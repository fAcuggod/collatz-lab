//! Module C (H012-c): Parallel cycle-root inverse DFS, sign-crossing leakage, and mod-32 De Bruijn.

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use collatz_core::{mul_mod_u128, pow_mod_u128};

use crate::math::{chi2_odd_mod32, comb_u128, m_star_mod, ord_mod, pow_u128, v0_table};

/// Exact anchor specification matching `experiment.py`.
pub struct AnchorSpec {
    pub label: &'static str,
    pub q: u64,
    pub c: i64,
    pub root: i128,
    pub cycle: &'static [i128],
}

pub const CYCLE_ANCHORS_Q3: &[AnchorSpec] = &[
    AnchorSpec { label: "3n+1 a=1 (triv)", q: 3, c: 1, root: 1, cycle: &[1] },
    AnchorSpec { label: "3n+1 a=-1 (fp)", q: 3, c: 1, root: -1, cycle: &[-1] },
    AnchorSpec { label: "3n-1 a=1 (fp)", q: 3, c: -1, root: 1, cycle: &[1] },
    AnchorSpec { label: "3n-1 a=5 (L=2)", q: 3, c: -1, root: 5, cycle: &[5, 7] },
    AnchorSpec {
        label: "3n-1 a=17 (L=7)",
        q: 3,
        c: -1,
        root: 17,
        cycle: &[17, 25, 37, 55, 41, 61, 91],
    },
    AnchorSpec { label: "3n+5 a=1 (L=1)", q: 3, c: 5, root: 1, cycle: &[1] },
    AnchorSpec { label: "3n+5 a=5 (scaled)", q: 3, c: 5, root: 5, cycle: &[5] },
    AnchorSpec { label: "3n+5 a=19 (L=3)", q: 3, c: 5, root: 19, cycle: &[19, 31, 49] },
    AnchorSpec { label: "3n+5 a=23 (L=3)", q: 3, c: 5, root: 23, cycle: &[23, 37, 29] },
    AnchorSpec { label: "3n+5 a=-5 (fp)", q: 3, c: 5, root: -5, cycle: &[-5] },
    AnchorSpec { label: "3n+7 a=5 (L=2)", q: 3, c: 7, root: 5, cycle: &[5, 11] },
    AnchorSpec { label: "3n+7 a=7 (scaled)", q: 3, c: 7, root: 7, cycle: &[7] },
    AnchorSpec { label: "3n+7 a=-7 (fp)", q: 3, c: 7, root: -7, cycle: &[-7] },
];

pub const CYCLE_ANCHORS_Q5: &[AnchorSpec] = &[
    AnchorSpec { label: "5n+1 a=1 (L=2)", q: 5, c: 1, root: 1, cycle: &[1, 3] },
    AnchorSpec { label: "5n+1 a=13 (L=3)", q: 5, c: 1, root: 13, cycle: &[13, 33, 83] },
    AnchorSpec { label: "5n+1 a=17 (L=3)", q: 5, c: 1, root: 17, cycle: &[17, 43, 27] },
];

pub const CYCLE_ANCHORS_Q7: &[AnchorSpec] = &[
    AnchorSpec { label: "7n+1 a=1 (L=1)", q: 7, c: 1, root: 1, cycle: &[1] },
];

/// Exact integer inverse DFS result row.
#[derive(Clone, Debug)]
pub struct IntRootRow {
    pub q: u64,
    pub c: i64,
    pub root: i128,
    pub s: u32,
    pub v_total: u32,
    pub active_exp: f64,
    pub n_mod: u128,
    pub n_pos: u128,
    pub n_prim: u128,
    pub ratio: f64,
    pub leak_frac: f64,
    pub mod32_all: [u128; 16],
    pub mod32_prim: [u128; 16],
    pub chi2_all: Option<f64>,
    pub chi2_prim: Option<f64>,
}

/// Exact modular inverse DFS result row for `m_*`.
#[derive(Clone, Debug)]
pub struct ModRootRow {
    pub q: u64,
    pub s: u32,
    pub v_total: u32,
    pub n_mod: u128,
    pub active_exp: f64,
    pub ratio: f64,
}

/// Unified entry per anchor series in JSON output.
#[derive(Clone, Debug)]
pub enum RootSeries {
    Integer(Vec<IntRootRow>),
    Modular(Vec<ModRootRow>),
}

/// Full H012-c output bundle.
#[derive(Clone, Debug)]
pub struct H012cOutput {
    pub roots_q3: Vec<(String, RootSeries)>,
    pub roots_q5: Vec<(String, RootSeries)>,
    pub roots_q7: Vec<(String, RootSeries)>,
    pub timing_ms: f64,
}

/// Addendum H012-c output for the high-`N_prim` `3n + 1 (a = 1)` control sweep (`V = 2s`).
#[derive(Clone, Debug)]
pub struct H012cA1TailOutput {
    pub s_min: u32,
    pub s_max: u32,
    pub rows: Vec<IntRootRow>,
    pub timing_ms: f64,
}

/// Exact parallel forward Syracuse sweep for `3n + 1 (a = 1)` at `V = 2s` (`s in s_min..=s_max`).
///
/// Matches `enum_integer_root_dfs(3, 1, 1, s, 2 * s, &[1])` bit-for-bit using `O(1)` memory.
/// Every odd `m` with `s`-step total `v_2`-sum `2s` ending at `1` satisfies `m <= (2^{2s} - 1) / 3^s`.
pub fn forward_syracuse_a1_sweep(s_min: u32, s_max: u32, threads: usize) -> Vec<IntRootRow> {
    assert!((1..=63).contains(&s_max) && s_min >= 1 && s_min <= s_max);
    let m_max = (((1u128 << (2 * s_max)) - 1) / pow_u128(3, s_max)) as u64;
    let num_odds = m_max.div_ceil(2) as usize;
    let span = (s_max - s_min + 1) as usize;
    let w = threads.clamp(1, 8).min(num_odds.max(1));

    let run_range = |start_idx: usize, end_idx: usize| -> (Vec<[u128; 16]>, Vec<[u128; 16]>) {
        let mut hist_mod = vec![[0u128; 16]; span];
        let mut hist_prim = vec![[0u128; 16]; span];

        for idx in start_idx..end_idx {
            let m = 2 * (idx as u64) + 1;
            let bucket = ((m & 31) >> 1) as usize;
            let mut x = u128::from(m);
            let mut v_sum = 0u32;
            let mut first_one: Option<u32> = if m == 1 { Some(0) } else { None };

            for step in 1..=s_max {
                // Upper bound: m_max(63) = 74,325,939 gives worst-case x_63 < 9.23e18 < 2^63,
                // and z_63 = 3*x_62 + 1 <= 1.85e19 (slightly above 2^64), still << 3.4e38 = u128::MAX.
                let z = 3u128 * x + 1;
                let tz = z.trailing_zeros();
                x = z >> tz;
                v_sum += tz;
                if x == 1 && first_one.is_none() {
                    first_one = Some(step);
                }
                if step >= s_min && x == 1 && v_sum == 2 * step {
                    let s_off = (step - s_min) as usize;
                    hist_mod[s_off][bucket] += 1;
                    if first_one == Some(step) {
                        hist_prim[s_off][bucket] += 1;
                    }
                }
                // If v_sum - step > s_max, then for every future step' <= s_max,
                // v_sum(step') >= v_sum + (step' - step) > s_max + step' >= 2 * step'.
                if v_sum > s_max + step {
                    break;
                }
            }
        }

        (hist_mod, hist_prim)
    };

    let (merged_mod, merged_prim) = if w == 1 {
        run_range(0, num_odds)
    } else {
        let chunk = num_odds.div_ceil(w);
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(w);
            for tid in 0..w {
                let start = tid * chunk;
                if start >= num_odds {
                    break;
                }
                let end = (start + chunk).min(num_odds);
                handles.push(scope.spawn(move || run_range(start, end)));
            }
            let mut mm = vec![[0u128; 16]; span];
            let mut mp = vec![[0u128; 16]; span];
            for h in handles {
                let (lm, lp) = h.join().expect("forward_syracuse_a1_sweep worker panicked");
                for i in 0..span {
                    for b in 0..16 {
                        mm[i][b] += lm[i][b];
                        mp[i][b] += lp[i][b];
                    }
                }
            }
            (mm, mp)
        })
    };

    let mut rows = Vec::with_capacity(span);
    for (i, s) in (s_min..=s_max).enumerate() {
        let v_total = 2 * s;
        let mod32_all = merged_mod[i];
        let mod32_prim = merged_prim[i];
        let n_mod: u128 = mod32_all.iter().sum();
        let n_prim: u128 = mod32_prim.iter().sum();
        let active_exp =
            (comb_u128(v_total - 1, s - 1) as f64) / (2.0 * (pow_u128(3, s - 1) as f64));
        let ratio = (n_mod as f64) / active_exp;
        rows.push(IntRootRow {
            q: 3,
            c: 1,
            root: 1,
            s,
            v_total,
            active_exp,
            n_mod,
            n_pos: n_mod,
            n_prim,
            ratio,
            leak_frac: 0.0,
            mod32_all,
            mod32_prim,
            chi2_all: chi2_odd_mod32(&mod32_all),
            chi2_prim: chi2_odd_mod32(&mod32_prim),
        });
    }
    rows
}

/// Run the `H012-c` addendum sweep for `3n + 1 (a = 1)` over `s = 18..=63` (`V = 2s`).
pub fn run_h012c_a1_tail(threads: usize) -> H012cA1TailOutput {
    let t0 = Instant::now();
    let s_min = 18u32;
    let s_max = 63u32;
    let rows = forward_syracuse_a1_sweep(s_min, s_max, threads);
    let timing_ms = t0.elapsed().as_secs_f64() * 1000.0;
    H012cA1TailOutput {
        s_min,
        s_max,
        rows,
        timing_ms,
    }
}

/// Exact signed `i128` inverse DFS enumerating all `u in C(s, V)` reaching `root`.
///
/// Uses `rem_euclid`/`div_euclid` (matching Python `%`/`//` on negative values) and checked shifts.
pub fn enum_integer_root_dfs(
    q: u64,
    c: i64,
    root: i128,
    s: u32,
    v_total: u32,
    cycle: &[i128],
) -> IntRootRow {
    let d_q = ord_mod(2, q) as u32;
    let v0_map = v0_table(q, c);
    let q_i128 = q as i128;
    let c_i128 = c as i128;

    struct DfsCtx<'a> {
        q: i128,
        c: i128,
        d_q: u32,
        s: u32,
        v0_map: &'a [i32],
        cycle: &'a [i128],
        n_mod: u128,
        n_pos: u128,
        n_prim: u128,
        mod32_all: [u128; 16],
        mod32_prim: [u128; 16],
    }

    fn dfs(ctx: &mut DfsCtx<'_>, y: i128, depth: u32, rem_v: u32, all_pos: bool, is_prim: bool) {
        if depth == ctx.s {
            if rem_v == 0 {
                ctx.n_mod += 1;
                let idx = ((y & 31) >> 1) as usize;
                ctx.mod32_all[idx] += 1;
                if all_pos {
                    ctx.n_pos += 1;
                    if is_prim {
                        ctx.n_prim += 1;
                        ctx.mod32_prim[idx] += 1;
                    }
                }
            }
            return;
        }
        let rem = y.rem_euclid(ctx.q) as usize;
        let v0 = ctx.v0_map[rem];
        if v0 < 0 {
            return;
        }
        let v0_u = v0 as u32;
        let rem_steps = ctx.s - depth;
        if rem_v < rem_steps {
            return;
        }
        let max_u = rem_v - (rem_steps - 1);
        let mut u = v0_u;
        while u <= max_u {
            let shifted = y
                .checked_shl(u)
                .expect("i128 overflow in enum_integer_root_dfs shift");
            let num = shifted
                .checked_sub(ctx.c)
                .expect("i128 overflow in enum_integer_root_dfs sub");
            debug_assert_eq!(num.rem_euclid(ctx.q), 0);
            let ny = num.div_euclid(ctx.q);
            let next_pos = all_pos && ny > 0;
            let next_prim = is_prim && !ctx.cycle.contains(&ny);
            dfs(ctx, ny, depth + 1, rem_v - u, next_pos, next_prim);
            u += ctx.d_q;
        }
    }

    let mut ctx = DfsCtx {
        q: q_i128,
        c: c_i128,
        d_q,
        s,
        v0_map: &v0_map,
        cycle,
        n_mod: 0,
        n_pos: 0,
        n_prim: 0,
        mod32_all: [0; 16],
        mod32_prim: [0; 16],
    };
    dfs(&mut ctx, root, 0, v_total, root > 0, true);
    let n_mod = ctx.n_mod;
    let n_pos = ctx.n_pos;
    let n_prim = ctx.n_prim;
    let mod32_all = ctx.mod32_all;
    let mod32_prim = ctx.mod32_prim;

    let active_exp = (comb_u128(v_total - 1, s - 1) as f64)
        / ((d_q as f64) * (pow_u128(q as u128, s - 1) as f64));
    let leak_frac = if n_mod > 0 {
        1.0 - (n_pos as f64) / (n_mod as f64)
    } else {
        0.0
    };
    let ratio = (n_mod as f64) / active_exp;
    let chi2_all = chi2_odd_mod32(&mod32_all);
    let chi2_prim = chi2_odd_mod32(&mod32_prim);

    IntRootRow {
        q,
        c,
        root,
        s,
        v_total,
        active_exp,
        n_mod,
        n_pos,
        n_prim,
        ratio,
        leak_frac,
        mod32_all,
        mod32_prim,
        chi2_all,
        chi2_prim,
    }
}

/// Exact modular inverse count `N_mod(s, V; a)` for arbitrary residue `a mod q^s`.
///
/// Uses overflow-proof `mul_mod_u128` for `((y_red * 2^u) - c) / q mod q^{rem_steps - 1}`
/// and memoizes on `(y_red, depth, rem_v)`.
pub fn enum_modular_root_dfs(q: u64, c: i64, root_mod_qs: u128, s: u32, v_total: u32) -> u128 {
    let d_q = ord_mod(2, q) as u32;
    let v0_map = v0_table(q, c);
    assert!(
        s <= u8::MAX as u32 && v_total <= u8::MAX as u32,
        "enum_modular_root_dfs packs (depth, rem_v) into (u8, u8); got s={s}, v_total={v_total}"
    );
    let q_u128 = q as u128;
    let pows_q: Vec<u128> = (0..=s).map(|k| pow_u128(q_u128, k)).collect();
    let c_mods: Vec<u128> = (0..=s as usize)
        .map(|k| {
            let m = pows_q[k];
            if c >= 0 {
                (c as u128) % m
            } else {
                let mag = (c as i128).unsigned_abs() % m;
                if mag == 0 { 0 } else { m - mag }
            }
        })
        .collect();
    // Precompute 2^u mod q^k for u in 0..=v_total, k in 0..=s
    let pow2_mod: Vec<Vec<u128>> = (0..=s as usize)
        .map(|k| {
            let m = pows_q[k];
            (0..=v_total)
                .map(|u| pow_mod_u128(2, u as u64, m))
                .collect()
        })
        .collect();

    struct ModCtx<'a> {
        q: u128,
        d_q: u32,
        s: u32,
        v0_map: &'a [i32],
        pows_q: &'a [u128],
        c_mods: &'a [u128],
        pow2_mod: &'a [Vec<u128>],
        memo: HashMap<(u128, u8, u8), u128>,
    }

    fn dfs(ctx: &mut ModCtx<'_>, y_mod: u128, depth: u32, rem_v: u32) -> u128 {
        if depth == ctx.s {
            return if rem_v == 0 { 1 } else { 0 };
        }
        let rem_steps = (ctx.s - depth) as usize;
        if rem_v < rem_steps as u32 {
            return 0;
        }
        let mod_cur = ctx.pows_q[rem_steps];
        let y_red = y_mod % mod_cur;
        let v0 = ctx.v0_map[(y_red % ctx.q) as usize];
        if v0 < 0 {
            return 0;
        }
        let v0_u = v0 as u32;
        if rem_steps == 1 {
            return if rem_v >= v0_u && (rem_v - v0_u).is_multiple_of(ctx.d_q) {
                1
            } else {
                0
            };
        }

        let key = (y_red, depth as u8, rem_v as u8);
        if depth > 0 {
            if let Some(&cached) = ctx.memo.get(&key) {
                return cached;
            }
        }

        let max_u = rem_v - (rem_steps as u32 - 1);
        let c_cur = ctx.c_mods[rem_steps];
        let p2_row = &ctx.pow2_mod[rem_steps];
        let mut total = 0u128;
        let mut u = v0_u;
        while u <= max_u {
            let prod = mul_mod_u128(y_red, p2_row[u as usize], mod_cur);
            let diff = if prod >= c_cur {
                prod - c_cur
            } else {
                prod + mod_cur - c_cur
            };
            debug_assert_eq!(diff % ctx.q, 0);
            let ny = diff / ctx.q;
            let sub = dfs(ctx, ny, depth + 1, rem_v - u);
            total = total
                .checked_add(sub)
                .expect("u128 overflow in enum_modular_root_dfs");
            u += ctx.d_q;
        }

        if depth > 0 {
            ctx.memo.insert(key, total);
        }
        total
    }

    let mut ctx = ModCtx {
        q: q_u128,
        d_q,
        s,
        v0_map: &v0_map,
        pows_q: &pows_q,
        c_mods: &c_mods,
        pow2_mod: &pow2_mod,
        memo: HashMap::new(),
    };
    dfs(&mut ctx, root_mod_qs % pows_q[s as usize], 0, v_total)
}

enum TaskKind {
    Q3Int { anchor_idx: usize, s: u32 },
    Q5Int { anchor_idx: usize, s: u32 },
    Q5Mod { s: u32 },
    Q7Int { anchor_idx: usize, s: u32 },
    Q7Mod { s: u32 },
}

enum TaskResult {
    Q3Int { anchor_idx: usize, row: IntRootRow },
    Q5Int { anchor_idx: usize, row: IntRootRow },
    Q5Mod { row: ModRootRow },
    Q7Int { anchor_idx: usize, row: IntRootRow },
    Q7Mod { row: ModRootRow },
}

/// Run full parallel H012-c sweeps across `q = 3, 5, 7` with `<= 8` threads.
pub fn run_h012c(threads: usize) -> H012cOutput {
    let t0 = Instant::now();
    let n_threads = threads.clamp(1, 8);

    // Build task list:
    // - roots_q3: all 13 anchors for even s in [12, 16] and every integer s in 18..=42
    //   plus extended s in 43..=48 for 3n+5 a=19, 3n+5 a=23, and 3n-1 a=5.
    // - roots_q5: 3 integer anchors + m_*=-1/3 for even s in 10..=28.
    // - roots_q7: 1 integer anchor + m_*=-1/5 for even s in 8..=22.
    let mut tasks: Vec<(u32, TaskKind)> = Vec::new();
    for (idx, anchor) in CYCLE_ANCHORS_Q3.iter().enumerate() {
        for &s in &[12u32, 14, 16] {
            tasks.push((2 * s, TaskKind::Q3Int { anchor_idx: idx, s }));
        }
        for s in 18..=42 {
            tasks.push((2 * s, TaskKind::Q3Int { anchor_idx: idx, s }));
        }
        if matches!(
            anchor.label,
            "3n+5 a=19 (L=3)" | "3n+5 a=23 (L=3)" | "3n-1 a=5 (L=2)"
        ) {
            for s in 43..=48 {
                tasks.push((2 * s, TaskKind::Q3Int { anchor_idx: idx, s }));
            }
        }
    }
    for (idx, _) in CYCLE_ANCHORS_Q5.iter().enumerate() {
        for s in (10..=28).step_by(2) {
            tasks.push((3 * s, TaskKind::Q5Int { anchor_idx: idx, s }));
        }
    }
    for s in (10..=28).step_by(2) {
        tasks.push((3 * s + 100, TaskKind::Q5Mod { s }));
    }
    for (idx, _) in CYCLE_ANCHORS_Q7.iter().enumerate() {
        for s in (8..=22).step_by(2) {
            tasks.push((4 * s, TaskKind::Q7Int { anchor_idx: idx, s }));
        }
    }
    for s in (8..=22).step_by(2) {
        tasks.push((4 * s + 100, TaskKind::Q7Mod { s }));
    }

    // Schedule heaviest tasks first to prevent straggler tail.
    tasks.sort_by_key(|a| std::cmp::Reverse(a.0));

    let next_idx = AtomicUsize::new(0);
    let total_tasks = tasks.len();
    let results_per_worker: Vec<Vec<TaskResult>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(n_threads);
        for _ in 0..n_threads {
            let next_ref = &next_idx;
            let tasks_ref = &tasks;
            handles.push(scope.spawn(move || {
                let mut local = Vec::new();
                loop {
                    let i = next_ref.fetch_add(1, Ordering::Relaxed);
                    if i >= total_tasks {
                        break;
                    }
                    let res = match tasks_ref[i].1 {
                        TaskKind::Q3Int { anchor_idx, s } => {
                            let a = &CYCLE_ANCHORS_Q3[anchor_idx];
                            TaskResult::Q3Int {
                                anchor_idx,
                                row: enum_integer_root_dfs(a.q, a.c, a.root, s, 2 * s, a.cycle),
                            }
                        }
                        TaskKind::Q5Int { anchor_idx, s } => {
                            let a = &CYCLE_ANCHORS_Q5[anchor_idx];
                            TaskResult::Q5Int {
                                anchor_idx,
                                row: enum_integer_root_dfs(a.q, a.c, a.root, s, 3 * s, a.cycle),
                            }
                        }
                        TaskKind::Q5Mod { s } => {
                            let v_total = 3 * s;
                            let mod_qs = pow_u128(5, s);
                            let ms = m_star_mod(5, 1, mod_qs);
                            let cnt = enum_modular_root_dfs(5, 1, ms, s, v_total);
                            let exp = (comb_u128(v_total - 1, s - 1) as f64)
                                / (4.0 * (pow_u128(5, s - 1) as f64));
                            TaskResult::Q5Mod {
                                row: ModRootRow {
                                    q: 5,
                                    s,
                                    v_total,
                                    n_mod: cnt,
                                    active_exp: exp,
                                    ratio: (cnt as f64) / exp,
                                },
                            }
                        }
                        TaskKind::Q7Int { anchor_idx, s } => {
                            let a = &CYCLE_ANCHORS_Q7[anchor_idx];
                            TaskResult::Q7Int {
                                anchor_idx,
                                row: enum_integer_root_dfs(a.q, a.c, a.root, s, 4 * s, a.cycle),
                            }
                        }
                        TaskKind::Q7Mod { s } => {
                            let v_total = 4 * s;
                            let mod_qs = pow_u128(7, s);
                            let ms = m_star_mod(7, 1, mod_qs);
                            let cnt = enum_modular_root_dfs(7, 1, ms, s, v_total);
                            let exp = (comb_u128(v_total - 1, s - 1) as f64)
                                / (3.0 * (pow_u128(7, s - 1) as f64));
                            TaskResult::Q7Mod {
                                row: ModRootRow {
                                    q: 7,
                                    s,
                                    v_total,
                                    n_mod: cnt,
                                    active_exp: exp,
                                    ratio: (cnt as f64) / exp,
                                },
                            }
                        }
                    };
                    local.push(res);
                }
                local
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let mut q3_vecs: Vec<Vec<IntRootRow>> = vec![Vec::new(); CYCLE_ANCHORS_Q3.len()];
    let mut q5_vecs: Vec<Vec<IntRootRow>> = vec![Vec::new(); CYCLE_ANCHORS_Q5.len()];
    let mut q5_mod = Vec::new();
    let mut q7_vecs: Vec<Vec<IntRootRow>> = vec![Vec::new(); CYCLE_ANCHORS_Q7.len()];
    let mut q7_mod = Vec::new();

    for bucket in results_per_worker {
        for item in bucket {
            match item {
                TaskResult::Q3Int { anchor_idx, row } => q3_vecs[anchor_idx].push(row),
                TaskResult::Q5Int { anchor_idx, row } => q5_vecs[anchor_idx].push(row),
                TaskResult::Q5Mod { row } => q5_mod.push(row),
                TaskResult::Q7Int { anchor_idx, row } => q7_vecs[anchor_idx].push(row),
                TaskResult::Q7Mod { row } => q7_mod.push(row),
            }
        }
    }

    let mut roots_q3 = Vec::with_capacity(CYCLE_ANCHORS_Q3.len());
    for (idx, mut rows) in q3_vecs.into_iter().enumerate() {
        rows.sort_by_key(|r| r.s);
        roots_q3.push((CYCLE_ANCHORS_Q3[idx].label.to_string(), RootSeries::Integer(rows)));
    }

    let mut roots_q5 = Vec::with_capacity(CYCLE_ANCHORS_Q5.len() + 1);
    for (idx, mut rows) in q5_vecs.into_iter().enumerate() {
        rows.sort_by_key(|r| r.s);
        roots_q5.push((CYCLE_ANCHORS_Q5[idx].label.to_string(), RootSeries::Integer(rows)));
    }
    q5_mod.sort_by_key(|r| r.s);
    roots_q5.push(("5n+1 m_*=-1/3".to_string(), RootSeries::Modular(q5_mod)));

    let mut roots_q7 = Vec::with_capacity(CYCLE_ANCHORS_Q7.len() + 1);
    for (idx, mut rows) in q7_vecs.into_iter().enumerate() {
        rows.sort_by_key(|r| r.s);
        roots_q7.push((CYCLE_ANCHORS_Q7[idx].label.to_string(), RootSeries::Integer(rows)));
    }
    q7_mod.sort_by_key(|r| r.s);
    roots_q7.push(("7n+1 m_*=-1/5".to_string(), RootSeries::Modular(q7_mod)));

    let timing_ms = t0.elapsed().as_secs_f64() * 1000.0;
    H012cOutput {
        roots_q3,
        roots_q5,
        roots_q7,
        timing_ms,
    }
}
