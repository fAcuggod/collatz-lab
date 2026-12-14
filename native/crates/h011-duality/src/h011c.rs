//! H011-c:
//! 1) Parallel `a = 1` forward Syracuse sweep (`s = 18..=60`, `V = 2s`) with mod-32 histograms
//!    and `1,000,000`-sample seeded `D_u < 2^V` barrier null (`s in {48, 54, 60}`).
//! 2) Off-center `a = 1` forward sweep (`(20,48)..(30,66)`) with analytic `d = 1` and `d = 2` priors.
//! 3) Parallel `O(1.5^s)` mod-`3^{s-k}` pruned inverse-tree DFS (`s = 16..=30` step `2`) on `a = 1`,
//!    `a = 3^s - 1`, and `M = 256` SplitMix64 uniform units.
//! 4) Independent exact MitM counter for verification tests.

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use collatz_core::pow3_u128;

use crate::h011b::{build_left_prefix_dp_u128, build_right_suffix_table};
use crate::math::{chi2_and_tv_16, pow_mod, BinomTable, SplitMix64, U256};

pub const UNIT_ENSEMBLE_SEED: u64 = 0x2026_0411_0000_0011;
pub const BARRIER_NULL_BASE_SEED: u64 = 0x2026_0411_B480_0000;
pub const BARRIER_SAMPLES: usize = 1_000_000;
pub const ENSEMBLE_SIZE: usize = 256;

#[derive(Clone, Debug)]
pub struct H011cBarrierStats {
    pub pass_count: usize,
    pub total_samples: usize,
    pub pass_frac: f64,
    pub hist_barrier: [u128; 16],
    pub chi2_barrier_vs_unif: f64,
    pub tv_barrier_vs_unif: f64,
    pub chi2_prim_vs_barrier: f64,
    pub tv_prim_vs_barrier: f64,
    pub chi2_mod_vs_barrier: f64,
    pub tv_mod_vs_barrier: f64,
}

#[derive(Clone, Debug)]
pub struct H011cForwardRecord {
    pub s: u32,
    pub v: u32,
    pub n_mod: u128,
    pub n_prim: u128,
    pub unit_exp: f64,
    pub mod_over_unit_exp: f64,
    pub prim_over_mod: f64,
    pub hist_mod: [u128; 16],
    pub hist_prim: [u128; 16],
    pub chi2_prim_vs_unif: f64,
    pub tv_prim_vs_unif: f64,
    pub chi2_mod_vs_unif: f64,
    pub tv_mod_vs_unif: f64,
    pub chi2_prim_vs_uncond: f64,
    pub tv_prim_vs_uncond: f64,
    pub chi2_mod_vs_uncond: f64,
    pub tv_mod_vs_uncond: f64,
    pub barrier: Option<H011cBarrierStats>,
}

#[derive(Clone, Debug)]
pub struct H011cOffCenterRecord {
    pub s: u32,
    pub v: u32,
    pub v_over_s: f64,
    pub n_mod: u128,
    pub n_prim: u128,
    pub hist_prim: [u128; 16],
    pub chi2_prim_vs_unif: f64,
    pub tv_prim_vs_unif: f64,
    pub chi2_prim_vs_uncond: f64,
    pub tv_prim_vs_uncond: f64,
    pub chi2_prim_vs_d1: f64,
    pub tv_prim_vs_d1: f64,
    pub chi2_prim_vs_d2: f64,
    pub tv_prim_vs_d2: f64,
    pub d2_chi2_reduction_pct: f64,
}

#[derive(Clone, Debug)]
pub struct H011cUnitContrastRecord {
    pub s: u32,
    pub v: u32,
    pub unit_exp: f64,
    pub n_mod_1: u128,
    pub ratio_1: f64,
    pub n_mod_minus1: u128,
    pub ratio_minus1: f64,
    pub ensemble_m: usize,
    pub ensemble_mean_count: f64,
    pub ensemble_mean_ratio: f64,
    pub ensemble_se_ratio: f64,
    pub ensemble_median_ratio: f64,
    pub ensemble_min_ratio: f64,
    pub ensemble_max_ratio: f64,
    pub ensemble_frac_below_0_5: f64,
    pub wall_ms: f64,
}

#[derive(Clone, Debug)]
pub struct H011cResult {
    pub forward_sweep: Vec<H011cForwardRecord>,
    pub offcenter_sweep: Vec<H011cOffCenterRecord>,
    pub unit_contrast: Vec<H011cUnitContrastRecord>,
    pub peak_ram_est_bytes: u64,
    pub total_wall_ms: f64,
}

/// Exact unconditioned `(s, V)` marginal probability vector on the 16 odd classes mod 32 (`s >= 5`).
pub fn unconditioned_mod32_marginal(s: usize, v: usize, binom: &BinomTable) -> [f64; 16] {
    assert!(s >= 5);
    let max_wt = v - (s - 4);
    let right_table = build_right_suffix_table(s, v, 5, max_wt);
    let stride_w = max_wt + 1;
    let mut counts = [0u128; 16];

    for t in 1..=4usize {
        let s_mid = s - t;
        for wt in 4..=max_wt {
            if wt + s_mid > v {
                break;
            }
            let ways = binom.compositions(s_mid, v - wt);
            if ways == 0 {
                continue;
            }
            let off = (t * stride_w + wt) * 16;
            for m_idx in 0..16 {
                let rc = right_table[off + m_idx];
                if rc != 0 {
                    counts[m_idx] += rc * ways;
                }
            }
        }
    }

    let total: u128 = counts.iter().sum();
    debug_assert_eq!(total, binom.compositions(s, v));
    let total_f = total as f64;
    let mut probs = [0.0_f64; 16];
    for i in 0..16 {
        probs[i] = (counts[i] as f64) / total_f;
    }
    probs
}

/// Purely analytic `d = 1` and `d = 2` root-conditioned combinatorial priors mod 32 (`a = 1` primitive).
pub fn analytic_root_conditioned_priors(
    s: usize,
    v: usize,
    binom: &BinomTable,
) -> ([f64; 16], [f64; 16]) {
    assert!(s >= 10);
    let right_table = build_right_suffix_table(s, v, 5, v);
    let stride_w = v + 1;

    // Precompute rem_counts(s_rem, v_rem)[m_idx] for s_rem in {s - 1, s - 2}.
    let build_rem = |s_rem: usize| -> Vec<[u128; 16]> {
        let mut out = vec![[0u128; 16]; v + 1];
        for (v_rem, slot) in out.iter_mut().enumerate().take(v + 1).skip(s_rem) {
            let mut acc = [0u128; 16];
            for t in 1..=4usize {
                let s_mid = s_rem - t;
                for wt in 4..=(v_rem - s_mid) {
                    let ways = binom.compositions(s_mid, v_rem - wt);
                    if ways == 0 {
                        continue;
                    }
                    let off = (t * stride_w + wt) * 16;
                    for m_idx in 0..16 {
                        let rc = right_table[off + m_idx];
                        if rc != 0 {
                            acc[m_idx] += rc * ways;
                        }
                    }
                }
            }
            *slot = acc;
        }
        out
    };

    let rem_d1 = build_rem(s - 1);
    let rem_d2 = build_rem(s - 2);

    let mut counts_d1 = [0u128; 16];
    let mut counts_d2 = [0u128; 16];

    let max_u1 = v - (s - 1);
    for u1 in (4..=max_u1).step_by(2) {
        if u1 % 6 == 0 {
            continue;
        }
        let c1 = &rem_d1[v - u1];
        for m_idx in 0..16 {
            counts_d1[m_idx] += c1[m_idx];
        }

        // y1 = (2^{u1} - 1) / 3; we need y1 mod 9 to avoid dead leaf y2 (3 | y2).
        let y1_mod9 = (((pow_mod(2, u1 as u64, 27) + 26) % 27) / 3) as u64;
        let y1_mod3 = y1_mod9 % 3;
        debug_assert_ne!(y1_mod3, 0);

        let start_u2 = if y1_mod3 == 1 { 2 } else { 1 };
        let max_u2 = v - u1 - (s - 2);
        let mut p2_mod9 = (1u64 << start_u2) % 9;
        for u2 in (start_u2..=max_u2).step_by(2) {
            if (p2_mod9 * y1_mod9) % 9 != 1 {
                let c2 = &rem_d2[v - u1 - u2];
                for m_idx in 0..16 {
                    counts_d2[m_idx] += c2[m_idx];
                }
            }
            p2_mod9 = (p2_mod9 * 4) % 9;
        }
    }

    let to_probs = |c: &[u128; 16]| -> [f64; 16] {
        let tot: u128 = c.iter().sum();
        let tf = tot as f64;
        let mut p = [0.0_f64; 16];
        for i in 0..16 {
            p[i] = (c[i] as f64) / tf;
        }
        p
    };

    (to_probs(&counts_d1), to_probs(&counts_d2))
}

/// Parallel forward Syracuse sweep for `a = 1` over `s in s_min..=s_max` at `V = 2s`.
pub fn forward_syracuse_a1_sweep(
    s_min: u32,
    s_max: u32,
    threads: usize,
) -> (Vec<[u128; 16]>, Vec<[u128; 16]>) {
    assert!((1..=60).contains(&s_max) && s_min <= s_max);
    let m_max = (((1u128 << (2 * s_max)) - 1) / pow3_u128(s_max)) as u64;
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
                // If v_sum - step > s_max, then at any later s <= s_max, v_sum(s) >= v_sum + (s - step) > s_max + s >= 2*s.
                if v_sum > s_max + step {
                    break;
                }
            }
        }

        (hist_mod, hist_prim)
    };

    if w == 1 {
        return run_range(0, num_odds);
    }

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
        let mut merged_mod = vec![[0u128; 16]; span];
        let mut merged_prim = vec![[0u128; 16]; span];
        for h in handles {
            let (lm, lp) = h.join().expect("forward_syracuse_a1_sweep worker panicked");
            for i in 0..span {
                for b in 0..16 {
                    merged_mod[i][b] += lm[i][b];
                    merged_prim[i][b] += lp[i][b];
                }
            }
        }
        (merged_mod, merged_prim)
    })
}

/// Forward Syracuse sweep for a single off-center `(s, V)` slice (`a = 1`).
pub fn forward_syracuse_a1_single(s: u32, v: u32, threads: usize) -> ([u128; 16], [u128; 16]) {
    assert!((1..=60).contains(&s) && v <= 120);
    let m_max = (((1u128 << v) - 1) / pow3_u128(s)) as u64;
    let num_odds = m_max.div_ceil(2) as usize;
    let w = threads.clamp(1, 8).min(num_odds.max(1));

    let run_range = |start_idx: usize, end_idx: usize| -> ([u128; 16], [u128; 16]) {
        let mut hist_mod = [0u128; 16];
        let mut hist_prim = [0u128; 16];

        for idx in start_idx..end_idx {
            let m = 2 * (idx as u64) + 1;
            let bucket = ((m & 31) >> 1) as usize;
            let mut x = u128::from(m);
            let mut v_sum = 0u32;
            let mut prim_ok = m > 1;

            for step in 1..=s {
                let z = 3u128 * x + 1;
                let tz = z.trailing_zeros();
                x = z >> tz;
                v_sum += tz;
                if step < s && x == 1 {
                    prim_ok = false;
                }
                if v_sum + (s - step) > v {
                    break;
                }
                if step == s && x == 1 && v_sum == v {
                    hist_mod[bucket] += 1;
                    if prim_ok {
                        hist_prim[bucket] += 1;
                    }
                }
            }
        }

        (hist_mod, hist_prim)
    };

    if w == 1 {
        return run_range(0, num_odds);
    }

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
        let mut merged_mod = [0u128; 16];
        let mut merged_prim = [0u128; 16];
        for h in handles {
            let (lm, lp) = h.join().expect("forward_syracuse_a1_single worker panicked");
            for b in 0..16 {
                merged_mod[b] += lm[b];
                merged_prim[b] += lp[b];
            }
        }
        (merged_mod, merged_prim)
    })
}

/// Seeded `1,000,000`-sample uniform composition sampler filtering on exact `U256` `D_u < 2^V`.
pub fn sample_barrier_null(
    s: usize,
    v: usize,
    n_samples: usize,
    base_seed: u64,
    threads: usize,
) -> (usize, [u128; 16]) {
    assert!(s >= 5 && v <= 120);
    let w = threads.clamp(1, 8).min(n_samples.max(1));

    let mut pow3_tab = Vec::with_capacity(s);
    let mut p3 = 1u128;
    for _ in 0..s {
        pow3_tab.push(U256::from_u128(p3));
        p3 = p3.checked_mul(3).expect("pow3 fits in u128 for s <= 60");
    }

    // 3^{-s} mod 32
    let inv3s = crate::math::inv_pow3_mod_pow2(s, 5);

    let run_worker = |tid: usize, count: usize, pow3_ref: &[U256]| -> (usize, [u128; 16]) {
        let seed = base_seed ^ (tid as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let mut rng = SplitMix64::new(seed);
        let mut pool: Vec<u16> = (1..v as u16).collect();
        let mut cuts = vec![0u16; s - 1];
        let mut u_parts = vec![0u32; s];
        let mut pass_count = 0usize;
        let mut hist = [0u128; 16];

        for _ in 0..count {
            // Partial Fisher-Yates for s - 1 distinct cut points in 1..V.
            let n_pool = pool.len();
            for i in 0..(s - 1) {
                let j = i + rng.gen_range_u64((n_pool - i) as u64) as usize;
                pool.swap(i, j);
                cuts[i] = pool[i];
            }
            cuts.sort_unstable();

            let mut prev = 0u16;
            for i in 0..(s - 1) {
                u_parts[i] = (cuts[i] - prev) as u32;
                prev = cuts[i];
            }
            u_parts[s - 1] = (v as u16 - prev) as u32;

            // Exact U256 check: D_u = sum_{j=0}^{s-1} 3^{s-1-j} * 2^{W_j} < 2^V.
            let mut acc = U256::default();
            let mut w_acc = 0u32;
            let mut ok = true;
            for (j, &uk) in u_parts.iter().rev().enumerate() {
                let Some(term) = pow3_ref[s - 1 - j].checked_shl(w_acc) else {
                    ok = false;
                    break;
                };
                let Some(next) = acc.checked_add(term) else {
                    ok = false;
                    break;
                };
                if !next.lt_pow2(v as u32) {
                    ok = false;
                    break;
                }
                acc = next;
                w_acc += uk;
            }

            if ok {
                pass_count += 1;
                // Compute m_u mod 32 directly from acc.lo (since V >= 5 => 2^V == 0 mod 32).
                let d_mod = (acc.lo as u64) & 31;
                let m_val = 0u64.wrapping_sub(d_mod).wrapping_mul(inv3s) & 31;
                hist[(m_val >> 1) as usize] += 1;
            }
        }

        (pass_count, hist)
    };

    let base_chunk = n_samples / w;
    let rem = n_samples % w;
    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(w);
        let pow3_ref = &pow3_tab;
        for tid in 0..w {
            let count = base_chunk + usize::from(tid < rem);
            handles.push(scope.spawn(move || run_worker(tid, count, pow3_ref)));
        }
        let mut total_pass = 0usize;
        let mut merged = [0u128; 16];
        for h in handles {
            let (p, lh) = h.join().expect("sample_barrier_null worker panicked");
            total_pass += p;
            for b in 0..16 {
                merged[b] += lh[b];
            }
        }
        (total_pass, merged)
    })
}

/// Exact `O(1.5^s)` mod-`3^{s-k}` pruned inverse-tree DFS for `N_mod(s, V; a)` (`1 <= s <= 39`).
pub fn dfs_count_mod3s(s: u32, v: u32, a: u64) -> u128 {
    assert!((1..=39).contains(&s) && v >= s);
    let mut pow3 = Vec::with_capacity(s as usize + 1);
    let mut p = 1u64;
    for _ in 0..=s {
        pow3.push(p);
        p *= 3;
    }
    let a_mod = a % pow3[s as usize];
    if a_mod.is_multiple_of(3) {
        return 0;
    }
    if s == 1 {
        let want_even = a_mod == 1;
        return u128::from((v & 1 == 0) == want_even);
    }

    fn rec(k: u32, u_sum: u32, r: u64, s: u32, v: u32, pow3: &[u64]) -> u128 {
        if k == s {
            let u = v - u_sum;
            let r3 = r % 3;
            let ok = (r3 == 1 && (u & 1) == 0) || (r3 == 2 && (u & 1) == 1);
            return u128::from(ok);
        }

        let m = pow3[(s - k + 1) as usize];
        let r3 = r % 3;
        if r3 == 0 {
            return 0;
        }
        let start_u = if r3 == 1 { 2 } else { 1 };
        let max_u = v - u_sum - (s - k);
        if start_u > max_u {
            return 0;
        }

        let mut pow2_r = (r << start_u) % m;
        let mut tot = 0u128;
        let mut u = start_u;
        loop {
            let val = if pow2_r == 0 { m - 1 } else { pow2_r - 1 };
            let r_next = val / 3;
            if r_next % 3 != 0 {
                tot += rec(k + 1, u_sum + u, r_next, s, v, pow3);
            }
            u += 2;
            if u > max_u {
                break;
            }
            pow2_r = (pow2_r << 2) % m;
        }
        tot
    }

    rec(1, 0, a_mod, s, v, &pow3)
}

/// Independent exact Meet-in-the-Middle counter for `N_mod(s, V; a)` (`2 <= s <= 20`)
/// verifying Theorem 2(3) against pruned DFS and forward sweep.
pub fn mitm_count_mod3s(s: u32, v: u32, a: u128) -> u128 {
    assert!((2..=20).contains(&s) && v >= s && v <= 90, "v={v} exceeds u128-safe MitM limit (90)");
    let s_l = s / 2;
    let s_r = s - s_l;
    let mod_l = pow3_u128(s_l);
    let mod_r = pow3_u128(s_r);
    let mod_s = pow3_u128(s);
    let a_s = a % mod_s;
    if a_s.is_multiple_of(3) || a_s == 0 {
        return 0;
    }

    // Left pruned DFS generating exact valid (u_1..u_{s_l}) with (2^{U_L} * a_s - D_{u_L}) / 3^{s_l} >= 1.
    let mut left_map: HashMap<(u32, usize), u128> = HashMap::new();

    #[allow(clippy::too_many_arguments)]
    fn dfs_left(
        k: u32,
        u_sum: u32,
        d_l: u128,
        r_mod: u128,
        s_l: u32,
        s_r: u32,
        v: u32,
        a_s: u128,
        mod_l: u128,
        mod_r: u128,
        left_map: &mut HashMap<(u32, usize), u128>,
    ) {
        if k > s_l {
            let lhs = a_s.checked_mul(1u128 << u_sum).expect("u128 overflow in MitM lhs");
            if lhs > d_l {
                let diff = lhs - d_l;
                debug_assert_eq!(diff % mod_l, 0);
                let y = diff / mod_l;
                let y_mod = (y % mod_r) as usize;
                *left_map.entry((u_sum, y_mod)).or_insert(0) += 1;
            }
            return;
        }
        let m = pow3_u128(s_l - k + 1);
        let r3 = r_mod % 3;
        if r3 == 0 {
            return;
        }
        let start_u = if r3 == 1 { 2 } else { 1 };
        let max_u = v - u_sum - (s_l - k) - s_r;
        let p3_k = pow3_u128(k - 1);
        for u in (start_u..=max_u).step_by(2) {
            let val = (((1u128 << u) % m) * r_mod + m - 1) % m;
            let r_next = val / 3;
            if k < s_l && r_next.is_multiple_of(3) {
                continue;
            }
            let d_next = (d_l << u) + p3_k;
            dfs_left(
                k + 1,
                u_sum + u,
                d_next,
                r_next,
                s_l,
                s_r,
                v,
                a_s,
                mod_l,
                mod_r,
                left_map,
            );
        }
    }

    dfs_left(
        1,
        0,
        0,
        a_s % mod_l,
        s_l,
        s_r,
        v,
        a_s,
        mod_l,
        mod_r,
        &mut left_map,
    );

    let right_dp = build_left_prefix_dp_u128(s_r, (v - s_l) as usize);
    let mod_r_usize = mod_r as usize;
    let mut total = 0u128;
    for ((u_l, y_mod), cnt_l) in left_map {
        let u_r = (v - u_l) as usize;
        let cnt_r = right_dp[u_r * mod_r_usize + y_mod];
        total += cnt_l * cnt_r;
    }
    total
}

/// Run all `H011-c` components (`forward_sweep`, `offcenter_sweep`, `unit_contrast`).
pub fn run_h011c(threads: usize) -> H011cResult {
    let t_all = Instant::now();
    let binom = BinomTable::new(124);
    let unif_q = [1.0 / 16.0; 16];
    let mut peak_ram_est_bytes: u64 = 0;

    // 1. Parallel a = 1 forward sweep (s = 18..=60, V = 2s).
    let (h_mods, h_prims) = forward_syracuse_a1_sweep(18, 60, threads);
    let mut forward_sweep = Vec::with_capacity(43);
    for (idx, s) in (18..=60u32).enumerate() {
        let v = 2 * s;
        let hist_mod = h_mods[idx];
        let hist_prim = h_prims[idx];
        let n_mod: u128 = hist_mod.iter().sum();
        let n_prim: u128 = hist_prim.iter().sum();

        let total_comp = binom.compositions(s as usize, v as usize) as f64;
        let unit_exp = total_comp / (2.0 * (pow3_u128(s - 1) as f64));
        let mod_over_unit_exp = (n_mod as f64) / unit_exp;
        let prim_over_mod = if n_mod > 0 {
            (n_prim as f64) / (n_mod as f64)
        } else {
            0.0
        };

        let q_uncond = unconditioned_mod32_marginal(s as usize, v as usize, &binom);
        let (chi2_prim_vs_unif, tv_prim_vs_unif) = chi2_and_tv_16(&hist_prim, &unif_q);
        let (chi2_mod_vs_unif, tv_mod_vs_unif) = chi2_and_tv_16(&hist_mod, &unif_q);
        let (chi2_prim_vs_uncond, tv_prim_vs_uncond) = chi2_and_tv_16(&hist_prim, &q_uncond);
        let (chi2_mod_vs_uncond, tv_mod_vs_uncond) = chi2_and_tv_16(&hist_mod, &q_uncond);

        let barrier = if matches!(s, 48 | 54 | 60) {
            let (pass_count, hist_barrier) = sample_barrier_null(
                s as usize,
                v as usize,
                BARRIER_SAMPLES,
                BARRIER_NULL_BASE_SEED + u64::from(s),
                threads,
            );
            let mut q_barrier = [0.0_f64; 16];
            let pass_f = pass_count as f64;
            for b in 0..16 {
                q_barrier[b] = (hist_barrier[b] as f64) / pass_f;
            }
            let (chi2_barrier_vs_unif, tv_barrier_vs_unif) =
                chi2_and_tv_16(&hist_barrier, &unif_q);
            let (chi2_prim_vs_barrier, tv_prim_vs_barrier) =
                chi2_and_tv_16(&hist_prim, &q_barrier);
            let (chi2_mod_vs_barrier, tv_mod_vs_barrier) =
                chi2_and_tv_16(&hist_mod, &q_barrier);
            Some(H011cBarrierStats {
                pass_count,
                total_samples: BARRIER_SAMPLES,
                pass_frac: pass_f / (BARRIER_SAMPLES as f64),
                hist_barrier,
                chi2_barrier_vs_unif,
                tv_barrier_vs_unif,
                chi2_prim_vs_barrier,
                tv_prim_vs_barrier,
                chi2_mod_vs_barrier,
                tv_mod_vs_barrier,
            })
        } else {
            None
        };

        forward_sweep.push(H011cForwardRecord {
            s,
            v,
            n_mod,
            n_prim,
            unit_exp,
            mod_over_unit_exp,
            prim_over_mod,
            hist_mod,
            hist_prim,
            chi2_prim_vs_unif,
            tv_prim_vs_unif,
            chi2_mod_vs_unif,
            tv_mod_vs_unif,
            chi2_prim_vs_uncond,
            tv_prim_vs_uncond,
            chi2_mod_vs_uncond,
            tv_mod_vs_uncond,
            barrier,
        });
    }

    // 2. Off-center a = 1 forward sweep.
    let offcenter_pairs: [(u32, u32); 7] = [
        (20, 48),
        (20, 50),
        (22, 52),
        (24, 56),
        (26, 60),
        (28, 64),
        (30, 66),
    ];
    let mut offcenter_sweep = Vec::with_capacity(offcenter_pairs.len());
    for &(s, v) in &offcenter_pairs {
        let (hist_mod, hist_prim) = forward_syracuse_a1_single(s, v, threads);
        let n_mod: u128 = hist_mod.iter().sum();
        let n_prim: u128 = hist_prim.iter().sum();
        let q_uncond = unconditioned_mod32_marginal(s as usize, v as usize, &binom);
        let (q_d1, q_d2) = analytic_root_conditioned_priors(s as usize, v as usize, &binom);

        let (chi2_prim_vs_unif, tv_prim_vs_unif) = chi2_and_tv_16(&hist_prim, &unif_q);
        let (chi2_prim_vs_uncond, tv_prim_vs_uncond) = chi2_and_tv_16(&hist_prim, &q_uncond);
        let (chi2_prim_vs_d1, tv_prim_vs_d1) = chi2_and_tv_16(&hist_prim, &q_d1);
        let (chi2_prim_vs_d2, tv_prim_vs_d2) = chi2_and_tv_16(&hist_prim, &q_d2);
        let d2_chi2_reduction_pct = (1.0 - chi2_prim_vs_d2 / chi2_prim_vs_uncond) * 100.0;

        offcenter_sweep.push(H011cOffCenterRecord {
            s,
            v,
            v_over_s: (v as f64) / (s as f64),
            n_mod,
            n_prim,
            hist_prim,
            chi2_prim_vs_unif,
            tv_prim_vs_unif,
            chi2_prim_vs_uncond,
            tv_prim_vs_uncond,
            chi2_prim_vs_d1,
            tv_prim_vs_d1,
            chi2_prim_vs_d2,
            tv_prim_vs_d2,
            d2_chi2_reduction_pct,
        });
    }

    // 3. Parallel O(1.5^s) pruned inverse-tree DFS for s in [16, 30] step 2.
    let w = threads.clamp(1, 8);
    let mut unit_contrast = Vec::with_capacity(8);
    for s in (16..=30u32).step_by(2) {
        let t_s = Instant::now();
        let v = 2 * s;
        let mod_s = pow3_u128(s) as u64;
        let unit_exp =
            (binom.compositions(s as usize, v as usize) as f64) / (2.0 * (pow3_u128(s - 1) as f64));

        let mut rng = SplitMix64::new(UNIT_ENSEMBLE_SEED ^ u64::from(s));
        let mut targets = Vec::with_capacity(ENSEMBLE_SIZE + 2);
        targets.push(1u64);
        targets.push(mod_s - 1);
        for _ in 0..ENSEMBLE_SIZE {
            targets.push(rng.sample_unit_mod_pow3(s));
        }

        let mut counts = vec![0u128; targets.len()];
        let next_idx = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(w);
            let targets_ref = &targets;
            let idx_ref = &next_idx;
            for _ in 0..w {
                handles.push(scope.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let i = idx_ref.fetch_add(1, Ordering::Relaxed);
                        if i >= targets_ref.len() {
                            break;
                        }
                        local.push((i, dfs_count_mod3s(s, v, targets_ref[i])));
                    }
                    local
                }));
            }
            for h in handles {
                for (i, c) in h.join().expect("unit contrast DFS worker panicked") {
                    counts[i] = c;
                }
            }
        });

        let n_mod_1 = counts[0];
        let n_mod_minus1 = counts[1];
        let mut ratios: Vec<f64> = counts[2..]
            .iter()
            .map(|&c| (c as f64) / unit_exp)
            .collect();
        let ens_sum_counts: f64 = counts[2..].iter().map(|&c| c as f64).sum();
        let ensemble_mean_count = ens_sum_counts / (ENSEMBLE_SIZE as f64);
        let ensemble_mean_ratio = ratios.iter().sum::<f64>() / (ENSEMBLE_SIZE as f64);
        let var = ratios
            .iter()
            .map(|&r| {
                let d = r - ensemble_mean_ratio;
                d * d
            })
            .sum::<f64>()
            / ((ENSEMBLE_SIZE - 1) as f64);
        let ensemble_se_ratio = (var / (ENSEMBLE_SIZE as f64)).sqrt();

        ratios.sort_by(|a, b| a.total_cmp(b));
        let ensemble_median_ratio = 0.5 * (ratios[ENSEMBLE_SIZE / 2 - 1] + ratios[ENSEMBLE_SIZE / 2]);
        let ensemble_min_ratio = ratios[0];
        let ensemble_max_ratio = ratios[ENSEMBLE_SIZE - 1];
        let below_half = ratios.iter().filter(|&&r| r < 0.5).count();
        let ensemble_frac_below_0_5 = (below_half as f64) / (ENSEMBLE_SIZE as f64);

        unit_contrast.push(H011cUnitContrastRecord {
            s,
            v,
            unit_exp,
            n_mod_1,
            ratio_1: (n_mod_1 as f64) / unit_exp,
            n_mod_minus1,
            ratio_minus1: (n_mod_minus1 as f64) / unit_exp,
            ensemble_m: ENSEMBLE_SIZE,
            ensemble_mean_count,
            ensemble_mean_ratio,
            ensemble_se_ratio,
            ensemble_median_ratio,
            ensemble_min_ratio,
            ensemble_max_ratio,
            ensemble_frac_below_0_5,
            wall_ms: t_s.elapsed().as_secs_f64() * 1_000.0,
        });
    }

    // Estimate memory for H011-c working buffers (< 2 MiB).
    peak_ram_est_bytes = peak_ram_est_bytes.max(1024 * 1024);

    H011cResult {
        forward_sweep,
        offcenter_sweep,
        unit_contrast,
        peak_ram_est_bytes,
        total_wall_ms: t_all.elapsed().as_secs_f64() * 1_000.0,
    }
}
