//! Track B native Rust engine for H017 (`h017-spine-mixing`):
//! Single-coset `O(q^{r-1})` base-coset tilted measure solver, deterministic fiber oscillation
//! diagnostics (`L^1`, `L^2`, `L^inf`, coarse-anchor `L^1` drift), optimal and fixed cylinder
//! persistence floors (`m = 1..=4`), antitone minimum checks, and Theorem S1 spine-spreading
//! verification in log10 space with zero underflow and 0-ULP thread-count parity.

use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::Instant;

use collatz_core::{mul_mod_u128, pow_mod_u128, BitSet};

use crate::math::{
    c1_const, critical_lambda_q, double_mod_u64, half_mod_odd_u64, inv_pow2_mod_odd,
    is_non_wieferich, is_single_base_cycle, ord_2_mod, pow_u128, pow_u64, read_peak_rss_kib,
    w_dq_mod_q, NeumaierSum,
};

const TARGET_BLOCKS: usize = 64;
const SINGLE_CYCLE_MIN_N: u64 = 2048;

/// Safe zero-overhead `f64` array backed by `AtomicU64` (8 bytes per entry, `Relaxed` ops).
pub struct BaseMeasure {
    data: Vec<AtomicU64>,
}

impl BaseMeasure {
    /// Allocate a zero-initialized base-coset vector of length `len`.
    pub fn new_zeros(len: usize) -> Self {
        let mut data = Vec::with_capacity(len);
        data.resize_with(len, || AtomicU64::new(0));
        Self { data }
    }

    /// Initialize level-0 trivial measure (`[1.0]`).
    pub fn level_zero() -> Self {
        Self {
            data: vec![AtomicU64::new(1.0_f64.to_bits())],
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.data.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    #[inline]
    pub fn get(&self, idx: usize) -> f64 {
        f64::from_bits(self.data[idx].load(Ordering::Relaxed))
    }

    #[inline]
    pub fn set(&self, idx: usize, val: f64) {
        self.data[idx].store(val.to_bits(), Ordering::Relaxed);
    }

    /// Heap allocation in bytes.
    #[inline]
    pub fn mem_bytes(&self) -> usize {
        self.data.len() * std::mem::size_of::<AtomicU64>()
    }
}

/// Precomputed O(1) lookup reconstructing `rho * pi_{r-1}^{(q, rho)}(src)` from `prev_base`.
struct TiltedPrevLookup {
    q: u64,
    y_base: u64,
    prev_mod: u64,
    r: u32,
    rho: f64,
    j_by_rem: Vec<i32>,
    pow2j_by_rem: Vec<u128>,
    scale_by_rem: Vec<f64>,
}

impl TiltedPrevLookup {
    fn new(q: u64, d_q: u32, r: u32, rho: f64) -> Self {
        let y_base = q.div_ceil(2);
        let prev_mod = pow_u64(q, r - 1);
        let q_usize = q as usize;
        let mut j_by_rem = vec![-1i32; q_usize];
        let mut pow2j_by_rem = vec![0u128; q_usize];
        let mut scale_by_rem = vec![0.0_f64; q_usize];

        if r >= 2 {
            let one_minus_rho = 1.0 - rho;
            let mut cur = y_base;
            let mut scale = rho;
            for j in 0..d_q {
                let rem = cur as usize;
                j_by_rem[rem] = j as i32;
                pow2j_by_rem[rem] = pow_mod_u128(2, j as u64, prev_mod as u128);
                scale_by_rem[rem] = scale;
                cur = half_mod_odd_u64(cur, q);
                scale *= one_minus_rho;
            }
        }

        Self {
            q,
            y_base,
            prev_mod,
            r,
            rho,
            j_by_rem,
            pow2j_by_rem,
            scale_by_rem,
        }
    }

    /// Evaluate `b[i] = rho * pi_{r-1}^{(q, rho)}(((2*(y_base + q*i)) % q^r - 1) / q)`.
    #[inline]
    fn eval_b(&self, i: usize, prev_base: &BaseMeasure) -> f64 {
        if self.r == 1 {
            return self.rho * prev_base.get(0);
        }
        let n_base = self.prev_mod;
        let s = 2 * (i as u64) + 1;
        let src = if s >= n_base { s - n_base } else { s };
        let rem = (src % self.q) as usize;
        let j = self.j_by_rem[rem];
        if j < 0 {
            return 0.0;
        }
        let src_base = if j == 0 {
            src
        } else if j <= 4 && n_base < (1u64 << 60) {
            let mut sb = src;
            for _ in 0..j {
                sb = double_mod_u64(sb, n_base);
            }
            sb
        } else {
            mul_mod_u128(src as u128, self.pow2j_by_rem[rem], n_base as u128) as u64
        };
        debug_assert!(src_base >= self.y_base && (src_base - self.y_base).is_multiple_of(self.q));
        let prev_idx = ((src_base - self.y_base) / self.q) as usize;
        self.scale_by_rem[rem] * prev_base.get(prev_idx)
    }
}

/// Step one position backward on the base-coset cycle: `y -> (y * 2^{-d_q}) mod mod_r`.
#[inline]
fn step_back_y(y: u64, d_q: u32, mod_r: u64, inv_step: u128) -> u64 {
    if d_q <= 8 && mod_r < (u64::MAX / 2) {
        let mut cur = y;
        for _ in 0..d_q {
            cur = half_mod_odd_u64(cur, mod_r);
        }
        cur
    } else {
        mul_mod_u128(y as u128, inv_step, mod_r as u128) as u64
    }
}

/// Advance the tilted single-coset spine measure `pi_r^{(q, rho)}` from level `r - 1` to level `r`.
///
/// Uses `<= threads` parallel chunks via `std::thread::scope` on large single cycles with dynamic
/// warmup `factor^{warmup_w} < e^{-380}` and exact boundary residual fixup for 0-ULP parity.
pub fn advance_tilted_base_level(
    q: u64,
    r: u32,
    rho: f64,
    prev_base: &BaseMeasure,
    threads: usize,
) -> BaseMeasure {
    assert!(q >= 3 && (q & 1) == 1, "Expected odd q >= 3, got {q}");
    assert!(r >= 1, "Expected r >= 1, got {r}");
    assert!(
        rho > 0.0 && rho < 1.0,
        "Expected tilt rho in (0, 1), got {rho}"
    );

    let d_q = ord_2_mod(q);
    let y_base = q.div_ceil(2);
    let mod_r_128 = pow_u128(q as u128, r);
    let mod_r = u64::try_from(mod_r_128).expect("q^r exceeds u64");
    let n_base = pow_u64(q, r - 1);
    assert_eq!(
        prev_base.len(),
        if r == 1 {
            1
        } else {
            pow_u64(q, r - 2) as usize
        }
    );

    let step_mul = pow_mod_u128(2, d_q as u64, mod_r_128);
    let inv_step = inv_pow2_mod_odd(d_q as u64, mod_r_128);
    let factor = (1.0 - rho).powi(d_q as i32);
    let neg_ln_factor = -(d_q as f64) * (-rho).ln_1p();
    let lookup = TiltedPrevLookup::new(q, d_q, r, rho);
    let curr_base = BaseMeasure::new_zeros(n_base as usize);
    let t_count = threads.clamp(1, 8);

    // Gate on thread-independent SINGLE_CYCLE_MIN_N (>= 8 * 256) so 1-thread and multi-thread
    // runs always enter the exact same algorithmic path.
    let can_parallel_single = n_base >= SINGLE_CYCLE_MIN_N
        && (n_base as f64) * neg_ln_factor >= 400.0
        && is_single_base_cycle(q, step_mul, n_base, mod_r_128);

    if can_parallel_single {
        let warmup_w = (380.0_f64 / neg_ln_factor).ceil().max(16.0) as usize;
        let chunk_base = n_base / (t_count as u64);
        let rem_chunks = n_base % (t_count as u64);

        let mut boundaries: Vec<(u64, f64)> = Vec::with_capacity(t_count);
        thread::scope(|s| {
            let mut handles = Vec::with_capacity(t_count);
            let mut start = 0u64;
            for tid in 0..t_count {
                let len = chunk_base + u64::from((tid as u64) < rem_chunks);
                let end = start + len;
                let curr_ref = &curr_base;
                let lookup_ref = &lookup;
                handles.push(s.spawn(move || {
                    let end_mod = end % n_base;
                    let end_pow = pow_mod_u128(step_mul, end_mod, mod_r_128);
                    let y_end = mul_mod_u128(y_base as u128, end_pow, mod_r_128) as u64;

                    let warm_pow = pow_mod_u128(step_mul, warmup_w as u64, mod_r_128);
                    let mut y = mul_mod_u128(y_end as u128, warm_pow, mod_r_128) as u64;
                    let mut g = 0.0_f64;
                    for _ in 0..warmup_w {
                        y = step_back_y(y, d_q, mod_r, inv_step);
                        let idx = ((y - y_base) / q) as usize;
                        g = lookup_ref.eval_b(idx, prev_base) + factor * g;
                    }
                    debug_assert_eq!(y, y_end);
                    let g_end_warmup = g;

                    for _ in start..end {
                        y = step_back_y(y, d_q, mod_r, inv_step);
                        let idx = ((y - y_base) / q) as usize;
                        g = lookup_ref.eval_b(idx, prev_base) + factor * g;
                        curr_ref.set(idx, g);
                    }
                    (y_end, g_end_warmup)
                }));
                start = end;
            }
            for h in handles {
                boundaries.push(h.join().expect("Tilted spine worker thread panicked"));
            }
        });

        // Exact boundary residual fixup guaranteeing 0-ULP parity with sequential traversal.
        for (y_end, g_end_warmup) in boundaries {
            let end_idx = ((y_end - y_base) / q) as usize;
            let actual_end = curr_base.get(end_idx);
            let mut diff = actual_end - g_end_warmup;
            let mut y = y_end;
            let mut steps = 0u64;
            while diff != 0.0 && steps < n_base {
                y = step_back_y(y, d_q, mod_r, inv_step);
                diff *= factor;
                let idx = ((y - y_base) / q) as usize;
                let old = curr_base.get(idx);
                let updated = old + diff;
                if updated == old {
                    break;
                }
                curr_base.set(idx, updated);
                steps += 1;
            }
        }
        return curr_base;
    }

    // Generic cycle decomposition (handles small n_base or slow decay exactly).
    let mut visited = BitSet::new_zeros(n_base as usize);
    for start_idx in 0..(n_base as usize) {
        if visited.get(start_idx) {
            continue;
        }
        let y_start = y_base + q * (start_idx as u64);
        let mut y_cur = y_start;
        let mut len = 0u64;
        loop {
            let idx = ((y_cur - y_base) / q) as usize;
            if !visited.set(idx) {
                break;
            }
            len += 1;
            y_cur = mul_mod_u128(y_cur as u128, step_mul, mod_r_128) as u64;
        }
        debug_assert_eq!(y_cur, y_start);

        let g0 = if (len as f64) * neg_ln_factor < 400.0 {
            let mut y = y_start;
            let mut g_acc = 0.0_f64;
            for _ in 0..len {
                y = step_back_y(y, d_q, mod_r, inv_step);
                let idx = ((y - y_base) / q) as usize;
                g_acc = lookup.eval_b(idx, prev_base) + factor * g_acc;
            }
            debug_assert_eq!(y, y_start);
            let denom = -((-(len as f64) * neg_ln_factor).exp_m1());
            g_acc / denom
        } else {
            let warmup_w = (380.0_f64 / neg_ln_factor).ceil().max(16.0) as usize;
            let warm_pow = pow_mod_u128(step_mul, warmup_w as u64, mod_r_128);
            let mut y = mul_mod_u128(y_start as u128, warm_pow, mod_r_128) as u64;
            let mut g_acc = 0.0_f64;
            for _ in 0..warmup_w {
                y = step_back_y(y, d_q, mod_r, inv_step);
                let idx = ((y - y_base) / q) as usize;
                g_acc = lookup.eval_b(idx, prev_base) + factor * g_acc;
            }
            debug_assert_eq!(y, y_start);
            g_acc
        };

        curr_base.set(start_idx, g0);
        let mut y = y_start;
        let mut g = g0;
        for _ in 1..len {
            y = step_back_y(y, d_q, mod_r, inv_step);
            let idx = ((y - y_base) / q) as usize;
            g = lookup.eval_b(idx, prev_base) + factor * g;
            curr_base.set(idx, g);
        }
        debug_assert_eq!(step_back_y(y, d_q, mod_r, inv_step), y_start);
    }

    curr_base
}

// ---------------------------------------------------------------------------
// Public Data Schema
// ---------------------------------------------------------------------------

/// Cylinder persistence and Theorem S1 spine-spreading check at depth `m < r`.
#[derive(Clone, Debug)]
pub struct CylinderRecord {
    pub m: u32,
    pub kappa_opt: f64,
    pub u_opt: usize,
    pub u_fix: usize,
    pub kappa_fix: f64,
    pub log10_beta_spread: f64,
    pub log10_beta_spread_exact: f64,
    pub log10_min_f: f64,
    pub spreading_ok: bool,
}

/// Per-level diagnostics for a `(q, regime)` sweep.
#[derive(Clone, Debug)]
pub struct LevelRecord {
    pub r: u32,
    pub n_base: u64,
    pub min_f: f64,
    pub max_f: f64,
    pub mass_err: f64,
    pub marginal_err: Option<f64>,
    pub tv1: Option<f64>,
    pub tv2: Option<f64>,
    pub tv_inf: Option<f64>,
    pub tv1_anchor_m2: Option<f64>,
    pub tv1_anchor_m3: Option<f64>,
    pub cylinders: Vec<CylinderRecord>,
}

/// Complete sweep for a single `(q, regime)` pair.
#[derive(Clone, Debug)]
pub struct SweepResult {
    pub q: u64,
    pub d_q: u32,
    pub w_dq_mod_q: u64,
    pub regime: &'static str,
    pub lambda: f64,
    pub rho: f64,
    pub c1: f64,
    pub r_max: u32,
    pub levels: Vec<LevelRecord>,
    pub peak_vec_bytes: usize,
    pub max_mass_err: f64,
    pub max_marginal_err: f64,
    pub antitone_violations: usize,
    pub spreading_violations: usize,
}

/// Top-level metadata summary.
#[derive(Clone, Debug)]
pub struct ReportMetadata {
    pub crate_name: &'static str,
    pub threads: usize,
    pub wall_ms: f64,
    pub peak_vec_bytes: usize,
    pub peak_rss_kib: u64,
    pub max_mass_err: f64,
    pub max_marginal_err: f64,
    pub antitone_violations: usize,
    pub spreading_violations: usize,
}

/// Complete H017 report (`metadata` + `sweeps`).
#[derive(Clone, Debug)]
pub struct FullReport {
    pub metadata: ReportMetadata,
    pub sweeps: Vec<SweepResult>,
}

// ---------------------------------------------------------------------------
// Deterministic Parallel Level Reductions (0-ULP Thread Parity)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
struct LevelBlockPartial {
    sum_f: NeumaierSum,
    min_f: f64,
    max_f: f64,
    sum_tv1: NeumaierSum,
    sum_tv2_sq: NeumaierSum,
    tv_inf: f64,
    sum_anchor_m2: NeumaierSum,
    sum_anchor_m3: NeumaierSum,
}

impl LevelBlockPartial {
    fn empty() -> Self {
        Self {
            sum_f: NeumaierSum::new(),
            min_f: f64::INFINITY,
            max_f: 0.0,
            sum_tv1: NeumaierSum::new(),
            sum_tv2_sq: NeumaierSum::new(),
            tv_inf: 0.0,
            sum_anchor_m2: NeumaierSum::new(),
            sum_anchor_m3: NeumaierSum::new(),
        }
    }
}

struct LevelReduction {
    mean_f: f64,
    min_f: f64,
    max_f: f64,
    tv1: Option<f64>,
    tv2: Option<f64>,
    tv_inf: Option<f64>,
    tv1_anchor_m2: Option<f64>,
    tv1_anchor_m3: Option<f64>,
    /// `cyl_min_deep[u] = min_{i % q^(m_max - 1) == u} f_r[i]` where `m_max = (r - 1).min(4)`.
    cyl_min_deep: Vec<f64>,
}

/// Deterministic fixed-block parallel reduction over `curr_base` (and `prev_base` for `r >= 2`).
fn reduce_level(
    q: u64,
    r: u32,
    curr_base: &BaseMeasure,
    prev_base: Option<&BaseMeasure>,
    anchor_m2: Option<&[f64]>,
    anchor_m3: Option<&[f64]>,
    threads: usize,
) -> LevelReduction {
    let n = curr_base.len();
    let scale_curr = n as f64;
    let block_len = n.div_ceil(TARGET_BLOCKS).max(1);
    let n_blocks = n.div_ceil(block_len);
    let t_count = threads.clamp(1, 8).min(n_blocks);
    let blocks_per_thread = n_blocks.div_ceil(t_count);

    let cyl_len = if r >= 2 {
        let m_max = (r - 1).min(4);
        pow_u64(q, m_max - 1) as usize
    } else {
        0
    };

    let mut block_partials = vec![LevelBlockPartial::empty(); n_blocks];
    let mut thread_cyl_mins: Vec<Vec<f64>> =
        (0..t_count).map(|_| vec![f64::INFINITY; cyl_len]).collect();

    let prev_len = prev_base.map_or(0, BaseMeasure::len);
    let scale_prev = prev_len as f64;
    let m2_len = anchor_m2.map_or(0, <[f64]>::len);
    let m3_len = anchor_m3.map_or(0, <[f64]>::len);

    thread::scope(|s| {
        for (tid, (bp_slice, cyl_local)) in block_partials
            .chunks_mut(blocks_per_thread)
            .zip(thread_cyl_mins.iter_mut())
            .enumerate()
        {
            let b_start = tid * blocks_per_thread;
            s.spawn(move || {
                for (off, slot) in bp_slice.iter_mut().enumerate() {
                    let b = b_start + off;
                    let lo = b * block_len;
                    let hi = (lo + block_len).min(n);
                    let mut p = LevelBlockPartial::empty();

                    if let Some(pb) = prev_base {
                        let mut p_idx = lo % prev_len;
                        let mut cyl_idx = lo % cyl_len;
                        let mut m2_idx = if m2_len > 0 { lo % m2_len } else { 0 };
                        let mut m3_idx = if m3_len > 0 { lo % m3_len } else { 0 };

                        for idx in lo..hi {
                            let v = curr_base.get(idx);
                            assert!(
                                v >= 0.0 && v.is_finite(),
                                "Invalid base-coset mass {v} at r={r}, idx={idx}"
                            );
                            let f_val = scale_curr * v;
                            p.sum_f.add(f_val);
                            if f_val < p.min_f {
                                p.min_f = f_val;
                            }
                            if f_val > p.max_f {
                                p.max_f = f_val;
                            }

                            let f_prev = scale_prev * pb.get(p_idx);
                            let diff = (f_val - f_prev).abs();
                            p.sum_tv1.add(diff);
                            p.sum_tv2_sq.add(diff * diff);
                            if diff > p.tv_inf {
                                p.tv_inf = diff;
                            }

                            if let Some(a2) = anchor_m2 {
                                p.sum_anchor_m2.add((f_val - a2[m2_idx]).abs());
                                m2_idx += 1;
                                if m2_idx == m2_len {
                                    m2_idx = 0;
                                }
                            }
                            if let Some(a3) = anchor_m3 {
                                p.sum_anchor_m3.add((f_val - a3[m3_idx]).abs());
                                m3_idx += 1;
                                if m3_idx == m3_len {
                                    m3_idx = 0;
                                }
                            }

                            if f_val < cyl_local[cyl_idx] {
                                cyl_local[cyl_idx] = f_val;
                            }

                            p_idx += 1;
                            if p_idx == prev_len {
                                p_idx = 0;
                            }
                            cyl_idx += 1;
                            if cyl_idx == cyl_len {
                                cyl_idx = 0;
                            }
                        }
                    } else {
                        for idx in lo..hi {
                            let v = curr_base.get(idx);
                            assert!(
                                v >= 0.0 && v.is_finite(),
                                "Invalid base-coset mass {v} at r={r}, idx={idx}"
                            );
                            let f_val = scale_curr * v;
                            p.sum_f.add(f_val);
                            if f_val < p.min_f {
                                p.min_f = f_val;
                            }
                            if f_val > p.max_f {
                                p.max_f = f_val;
                            }
                        }
                    }

                    *slot = p;
                }
            });
        }
    });

    // Strict deterministic block merge order (independent of thread count).
    let mut sum_f = NeumaierSum::new();
    let mut min_f = f64::INFINITY;
    let mut max_f = 0.0_f64;
    let mut sum_tv1 = NeumaierSum::new();
    let mut sum_tv2_sq = NeumaierSum::new();
    let mut tv_inf = 0.0_f64;
    let mut sum_anchor_m2 = NeumaierSum::new();
    let mut sum_anchor_m3 = NeumaierSum::new();

    for bp in block_partials {
        sum_f.merge(bp.sum_f);
        min_f = min_f.min(bp.min_f);
        max_f = max_f.max(bp.max_f);
        sum_tv1.merge(bp.sum_tv1);
        sum_tv2_sq.merge(bp.sum_tv2_sq);
        tv_inf = tv_inf.max(bp.tv_inf);
        sum_anchor_m2.merge(bp.sum_anchor_m2);
        sum_anchor_m3.merge(bp.sum_anchor_m3);
    }

    let mut cyl_min_deep = vec![f64::INFINITY; cyl_len];
    if cyl_len > 0 {
        for local in thread_cyl_mins {
            for (dst, &src) in cyl_min_deep.iter_mut().zip(local.iter()) {
                if src < *dst {
                    *dst = src;
                }
            }
        }
    }

    let mean_f = sum_f.total() / scale_curr;
    let (tv1, tv2, tv_inf_opt) = if r >= 2 {
        (
            Some(sum_tv1.total() / scale_curr),
            Some((sum_tv2_sq.total() / scale_curr).sqrt()),
            Some(tv_inf),
        )
    } else {
        (None, None, None)
    };
    let tv1_anchor_m2 = anchor_m2.map(|_| sum_anchor_m2.total() / scale_curr);
    let tv1_anchor_m3 = anchor_m3.map(|_| sum_anchor_m3.total() / scale_curr);

    LevelReduction {
        mean_f,
        min_f,
        max_f,
        tv1,
        tv2,
        tv_inf: tv_inf_opt,
        tv1_anchor_m2,
        tv1_anchor_m3,
        cyl_min_deep,
    }
}

/// Compute `max_{j in 0..q^(r-2)} |(1/q) * sum_{a=0..q-1} f_r[j + a * q^(r-2)] - f_{r-1}[j]|`.
fn compute_marginal_err(
    q: u64,
    curr_base: &BaseMeasure,
    prev_base: &BaseMeasure,
    threads: usize,
) -> f64 {
    let prev_len = prev_base.len();
    let n_base = curr_base.len();
    let q_usize = q as usize;
    assert_eq!(n_base, q_usize * prev_len);

    let scale_curr = n_base as f64;
    let scale_prev = prev_len as f64;
    let q_f = q as f64;

    let t_count = threads.clamp(1, 8).min(prev_len);
    let chunk_len = prev_len.div_ceil(t_count);
    let mut thread_max = vec![0.0_f64; t_count];

    thread::scope(|s| {
        for (tid, max_slot) in thread_max.iter_mut().enumerate() {
            let lo = tid * chunk_len;
            let hi = (lo + chunk_len).min(prev_len);
            s.spawn(move || {
                let mut local_max = 0.0_f64;
                for j in lo..hi {
                    let mut sum_fiber = 0.0_f64;
                    let mut idx = j;
                    for _ in 0..q_usize {
                        sum_fiber += scale_curr * curr_base.get(idx);
                        idx += prev_len;
                    }
                    let avg = sum_fiber / q_f;
                    let f_prev = scale_prev * prev_base.get(j);
                    let err = (avg - f_prev).abs();
                    if err > local_max {
                        local_max = err;
                    }
                }
                *max_slot = local_max;
            });
        }
    });

    thread_max.into_iter().fold(0.0_f64, f64::max)
}

/// Fold `cyl_min_deep` (at `m_max = (r - 1).min(4)`) downward to obtain `cyl_min[m]` for all
/// `1 <= m <= m_max` (`cyl_mins[m]` has length `q^{m - 1}`).
fn fold_cylinder_minima(q: u64, m_max: u32, cyl_min_deep: Vec<f64>) -> Vec<Vec<f64>> {
    let mut tables: Vec<Vec<f64>> = vec![Vec::new(); (m_max as usize) + 1];
    tables[m_max as usize] = cyl_min_deep;
    for m in (1..m_max).rev() {
        let len_m = pow_u64(q, m - 1) as usize;
        let mut cm = vec![f64::INFINITY; len_m];
        let child = &tables[(m + 1) as usize];
        let mut u = 0usize;
        for &val in child {
            if val < cm[u] {
                cm[u] = val;
            }
            u += 1;
            if u == len_m {
                u = 0;
            }
        }
        tables[m as usize] = cm;
    }
    tables
}

/// Run a single `(q, regime)` sweep across levels `r = 1..=r_max`.
pub fn run_sweep(
    q: u64,
    r_max: u32,
    regime: &'static str,
    lambda: f64,
    threads: usize,
) -> SweepResult {
    assert!(
        is_non_wieferich(q),
        "q={q} must be a non-Wieferich odd prime >= 5"
    );
    assert!(r_max >= 1, "r_max must be >= 1, got {r_max}");
    assert!(lambda > 1.0, "lambda must be > 1.0, got {lambda}");
    let threads = threads.clamp(1, 8);

    let d_q = ord_2_mod(q);
    let w_dq = w_dq_mod_q(q);
    let rho = 1.0 - 1.0 / lambda;
    let c1 = c1_const(d_q, rho);
    let ln_10 = 10.0_f64.ln();
    let log10_lam = lambda.log10();
    let ln_lam = lambda.ln();
    let log10_q_rho = ((q as f64) * (1.0 - 1.0 / lambda)).log10();

    let mut prev_base = BaseMeasure::level_zero();
    let mut f_anchor_m2: Option<Vec<f64>> = None;
    let mut f_anchor_m3: Option<Vec<f64>> = None;
    let mut prev_min_f: Option<f64> = None;
    let mut prev_cyl_opt = [0.0_f64; 5];
    let mut u_fix = [0usize; 5];

    let mut peak_vec_bytes = prev_base.mem_bytes();
    let mut max_mass_err = 0.0_f64;
    let mut max_marginal_err = 0.0_f64;
    let mut antitone_violations = 0usize;
    let mut spreading_violations = 0usize;
    let mut levels = Vec::with_capacity(r_max as usize);

    for r in 1..=r_max {
        let curr_base = advance_tilted_base_level(q, r, rho, &prev_base, threads);
        let n_base = curr_base.len() as u64;
        let anchor_bytes = (f_anchor_m2.as_ref().map_or(0, Vec::len)
            + f_anchor_m3.as_ref().map_or(0, Vec::len))
            * std::mem::size_of::<f64>();
        let cyl_bytes = if r >= 2 {
            let m_max = (r - 1).min(4);
            let cyl_len = pow_u64(q, m_max - 1) as usize;
            threads * cyl_len * std::mem::size_of::<f64>()
        } else {
            0
        };
        let live_bytes = prev_base.mem_bytes() + curr_base.mem_bytes() + anchor_bytes + cyl_bytes;
        peak_vec_bytes = peak_vec_bytes.max(live_bytes);

        let prev_opt = if r >= 2 { Some(&prev_base) } else { None };
        let red = reduce_level(
            q,
            r,
            &curr_base,
            prev_opt,
            f_anchor_m2.as_deref(),
            f_anchor_m3.as_deref(),
            threads,
        );

        let marginal_err = prev_opt.map(|pb| compute_marginal_err(q, &curr_base, pb, threads));
        let mass_err = (red.mean_f - c1).abs();
        max_mass_err = max_mass_err.max(mass_err);
        if let Some(me) = marginal_err {
            max_marginal_err = max_marginal_err.max(me);
        }

        let min_f = red.min_f;
        let max_f = red.max_f;

        if min_f > c1 + 1e-13 || prev_min_f.is_some_and(|pm| min_f > pm + 1e-13) {
            antitone_violations += 1;
        }

        let mut cylinders = Vec::new();
        if r >= 2 {
            let m_max = (r - 1).min(4);
            let cyl_tables = fold_cylinder_minima(q, m_max, red.cyl_min_deep);
            debug_assert_eq!(cyl_tables[1][0].to_bits(), min_f.to_bits());

            let exp_arg = (d_q as f64) * (n_base as f64) * ln_lam;
            let log10_inv_denom = if exp_arg > 700.0 {
                0.0
            } else {
                -(-((-exp_arg).exp())).ln_1p() / ln_10
            };
            let log10_min_f = min_f.log10();

            cylinders.reserve(m_max as usize);
            for m in 1..=m_max {
                let m_idx = m as usize;
                let cm = &cyl_tables[m_idx];
                let mut best_u = 0usize;
                let mut best_val = f64::NEG_INFINITY;
                for (u, &val) in cm.iter().enumerate() {
                    if val > best_val {
                        best_val = val;
                        best_u = u;
                    }
                }
                let kappa_opt = best_val;
                let u_opt = best_u;
                if r == m + 1 {
                    u_fix[m_idx] = u_opt;
                }
                let fix_u = u_fix[m_idx];
                let kappa_fix = cm[fix_u];

                let q_pow_m_minus_1 = (pow_u64(q, m) - 1) as f64;
                let log10_beta_spread = -((d_q as f64) * q_pow_m_minus_1) * log10_lam
                    + log10_q_rho
                    + prev_cyl_opt[m_idx].log10();
                let log10_beta_spread_exact = log10_beta_spread + log10_inv_denom;
                let spreading_ok = log10_beta_spread_exact <= log10_min_f + 1e-12;
                if !spreading_ok {
                    spreading_violations += 1;
                }

                cylinders.push(CylinderRecord {
                    m,
                    kappa_opt,
                    u_opt,
                    u_fix: fix_u,
                    kappa_fix,
                    log10_beta_spread,
                    log10_beta_spread_exact,
                    log10_min_f,
                    spreading_ok,
                });

                prev_cyl_opt[m_idx] = kappa_opt;
            }
        }

        if r <= 4 {
            prev_cyl_opt[r as usize] = max_f;
        }

        if r == 2 {
            let scale = n_base as f64;
            let mut a2 = Vec::with_capacity(n_base as usize);
            for i in 0..(n_base as usize) {
                a2.push(scale * curr_base.get(i));
            }
            f_anchor_m2 = Some(a2);
        } else if r == 3 {
            let scale = n_base as f64;
            let mut a3 = Vec::with_capacity(n_base as usize);
            for i in 0..(n_base as usize) {
                a3.push(scale * curr_base.get(i));
            }
            f_anchor_m3 = Some(a3);
        }

        levels.push(LevelRecord {
            r,
            n_base,
            min_f,
            max_f,
            mass_err,
            marginal_err,
            tv1: red.tv1,
            tv2: red.tv2,
            tv_inf: red.tv_inf,
            tv1_anchor_m2: red.tv1_anchor_m2,
            tv1_anchor_m3: red.tv1_anchor_m3,
            cylinders,
        });

        prev_min_f = Some(min_f);
        drop(prev_base);
        prev_base = curr_base;
    }

    SweepResult {
        q,
        d_q,
        w_dq_mod_q: w_dq,
        regime,
        lambda,
        rho,
        c1,
        r_max,
        levels,
        peak_vec_bytes,
        max_mass_err,
        max_marginal_err,
        antitone_violations,
        spreading_violations,
    }
}

/// Run all `(q, regime)` sweeps for the given `(q, r_max)` range table.
pub fn run_all_sweeps(ranges: &[(u64, u32)], threads: usize) -> FullReport {
    let threads = threads.clamp(1, 8);
    let t0 = Instant::now();
    let mut sweeps = Vec::with_capacity(ranges.len() * 3);
    let mut peak_vec_bytes = 0usize;
    let mut max_mass_err = 0.0_f64;
    let mut max_marginal_err = 0.0_f64;
    let mut antitone_violations = 0usize;
    let mut spreading_violations = 0usize;

    for &(q, r_max) in ranges {
        let lam_crit = critical_lambda_q(q as f64);
        let regime_specs: [(&'static str, f64); 3] = [
            ("mid", 0.5 * (1.0 + lam_crit)),
            ("sub90", 0.1 + 0.9 * lam_crit),
            ("crit", lam_crit),
        ];
        for (regime, lam) in regime_specs {
            let sw = run_sweep(q, r_max, regime, lam, threads);
            peak_vec_bytes = peak_vec_bytes.max(sw.peak_vec_bytes);
            max_mass_err = max_mass_err.max(sw.max_mass_err);
            max_marginal_err = max_marginal_err.max(sw.max_marginal_err);
            antitone_violations += sw.antitone_violations;
            spreading_violations += sw.spreading_violations;
            sweeps.push(sw);
        }
    }

    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let peak_rss_kib = read_peak_rss_kib();

    FullReport {
        metadata: ReportMetadata {
            crate_name: "h017-spine-mixing",
            threads,
            wall_ms,
            peak_vec_bytes,
            peak_rss_kib,
            max_mass_err,
            max_marginal_err,
            antitone_violations,
            spreading_violations,
        },
        sweeps,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Independent brute-force full `Z/q^r Z` orbit solver for exact parity verification.
    fn brute_force_tilted_pi(q: u64, r: u32, rho: f64) -> Vec<f64> {
        let mut pi = vec![1.0_f64];
        let qb = 1.0 - rho;
        let q_u = q as usize;
        for lvl in 1..=r {
            let mod_l = pow_u64(q, lvl) as usize;
            let mut b = vec![0.0_f64; mod_l];
            for (y, by) in b.iter_mut().enumerate() {
                let w = (2 * y) % mod_l;
                if w % q_u == 1 {
                    *by = rho * pi[(w - 1) / q_u];
                }
            }
            let mut visited = vec![false; mod_l];
            let mut next_pi = vec![0.0_f64; mod_l];
            for start in 0..mod_l {
                if visited[start] {
                    continue;
                }
                let mut cyc = Vec::new();
                let mut cur = start;
                while !visited[cur] {
                    visited[cur] = true;
                    cyc.push(cur);
                    cur = (2 * cur) % mod_l;
                }
                let len = cyc.len();
                let mut num = 0.0_f64;
                let mut pow_qb = 1.0_f64;
                for &node in &cyc {
                    num += pow_qb * b[node];
                    pow_qb *= qb;
                }
                let denom = -((len as f64) * (-rho).ln_1p()).exp_m1();
                let val0 = num / denom;
                next_pi[cyc[0]] = val0;
                let mut nxt = val0;
                for idx in (1..len).rev() {
                    let node = cyc[idx];
                    nxt = qb * nxt + b[node];
                    next_pi[node] = nxt;
                }
            }
            pi = next_pi;
        }
        pi
    }

    fn assert_opt_f64_bits_eq(a: Option<f64>, b: Option<f64>, ctx: &str) {
        assert_eq!(
            a.map(f64::to_bits),
            b.map(f64::to_bits),
            "Bit-parity mismatch for {ctx}: {a:?} vs {b:?}"
        );
    }

    fn assert_sweeps_bit_identical(a: &SweepResult, b: &SweepResult) {
        assert_eq!(a.q, b.q);
        assert_eq!(a.regime, b.regime);
        assert_eq!(a.levels.len(), b.levels.len());
        assert_eq!(a.antitone_violations, b.antitone_violations);
        assert_eq!(a.spreading_violations, b.spreading_violations);

        for (la, lb) in a.levels.iter().zip(b.levels.iter()) {
            assert_eq!(la.r, lb.r);
            assert_eq!(la.n_base, lb.n_base);
            assert_eq!(la.min_f.to_bits(), lb.min_f.to_bits(), "min_f r={}", la.r);
            assert_eq!(la.max_f.to_bits(), lb.max_f.to_bits(), "max_f r={}", la.r);
            assert_eq!(
                la.mass_err.to_bits(),
                lb.mass_err.to_bits(),
                "mass_err r={}",
                la.r
            );
            assert_opt_f64_bits_eq(la.marginal_err, lb.marginal_err, "marginal_err");
            assert_opt_f64_bits_eq(la.tv1, lb.tv1, "tv1");
            assert_opt_f64_bits_eq(la.tv2, lb.tv2, "tv2");
            assert_opt_f64_bits_eq(la.tv_inf, lb.tv_inf, "tv_inf");
            assert_opt_f64_bits_eq(la.tv1_anchor_m2, lb.tv1_anchor_m2, "tv1_anchor_m2");
            assert_opt_f64_bits_eq(la.tv1_anchor_m3, lb.tv1_anchor_m3, "tv1_anchor_m3");

            assert_eq!(la.cylinders.len(), lb.cylinders.len());
            for (ca, cb) in la.cylinders.iter().zip(lb.cylinders.iter()) {
                assert_eq!(ca.m, cb.m);
                assert_eq!(ca.u_opt, cb.u_opt);
                assert_eq!(ca.u_fix, cb.u_fix);
                assert_eq!(ca.spreading_ok, cb.spreading_ok);
                assert_eq!(ca.kappa_opt.to_bits(), cb.kappa_opt.to_bits());
                assert_eq!(ca.kappa_fix.to_bits(), cb.kappa_fix.to_bits());
                assert_eq!(
                    ca.log10_beta_spread.to_bits(),
                    cb.log10_beta_spread.to_bits()
                );
                assert_eq!(
                    ca.log10_beta_spread_exact.to_bits(),
                    cb.log10_beta_spread_exact.to_bits()
                );
                assert_eq!(ca.log10_min_f.to_bits(), cb.log10_min_f.to_bits());
            }
        }
    }

    #[test]
    fn test_small_r_exact_invariants_against_brute_force() {
        for &(q, r_max) in &[(5u64, 5u32), (7, 4)] {
            let lam_crit = critical_lambda_q(q as f64);
            let y_base = q.div_ceil(2) as usize;
            let q_u = q as usize;
            for (regime, lam) in [
                ("mid", 0.5 * (1.0 + lam_crit)),
                ("sub90", 0.1 + 0.9 * lam_crit),
                ("crit", lam_crit),
            ] {
                let rho = 1.0 - 1.0 / lam;
                let sw = run_sweep(q, r_max, regime, lam, 2);
                assert_eq!(sw.antitone_violations, 0);
                assert_eq!(sw.spreading_violations, 0);
                assert!(sw.max_mass_err < 1e-13);
                assert!(sw.max_marginal_err < 1e-13);

                let mut bf_f: Vec<Vec<f64>> = Vec::new();
                for r in 1..=r_max {
                    let pi = brute_force_tilted_pi(q, r, rho);
                    let n_r = pow_u64(q, r - 1) as usize;
                    let mut fr = Vec::with_capacity(n_r);
                    for i in 0..n_r {
                        fr.push((n_r as f64) * pi[y_base + q_u * i]);
                    }
                    bf_f.push(fr);
                }

                let mut bf_u_fix = [0usize; 5];
                let mut bf_prev_cyl_opt = [0.0_f64; 5];

                for (idx, lvl) in sw.levels.iter().enumerate() {
                    let r = (idx + 1) as u32;
                    let fr = &bf_f[idx];
                    let bf_min = fr.iter().copied().fold(f64::INFINITY, f64::min);
                    let bf_max = fr.iter().copied().fold(0.0_f64, f64::max);
                    assert!((lvl.min_f - bf_min).abs() < 1e-13);
                    assert!((lvl.max_f - bf_max).abs() < 1e-13);

                    if r == 1 {
                        assert!((lvl.min_f - sw.c1).abs() < 1e-15);
                        assert!((lvl.max_f - sw.c1).abs() < 1e-15);
                        assert!(lvl.marginal_err.is_none());
                        assert!(lvl.tv1.is_none());
                        assert!(lvl.tv2.is_none());
                        assert!(lvl.tv_inf.is_none());
                        assert!(lvl.tv1_anchor_m2.is_none());
                        assert!(lvl.tv1_anchor_m3.is_none());
                        assert!(lvl.cylinders.is_empty());
                    } else {
                        let fprev = &bf_f[idx - 1];
                        let n_prev = fprev.len();
                        let n_r = fr.len();

                        // Exact marginal check
                        let mut bf_marg = 0.0_f64;
                        for (j, &fp) in fprev.iter().enumerate() {
                            let mut s = 0.0_f64;
                            for a in 0..q_u {
                                s += fr[j + a * n_prev];
                            }
                            bf_marg = bf_marg.max((s / (q as f64) - fp).abs());
                        }
                        assert!((lvl.marginal_err.unwrap() - bf_marg).abs() < 1e-14);

                        // Exact TV1, TV2, TV_inf
                        let mut s1 = 0.0_f64;
                        let mut s2 = 0.0_f64;
                        let mut sinf = 0.0_f64;
                        for (i, &fv) in fr.iter().enumerate() {
                            let d = (fv - fprev[i % n_prev]).abs();
                            s1 += d;
                            s2 += d * d;
                            sinf = sinf.max(d);
                        }
                        let bf_tv1 = s1 / (n_r as f64);
                        let bf_tv2 = (s2 / (n_r as f64)).sqrt();
                        assert!((lvl.tv1.unwrap() - bf_tv1).abs() < 1e-13);
                        assert!((lvl.tv2.unwrap() - bf_tv2).abs() < 1e-13);
                        assert!((lvl.tv_inf.unwrap() - sinf).abs() < 1e-13);
                        // Norm ordering: TV1 <= TV2 <= TV_inf
                        assert!(lvl.tv1.unwrap() <= lvl.tv2.unwrap() + 1e-14);
                        assert!(lvl.tv2.unwrap() <= lvl.tv_inf.unwrap() + 1e-14);

                        // Coarse anchors
                        if r >= 3 {
                            let a2 = &bf_f[1];
                            let bf_a2: f64 = fr
                                .iter()
                                .enumerate()
                                .map(|(i, &fv)| (fv - a2[i % q_u]).abs())
                                .sum::<f64>()
                                / (n_r as f64);
                            assert!((lvl.tv1_anchor_m2.unwrap() - bf_a2).abs() < 1e-13);
                        } else {
                            assert!(lvl.tv1_anchor_m2.is_none());
                        }
                        if r >= 4 {
                            let a3 = &bf_f[2];
                            let bf_a3: f64 = fr
                                .iter()
                                .enumerate()
                                .map(|(i, &fv)| (fv - a3[i % (q_u * q_u)]).abs())
                                .sum::<f64>()
                                / (n_r as f64);
                            assert!((lvl.tv1_anchor_m3.unwrap() - bf_a3).abs() < 1e-13);
                        } else {
                            assert!(lvl.tv1_anchor_m3.is_none());
                        }

                        // Direct cylinder minima and Theorem S1 check
                        let m_max = (r - 1).min(4);
                        assert_eq!(lvl.cylinders.len(), m_max as usize);
                        for (c_idx, cyl) in lvl.cylinders.iter().enumerate() {
                            let m = (c_idx + 1) as u32;
                            assert_eq!(cyl.m, m);
                            let len_m = pow_u64(q, m - 1) as usize;
                            let mut cm = vec![f64::INFINITY; len_m];
                            for (i, &fv) in fr.iter().enumerate() {
                                let u = i % len_m;
                                if fv < cm[u] {
                                    cm[u] = fv;
                                }
                            }
                            let mut best_u = 0usize;
                            let mut best_v = f64::NEG_INFINITY;
                            for (u, &v) in cm.iter().enumerate() {
                                if v > best_v {
                                    best_v = v;
                                    best_u = u;
                                }
                            }
                            if r == m + 1 {
                                bf_u_fix[m as usize] = best_u;
                            }
                            assert_eq!(cyl.u_opt, best_u);
                            assert_eq!(cyl.u_fix, bf_u_fix[m as usize]);
                            assert!((cyl.kappa_opt - best_v).abs() < 1e-13);
                            assert!((cyl.kappa_fix - cm[bf_u_fix[m as usize]]).abs() < 1e-13);
                            assert!(cyl.kappa_fix <= cyl.kappa_opt + 1e-14);
                            assert!(cyl.spreading_ok);

                            // Verify non-log exact spreading bound when not underflowing
                            let d_q = ord_2_mod(q);
                            let exp_arg = (d_q as f64) * (n_r as f64) * lam.ln();
                            let inv_denom = if exp_arg > 700.0 {
                                1.0
                            } else {
                                1.0 / (1.0 - (-exp_arg).exp())
                            };
                            let exact_log10 = -((d_q as f64) * ((pow_u64(q, m) - 1) as f64))
                                * lam.log10()
                                + ((q as f64) * (1.0 - 1.0 / lam)).log10()
                                + bf_prev_cyl_opt[m as usize].log10()
                                + inv_denom.log10();
                            assert!(
                                (cyl.log10_beta_spread_exact - exact_log10).abs() < 1e-12,
                                "log10_beta_spread_exact mismatch q={q}, r={r}, m={m}: {} vs {exact_log10}",
                                cyl.log10_beta_spread_exact
                            );
                            bf_prev_cyl_opt[m as usize] = best_v;
                        }
                    }

                    if r <= 4 {
                        bf_prev_cyl_opt[r as usize] = bf_max;
                    }
                }
            }
        }
    }

    #[test]
    fn test_zero_ulp_1_thread_vs_4_thread_parity_q5_r6_and_q7_r5() {
        for &(q, r_max) in &[(5u64, 6u32), (7u64, 5u32)] {
            let lam_crit = critical_lambda_q(q as f64);
            for (regime, lam) in [
                ("mid", 0.5 * (1.0 + lam_crit)),
                ("sub90", 0.1 + 0.9 * lam_crit),
                ("crit", lam_crit),
            ] {
                let s1 = run_sweep(q, r_max, regime, lam, 1);
                let s4 = run_sweep(q, r_max, regime, lam, 4);
                let s8 = run_sweep(q, r_max, regime, lam, 8);
                assert_eq!(s1.antitone_violations, 0);
                assert_eq!(s1.spreading_violations, 0);
                assert_sweeps_bit_identical(&s1, &s4);
                assert_sweeps_bit_identical(&s1, &s8);
            }
        }
    }

    #[test]
    fn test_log10_spreading_no_underflow_q13_m4_and_fold_consistency() {
        // At q=13, r=5, m=4: d_q * (q^4 - 1) = 12 * 28560 = 342,720, which would underflow
        // naive f64 powf to 0.0; log10 representation must remain finite and exact.
        let lam_crit = critical_lambda_q(13.0);
        let sw = run_sweep(13, 5, "crit", lam_crit, 4);
        assert_eq!(sw.antitone_violations, 0);
        assert_eq!(sw.spreading_violations, 0);
        let lvl5 = &sw.levels[4];
        assert_eq!(lvl5.r, 5);
        assert_eq!(lvl5.cylinders.len(), 4);
        let c4 = &lvl5.cylinders[3];
        assert_eq!(c4.m, 4);
        assert!(c4.log10_beta_spread.is_finite());
        assert!(c4.log10_beta_spread_exact.is_finite());
        assert!(c4.log10_beta_spread < -1000.0);
        assert!(c4.log10_beta_spread_exact >= c4.log10_beta_spread);
        assert!(c4.spreading_ok);

        // Verify fold_cylinder_minima exact nested minima on a synthetic q=5, m_max=3 array.
        let syn: Vec<f64> = (0..25).map(|i| ((i % 5) as f64) + 1.0).collect();
        let folded = fold_cylinder_minima(5, 3, syn);
        assert_eq!(folded[3].len(), 25);
        assert_eq!(folded[2], vec![1.0, 2.0, 3.0, 4.0, 5.0]);
        assert_eq!(folded[1], vec![1.0]);
    }

    #[test]
    fn test_zero_violations_across_all_four_primes_small() {
        let rep = run_all_sweeps(&[(5, 6), (7, 5), (11, 4), (13, 4)], 4);
        assert_eq!(rep.sweeps.len(), 12);
        assert_eq!(rep.metadata.antitone_violations, 0);
        assert_eq!(rep.metadata.spreading_violations, 0);
        assert!(rep.metadata.max_mass_err < 1e-13);
        assert!(rep.metadata.max_marginal_err < 1e-13);
    }
}
