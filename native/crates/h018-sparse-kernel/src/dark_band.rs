//! Sub-engine `H018-b` (`dark_band_sweeps`): Dark-Band Phase-Transition Backward Solver.
//!
//! Reuses the exact `O(q^(r-1))` backward base-coset `rhoTilted` / `tiltedDensity_q` solver from
//! `h017-spine-mixing` across four regimes (`sub75`, `crit`, `dark`, `super_drift`) for
//! `q in {5, 7, 11, 13}` with `std::thread::scope` (`<= 8` threads), subnormal-clearing warmup
//! decay `e^{-750}`, exact boundary fixup, and 0-ULP deterministic fixed-block reductions.

use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

use collatz_core::{mul_mod_u128, pow_mod_u128, BitSet};

use crate::math::{
    c1_const, double_mod_u64, h_geom, half_mod_odd_u64, inv_pow2_mod_odd, is_non_wieferich,
    is_single_base_cycle, ord_2_mod, pow_u128, pow_u64, rho_crit_q, rho_drift_q, rho_h_q,
    NeumaierSum,
};

const TARGET_BLOCKS: usize = 64;
const SINGLE_CYCLE_MIN_N: u64 = 2048;
/// Decay threshold `e^{-750} < 10^{-325} == 0.0` in IEEE-754 `f64`, ensuring 0-ULP warmup parity
/// even in singular dark-band and super-drift regimes with extreme dynamic range.
const WARMUP_DECAY: f64 = 750.0;
const MIN_CYCLE_DECAY: f64 = 800.0;

/// Full-scale `H018-b` base-coset ranges `(q, r_max)`.
pub const H018B_FULL_RANGES: [(u64, u32); 4] = [(5, 12), (7, 10), (11, 8), (13, 8)];

/// Quick verification `H018-b` base-coset ranges `(q, r_max)`.
pub const H018B_QUICK_RANGES: [(u64, u32); 4] = [(5, 6), (7, 5), (11, 4), (13, 4)];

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

/// Precomputed `O(1)` lookup reconstructing `rho * pi_{r-1}^{(q, rho)}(src)` from `prev_base`.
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

    let can_parallel_single = n_base >= SINGLE_CYCLE_MIN_N
        && (n_base as f64) * neg_ln_factor >= MIN_CYCLE_DECAY
        && is_single_base_cycle(q, step_mul, n_base, mod_r_128);

    if can_parallel_single {
        let warmup_w = (WARMUP_DECAY / neg_ln_factor).ceil().max(16.0) as usize;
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
                boundaries.push(h.join().expect("Dark-band worker thread panicked"));
            }
        });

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

        let g0 = if (len as f64) * neg_ln_factor < MIN_CYCLE_DECAY {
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
            let warmup_w = (WARMUP_DECAY / neg_ln_factor).ceil().max(16.0) as usize;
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

/// Per-level diagnostics for one `(q, regime)` dark-band sweep.
#[derive(Clone, Debug)]
pub struct DarkBandLevelRecord {
    pub r: u32,
    pub mass_err: f64,
    pub marginal_err: Option<f64>,
    pub tv1: Option<f64>,
    pub tv2: Option<f64>,
    pub tv_inf: Option<f64>,
    pub min_f: f64,
    pub max_f: f64,
    pub l2_energy: f64,
    pub active_frac_10pct: f64,
}

/// Complete sweep record for one `(q, regime)` pair in `H018-b`.
#[derive(Clone, Debug)]
pub struct DarkBandSweepRecord {
    pub q: u64,
    pub regime: &'static str,
    pub rho: f64,
    pub lam: f64,
    pub h_geom: f64,
    pub log_q: f64,
    pub rho_crit: f64,
    pub rho_h: f64,
    pub rho_drift: f64,
    pub c1_q: f64,
    pub r_max: u32,
    pub levels: Vec<DarkBandLevelRecord>,
}

#[derive(Clone, Copy, Debug)]
struct LevelBlockPartial {
    sum_f: NeumaierSum,
    sum_f2: NeumaierSum,
    active_count: u64,
    min_f: f64,
    max_f: f64,
    sum_tv1: NeumaierSum,
    sum_tv2_sq: NeumaierSum,
    tv_inf: f64,
}

impl LevelBlockPartial {
    fn empty() -> Self {
        Self {
            sum_f: NeumaierSum::new(),
            sum_f2: NeumaierSum::new(),
            active_count: 0,
            min_f: f64::INFINITY,
            max_f: 0.0,
            sum_tv1: NeumaierSum::new(),
            sum_tv2_sq: NeumaierSum::new(),
            tv_inf: 0.0,
        }
    }
}

struct LevelReduction {
    mean_f: f64,
    min_f: f64,
    max_f: f64,
    l2_energy: f64,
    active_frac_10pct: f64,
    tv1: Option<f64>,
    tv2: Option<f64>,
    tv_inf: Option<f64>,
}

/// Deterministic fixed-block parallel reduction over `curr_base` (and `prev_base` for `r >= 2`).
fn reduce_level(
    r: u32,
    c1_q: f64,
    curr_base: &BaseMeasure,
    prev_base: Option<&BaseMeasure>,
    threads: usize,
) -> LevelReduction {
    let n = curr_base.len();
    let scale_curr = n as f64;
    let active_threshold = 0.1 * c1_q;

    let block_len = n.div_ceil(TARGET_BLOCKS).max(1);
    let n_blocks = n.div_ceil(block_len);
    let t_count = threads.clamp(1, 8).min(n_blocks);
    let blocks_per_thread = n_blocks.div_ceil(t_count);

    let prev_len = prev_base.map_or(0, BaseMeasure::len);
    let scale_prev = prev_len as f64;

    let mut block_partials = vec![LevelBlockPartial::empty(); n_blocks];

    thread::scope(|s| {
        for (tid, bp_slice) in block_partials.chunks_mut(blocks_per_thread).enumerate() {
            let b_start = tid * blocks_per_thread;
            s.spawn(move || {
                for (off, slot) in bp_slice.iter_mut().enumerate() {
                    let b = b_start + off;
                    let lo = b * block_len;
                    let hi = (lo + block_len).min(n);
                    let mut p = LevelBlockPartial::empty();

                    if let Some(pb) = prev_base {
                        let mut p_idx = lo % prev_len;
                        for idx in lo..hi {
                            let v = curr_base.get(idx);
                            assert!(
                                v >= 0.0 && v.is_finite(),
                                "Invalid base-coset mass {v} at r={r}, idx={idx}"
                            );
                            let f_val = scale_curr * v;
                            p.sum_f.add(f_val);
                            p.sum_f2.add(f_val * f_val);
                            if f_val >= active_threshold {
                                p.active_count += 1;
                            }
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

                            p_idx += 1;
                            if p_idx == prev_len {
                                p_idx = 0;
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
                            p.sum_f2.add(f_val * f_val);
                            if f_val >= active_threshold {
                                p.active_count += 1;
                            }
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

    // Strict deterministic block merge order (0-ULP independent of thread count).
    let mut sum_f = NeumaierSum::new();
    let mut sum_f2 = NeumaierSum::new();
    let mut active_count = 0u64;
    let mut min_f = f64::INFINITY;
    let mut max_f = 0.0_f64;
    let mut sum_tv1 = NeumaierSum::new();
    let mut sum_tv2_sq = NeumaierSum::new();
    let mut tv_inf = 0.0_f64;

    for bp in block_partials {
        sum_f.merge(bp.sum_f);
        sum_f2.merge(bp.sum_f2);
        active_count += bp.active_count;
        min_f = min_f.min(bp.min_f);
        max_f = max_f.max(bp.max_f);
        sum_tv1.merge(bp.sum_tv1);
        sum_tv2_sq.merge(bp.sum_tv2_sq);
        tv_inf = tv_inf.max(bp.tv_inf);
    }

    let mean_f = sum_f.total() / scale_curr;
    let l2_energy = sum_f2.total() / scale_curr;
    let active_frac_10pct = (active_count as f64) / scale_curr;
    let (tv1, tv2, tv_inf_opt) = if r >= 2 {
        (
            Some(sum_tv1.total() / scale_curr),
            Some((sum_tv2_sq.total() / scale_curr).sqrt()),
            Some(tv_inf),
        )
    } else {
        (None, None, None)
    };

    LevelReduction {
        mean_f,
        min_f,
        max_f,
        l2_energy,
        active_frac_10pct,
        tv1,
        tv2,
        tv_inf: tv_inf_opt,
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

/// Run a single `(q, regime)` sweep across levels `r = 1..=r_max`.
pub fn run_dark_band_sweep(
    q: u64,
    r_max: u32,
    regime: &'static str,
    rho: f64,
    threads: usize,
) -> (DarkBandSweepRecord, usize) {
    assert!(
        is_non_wieferich(q),
        "q={q} must be a non-Wieferich odd prime >= 5"
    );
    assert!(r_max >= 1, "r_max must be >= 1, got {r_max}");
    assert!(rho > 0.0 && rho < 1.0, "rho must be in (0, 1), got {rho}");
    let threads = threads.clamp(1, 8);

    let q_f = q as f64;
    let d_q = ord_2_mod(q);
    let lam = 1.0 / (1.0 - rho);
    let h_val = h_geom(rho);
    let log_q = q_f.ln();
    let rho_crit = rho_crit_q(q_f);
    let rho_h = rho_h_q(q_f);
    let rho_drift = rho_drift_q(q_f);
    let c1_q = c1_const(d_q, rho);

    let mut prev_base = BaseMeasure::level_zero();
    let mut peak_vec_bytes = prev_base.mem_bytes();
    let mut levels = Vec::with_capacity(r_max as usize);

    for r in 1..=r_max {
        let curr_base = advance_tilted_base_level(q, r, rho, &prev_base, threads);
        let live_bytes = prev_base.mem_bytes() + curr_base.mem_bytes();
        peak_vec_bytes = peak_vec_bytes.max(live_bytes);

        let prev_opt = if r >= 2 { Some(&prev_base) } else { None };
        let red = reduce_level(r, c1_q, &curr_base, prev_opt, threads);
        let marginal_err = prev_opt.map(|pb| compute_marginal_err(q, &curr_base, pb, threads));
        let mass_err = (red.mean_f - c1_q).abs();

        levels.push(DarkBandLevelRecord {
            r,
            mass_err,
            marginal_err,
            tv1: red.tv1,
            tv2: red.tv2,
            tv_inf: red.tv_inf,
            min_f: red.min_f,
            max_f: red.max_f,
            l2_energy: red.l2_energy,
            active_frac_10pct: red.active_frac_10pct,
        });

        prev_base = curr_base;
    }

    (
        DarkBandSweepRecord {
            q,
            regime,
            rho,
            lam,
            h_geom: h_val,
            log_q,
            rho_crit,
            rho_h,
            rho_drift,
            c1_q,
            r_max,
            levels,
        },
        peak_vec_bytes,
    )
}

/// Run all four regimes (`sub75`, `crit`, `dark`, `super_drift`) across all `(q, r_max)` ranges.
pub fn run_dark_band_sweeps(
    ranges: &[(u64, u32)],
    threads: usize,
) -> (Vec<DarkBandSweepRecord>, usize) {
    let threads = threads.clamp(1, 8);
    let mut sweeps = Vec::with_capacity(ranges.len() * 4);
    let mut peak_vec_bytes = 0usize;

    for &(q, r_max) in ranges {
        let q_f = q as f64;
        let rho_crit = rho_crit_q(q_f);
        let rho_h = rho_h_q(q_f);
        let rho_drift = rho_drift_q(q_f);

        let regimes = [
            ("sub75", 0.75 * rho_crit),
            ("crit", rho_crit),
            ("dark", 0.5 * (rho_h + rho_drift)),
            ("super_drift", 0.5 * (rho_drift + 0.5)),
        ];

        for (regime, rho) in regimes {
            let (sw, bytes) = run_dark_band_sweep(q, r_max, regime, rho, threads);
            peak_vec_bytes = peak_vec_bytes.max(bytes);
            sweeps.push(sw);
        }
    }

    (sweeps, peak_vec_bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_h018b_thread_determinism_0ulp_all_regimes() {
        // Test levels large enough to trigger the parallel single-cycle path (n_base >= 2048):
        // q = 5, r = 6 (5^5 = 3125 >= 2048); q = 7, r = 5 (7^4 = 2401 >= 2048).
        let ranges = [(5u64, 6u32), (7u64, 5u32)];
        let (s1, _) = run_dark_band_sweeps(&ranges, 1);
        let (s4, _) = run_dark_band_sweeps(&ranges, 4);
        let (s8, _) = run_dark_band_sweeps(&ranges, 8);

        assert_eq!(s1.len(), 8);
        for (t, st) in [(4usize, &s4), (8usize, &s8)] {
            assert_eq!(s1.len(), st.len());
            for (a, b) in s1.iter().zip(st.iter()) {
                assert_eq!(a.q, b.q);
                assert_eq!(a.regime, b.regime);
                assert_eq!(a.levels.len(), b.levels.len());
                for (la, lb) in a.levels.iter().zip(b.levels.iter()) {
                    assert_eq!(la.r, lb.r);
                    assert_eq!(
                        la.mass_err.to_bits(),
                        lb.mass_err.to_bits(),
                        "mass_err 0-ULP mismatch q={} {} r={} t={t}",
                        a.q,
                        a.regime,
                        la.r
                    );
                    assert_eq!(
                        la.marginal_err.map(f64::to_bits),
                        lb.marginal_err.map(f64::to_bits),
                        "marginal_err 0-ULP mismatch q={} {} r={} t={t}",
                        a.q,
                        a.regime,
                        la.r
                    );
                    assert_eq!(
                        la.tv1.map(f64::to_bits),
                        lb.tv1.map(f64::to_bits),
                        "tv1 0-ULP mismatch q={} {} r={} t={t}",
                        a.q,
                        a.regime,
                        la.r
                    );
                    assert_eq!(
                        la.tv2.map(f64::to_bits),
                        lb.tv2.map(f64::to_bits),
                        "tv2 0-ULP mismatch q={} {} r={} t={t}",
                        a.q,
                        a.regime,
                        la.r
                    );
                    assert_eq!(
                        la.tv_inf.map(f64::to_bits),
                        lb.tv_inf.map(f64::to_bits),
                        "tv_inf 0-ULP mismatch q={} {} r={} t={t}",
                        a.q,
                        a.regime,
                        la.r
                    );
                    assert_eq!(la.min_f.to_bits(), lb.min_f.to_bits());
                    assert_eq!(la.max_f.to_bits(), lb.max_f.to_bits());
                    assert_eq!(la.l2_energy.to_bits(), lb.l2_energy.to_bits());
                    assert_eq!(
                        la.active_frac_10pct.to_bits(),
                        lb.active_frac_10pct.to_bits()
                    );
                }
            }
        }
    }

    #[test]
    fn test_h018b_conservation_and_r1_nulls() {
        let (sweeps, _) = run_dark_band_sweeps(&[(5, 6), (7, 5), (11, 4), (13, 4)], 4);
        for sw in &sweeps {
            assert_eq!(sw.levels.len(), sw.r_max as usize);
            let l1 = &sw.levels[0];
            assert_eq!(l1.r, 1);
            assert!(l1.marginal_err.is_none());
            assert!(l1.tv1.is_none());
            assert!(l1.tv2.is_none());
            assert!(l1.tv_inf.is_none());
            assert!(l1.mass_err < 1e-14);
            assert!((l1.l2_energy - sw.c1_q * sw.c1_q).abs() < 1e-14);
            assert_eq!(l1.active_frac_10pct, 1.0);

            for lvl in &sw.levels[1..] {
                assert!(
                    lvl.mass_err < 1e-12,
                    "mass_err too large q={} {} r={}: {}",
                    sw.q,
                    sw.regime,
                    lvl.r,
                    lvl.mass_err
                );
                let me = lvl
                    .marginal_err
                    .expect("marginal_err must be Some for r>=2");
                assert!(
                    me < 1e-11,
                    "marginal_err too large q={} {} r={}: {me}",
                    sw.q,
                    sw.regime,
                    lvl.r
                );
                assert!(lvl.tv1.is_some() && lvl.tv2.is_some() && lvl.tv_inf.is_some());
                assert!(lvl.l2_energy >= sw.c1_q * sw.c1_q - 1e-12);
                assert!((0.0..=1.0).contains(&lvl.active_frac_10pct));
            }
        }
    }
}
