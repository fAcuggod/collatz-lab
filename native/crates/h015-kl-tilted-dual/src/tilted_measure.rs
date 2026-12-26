//! Single-coset `O(q^{r-1})` tilted stationary measure solver `pi_r^{(q, rho)}` and exact
//! linearized `A_{q, r, lam_crit}` fixed-point duality verifier (`H015-b`).

use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use collatz_core::{mul_mod_u128, pow_mod_u128, BitSet};

use crate::kl_prime::{
    apply_general_q_operator_impl, compute_fiber_avg_gen, GeneralQSpineLevel, PARALLEL_THRESHOLD,
};
use crate::math::{
    alpha2_q, critical_lambda_q, double_mod_u64, gamma_crit_q, half_mod_odd_u64, inv_pow2_mod_odd,
    is_non_wieferich, is_single_base_cycle, ord_2_mod, pow_u128, pow_u64, rho_crit_q,
    tri_eps_bound, tri_upper_factor, NeumaierSum,
};

/// Maximum base-coset dimension for which `a_dual_fixed_err` is explicitly evaluated.
pub const DUAL_CHECK_MAX_N_BASE: u64 = 500_000;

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
    let neg_ln_factor = -factor.ln();
    let lookup = TiltedPrevLookup::new(q, d_q, r, rho);
    let curr_base = BaseMeasure::new_zeros(n_base as usize);
    let t_count = threads.clamp(1, 8);

    let can_parallel_single = n_base >= (t_count as u64) * 256
        && (n_base as f64) * neg_ln_factor >= 400.0
        && is_single_base_cycle(q, step_mul, n_base, mod_r_128);

    if can_parallel_single {
        let warmup_w = (380.0_f64 / neg_ln_factor).ceil().max(16.0) as usize;
        let chunk_base = n_base / (t_count as u64);
        let rem_chunks = n_base % (t_count as u64);

        let mut boundaries: Vec<(u64, f64)> = Vec::with_capacity(t_count);
        std::thread::scope(|s| {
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

    // Generic cycle decomposition (handles small n_base or multi-cycle moduli exactly).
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

/// Expand `base` (length `q^{r-1}`) into full `pi_r^{(q, rho)}` on `Z/q^r Z` (used in tests).
pub fn expand_full_tilted_pi(q: u64, r: u32, rho: f64, base: &BaseMeasure) -> Vec<f64> {
    let d_q = ord_2_mod(q);
    let mod_r = pow_u64(q, r);
    let y_base = q.div_ceil(2);
    let one_minus_rho = 1.0 - rho;
    let mut full = vec![0.0_f64; mod_r as usize];
    for i in 0..base.len() {
        let mut val = base.get(i);
        let mut y = y_base + q * (i as u64);
        for _ in 0..d_q {
            full[y as usize] = val;
            y = half_mod_odd_u64(y, mod_r);
            val *= one_minus_rho;
        }
    }
    full
}

/// Exact `L^p` coset multiplier `sum_{j=0}^{d_q-1} (1 - rho)^{p*j}`.
#[inline]
fn tilted_lp_multiplier(d_q: u32, rho: f64, p: f64) -> f64 {
    let one_minus_rho = 1.0 - rho;
    (1.0 - one_minus_rho.powf(p * (d_q as f64))) / (1.0 - one_minus_rho.powf(p))
}

#[derive(Clone, Copy, Debug)]
struct TiltedReduction {
    sum_v: f64,
    sum_p15: f64,
    sum_p20: f64,
    sum_p25: f64,
    sum_p30: f64,
    max_v: f64,
    min_pos_v: f64,
}

#[derive(Clone, Copy, Debug)]
struct BlockPartial {
    s1: NeumaierSum,
    s15: NeumaierSum,
    s20: NeumaierSum,
    s25: NeumaierSum,
    s30: NeumaierSum,
    max_v: f64,
    min_pos_v: f64,
}

impl BlockPartial {
    fn empty() -> Self {
        Self {
            s1: NeumaierSum::new(),
            s15: NeumaierSum::new(),
            s20: NeumaierSum::new(),
            s25: NeumaierSum::new(),
            s30: NeumaierSum::new(),
            max_v: 0.0,
            min_pos_v: f64::INFINITY,
        }
    }
}

/// Deterministic fixed-block parallel reduction over `base`, guaranteeing bit-identical results
/// regardless of `threads in 1..=8`.
fn reduce_tilted_sums(base: &BaseMeasure, threads: usize) -> TiltedReduction {
    const NUM_BLOCKS: usize = 64;
    let n = base.len();
    let n_blocks = NUM_BLOCKS.min(n.max(1));
    let block_len = n.div_ceil(n_blocks);
    let t_count = threads.clamp(1, 8).min(n_blocks);

    let mut block_partials = vec![BlockPartial::empty(); n_blocks];
    let blocks_per_thread = n_blocks.div_ceil(t_count);

    std::thread::scope(|s| {
        for (tid, out_slice) in block_partials.chunks_mut(blocks_per_thread).enumerate() {
            let b_start = tid * blocks_per_thread;
            s.spawn(move || {
                for (off, slot) in out_slice.iter_mut().enumerate() {
                    let b = b_start + off;
                    let lo = b * block_len;
                    let hi = (lo + block_len).min(n);
                    let mut p = BlockPartial::empty();
                    for idx in lo..hi {
                        let v = base.get(idx);
                        assert!(v >= 0.0, "Negative base-coset mass {v} at idx={idx}");
                        if v < p.min_pos_v {
                            p.min_pos_v = v;
                        }
                        if v > 0.0 {
                            let sq = v.sqrt();
                            let v2 = v * v;
                            p.s1.add(v);
                            p.s15.add(v * sq);
                            p.s20.add(v2);
                            p.s25.add(v2 * sq);
                            p.s30.add(v2 * v);
                            if v > p.max_v {
                                p.max_v = v;
                            }
                        }
                    }
                    *slot = p;
                }
            });
        }
    });

    let mut s1 = NeumaierSum::new();
    let mut s15 = NeumaierSum::new();
    let mut s20 = NeumaierSum::new();
    let mut s25 = NeumaierSum::new();
    let mut s30 = NeumaierSum::new();
    let mut max_v = 0.0_f64;
    let mut min_pos_v = f64::INFINITY;
    for bp in block_partials {
        s1.merge(bp.s1);
        s15.merge(bp.s15);
        s20.merge(bp.s20);
        s25.merge(bp.s25);
        s30.merge(bp.s30);
        max_v = max_v.max(bp.max_v);
        min_pos_v = min_pos_v.min(bp.min_pos_v);
    }

    TiltedReduction {
        sum_v: s1.total(),
        sum_p15: s15.total(),
        sum_p20: s20.total(),
        sum_p25: s25.total(),
        sum_p30: s30.total(),
        max_v,
        min_pos_v,
    }
}

/// Compute `max_i |A_{q, r, lam_crit} v[i] - v[i]|` where `v` is the spine-ordered base-coset
/// vector of `pi_r^{(q, rho_crit)}`, directly checking the linearized fixed-point duality.
pub fn compute_a_dual_fixed_err(
    q: u64,
    r: u32,
    lam_crit: f64,
    base: &BaseMeasure,
    threads: usize,
) -> f64 {
    assert!(r >= 2, "Linearized A-operator requires r >= 2, got {r}");
    let level = GeneralQSpineLevel::build(q, 1, r);
    let n = level.n;
    let n_prev = level.n_prev;
    assert_eq!(base.len(), n);

    let q128 = q as u128;
    let mod_r = pow_u128(q128, r);
    let y_base = q.div_ceil(2) as u128;
    let step_mul = pow_mod_u128(2, level.d_q as u64, mod_r);

    // Reorder `base` from residue order to spine order `m_i = y_base * (2^{d_q})^i mod q^r`.
    let mut v = vec![0.0_f64; n];
    let mut cur = y_base;
    for slot in &mut v {
        let idx = ((cur - y_base) / q128) as usize;
        *slot = base.get(idx);
        cur = mul_mod_u128(cur, step_mul, mod_r);
    }
    debug_assert_eq!(cur, y_base);

    let mut vbar = vec![0.0_f64; n_prev];
    compute_fiber_avg_gen(&v, &mut vbar, q as usize, n_prev, threads);

    let alpha_q = (q as f64).log2();
    let d_q = level.d_q as usize;
    let lmd = lam_crit.powf(-(level.d_q as f64));
    let mut weights = vec![0.0_f64; d_q + 1];
    for (s, w) in weights.iter_mut().enumerate().skip(1) {
        *w = lam_crit.powf(alpha_q - (s as f64));
    }

    let mut y = vec![0.0_f64; n];
    apply_general_q_operator_impl(
        &level,
        &v,
        &vbar,
        &mut y,
        lmd,
        &weights,
        threads,
        PARALLEL_THRESHOLD,
    );

    let mut max_err = 0.0_f64;
    for i in 0..n {
        let diff = (y[i] - v[i]).abs();
        if diff > max_err {
            max_err = diff;
        }
    }
    max_err
}

/// Per-level record for `H015-b` tilted stationary measure `pi_r^{(q, rho_crit)}`.
#[derive(Clone, Debug)]
pub struct TiltedMeasureRow {
    pub r: u32,
    pub n_base: u64,
    pub mass_err: f64,
    pub l2_energy: f64,
    pub delta_l: f64,
    pub delta_l_ratio: Option<f64>,
    pub eps_defect: Option<f64>,
    pub lp_1_5: f64,
    pub lp_2_0: f64,
    pub lp_2_5: f64,
    pub lp_3_0: f64,
    pub max_density: f64,
    pub min_pos_density: f64,
    pub a_dual_fixed_err: Option<f64>,
    pub wall_ms: f64,
}

/// Complete `H015-b` family summary for a single non-Wieferich prime `q >= 5` at `rho = rho_crit(q)`.
#[derive(Clone, Debug)]
pub struct TiltedMeasureFamily {
    pub q: u64,
    pub d_q: u32,
    pub gamma_crit: f64,
    pub lambda_crit: f64,
    pub rho_crit: f64,
    pub alpha2_crit: f64,
    pub tri_eps_bound: f64,
    pub tri_upper_factor: f64,
    pub rows: Vec<TiltedMeasureRow>,
    pub peak_vec_bytes: usize,
}

/// Execute `H015-b` for non-Wieferich prime `q >= 5` across `r = 1..=r_max` at `rho = rho_crit(q)`.
pub fn run_tilted_measure_for_q(q: u64, r_max: u32, threads: usize) -> TiltedMeasureFamily {
    assert!(
        is_non_wieferich(q),
        "q={q} must be a non-Wieferich odd prime >= 5"
    );
    assert!(r_max >= 1, "r_max must be >= 1, got {r_max}");

    let threads = threads.clamp(1, 8);
    let q_f = q as f64;
    let d_q = ord_2_mod(q);
    let lambda_crit = critical_lambda_q(q_f);
    let gamma_crit = gamma_crit_q(q_f);
    let rho_crit = rho_crit_q(q_f);
    let alpha2_crit = alpha2_q(q_f, rho_crit);
    let tri_eps = tri_eps_bound(q, rho_crit);
    let tri_upper = tri_upper_factor(q, rho_crit);

    let one_minus_rho = 1.0 - rho_crit;
    let mass_factor = (1.0 - one_minus_rho.powi(d_q as i32)) / rho_crit;
    let c_1_5 = tilted_lp_multiplier(d_q, rho_crit, 1.5);
    let c_2_0 = tilted_lp_multiplier(d_q, rho_crit, 2.0);
    let c_2_5 = tilted_lp_multiplier(d_q, rho_crit, 2.5);
    let c_3_0 = tilted_lp_multiplier(d_q, rho_crit, 3.0);
    let min_coset_factor = one_minus_rho.powi((d_q - 1) as i32);

    let mut prev_base = BaseMeasure::level_zero();
    let mut prev_l = 1.0_f64;
    let mut prev_delta_l: Option<f64> = None;
    let mut peak_vec_bytes = prev_base.mem_bytes();
    let mut rows = Vec::with_capacity(r_max as usize);

    for r in 1..=r_max {
        let t0 = Instant::now();
        let curr_base = advance_tilted_base_level(q, r, rho_crit, &prev_base, threads);
        let live_bytes = prev_base.mem_bytes() + curr_base.mem_bytes();
        if live_bytes > peak_vec_bytes {
            peak_vec_bytes = live_bytes;
        }
        drop(prev_base);

        let n_base = curr_base.len() as u64;
        let red = reduce_tilted_sums(&curr_base, threads);

        let mod_f = pow_u64(q, r) as f64;
        let sqrt_mod = mod_f.sqrt();

        let mass_err = (mass_factor * red.sum_v - 1.0).abs();
        let lp_1_5 = sqrt_mod * c_1_5 * red.sum_p15;
        let lp_2_0 = mod_f * c_2_0 * red.sum_p20;
        let lp_2_5 = (mod_f * sqrt_mod) * c_2_5 * red.sum_p25;
        let lp_3_0 = (mod_f * mod_f) * c_3_0 * red.sum_p30;

        let l2_energy = lp_2_0;
        let delta_l = l2_energy - prev_l;
        let delta_l_ratio = prev_delta_l.map(|pdl| delta_l / pdl);
        let eps_defect = prev_delta_l.map(|pdl| (delta_l / (alpha2_crit * pdl)) - 1.0);

        let max_density = mod_f * red.max_v;
        let min_pos_density = mod_f * min_coset_factor * red.min_pos_v;

        let a_dual_fixed_err = if r >= 2 && n_base <= DUAL_CHECK_MAX_N_BASE {
            Some(compute_a_dual_fixed_err(
                q,
                r,
                lambda_crit,
                &curr_base,
                threads,
            ))
        } else {
            None
        };

        let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

        rows.push(TiltedMeasureRow {
            r,
            n_base,
            mass_err,
            l2_energy,
            delta_l,
            delta_l_ratio,
            eps_defect,
            lp_1_5,
            lp_2_0,
            lp_2_5,
            lp_3_0,
            max_density,
            min_pos_density,
            a_dual_fixed_err,
            wall_ms,
        });

        prev_l = l2_energy;
        prev_delta_l = Some(delta_l);
        prev_base = curr_base;
    }

    TiltedMeasureFamily {
        q,
        d_q,
        gamma_crit,
        lambda_crit,
        rho_crit,
        alpha2_crit,
        tri_eps_bound: tri_eps,
        tri_upper_factor: tri_upper,
        rows,
        peak_vec_bytes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Independent brute-force orbit solver on all of `Z/q^r Z` for arbitrary tilt `rho in (0, 1)`.
    fn brute_force_tilted_pi(q: u64, r: u32, rho: f64) -> Vec<f64> {
        let mut pi = vec![1.0_f64];
        let one_minus_rho = 1.0 - rho;
        for lvl in 1..=r {
            let mod_l = pow_u64(q, lvl) as usize;
            let q_u = q as usize;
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
                let mut orb = Vec::new();
                let mut cur = start;
                while !visited[cur] {
                    visited[cur] = true;
                    orb.push(cur);
                    cur = (2 * cur) % mod_l;
                }
                let len = orb.len();
                let denom = 1.0 - one_minus_rho.powi(len as i32);
                for i in 0..len {
                    let mut acc = 0.0_f64;
                    let mut pf = 1.0_f64;
                    for j in 0..len {
                        acc += pf * b[orb[(i + j) % len]];
                        pf *= one_minus_rho;
                    }
                    next_pi[orb[i]] = acc / denom;
                }
            }
            pi = next_pi;
        }
        pi
    }

    #[test]
    fn test_exact_r1_closed_form_l1_and_brute_force_parity() {
        for (q, max_r) in [(5u64, 3u32), (7, 3), (11, 2), (13, 2)] {
            let rho = rho_crit_q(q as f64);
            let d_q = ord_2_mod(q) as i32;
            let a = (1.0 - rho).powi(d_q);
            let exact_l1 = alpha2_q(q as f64, rho) * (1.0 + a) / (1.0 - a);

            let fam = run_tilted_measure_for_q(q, max_r, 2);
            assert!(
                (fam.rows[0].l2_energy - exact_l1).abs() < 1e-14,
                "r=1 L1 mismatch for q={q}: got {}, exact {exact_l1}",
                fam.rows[0].l2_energy
            );
            assert!(
                (fam.rows[0].l2_energy - fam.tri_upper_factor).abs() < 1e-14,
                "Expected L_1 == tri_upper_factor for q={q}"
            );

            let mut base = BaseMeasure::level_zero();
            for r in 1..=max_r {
                base = advance_tilted_base_level(q, r, rho, &base, 2);
                let expanded = expand_full_tilted_pi(q, r, rho, &base);
                let oracle = brute_force_tilted_pi(q, r, rho);
                let max_err = expanded
                    .iter()
                    .zip(oracle.iter())
                    .map(|(x, y)| (x - y).abs())
                    .fold(0.0_f64, f64::max);
                assert!(
                    max_err < 1e-14,
                    "Tilted brute-force mismatch for q={q}, r={r}: max_err={max_err:.3e}"
                );
            }
        }
    }

    #[test]
    fn test_linearized_a_duality_and_mass_conservation_all_primes() {
        for (q, max_r) in [(5u64, 5u32), (7, 4), (11, 3), (13, 3)] {
            let fam = run_tilted_measure_for_q(q, max_r, 2);
            for row in &fam.rows {
                assert!(
                    row.mass_err < 1e-13,
                    "Expected mass_err < 1e-13 for q={q}, r={}, got {:.3e}",
                    row.r,
                    row.mass_err
                );
                assert_eq!(row.l2_energy.to_bits(), row.lp_2_0.to_bits());
                assert!(row.max_density >= row.min_pos_density && row.min_pos_density > 0.0);
                if row.r >= 2 {
                    let dual_err = row.a_dual_fixed_err.expect("Expected a_dual_fixed_err");
                    assert!(
                        dual_err < 1e-14,
                        "Expected a_dual_fixed_err < 1e-14 for q={q}, r={}, got {:.3e}",
                        row.r,
                        dual_err
                    );
                    // Also check relative error against max base entry (`max_density / q^r`).
                    let max_base = row.max_density / (pow_u64(q, row.r) as f64);
                    assert!(
                        dual_err / max_base < 1e-13,
                        "Expected relative A-duality err < 1e-13 for q={q}, r={}, got {:.3e}",
                        row.r,
                        dual_err / max_base
                    );
                } else {
                    assert!(row.a_dual_fixed_err.is_none());
                }
            }
        }
    }

    #[test]
    fn test_tilted_measure_single_vs_4_thread_bit_parity() {
        // q=5, r=6 has n_base = 5^5 = 3125 >= 4 * 256 and 3125 * (-ln(a)) > 5600 >= 400,
        // exercising both the parallel single-cycle solver and fixed-block reductions.
        let fam_1 = run_tilted_measure_for_q(5, 6, 1);
        let fam_4 = run_tilted_measure_for_q(5, 6, 4);
        assert_eq!(fam_1.rows.len(), fam_4.rows.len());
        for (a, b) in fam_1.rows.iter().zip(fam_4.rows.iter()) {
            assert_eq!(a.r, b.r);
            assert_eq!(
                a.mass_err.to_bits(),
                b.mass_err.to_bits(),
                "mass_err r={}",
                a.r
            );
            assert_eq!(
                a.l2_energy.to_bits(),
                b.l2_energy.to_bits(),
                "l2_energy r={}",
                a.r
            );
            assert_eq!(
                a.delta_l.to_bits(),
                b.delta_l.to_bits(),
                "delta_l r={}",
                a.r
            );
            assert_eq!(a.lp_1_5.to_bits(), b.lp_1_5.to_bits(), "lp_1_5 r={}", a.r);
            assert_eq!(a.lp_2_5.to_bits(), b.lp_2_5.to_bits(), "lp_2_5 r={}", a.r);
            assert_eq!(a.lp_3_0.to_bits(), b.lp_3_0.to_bits(), "lp_3_0 r={}", a.r);
            assert_eq!(
                a.max_density.to_bits(),
                b.max_density.to_bits(),
                "max_density r={}",
                a.r
            );
            assert_eq!(
                a.min_pos_density.to_bits(),
                b.min_pos_density.to_bits(),
                "min_pos_density r={}",
                a.r
            );
            assert_eq!(
                a.a_dual_fixed_err.map(f64::to_bits),
                b.a_dual_fixed_err.map(f64::to_bits),
                "a_dual_fixed_err r={}",
                a.r
            );
        }
    }
}
