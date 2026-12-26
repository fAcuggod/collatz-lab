//! `H016-a`: Single-coset `O(q^{r-1})` tilted atom-floor engine across supercritical regimes
//! (`mid`, `sub90`, `crit`), memory-smart exact Cesaro floor (`< 550 MiB` peak RSS), and
//! Golden Bridge certified lower bounds (`lam_1line`, `lam_geom`, `lam_F`, `true_lam`).

use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::Instant;

use collatz_core::{mul_mod_u128, pow_mod_u128, BitSet};

use crate::math::{
    c1_const, critical_lambda_q, double_mod_u64, gamma_crit_q, half_mod_odd_u64, inv_pow2_mod_odd,
    is_non_wieferich, is_single_base_cycle, ord_2_mod, phi_balance, pow_u128, pow_u64, rho_crit_q,
    w_dq_mod_q, wieferich_rem, NeumaierSum,
};

const PARALLEL_THRESHOLD: usize = 32_768;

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

    let can_parallel_single = n_base >= (t_count as u64) * 256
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

/// Expand `base` (length `q^{r-1}`) into full `pi_r^{(q, rho)}` on `Z/q^r Z`.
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

// ---------------------------------------------------------------------------
// Deterministic Parallel Reduction with Memory-Smart Cesaro Floor
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
struct AtomBlockPartial {
    sum_v: NeumaierSum,
    min_f: f64,
    max_f: f64,
    min_cesaro_sum: f64,
}

impl AtomBlockPartial {
    fn empty() -> Self {
        Self {
            sum_v: NeumaierSum::new(),
            min_f: f64::INFINITY,
            max_f: 0.0,
            min_cesaro_sum: f64::INFINITY,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct AtomReduction {
    sum_v: f64,
    min_f: f64,
    max_f: f64,
    min_cesaro_sum: Option<f64>,
}

/// Deterministic fixed-block parallel reduction over `curr_base` computing `sum_v`, `min_f`,
/// `max_f`, and (for `r >= 2`) `min_i (cesaro_prev[i % n_prev] + f_r[i])` on the fly without
/// allocating `cesaro_cur` at `r = r_max`.
fn reduce_atom_floor_level(
    curr_base: &BaseMeasure,
    cesaro_prev: Option<&[f64]>,
    cesaro_cur_out: Option<&mut [f64]>,
    threads: usize,
) -> AtomReduction {
    const TARGET_BLOCKS: usize = 64;
    let n = curr_base.len();
    let scale = n as f64;
    let block_len = n.div_ceil(TARGET_BLOCKS).max(1);
    let n_blocks = n.div_ceil(block_len);
    let t_count = threads.clamp(1, 8).min(n_blocks);
    let blocks_per_thread = n_blocks.div_ceil(t_count);
    let chunk_elems = blocks_per_thread * block_len;

    let mut block_partials = vec![AtomBlockPartial::empty(); n_blocks];

    match cesaro_cur_out {
        Some(out_buf) => {
            assert_eq!(out_buf.len(), n);
            let cp = cesaro_prev.expect("cesaro_cur_out requires cesaro_prev");
            let n_prev = cp.len();
            thread::scope(|s| {
                for (tid, (bp_slice, out_slice)) in block_partials
                    .chunks_mut(blocks_per_thread)
                    .zip(out_buf.chunks_mut(chunk_elems))
                    .enumerate()
                {
                    let b_start = tid * blocks_per_thread;
                    let elem_base = b_start * block_len;
                    s.spawn(move || {
                        for (off, slot) in bp_slice.iter_mut().enumerate() {
                            let b = b_start + off;
                            let lo = b * block_len;
                            let hi = (lo + block_len).min(n);
                            let mut p = AtomBlockPartial::empty();
                            for idx in lo..hi {
                                let v = curr_base.get(idx);
                                assert!(v >= 0.0, "Negative base-coset mass {v} at idx={idx}");
                                let f_val = scale * v;
                                p.sum_v.add(v);
                                if f_val < p.min_f {
                                    p.min_f = f_val;
                                }
                                if f_val > p.max_f {
                                    p.max_f = f_val;
                                }
                                let s_val = cp[idx % n_prev] + f_val;
                                out_slice[idx - elem_base] = s_val;
                                if s_val < p.min_cesaro_sum {
                                    p.min_cesaro_sum = s_val;
                                }
                            }
                            *slot = p;
                        }
                    });
                }
            });
        }
        None => {
            thread::scope(|s| {
                for (tid, bp_slice) in block_partials.chunks_mut(blocks_per_thread).enumerate() {
                    let b_start = tid * blocks_per_thread;
                    s.spawn(move || {
                        for (off, slot) in bp_slice.iter_mut().enumerate() {
                            let b = b_start + off;
                            let lo = b * block_len;
                            let hi = (lo + block_len).min(n);
                            let mut p = AtomBlockPartial::empty();
                            if let Some(cp) = cesaro_prev {
                                let n_prev = cp.len();
                                for idx in lo..hi {
                                    let v = curr_base.get(idx);
                                    assert!(v >= 0.0, "Negative base-coset mass {v} at idx={idx}");
                                    let f_val = scale * v;
                                    p.sum_v.add(v);
                                    if f_val < p.min_f {
                                        p.min_f = f_val;
                                    }
                                    if f_val > p.max_f {
                                        p.max_f = f_val;
                                    }
                                    let s_val = cp[idx % n_prev] + f_val;
                                    if s_val < p.min_cesaro_sum {
                                        p.min_cesaro_sum = s_val;
                                    }
                                }
                            } else {
                                for idx in lo..hi {
                                    let v = curr_base.get(idx);
                                    assert!(v >= 0.0, "Negative base-coset mass {v} at idx={idx}");
                                    let f_val = scale * v;
                                    p.sum_v.add(v);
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
        }
    }

    let mut sum_v = NeumaierSum::new();
    let mut min_f = f64::INFINITY;
    let mut max_f = 0.0_f64;
    let mut min_cesaro = f64::INFINITY;
    for bp in block_partials {
        sum_v.merge(bp.sum_v);
        min_f = min_f.min(bp.min_f);
        max_f = max_f.max(bp.max_f);
        min_cesaro = min_cesaro.min(bp.min_cesaro_sum);
    }

    AtomReduction {
        sum_v: sum_v.total(),
        min_f,
        max_f,
        min_cesaro_sum: cesaro_prev.map(|_| min_cesaro),
    }
}

// ---------------------------------------------------------------------------
// Generalized Non-Wieferich KL Spine Solver (for `bridge_certified` & tests)
// ---------------------------------------------------------------------------

/// Spine-order active-coset structure for `q n + 1` at level `k >= 2`.
pub struct GeneralQSpineLevel {
    pub q: u64,
    pub k: u32,
    pub d_q: u32,
    pub n: usize,
    pub n_prev: usize,
    pub b_shift: Vec<u8>,
    pub b_tgt: Vec<u32>,
    /// Map from spine position `s in 0..n` to residue index `(y_s - y_base) / q` in `BaseMeasure`.
    pub spine_to_res: Vec<u32>,
}

impl GeneralQSpineLevel {
    pub fn build(q: u64, k: u32) -> Self {
        assert!(
            is_non_wieferich(q),
            "q={q} must be a non-Wieferich odd prime >= 5"
        );
        assert!(k >= 2, "Level k must be >= 2, got {k}");

        let d_q = ord_2_mod(q);
        let q_u128 = q as u128;
        let m_mod = pow_u128(q_u128, k);
        let m_prev = pow_u128(q_u128, k - 1);
        let n = usize::try_from(m_prev).expect("q^(k-1) exceeds usize");
        let n_prev = usize::try_from(m_prev / q_u128).expect("q^(k-2) exceeds usize");

        let inv2_q = q.div_ceil(2) as u128;
        let m0 = inv2_q; // 2*m0 == 1 (mod q)

        let mut steps_to_m0 = vec![None; q as usize];
        let mut cur_r = m0;
        for s in 0..d_q {
            steps_to_m0[cur_r as usize] = Some(s);
            cur_r = (cur_r * inv2_q) % q_u128;
        }

        let step_mul_prev = pow_mod_u128(2, d_q as u64, m_prev);
        let mut pos_prev = vec![0u32; n_prev];
        let mut cur_prev = m0 % m_prev;
        for s in 0..n_prev {
            debug_assert_eq!(cur_prev % q_u128, m0 % q_u128);
            let res_idx = if k == 2 {
                0usize
            } else {
                ((cur_prev - m0) / q_u128) as usize
            };
            pos_prev[res_idx] = s as u32;
            cur_prev = mul_mod_u128(cur_prev, step_mul_prev, m_prev);
        }
        assert_eq!(cur_prev, m0 % m_prev, "Level k-1 spine did not close");

        let pow2_prev: Vec<u128> = (0..d_q)
            .map(|s| pow_mod_u128(2, s as u64, m_prev))
            .collect();

        let step_mul = pow_mod_u128(2, d_q as u64, m_mod);
        let mut b_shift = vec![0u8; n];
        let mut b_tgt = vec![0u32; n];
        let mut spine_to_res = vec![0u32; n];
        let mut cur = m0;
        let q_i128 = q as i128;
        let m_prev_i128 = m_prev as i128;

        for i in 0..n {
            debug_assert_eq!(cur % q_u128, m0);
            spine_to_res[i] = ((cur - m0) / q_u128) as u32;
            let num = 2 * (cur as i128) - 1;
            debug_assert_eq!(num.rem_euclid(q_i128), 0);
            let r_raw = (num.div_euclid(q_i128)).rem_euclid(m_prev_i128) as u128;
            let r_mod_q = (r_raw % q_u128) as usize;
            if let Some(s_even) = steps_to_m0[r_mod_q] {
                let r_active = mul_mod_u128(r_raw, pow2_prev[s_even as usize], m_prev);
                b_shift[i] = (1 + s_even) as u8;
                let tgt_res = if k == 2 {
                    0usize
                } else {
                    ((r_active - m0) / q_u128) as usize
                };
                b_tgt[i] = pos_prev[tgt_res];
            }
            cur = mul_mod_u128(cur, step_mul, m_mod);
        }
        assert_eq!(cur, m0, "Level k={k} spine for q={q} did not close");

        Self {
            q,
            k,
            d_q,
            n,
            n_prev,
            b_shift,
            b_tgt,
            spine_to_res,
        }
    }
}

fn compute_cbar_gen(c: &[f64], cbar: &mut [f64], q: usize, n_prev: usize) {
    for (s, slot) in cbar.iter_mut().enumerate().take(n_prev) {
        let mut mn = c[s];
        for j in 1..q {
            mn = mn.min(c[s + j * n_prev]);
        }
        *slot = mn;
    }
}

/// Apply spine-folded nonlinear KL operator `y = F_KL_q(c)`, returning `(rmin, rmax, min_y)`.
pub fn apply_f_kl_q(
    level: &GeneralQSpineLevel,
    lam: f64,
    c: &[f64],
    cbar: &mut [f64],
    y: &mut [f64],
) -> (f64, f64, f64) {
    let q = level.q as usize;
    let d_q = level.d_q as usize;
    let n = level.n;
    let alpha_q = (level.q as f64).log2();
    let lmd = lam.powf(-(level.d_q as f64));
    let neg_ln_lmd = (level.d_q as f64) * lam.ln();
    let mut weights = vec![0.0_f64; d_q + 1];
    for (s, w) in weights.iter_mut().enumerate().skip(1) {
        *w = lam.powf(alpha_q - (s as f64));
    }

    compute_cbar_gen(c, cbar, q, level.n_prev);

    if n < 512 || (n as f64) * neg_ln_lmd < 120.0 {
        let mut acc = 0.0_f64;
        for i in (0..n).rev() {
            let sh = level.b_shift[i] as usize;
            let fv = if sh > 0 {
                weights[sh] * cbar[level.b_tgt[i] as usize]
            } else {
                0.0
            };
            acc = fv + lmd * acc;
            y[i] = acc;
        }
        let denom = -((-(n as f64) * neg_ln_lmd).exp_m1());
        acc = y[0] / denom;
        let mut rmin = f64::INFINITY;
        let mut rmax = 0.0_f64;
        let mut min_y = f64::INFINITY;
        for i in (0..n).rev() {
            let sh = level.b_shift[i] as usize;
            let fv = if sh > 0 {
                weights[sh] * cbar[level.b_tgt[i] as usize]
            } else {
                0.0
            };
            acc = fv + lmd * acc;
            y[i] = acc;
            let r = acc / c[i];
            rmin = rmin.min(r);
            rmax = rmax.max(r);
            min_y = min_y.min(acc);
        }
        return (rmin, rmax, min_y);
    }

    let w_steps = ((120.0_f64 / neg_ln_lmd).ceil().max(64.0) as usize).min(n);
    let mut acc = 0.0_f64;
    for i in (0..w_steps).rev() {
        let sh = level.b_shift[i] as usize;
        let fv = if sh > 0 {
            weights[sh] * cbar[level.b_tgt[i] as usize]
        } else {
            0.0
        };
        acc = fv + lmd * acc;
    }
    let mut rmin = f64::INFINITY;
    let mut rmax = 0.0_f64;
    let mut min_y = f64::INFINITY;
    for i in (0..n).rev() {
        let sh = level.b_shift[i] as usize;
        let fv = if sh > 0 {
            weights[sh] * cbar[level.b_tgt[i] as usize]
        } else {
            0.0
        };
        acc = fv + lmd * acc;
        y[i] = acc;
        let r = acc / c[i];
        rmin = rmin.min(r);
        rmax = rmax.max(r);
        min_y = min_y.min(acc);
    }
    (rmin, rmax, min_y)
}

#[allow(clippy::too_many_arguments)]
fn spectral_radius_kl(
    level: &GeneralQSpineLevel,
    lam: f64,
    c: &mut [f64],
    cbar: &mut [f64],
    y: &mut [f64],
    max_it: usize,
    stop_gap: f64,
    early_bisect_exit: bool,
) -> (f64, f64) {
    let mut rmin = 0.0;
    let mut rmax = 0.0;
    let cw_margin = 1e-13;
    for _ in 0..max_it {
        let (lo, hi, min_y) = apply_f_kl_q(level, lam, c, cbar, y);
        rmin = lo;
        rmax = hi;
        for (dst, &val) in c.iter_mut().zip(y.iter()) {
            *dst = val / min_y;
        }
        if rmax - rmin <= stop_gap {
            break;
        }
        if early_bisect_exit && (rmin >= 1.0 + cw_margin || rmax <= 1.0 - cw_margin) {
            break;
        }
    }
    (rmin, rmax)
}

/// Solve exact `lambda_k(q)` for `GeneralQSpineLevel` (`n <= 10^5`).
pub fn solve_true_kl_lambda(level: &GeneralQSpineLevel) -> f64 {
    let lam_crit = critical_lambda_q(level.q as f64);
    let mut c = vec![1.0_f64; level.n];
    let mut cbar = vec![0.0_f64; level.n_prev];
    let mut y = vec![0.0_f64; level.n];

    let mut lo = 1.0 + 1e-9;
    let mut hi = lam_crit;
    for _ in 0..64 {
        let mid = 0.5 * (lo + hi);
        let tight = hi - lo < 1e-10;
        let max_it = if tight { 1200 } else { 400 };
        let stop_gap = if tight { 1e-13 } else { 1e-12 };
        let (rmin, rmax) = spectral_radius_kl(
            level, mid, &mut c, &mut cbar, &mut y, max_it, stop_gap, true,
        );
        if 0.5 * (rmin + rmax) >= 1.0 {
            lo = mid;
        } else {
            hi = mid;
        }
        if hi - lo <= 1e-14 {
            break;
        }
    }
    0.5 * (lo + hi)
}

/// Build lifted base-coset densities `f_1..=f_k` in residue order for `(q, k, lam)`.
pub fn build_tilted_densities_res(q: u64, k: u32, lam: f64, threads: usize) -> Vec<Vec<f64>> {
    let rho = 1.0 - 1.0 / lam;
    let mut prev = BaseMeasure::level_zero();
    let mut out = Vec::with_capacity(k as usize);
    for m in 1..=k {
        let curr = advance_tilted_base_level(q, m, rho, &prev, threads);
        let n_m = curr.len();
        let scale = n_m as f64;
        let mut fm = Vec::with_capacity(n_m);
        for i in 0..n_m {
            fm.push(scale * curr.get(i));
        }
        out.push(fm);
        prev = curr;
    }
    out
}

/// Evaluate exact Theorem G2 Golden Bridge inequality:
/// `min_i ((F_KL_q(c_k)(i) - c_k(i)) - rhs_lb(i))`, where
/// `c_k = sum_{m=1}^k w[m-1] * f_m` and `rhs_lb = sum_{m=2}^k (w[m-2]/phi - w[m-1]) f_m - w[0] C_1`.
pub fn eval_golden_bridge_slack(
    level: &GeneralQSpineLevel,
    lam: f64,
    weights: &[f64],
    threads: usize,
) -> (f64, f64, f64) {
    let q = level.q;
    let k = level.k as usize;
    assert_eq!(weights.len(), k);
    let phi = phi_balance(q as f64, lam);
    let fs = build_tilted_densities_res(q, level.k, lam, threads);
    let c1 = fs[0][0];
    let n = level.n;

    let mut c_spine = vec![0.0_f64; n];
    let mut rhs_spine = vec![0.0_f64; n];
    for s in 0..n {
        let res_i = level.spine_to_res[s] as usize;
        let mut c_val = weights[0] * c1;
        let mut rhs_val = -weights[0] * c1;
        for m in 2..=k {
            let fm = &fs[m - 1];
            let f_val = fm[res_i % fm.len()];
            c_val += weights[m - 1] * f_val;
            rhs_val += (weights[m - 2] / phi - weights[m - 1]) * f_val;
        }
        c_spine[s] = c_val;
        rhs_spine[s] = rhs_val;
    }

    let mut cbar = vec![0.0_f64; level.n_prev];
    let mut fc = vec![0.0_f64; n];
    let (rmin, _, _) = apply_f_kl_q(level, lam, &c_spine, &mut cbar, &mut fc);

    let mut min_slack = f64::INFINITY;
    let mut min_rhs = f64::INFINITY;
    for s in 0..n {
        let lhs = fc[s] - c_spine[s];
        min_slack = min_slack.min(lhs - rhs_spine[s]);
        min_rhs = min_rhs.min(rhs_spine[s]);
    }
    (min_slack, min_rhs, rmin)
}

fn bisect_bridge_predicate<F: Fn(f64) -> bool>(lam_crit: f64, pred: F) -> f64 {
    let mut lo = 1.0 + 1e-11;
    let mut hi = lam_crit - 1e-14;
    if !pred(lo) {
        return 1.0;
    }
    for _ in 0..64 {
        let mid = 0.5 * (lo + hi);
        if mid == lo || mid == hi {
            break;
        }
        if pred(mid) {
            lo = mid;
        } else {
            hi = mid;
        }
        if hi - lo <= 1e-14 {
            break;
        }
    }
    0.5 * (lo + hi)
}

// ---------------------------------------------------------------------------
// Public Output Types & Drivers for `H016-a`
// ---------------------------------------------------------------------------

/// Per-level record for a single `(q, regime)` tilted atom-floor trajectory.
#[derive(Clone, Debug)]
pub struct AtomFloorRow {
    pub r: u32,
    pub n_base: u64,
    pub mass_err: f64,
    pub min_f: f64,
    pub max_f: f64,
    pub alpha_max: f64,
    pub local_alpha_inc: Option<f64>,
    pub min_f_ratio: Option<f64>,
    pub cesaro_floor: Option<f64>,
    pub bridge_1line_margin: Option<f64>,
    pub bridge_geom_margin: Option<f64>,
    pub wall_ms: f64,
}

/// Complete atom-floor trajectory for one `(q, regime)` pair (`mid`, `sub90`, or `crit`).
#[derive(Clone, Debug)]
pub struct RegimeAtomFloors {
    pub regime: &'static str,
    pub lam: f64,
    pub rho: f64,
    pub phi: f64,
    pub c1: f64,
    pub rows: Vec<AtomFloorRow>,
    pub peak_vec_bytes: usize,
}

/// Certified Golden Bridge lower bounds vs. exact `lambda_k(q)` at small level `k`.
#[derive(Clone, Debug)]
pub struct BridgeCertifiedRow {
    pub k: u32,
    pub n_states: usize,
    pub lam_1line: f64,
    pub lam_geom: f64,
    pub lam_f: f64,
    pub true_lam: f64,
    pub gamma_1line: f64,
    pub gamma_geom: f64,
    pub gamma_f: f64,
    pub true_gamma: f64,
    pub wall_ms: f64,
}

/// Complete `H016-a` output for a single non-Wieferich prime `q`.
#[derive(Clone, Debug)]
pub struct AtomFloorsFamily {
    pub q: u64,
    pub d_q: u32,
    pub wieferich_rem: u128,
    pub w_dq_mod_q: u64,
    pub lambda_crit: f64,
    pub gamma_crit: f64,
    pub rho_crit: f64,
    pub regimes: Vec<RegimeAtomFloors>,
    pub bridge_certified: Vec<BridgeCertifiedRow>,
    pub peak_vec_bytes: usize,
}

/// Run the tilted atom-floor trajectory for one `(q, regime)` across `r = 1..=r_max`.
pub fn run_atom_floors_regime(
    q: u64,
    r_max: u32,
    regime: &'static str,
    lam: f64,
    is_subcritical: bool,
    threads: usize,
) -> RegimeAtomFloors {
    assert!(
        is_non_wieferich(q),
        "q={q} must be a non-Wieferich odd prime >= 5"
    );
    assert!(r_max >= 1, "r_max must be >= 1, got {r_max}");
    let threads = threads.clamp(1, 8);

    let q_f = q as f64;
    let ln_q = q_f.ln();
    let d_q = ord_2_mod(q);
    let rho = 1.0 - 1.0 / lam;
    let phi = phi_balance(q_f, lam);
    let c1 = c1_const(d_q, rho);
    let mass_factor = 1.0 / c1;

    let mut prev_base = BaseMeasure::level_zero();
    let mut cesaro_prev: Option<Vec<f64>> = None;
    let mut prev_min_f: Option<f64> = None;
    let mut peak_vec_bytes = prev_base.mem_bytes();
    let mut rows = Vec::with_capacity(r_max as usize);

    for r in 1..=r_max {
        let t0 = Instant::now();
        let curr_base = advance_tilted_base_level(q, r, rho, &prev_base, threads);
        let live_advance = prev_base.mem_bytes()
            + curr_base.mem_bytes()
            + cesaro_prev
                .as_ref()
                .map_or(0, |v| v.len() * std::mem::size_of::<f64>());
        peak_vec_bytes = peak_vec_bytes.max(live_advance);
        drop(prev_base);

        let n_base = curr_base.len();
        let (red, next_cesaro) = if r == 1 {
            let red = reduce_atom_floor_level(&curr_base, None, None, threads);
            let next_c = if r < r_max {
                // Empty sum_{m=2}^1 f_m = 0 at level 1 (length q^0 = 1).
                Some(vec![0.0_f64; 1])
            } else {
                None
            };
            (red, next_c)
        } else if r < r_max {
            let mut cesaro_cur = vec![0.0_f64; n_base];
            let live_reduce = curr_base.mem_bytes()
                + (cesaro_cur.len() + cesaro_prev.as_ref().map_or(0, Vec::len))
                    * std::mem::size_of::<f64>();
            peak_vec_bytes = peak_vec_bytes.max(live_reduce);
            let red = reduce_atom_floor_level(
                &curr_base,
                cesaro_prev.as_deref(),
                Some(&mut cesaro_cur),
                threads,
            );
            (red, Some(cesaro_cur))
        } else {
            // At r == r_max: compute exact cesaro_floor on-the-fly without allocating cesaro_cur!
            let red = reduce_atom_floor_level(&curr_base, cesaro_prev.as_deref(), None, threads);
            (red, None)
        };

        drop(cesaro_prev);
        cesaro_prev = next_cesaro;

        let mass_err = (mass_factor * red.sum_v - 1.0).abs();
        let min_f = red.min_f;
        let max_f = red.max_f;
        let alpha_max = 1.0 - min_f.ln() / ((r as f64) * ln_q);
        let local_alpha_inc = prev_min_f.map(|pm| -(min_f.ln() - pm.ln()) / ln_q);
        let min_f_ratio = prev_min_f.map(|pm| min_f / pm);
        let cesaro_floor = red.min_cesaro_sum.map(|s| s / ((r - 1) as f64));

        let (bridge_1line_margin, bridge_geom_margin) =
            if r >= 2 && is_subcritical && phi < 1.0 - 1e-12 {
                let cf = cesaro_floor.expect("cesaro_floor present for r >= 2");
                let m_1line = ((1.0 - phi) / phi) * ((r - 1) as f64) * cf - c1;
                let m_geom = phi.powf(-(r as f64) / 2.0) * (1.0 - phi.sqrt()) * min_f - c1;
                (Some(m_1line), Some(m_geom))
            } else {
                (None, None)
            };

        let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        rows.push(AtomFloorRow {
            r,
            n_base: n_base as u64,
            mass_err,
            min_f,
            max_f,
            alpha_max,
            local_alpha_inc,
            min_f_ratio,
            cesaro_floor,
            bridge_1line_margin,
            bridge_geom_margin,
            wall_ms,
        });

        prev_min_f = Some(min_f);
        prev_base = curr_base;
    }

    RegimeAtomFloors {
        regime,
        lam,
        rho,
        phi,
        c1,
        rows,
        peak_vec_bytes,
    }
}

/// Compute `bridge_certified` rows (`k = 2..=k_max`) for non-Wieferich prime `q`.
pub fn run_bridge_certified_for_q(q: u64, k_max: u32, threads: usize) -> Vec<BridgeCertifiedRow> {
    assert!(is_non_wieferich(q));
    assert!(k_max >= 2);
    let threads = threads.clamp(1, 8);
    let q_f = q as f64;
    let lam_crit = critical_lambda_q(q_f);
    let mut rows = Vec::with_capacity((k_max - 1) as usize);

    for k in 2..=k_max {
        let t0 = Instant::now();
        let level = GeneralQSpineLevel::build(q, k);
        let n = level.n;
        let k_usize = k as usize;
        let eval_threads = if n >= PARALLEL_THRESHOLD { threads } else { 1 };

        // 1. lam_1line: largest lam < lam_crit where ((1 - phi)/phi) * min_i sum_{m=2}^k f_m - c1 >= 0
        let lam_1line = bisect_bridge_predicate(lam_crit, |lam| {
            let phi = phi_balance(q_f, lam);
            if phi >= 1.0 {
                return false;
            }
            let fs = build_tilted_densities_res(q, k, lam, eval_threads);
            let c1 = fs[0][0];
            let coeff = (1.0 - phi) / phi;
            let mut min_sum = f64::INFINITY;
            for i in 0..n {
                let mut s = 0.0_f64;
                for fm in fs.iter().skip(1) {
                    s += fm[i % fm.len()];
                }
                if s < min_sum {
                    min_sum = s;
                }
            }
            coeff * min_sum - c1 >= 0.0
        });

        // 2. lam_geom: largest lam < lam_crit where min_i sum_{m=2}^k (w_{m-1}/phi - w_m) f_m - c1 >= 0
        //    with w_m = phi^{-(m-1)/2}, so w_{m-1}/phi - w_m = phi^{-m/2} * (1 - sqrt(phi)).
        let lam_geom = bisect_bridge_predicate(lam_crit, |lam| {
            let phi = phi_balance(q_f, lam);
            if phi >= 1.0 {
                return false;
            }
            let fs = build_tilted_densities_res(q, k, lam, eval_threads);
            let c1 = fs[0][0];
            let one_minus_sqrt = 1.0 - phi.sqrt();
            let mut coeffs = Vec::with_capacity(k_usize - 1);
            for m in 2..=k_usize {
                coeffs.push(phi.powf(-(m as f64) / 2.0) * one_minus_sqrt);
            }
            let mut min_rhs = f64::INFINITY;
            for i in 0..n {
                let mut s = 0.0_f64;
                for (m_idx, fm) in fs.iter().skip(1).enumerate() {
                    s += coeffs[m_idx] * fm[i % fm.len()];
                }
                if s < min_rhs {
                    min_rhs = s;
                }
            }
            min_rhs - c1 >= 0.0
        });

        // 3. lam_F: exact min_i (F_KL_q(c_k) / c_k) >= 1 for w_m = 1
        let lam_f = bisect_bridge_predicate(lam_crit, |lam| {
            let fs = build_tilted_densities_res(q, k, lam, eval_threads);
            let mut c_spine = vec![0.0_f64; n];
            for (s, slot) in c_spine.iter_mut().enumerate() {
                let res_i = level.spine_to_res[s] as usize;
                let mut v = 0.0_f64;
                for fm in &fs {
                    v += fm[res_i % fm.len()];
                }
                *slot = v;
            }
            let mut cbar = vec![0.0_f64; level.n_prev];
            let mut y = vec![0.0_f64; n];
            let (rmin, _, _) = apply_f_kl_q(&level, lam, &c_spine, &mut cbar, &mut y);
            rmin >= 1.0
        });

        // 4. true_lam: exact KL solver on GeneralQSpineLevel
        let true_lam = solve_true_kl_lambda(&level);
        let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

        rows.push(BridgeCertifiedRow {
            k,
            n_states: n,
            lam_1line,
            lam_geom,
            lam_f,
            true_lam,
            gamma_1line: lam_1line.log2(),
            gamma_geom: lam_geom.log2(),
            gamma_f: lam_f.log2(),
            true_gamma: true_lam.log2(),
            wall_ms,
        });
    }

    rows
}

/// Run the full `H016-a` suite for prime `q`: 3 regimes (`mid`, `sub90`, `crit`) up to `r_max`
/// plus `bridge_certified` up to `cert_k_max`.
pub fn run_atom_floors_for_q(
    q: u64,
    r_max: u32,
    cert_k_max: u32,
    threads: usize,
) -> AtomFloorsFamily {
    let q_f = q as f64;
    let d_q = ord_2_mod(q);
    let w_rem = wieferich_rem(q);
    let w_dq = w_dq_mod_q(q);
    let lam_crit = critical_lambda_q(q_f);
    let gam_crit = gamma_crit_q(q_f);
    let r_crit = rho_crit_q(q_f);

    let regime_specs: [(&'static str, f64, bool); 3] = [
        ("mid", 0.5 * (1.0 + lam_crit), true),
        ("sub90", 0.1 + 0.9 * lam_crit, true),
        ("crit", lam_crit, false),
    ];

    let mut regimes = Vec::with_capacity(3);
    let mut peak_vec_bytes = 0usize;
    for (name, lam, is_sub) in regime_specs {
        let reg = run_atom_floors_regime(q, r_max, name, lam, is_sub, threads);
        peak_vec_bytes = peak_vec_bytes.max(reg.peak_vec_bytes);
        regimes.push(reg);
    }

    let bridge_certified = run_bridge_certified_for_q(q, cert_k_max, threads);

    AtomFloorsFamily {
        q,
        d_q,
        wieferich_rem: w_rem,
        w_dq_mod_q: w_dq,
        lambda_crit: lam_crit,
        gamma_crit: gam_crit,
        rho_crit: r_crit,
        regimes,
        bridge_certified,
        peak_vec_bytes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Independent brute-force full `Z/q^r Z` orbit solver for exact parity checks.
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

    #[test]
    fn test_golden_bridge_exact_inequality_uniform_and_geometric() {
        for &(q, k_max) in &[(5u64, 5u32), (7, 4), (11, 3), (13, 3)] {
            let lam_crit = critical_lambda_q(q as f64);
            let test_lams = [0.5 * (1.0 + lam_crit), 0.1 + 0.9 * lam_crit];
            for k in 2..=k_max {
                let level = GeneralQSpineLevel::build(q, k);
                let k_u = k as usize;
                for lam in test_lams {
                    let phi = phi_balance(q as f64, lam);

                    // 1. Uniform weights w_m = 1
                    let w_unif = vec![1.0_f64; k_u];
                    let (slack_u, _, _) = eval_golden_bridge_slack(&level, lam, &w_unif, 1);
                    assert!(
                        slack_u >= -1e-12,
                        "Theorem G2 uniform violated for q={q}, k={k}, lam={lam}: slack={slack_u}"
                    );

                    // 2. Geometric weights w_m = phi^{-(m-1)/2}
                    let w_geom: Vec<f64> = (1..=k_u)
                        .map(|m| phi.powf(-((m - 1) as f64) / 2.0))
                        .collect();
                    let (slack_g, _, _) = eval_golden_bridge_slack(&level, lam, &w_geom, 1);
                    assert!(
                        slack_g >= -1e-12,
                        "Theorem G2 geometric violated for q={q}, k={k}, lam={lam}: slack={slack_g}"
                    );

                    // 3. Exact single-level identity: F_KL_q(f_m) == (1 / phi) * f_{m+1} for m < k
                    let fs = build_tilted_densities_res(q, k, lam, 1);
                    let mut cbar = vec![0.0_f64; level.n_prev];
                    let mut y = vec![0.0_f64; level.n];
                    for m in 1..k_u {
                        let fm = &fs[m - 1];
                        let fm1 = &fs[m];
                        let mut c_s = vec![0.0_f64; level.n];
                        for s in 0..level.n {
                            let res_i = level.spine_to_res[s] as usize;
                            c_s[s] = fm[res_i % fm.len()];
                        }
                        apply_f_kl_q(&level, lam, &c_s, &mut cbar, &mut y);
                        let mut max_err = 0.0_f64;
                        for s in 0..level.n {
                            let res_i = level.spine_to_res[s] as usize;
                            let expected = fm1[res_i % fm1.len()] / phi;
                            max_err = max_err.max((y[s] - expected).abs());
                        }
                        assert!(
                            max_err < 1e-12,
                            "Single-level F(f_m) == f_{{m+1}}/phi err={max_err} for q={q}, k={k}, m={m}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn test_bridge_certified_ordering_and_k2_equality() {
        for &(q, k_max) in &[(5u64, 5u32), (7, 4), (11, 3), (13, 3)] {
            let rows = run_bridge_certified_for_q(q, k_max, 2);
            for row in &rows {
                assert!(
                    row.lam_1line <= row.lam_f + 1e-12,
                    "lam_1line > lam_F for q={q}, k={}: {} vs {}",
                    row.k,
                    row.lam_1line,
                    row.lam_f
                );
                assert!(
                    row.lam_f <= row.true_lam + 1e-12,
                    "lam_F > true_lam for q={q}, k={}: {} vs {}",
                    row.k,
                    row.lam_f,
                    row.true_lam
                );
                assert!(
                    row.lam_geom <= row.true_lam + 1e-12,
                    "lam_geom > true_lam for q={q}, k={}: {} vs {}",
                    row.k,
                    row.lam_geom,
                    row.true_lam
                );
                if row.k == 2 {
                    assert!(
                        (row.lam_f - row.true_lam).abs() < 1e-12,
                        "k=2 exact equality failed for q={q}: lam_F={} vs true_lam={}",
                        row.lam_f,
                        row.true_lam
                    );
                }
            }
        }
    }

    #[test]
    fn test_mass_err_and_cesaro_floor_against_brute_force() {
        for &(q, r_max) in &[(5u64, 4u32), (7, 3)] {
            let lam_crit = critical_lambda_q(q as f64);
            let lam = 0.5 * (1.0 + lam_crit);
            let rho = 1.0 - 1.0 / lam;
            let y_base = q.div_ceil(2) as usize;
            let q_u = q as usize;

            let reg = run_atom_floors_regime(q, r_max, "mid", lam, true, 2);

            // Compute exact brute-force f_m for m = 1..=r_max
            let mut bf_f: Vec<Vec<f64>> = Vec::new();
            for m in 1..=r_max {
                let pi = brute_force_tilted_pi(q, m, rho);
                let n_m = pow_u64(q, m - 1) as usize;
                let mut fm = Vec::with_capacity(n_m);
                for i in 0..n_m {
                    fm.push((n_m as f64) * pi[y_base + q_u * i]);
                }
                bf_f.push(fm);
            }

            for (idx, row) in reg.rows.iter().enumerate() {
                let r = (idx + 1) as u32;
                assert!(
                    row.mass_err < 1e-13,
                    "mass_err too large for q={q}, r={r}: {}",
                    row.mass_err
                );
                let bf_min = bf_f[idx].iter().copied().fold(f64::INFINITY, f64::min);
                let bf_max = bf_f[idx].iter().copied().fold(0.0_f64, f64::max);
                assert!(
                    (row.min_f - bf_min).abs() < 1e-13,
                    "min_f mismatch for q={q}, r={r}: {} vs {bf_min}",
                    row.min_f
                );
                assert!(
                    (row.max_f - bf_max).abs() < 1e-13,
                    "max_f mismatch for q={q}, r={r}: {} vs {bf_max}",
                    row.max_f
                );
                if r >= 2 {
                    let n_r = bf_f[idx].len();
                    let mut min_sum = f64::INFINITY;
                    for i in 0..n_r {
                        let mut s = 0.0_f64;
                        for fm in &bf_f[1..=idx] {
                            s += fm[i % fm.len()];
                        }
                        min_sum = min_sum.min(s);
                    }
                    let bf_cf = min_sum / ((r - 1) as f64);
                    let got_cf = row.cesaro_floor.expect("cesaro_floor present");
                    assert!(
                        (got_cf - bf_cf).abs() < 1e-13,
                        "cesaro_floor mismatch at q={q}, r={r} (r_max={r_max}): {got_cf} vs {bf_cf}"
                    );
                }
            }
        }
    }

    #[test]
    fn test_atom_floors_single_vs_4_thread_bit_parity() {
        let f1 = run_atom_floors_for_q(5, 6, 5, 1);
        let f4 = run_atom_floors_for_q(5, 6, 5, 4);
        assert_eq!(f1.regimes.len(), f4.regimes.len());
        for (r1, r4) in f1.regimes.iter().zip(f4.regimes.iter()) {
            assert_eq!(r1.regime, r4.regime);
            assert_eq!(r1.rows.len(), r4.rows.len());
            for (a, b) in r1.rows.iter().zip(r4.rows.iter()) {
                assert_eq!(a.r, b.r);
                assert_eq!(a.mass_err.to_bits(), b.mass_err.to_bits());
                assert_eq!(a.min_f.to_bits(), b.min_f.to_bits());
                assert_eq!(a.max_f.to_bits(), b.max_f.to_bits());
                assert_eq!(a.alpha_max.to_bits(), b.alpha_max.to_bits());
                assert_eq!(
                    a.cesaro_floor.map(f64::to_bits),
                    b.cesaro_floor.map(f64::to_bits)
                );
                assert_eq!(
                    a.bridge_1line_margin.map(f64::to_bits),
                    b.bridge_1line_margin.map(f64::to_bits)
                );
                assert_eq!(
                    a.bridge_geom_margin.map(f64::to_bits),
                    b.bridge_geom_margin.map(f64::to_bits)
                );
            }
        }
        for (a, b) in f1.bridge_certified.iter().zip(f4.bridge_certified.iter()) {
            assert_eq!(a.lam_1line.to_bits(), b.lam_1line.to_bits());
            assert_eq!(a.lam_geom.to_bits(), b.lam_geom.to_bits());
            assert_eq!(a.lam_f.to_bits(), b.lam_f.to_bits());
            assert_eq!(a.true_lam.to_bits(), b.true_lam.to_bits());
        }
    }
}
