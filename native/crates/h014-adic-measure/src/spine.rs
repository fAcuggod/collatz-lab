//! Single-coset `O(q^{r-1})` spine solver and parallel moment / Rényi entropy reductions.

use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use collatz_core::{mul_mod_u128, pow_mod_u128, BitSet};

use crate::math::{
    double_mod_u64, half_mod_odd_u64, inv_pow2_mod_odd, is_single_base_cycle, ord_mod, pow_u128,
    pow_u64, NeumaierSum,
};
use crate::ALPHA_GRID;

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

/// Precomputed O(1) lookup table reconstructing `0.5 * pi_{r-1}(src)` from `prev_base`.
struct PrevLookup {
    q: u64,
    y_base: u64,
    prev_mod: u64,
    r: u32,
    j_by_rem: Vec<i32>,
    pow2j_by_rem: Vec<u128>,
    scale_by_rem: Vec<f64>,
}

impl PrevLookup {
    fn new(q: u64, d_q: u64, r: u32) -> Self {
        let y_base = q.div_ceil(2);
        let prev_mod = pow_u64(q, r - 1);
        let q_usize = q as usize;
        let mut j_by_rem = vec![-1i32; q_usize];
        let mut pow2j_by_rem = vec![0u128; q_usize];
        let mut scale_by_rem = vec![0.0_f64; q_usize];

        if r >= 2 {
            let mut cur = y_base;
            for j in 0..d_q {
                let rem = cur as usize;
                j_by_rem[rem] = j as i32;
                pow2j_by_rem[rem] = pow_mod_u128(2, j, prev_mod as u128);
                scale_by_rem[rem] = 0.5 * 2.0_f64.powi(-(j as i32));
                cur = half_mod_odd_u64(cur, q);
            }
        }

        Self {
            q,
            y_base,
            prev_mod,
            r,
            j_by_rem,
            pow2j_by_rem,
            scale_by_rem,
        }
    }

    /// Evaluate `b[i] = 0.5 * pi_{r-1}(((2*(y_base + q*i)) % q^r - 1) / q)`.
    #[inline]
    fn eval_b(&self, i: usize, prev_base: &BaseMeasure) -> f64 {
        if self.r == 1 {
            return 0.5 * prev_base.get(0);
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
fn step_back_y(y: u64, d_q: u64, mod_r: u64, inv_step: u128) -> u64 {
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

/// Advance the single-coset spine measure from level `r - 1` (`prev_base`) to level `r`.
///
/// Works for ANY odd `q >= 3` (including multi-cycle composite `q` or `e_q > 1`).
/// Uses `<= threads` parallel chunks via `std::thread::scope` on large single cycles,
/// with exact boundary residual fixup guaranteeing 0-ULP parity with sequential traversal.
pub fn advance_base_level(q: u64, r: u32, prev_base: &BaseMeasure, threads: usize) -> BaseMeasure {
    assert!(q >= 3 && (q & 1) == 1, "Expected odd q >= 3, got {q}");
    assert!(r >= 1, "Expected r >= 1");

    let d_q = ord_mod(2, q);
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

    let step_mul = pow_mod_u128(2, d_q, mod_r_128);
    let inv_step = inv_pow2_mod_odd(d_q, mod_r_128);
    let factor = 2.0_f64.powi(-(d_q as i32));
    let lookup = PrevLookup::new(q, d_q, r);
    let curr_base = BaseMeasure::new_zeros(n_base as usize);
    let t_count = threads.clamp(1, 8);

    // Parallel single-cycle fast path (e.g., all large levels for q in {3, 5, 7})
    let can_parallel_single = n_base >= (t_count as u64) * 256
        && (n_base as u128) * (d_q as u128) >= 700
        && is_single_base_cycle(q, step_mul, n_base, mod_r_128);

    if can_parallel_single {
        let warmup_w = 550usize.div_ceil(d_q as usize);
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
                boundaries.push(h.join().expect("Spine worker thread panicked"));
            }
        });

        // Exact boundary residual propagation (usually 0 iterations since 2^{-550} < 1e-165)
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

    // Generic cycle decomposition (handles arbitrary odd q >= 3, multi-cycle or small n_base)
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

        let g0 = if (len as u128) * (d_q as u128) < 700 {
            let mut y = y_start;
            let mut g_acc = 0.0_f64;
            for _ in 0..len {
                y = step_back_y(y, d_q, mod_r, inv_step);
                let idx = ((y - y_base) / q) as usize;
                g_acc = lookup.eval_b(idx, prev_base) + factor * g_acc;
            }
            debug_assert_eq!(y, y_start);
            g_acc / (1.0 - factor.powi(len as i32))
        } else {
            let warmup_w = 550usize.div_ceil(d_q as usize);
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

/// Expand `base` (length `q^{r-1}`) into full `pi_r` on `Z/q^r Z` (used in tests & small levels).
pub fn expand_full_pi(q: u64, r: u32, base: &BaseMeasure) -> Vec<f64> {
    let d_q = ord_mod(2, q);
    let mod_r = pow_u64(q, r);
    let y_base = q.div_ceil(2);
    let mut full = vec![0.0_f64; mod_r as usize];
    for i in 0..base.len() {
        let mut val = base.get(i);
        let mut y = y_base + q * (i as u64);
        for _ in 0..d_q {
            full[y as usize] = val;
            y = half_mod_odd_u64(y, mod_r);
            val *= 0.5;
        }
    }
    full
}

/// Lightweight spatial shell-energy bundle (`delta_l_r` and `mass_err`) used as the
/// critical `q = 3` baseline input for Lemma A3 / H014-c Neumann parity verification.
#[derive(Clone, Debug)]
pub struct DeltaLOutput {
    pub delta_l_r: Vec<f64>,
    pub max_mass_err: f64,
    pub peak_vec_bytes: usize,
    pub timing_ms: f64,
}

/// Parallel reduction of base-coset mass (`sum v`) and squared sum (`sum v^2`).
fn reduce_l2_sums(base: &BaseMeasure, threads: usize) -> (f64, f64) {
    let n = base.len();
    let t_count = threads.clamp(1, 8).min(n.max(1));
    let chunk = n.div_ceil(t_count);

    let mut partials: Vec<(NeumaierSum, NeumaierSum)> = Vec::with_capacity(t_count);
    std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(t_count);
        for tid in 0..t_count {
            let lo = tid * chunk;
            let hi = (lo + chunk).min(n);
            if lo >= hi {
                continue;
            }
            handles.push(s.spawn(move || {
                let mut sum_v = NeumaierSum::new();
                let mut sum_v2 = NeumaierSum::new();
                for idx in lo..hi {
                    let v = base.get(idx);
                    if v > 0.0 {
                        sum_v.add(v);
                        sum_v2.add(v * v);
                    }
                }
                (sum_v, sum_v2)
            }));
        }
        for h in handles {
            partials.push(h.join().expect("L2 reduction thread panicked"));
        }
    });

    let mut total_v = NeumaierSum::new();
    let mut total_v2 = NeumaierSum::new();
    for (sv, sv2) in partials {
        total_v.merge(sv);
        total_v2.merge(sv2);
    }
    (total_v.total(), total_v2.total())
}

/// Compute spatial shell increments `Delta L_r(q)` for `r = 1..=max_r` (Lemma A3 / H014-c input).
pub fn compute_delta_l_series(q: u64, max_r: u32, threads: usize) -> DeltaLOutput {
    let t0 = Instant::now();
    let d_q = ord_mod(2, q);
    let s0: f64 = (0..d_q).map(|j| 2.0_f64.powi(-(j as i32))).sum();
    let c2: f64 = (0..d_q).map(|j| 4.0_f64.powi(-(j as i32))).sum();

    let mut prev_base = BaseMeasure::level_zero();
    let mut prev_l = 1.0_f64;
    let mut max_mass_err = 0.0_f64;
    let mut peak_vec_bytes = prev_base.mem_bytes();
    let mut delta_l_r = Vec::with_capacity(max_r as usize);

    for r in 1..=max_r {
        let curr_base = advance_base_level(q, r, &prev_base, threads);
        let live_bytes = prev_base.mem_bytes() + curr_base.mem_bytes();
        if live_bytes > peak_vec_bytes {
            peak_vec_bytes = live_bytes;
        }
        drop(prev_base);

        let (sum_v, sum_v2) = reduce_l2_sums(&curr_base, threads);
        let mod_f = pow_u64(q, r) as f64;
        let mass_err = (s0 * sum_v - 1.0).abs();
        if mass_err > max_mass_err {
            max_mass_err = mass_err;
        }
        let l_r = mod_f * c2 * sum_v2;
        delta_l_r.push(l_r - prev_l);

        prev_l = l_r;
        prev_base = curr_base;
    }

    DeltaLOutput {
        delta_l_r,
        max_mass_err,
        peak_vec_bytes,
        timing_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}

/// H014-b row (`q in {5, 7}`).
#[derive(Clone, Debug)]
pub struct H014bRow {
    pub r: u32,
    pub supp_size: u64,
    pub mass_err: f64,
    pub l_r: f64,
    pub delta_l_r: f64,
    pub d_kl_q: f64,
    pub delta_d_kl_q: f64,
    pub h_alpha: [f64; 9],
    pub cap_d_alpha: [f64; 9],
    pub diff_d_alpha: [f64; 9],
}

/// H014-b single-`q` output bundle.
#[derive(Clone, Debug)]
pub struct H014bQOutput {
    pub rows: Vec<H014bRow>,
    pub peak_vec_bytes: usize,
}

/// Parallel reduction of support count, mass, Shannon entropy, and all quarter-integer powers
/// `[0.25, 0.5, 0.75, 1.25, 1.5, 1.75, 2.0]` on `curr_base` (zero `exp` calls!).
fn reduce_h014b_sums(base: &BaseMeasure, threads: usize) -> (u64, f64, f64, [f64; 7]) {
    let n = base.len();
    let t_count = threads.clamp(1, 8).min(n.max(1));
    let chunk = n.div_ceil(t_count);

    let mut partials: Vec<(u64, NeumaierSum, NeumaierSum, [NeumaierSum; 7])> =
        Vec::with_capacity(t_count);
    std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(t_count);
        for tid in 0..t_count {
            let lo = tid * chunk;
            let hi = (lo + chunk).min(n);
            if lo >= hi {
                continue;
            }
            handles.push(s.spawn(move || {
                let mut nz = 0u64;
                let mut sum_v = NeumaierSum::new();
                let mut sum_neg_vlnv = NeumaierSum::new();
                let mut a_sums = [NeumaierSum::new(); 7];
                for idx in lo..hi {
                    let v = base.get(idx);
                    if v > 0.0 {
                        nz += 1;
                        let sq = v.sqrt();
                        let qrt = sq.sqrt();
                        let v2 = v * v;

                        sum_v.add(v);
                        sum_neg_vlnv.add(-v * v.ln());

                        // Non-trivial alphas: [0.25, 0.5, 0.75, 1.25, 1.5, 1.75, 2.0]
                        a_sums[0].add(qrt);
                        a_sums[1].add(sq);
                        a_sums[2].add(sq * qrt);
                        a_sums[3].add(v * qrt);
                        a_sums[4].add(v * sq);
                        a_sums[5].add(v * sq * qrt);
                        a_sums[6].add(v2);
                    }
                }
                (nz, sum_v, sum_neg_vlnv, a_sums)
            }));
        }
        for h in handles {
            partials.push(h.join().expect("H014-b reduction thread panicked"));
        }
    });

    let mut total_nz = 0u64;
    let mut total_v = NeumaierSum::new();
    let mut total_ent = NeumaierSum::new();
    let mut total_a = [NeumaierSum::new(); 7];
    for (nz, sv, se, sa) in partials {
        total_nz += nz;
        total_v.merge(sv);
        total_ent.merge(se);
        for k in 0..7 {
            total_a[k].merge(sa[k]);
        }
    }
    let mut a_out = [0.0_f64; 7];
    for k in 0..7 {
        a_out[k] = total_a[k].total();
    }
    (total_nz, total_v.total(), total_ent.total(), a_out)
}

/// Execute Stage H014-b for one odd `q >= 3` (`r = 1..=max_r`).
pub fn run_h014b_for_q(q: u64, max_r: u32, threads: usize) -> H014bQOutput {
    let d_q = ord_mod(2, q);
    let ln_q = (q as f64).ln();
    let ln_2 = std::f64::consts::LN_2;

    let s0: f64 = (0..d_q).map(|j| 2.0_f64.powi(-(j as i32))).sum();
    let s1: f64 = (0..d_q)
        .map(|j| (j as f64) * 2.0_f64.powi(-(j as i32)))
        .sum();
    let mut c_alpha = [0.0_f64; 9];
    for (k, &a) in ALPHA_GRID.iter().enumerate() {
        c_alpha[k] = (0..d_q).map(|j| 2.0_f64.powf(-(j as f64) * a)).sum();
    }

    let mut prev_base = BaseMeasure::level_zero();
    let mut prev_l = 1.0_f64;
    let mut prev_d_kl = 0.0_f64;
    let mut prev_h_alpha = [0.0_f64; 9];
    let mut peak_vec_bytes = prev_base.mem_bytes();
    let mut rows = Vec::with_capacity(max_r as usize);

    for r in 1..=max_r {
        let curr_base = advance_base_level(q, r, &prev_base, threads);
        let live_bytes = prev_base.mem_bytes() + curr_base.mem_bytes();
        if live_bytes > peak_vec_bytes {
            peak_vec_bytes = live_bytes;
        }
        drop(prev_base);

        let (nz_base, sum_v, sum_neg_vlnv, a_sums) = reduce_h014b_sums(&curr_base, threads);
        let mod_f = pow_u64(q, r) as f64;
        let supp_size = d_q * nz_base;
        let mass_err = (s0 * sum_v - 1.0).abs();

        // Map a_sums indices [0..7] -> ALPHA_GRID indices [1, 2, 3, 5, 6, 7, 8]
        let mut h_alpha = [0.0_f64; 9];
        h_alpha[0] = (supp_size as f64).ln() / ln_q;
        h_alpha[4] = (s0 * sum_neg_vlnv + (s1 * ln_2) * sum_v) / ln_q;

        let alpha_map = [
            (1usize, 0usize),
            (2, 1),
            (3, 2),
            (5, 3),
            (6, 4),
            (7, 5),
            (8, 6),
        ];
        for (grid_idx, sum_idx) in alpha_map {
            let a = ALPHA_GRID[grid_idx];
            let s_a = c_alpha[grid_idx] * a_sums[sum_idx];
            h_alpha[grid_idx] = s_a.ln() / ((1.0 - a) * ln_q);
        }

        let mut cap_d_alpha = [0.0_f64; 9];
        let mut diff_d_alpha = [0.0_f64; 9];
        let r_f = r as f64;
        for k in 0..9 {
            cap_d_alpha[k] = h_alpha[k] / r_f;
            diff_d_alpha[k] = h_alpha[k] - prev_h_alpha[k];
        }

        let l_r = mod_f * c_alpha[8] * a_sums[6];
        let delta_l_r = l_r - prev_l;
        let d_kl_q = r_f - h_alpha[4];
        let delta_d_kl_q = d_kl_q - prev_d_kl;

        rows.push(H014bRow {
            r,
            supp_size,
            mass_err,
            l_r,
            delta_l_r,
            d_kl_q,
            delta_d_kl_q,
            h_alpha,
            cap_d_alpha,
            diff_d_alpha,
        });

        prev_l = l_r;
        prev_d_kl = d_kl_q;
        prev_h_alpha = h_alpha;
        prev_base = curr_base;
    }

    H014bQOutput {
        rows,
        peak_vec_bytes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Independent brute-force exact orbit solver on all of `Z/q^r Z` for cross-checking.
    fn brute_force_full_pi(q: u64, r: u32) -> Vec<f64> {
        let mut pi = vec![1.0_f64];
        for lvl in 1..=r {
            let mod_l = pow_u64(q, lvl) as usize;
            let q_u = q as usize;
            let mut b = vec![0.0_f64; mod_l];
            for (y, by) in b.iter_mut().enumerate() {
                let w = (2 * y) % mod_l;
                if w % q_u == 1 {
                    *by = 0.5 * pi[(w - 1) / q_u];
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
                let denom = 1.0 - 0.5_f64.powi(len as i32);
                for i in 0..len {
                    let mut acc = 0.0_f64;
                    let mut pf = 1.0_f64;
                    for j in 0..len {
                        acc += pf * b[orb[(i + j) % len]];
                        pf *= 0.5;
                    }
                    next_pi[orb[i]] = acc / denom;
                }
            }
            pi = next_pi;
        }
        pi
    }

    #[test]
    fn test_spine_matches_brute_force_for_prime_composite_and_multicycle() {
        // Includes q=21 (r=2 has 3 disjoint cycles of length 7 on the base coset!)
        for (q, max_r) in [(3u64, 5u32), (5, 3), (7, 3), (9, 2), (15, 2), (21, 2)] {
            let mut base = BaseMeasure::level_zero();
            for r in 1..=max_r {
                base = advance_base_level(q, r, &base, 4);
                let expanded = expand_full_pi(q, r, &base);
                let oracle = brute_force_full_pi(q, r);
                assert_eq!(expanded.len(), oracle.len());
                let max_err = expanded
                    .iter()
                    .zip(oracle.iter())
                    .map(|(a, b)| (a - b).abs())
                    .fold(0.0_f64, f64::max);
                assert!(
                    max_err < 1e-14,
                    "Mismatch for q={q}, r={r}: max_err={max_err:.3e}"
                );
            }
        }
    }

    #[test]
    fn test_parallel_chunked_single_cycle_matches_sequential_zero_drift() {
        // q=3, r=9 -> n_base = 3^8 = 6561 >= 8 * 256, exercises the parallel single-cycle path!
        let mut seq_base = BaseMeasure::level_zero();
        let mut par_base = BaseMeasure::level_zero();
        for r in 1..=9 {
            seq_base = advance_base_level(3, r, &seq_base, 1);
            par_base = advance_base_level(3, r, &par_base, 8);
        }
        assert_eq!(seq_base.len(), par_base.len());
        let mut max_err = 0.0_f64;
        for i in 0..seq_base.len() {
            max_err = max_err.max((seq_base.get(i) - par_base.get(i)).abs());
        }
        assert!(
            max_err < 1e-15,
            "Parallel vs sequential spine drift at q=3, r=9: {max_err:.3e}"
        );
    }

    #[test]
    fn test_delta_l_series_known_exact_values() {
        let out = compute_delta_l_series(3, 4, 4);
        // Known exact H010 values: Delta L_1 = 2/3, Delta L_2 = 10/21
        assert!((out.delta_l_r[0] - 2.0 / 3.0).abs() < 1e-14);
        assert!((out.delta_l_r[1] - 10.0 / 21.0).abs() < 1e-14);
        assert!(out.max_mass_err < 1e-13);
    }

    #[test]
    fn test_h014b_support_and_renyi_bounds() {
        for (q, max_r) in [(5u64, 4u32), (7u64, 3u32)] {
            let d_q = ord_mod(2, q);
            let log_q_3 = 3.0_f64.ln() / (q as f64).ln();
            let out = run_h014b_for_q(q, max_r, 4);
            for row in &out.rows {
                assert_eq!(row.supp_size, d_q * pow_u64(q, row.r - 1));
                assert!(row.mass_err < 1e-13);
                assert!(row.cap_d_alpha[8] <= log_q_3 + 1e-12);
                if row.r >= 2 {
                    assert!((row.diff_d_alpha[0] - 1.0).abs() < 1e-12);
                }
            }
        }
    }
}
