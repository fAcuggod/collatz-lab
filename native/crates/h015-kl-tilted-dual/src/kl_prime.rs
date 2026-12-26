//! Generalized non-Wieferich prime (`q >= 5, c = +1`) active-coset KL spine solver (`H015-a`).

use std::thread;
use std::time::Instant;

use collatz_core::{mul_mod_u128, pow_mod_u128};

use crate::math::{
    alpha2_q, critical_lambda_q, gamma_crit_q, is_non_wieferich, ord_2_mod, phi_balance, pow_u128,
    rho_crit_q, wieferich_rem, NeumaierSum,
};

pub(crate) const PARALLEL_THRESHOLD: usize = 32_768;

/// Spine-order active-coset structure for `q n + c` at level `k >= 2`.
///
/// Requires non-Wieferich odd prime `q >= 5` (`2^(d_q) != 1 mod q^2`) and `gcd(c_offset, q) = 1`,
/// so multiplication by `2^(d_q)` generates a single transitive spine cycle of length `N = q^(k-1)`
/// on `[q^k] = {m mod q^k : 2m == c (mod q)}` whose fibers over `[q^(k-1)]` sit at stride `q^(k-2)`.
pub struct GeneralQSpineLevel {
    pub q: u64,
    pub c_offset: i64,
    pub k: u32,
    pub d_q: u32,
    pub n: usize,
    pub n_prev: usize,
    /// `b_shift[i] = 0` for dead leaf, or `1..=d_q` for active branch with exponent `alpha_q - sh`.
    pub b_shift: Vec<u8>,
    /// Target index in level `k-1` spine (`0..n_prev`), valid when `b_shift[i] > 0`.
    pub b_tgt: Vec<u32>,
}

impl GeneralQSpineLevel {
    pub fn build(q: u64, c_offset: i64, k: u32) -> Self {
        assert!(
            is_non_wieferich(q),
            "q={q} must be a non-Wieferich odd prime >= 5"
        );
        assert!(k >= 2, "Level k must be >= 2, got {k}");
        assert!(
            c_offset.rem_euclid(q as i64) != 0,
            "c_offset={c_offset} must be coprime to q={q}"
        );

        let d_q = ord_2_mod(q);
        let q_u128 = q as u128;

        let m_mod = pow_u128(q_u128, k);
        let m_prev = pow_u128(q_u128, k - 1);
        let n = usize::try_from(m_prev).expect("q^(k-1) exceeds usize");
        let n_prev = usize::try_from(m_prev / q_u128).expect("q^(k-2) exceeds usize");

        let inv2_q = q.div_ceil(2) as i64;
        let m0 = (c_offset * inv2_q).rem_euclid(q as i64) as u128;

        // Map active residue `r mod q` -> even steps `s_even in 0..d_q` with `r * 2^s == m0 (mod q)`.
        let mut steps_to_m0 = vec![None; q as usize];
        let mut cur_r = m0;
        for s in 0..d_q {
            steps_to_m0[cur_r as usize] = Some(s);
            cur_r = (cur_r * (inv2_q as u128)) % q_u128;
        }

        // Level k-1 spine map: residue index `(m_prev_val - m0) / q` -> spine position `s`.
        let step_mul_prev = pow_mod_u128(2, d_q as u64, m_prev);
        let mut pos_prev = vec![0u32; n_prev];
        let mut cur_prev = m0 % m_prev;
        for s in 0..n_prev {
            debug_assert_eq!(cur_prev % q_u128, m0);
            pos_prev[((cur_prev - m0) / q_u128) as usize] = s as u32;
            cur_prev = mul_mod_u128(cur_prev, step_mul_prev, m_prev);
        }
        assert_eq!(cur_prev, m0 % m_prev, "Level k-1 spine did not close");

        // Precompute `2^s_even mod m_prev` for `s_even in 0..d_q`.
        let pow2_prev: Vec<u128> = (0..d_q)
            .map(|s| pow_mod_u128(2, s as u64, m_prev))
            .collect();

        // Walk level k spine and populate `b_shift`, `b_tgt`.
        let step_mul = pow_mod_u128(2, d_q as u64, m_mod);
        let mut b_shift = vec![0u8; n];
        let mut b_tgt = vec![0u32; n];
        let mut cur = m0;
        let c_i128 = c_offset as i128;
        let q_i128 = q as i128;
        let m_prev_i128 = m_prev as i128;

        for i in 0..n {
            debug_assert_eq!(cur % q_u128, m0);
            let num = 2 * (cur as i128) - c_i128;
            debug_assert_eq!(num.rem_euclid(q_i128), 0);
            let r_raw = (num.div_euclid(q_i128)).rem_euclid(m_prev_i128) as u128;
            let r_mod_q = (r_raw % q_u128) as usize;
            if let Some(s_even) = steps_to_m0[r_mod_q] {
                let r_active = mul_mod_u128(r_raw, pow2_prev[s_even as usize], m_prev);
                debug_assert_eq!(r_active % q_u128, m0);
                b_shift[i] = (1 + s_even) as u8;
                b_tgt[i] = pos_prev[((r_active - m0) / q_u128) as usize];
            }
            cur = mul_mod_u128(cur, step_mul, m_mod);
        }
        assert_eq!(cur, m0, "Level k={k} spine for q={q} did not close");

        Self {
            q,
            c_offset,
            k,
            d_q,
            n,
            n_prev,
            b_shift,
            b_tgt,
        }
    }

    /// Heap allocation of `b_shift` + `b_tgt` in bytes.
    pub fn mem_bytes(&self) -> usize {
        self.b_shift.len() * std::mem::size_of::<u8>()
            + self.b_tgt.len() * std::mem::size_of::<u32>()
    }
}

/// Compute `cbar[s] = min_{j=0..q-1} c[s + j * n_prev]` in spine order.
fn compute_cbar_gen(c: &[f64], cbar: &mut [f64], q: usize, n_prev: usize, threads: usize) {
    if threads <= 1 || n_prev * q < PARALLEL_THRESHOLD {
        for s in 0..n_prev {
            let mut mn = c[s];
            for j in 1..q {
                mn = mn.min(c[s + j * n_prev]);
            }
            cbar[s] = mn;
        }
        return;
    }
    let chunk_len = n_prev.div_ceil(threads);
    thread::scope(|scope| {
        for (idx, cbar_chunk) in cbar.chunks_mut(chunk_len).enumerate() {
            let start = idx * chunk_len;
            scope.spawn(move || {
                for (off, slot) in cbar_chunk.iter_mut().enumerate() {
                    let s = start + off;
                    let mut mn = c[s];
                    for j in 1..q {
                        mn = mn.min(c[s + j * n_prev]);
                    }
                    *slot = mn;
                }
            });
        }
    });
}

/// Compute linearized fiber average `vbar[s] = (1/q) * sum_{j=0..q-1} v[s + j * n_prev]`.
pub(crate) fn compute_fiber_avg_gen(
    v: &[f64],
    vbar: &mut [f64],
    q: usize,
    n_prev: usize,
    threads: usize,
) {
    let inv_q = 1.0 / (q as f64);
    if threads <= 1 || n_prev * q < PARALLEL_THRESHOLD {
        for s in 0..n_prev {
            let mut sum = 0.0_f64;
            for j in 0..q {
                sum += v[s + j * n_prev];
            }
            vbar[s] = sum * inv_q;
        }
        return;
    }
    let chunk_len = n_prev.div_ceil(threads);
    thread::scope(|scope| {
        for (idx, vbar_chunk) in vbar.chunks_mut(chunk_len).enumerate() {
            let start = idx * chunk_len;
            scope.spawn(move || {
                for (off, slot) in vbar_chunk.iter_mut().enumerate() {
                    let s = start + off;
                    let mut sum = 0.0_f64;
                    for j in 0..q {
                        sum += v[s + j * n_prev];
                    }
                    *slot = sum * inv_q;
                }
            });
        }
    });
}

/// One spine-folded operator application `y = G_{q, k, lam}(c)`, returning `(rmin, rmax, min_y)`.
#[allow(clippy::too_many_arguments)]
fn apply_general_q_operator(
    level: &GeneralQSpineLevel,
    c: &[f64],
    cbar: &[f64],
    y: &mut [f64],
    lmd: f64,
    weights: &[f64],
    threads: usize,
) -> (f64, f64, f64) {
    apply_general_q_operator_impl(level, c, cbar, y, lmd, weights, threads, PARALLEL_THRESHOLD)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn apply_general_q_operator_impl(
    level: &GeneralQSpineLevel,
    c: &[f64],
    cbar: &[f64],
    y: &mut [f64],
    lmd: f64,
    weights: &[f64],
    threads: usize,
    parallel_threshold: usize,
) -> (f64, f64, f64) {
    let n = level.n;
    let b_shift = &level.b_shift;
    let b_tgt = &level.b_tgt;
    let neg_ln_lmd = -lmd.ln();

    // Small N or slow cycle decay: exact 2-pass closed-form cyclic solve.
    if n < 512 || (n as f64) * neg_ln_lmd < 120.0 {
        let mut acc = 0.0_f64;
        for i in (0..n).rev() {
            let sh = b_shift[i] as usize;
            let fv = if sh > 0 {
                weights[sh] * cbar[b_tgt[i] as usize]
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
            let sh = b_shift[i] as usize;
            let fv = if sh > 0 {
                weights[sh] * cbar[b_tgt[i] as usize]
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

    // Lookahead window W so lmd^W < e^{-120} ~ 7.7e-53 (0-ULP parity across thread counts).
    let w_steps = (120.0_f64 / neg_ln_lmd).ceil().max(64.0) as usize;
    let w_steps = w_steps.min(n);

    let seed_at = |start: usize| -> f64 {
        let mut acc = 0.0_f64;
        let start_mod = start % n;
        if start_mod + w_steps <= n {
            for i in (start_mod..start_mod + w_steps).rev() {
                let sh = b_shift[i] as usize;
                let fv = if sh > 0 {
                    weights[sh] * cbar[b_tgt[i] as usize]
                } else {
                    0.0
                };
                acc = fv + lmd * acc;
            }
        } else {
            for off in (0..w_steps).rev() {
                let i = (start_mod + off) % n;
                let sh = b_shift[i] as usize;
                let fv = if sh > 0 {
                    weights[sh] * cbar[b_tgt[i] as usize]
                } else {
                    0.0
                };
                acc = fv + lmd * acc;
            }
        }
        acc
    };

    if threads <= 1 || n < parallel_threshold {
        let mut acc = seed_at(0);
        let mut rmin = f64::INFINITY;
        let mut rmax = 0.0_f64;
        let mut min_y = f64::INFINITY;
        for i in (0..n).rev() {
            let sh = b_shift[i] as usize;
            let fv = if sh > 0 {
                weights[sh] * cbar[b_tgt[i] as usize]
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

    let t_count = threads.clamp(1, 8);
    let chunk_len = n.div_ceil(t_count);
    let mut partials = [(f64::INFINITY, 0.0_f64, f64::INFINITY); 8];
    let mut n_chunks = 0usize;

    thread::scope(|scope| {
        let mut handles = Vec::with_capacity(t_count);
        for (chunk_idx, y_chunk) in y.chunks_mut(chunk_len).enumerate() {
            let start = chunk_idx * chunk_len;
            let len = y_chunk.len();
            let end = start + len;
            let c_chunk = &c[start..end];
            let sh_chunk = &b_shift[start..end];
            let tgt_chunk = &b_tgt[start..end];
            let seed = seed_at(end);
            handles.push(scope.spawn(move || {
                let mut acc = seed;
                let mut rmin = f64::INFINITY;
                let mut rmax = 0.0_f64;
                let mut min_y = f64::INFINITY;
                for local_i in (0..len).rev() {
                    let sh = sh_chunk[local_i] as usize;
                    let fv = if sh > 0 {
                        weights[sh] * cbar[tgt_chunk[local_i] as usize]
                    } else {
                        0.0
                    };
                    acc = fv + lmd * acc;
                    y_chunk[local_i] = acc;
                    let r = acc / c_chunk[local_i];
                    rmin = rmin.min(r);
                    rmax = rmax.max(r);
                    min_y = min_y.min(acc);
                }
                (rmin, rmax, min_y)
            }));
        }
        n_chunks = handles.len();
        for (idx, h) in handles.into_iter().enumerate() {
            partials[idx] = h.join().expect("KL worker thread panicked");
        }
    });

    let mut rmin = f64::INFINITY;
    let mut rmax = 0.0_f64;
    let mut min_y = f64::INFINITY;
    for &(lo, hi, mn) in partials.iter().take(n_chunks) {
        rmin = rmin.min(lo);
        rmax = rmax.max(hi);
        min_y = min_y.min(mn);
    }
    (rmin, rmax, min_y)
}

fn normalize_from_y(c: &mut [f64], y: &[f64], min_y: f64, threads: usize) {
    let n = c.len();
    if threads <= 1 || n < PARALLEL_THRESHOLD {
        for i in 0..n {
            c[i] = y[i] / min_y;
        }
        return;
    }
    let chunk_len = n.div_ceil(threads);
    thread::scope(|scope| {
        for (idx, c_chunk) in c.chunks_mut(chunk_len).enumerate() {
            let start = idx * chunk_len;
            let y_chunk = &y[start..start + c_chunk.len()];
            scope.spawn(move || {
                for j in 0..c_chunk.len() {
                    c_chunk[j] = y_chunk[j] / min_y;
                }
            });
        }
    });
}

#[allow(clippy::too_many_arguments)]
fn spectral_radius_gen(
    level: &GeneralQSpineLevel,
    lam: f64,
    c: &mut [f64],
    cbar: &mut [f64],
    y: &mut [f64],
    max_it: usize,
    stop_gap: f64,
    early_bisect_exit: bool,
    threads: usize,
) -> (f64, f64) {
    let alpha_q = (level.q as f64).log2();
    let d_q = level.d_q as usize;
    let lmd = lam.powf(-(level.d_q as f64));
    let mut weights = vec![0.0_f64; d_q + 1];
    for (s, w) in weights.iter_mut().enumerate().skip(1) {
        *w = lam.powf(alpha_q - (s as f64));
    }

    let mut rmin = 0.0;
    let mut rmax = 0.0;
    let cw_margin = 1e-13;
    let q = level.q as usize;

    for _ in 0..max_it {
        compute_cbar_gen(c, cbar, q, level.n_prev, threads);
        let (lo, hi, min_y) = apply_general_q_operator(level, c, cbar, y, lmd, &weights, threads);
        rmin = lo;
        rmax = hi;
        normalize_from_y(c, y, min_y, threads);
        if rmax - rmin <= stop_gap {
            break;
        }
        if early_bisect_exit && (rmin >= 1.0 + cw_margin || rmax <= 1.0 - cw_margin) {
            break;
        }
    }
    (rmin, rmax)
}

/// Per-level record for `H015-a` generalized non-Wieferich prime KL hierarchy (`c = +1`).
#[derive(Clone, Debug)]
pub struct KlPrimeRow {
    pub k: u32,
    pub n_states: usize,
    pub lambda_k: f64,
    pub gamma_k: f64,
    pub gap_gamma: f64,
    pub delta_gamma: Option<f64>,
    pub step_ratio: Option<f64>,
    pub one_minus_phi: f64,
    pub c_max: f64,
    pub t5b_err: f64,
    pub eig_gap: f64,
    pub wall_ms: f64,
}

/// Complete `H015-a` family summary for a single non-Wieferich prime `q >= 5` (`c = +1`).
#[derive(Clone, Debug)]
pub struct KlPrimeFamily {
    pub q: u64,
    pub d_q: u32,
    pub c_offset: i64,
    pub wieferich_rem: u128,
    pub gamma_crit: f64,
    pub lambda_crit: f64,
    pub rho_crit: f64,
    pub alpha2_crit: f64,
    pub rows: Vec<KlPrimeRow>,
    pub peak_vec_bytes: usize,
}

/// Solve generalized non-Wieferich prime (`q >= 5, c = +1`) KL hierarchy for `k = 2..=k_max`.
pub fn run_kl_prime_family(q: u64, k_max: u32, threads: usize) -> KlPrimeFamily {
    assert!(
        is_non_wieferich(q),
        "q={q} must be a non-Wieferich odd prime >= 5"
    );
    assert!(k_max >= 2, "k_max must be >= 2, got {k_max}");

    let threads = threads.clamp(1, 8);
    let q_f = q as f64;
    let d_q = ord_2_mod(q);
    let w_rem = wieferich_rem(q);
    let lambda_crit = critical_lambda_q(q_f);
    let gamma_crit = gamma_crit_q(q_f);
    let rho_crit = rho_crit_q(q_f);
    let alpha2_crit = alpha2_q(q_f, rho_crit);

    let base_lo = 1.0 + 1e-6;
    let q_usize = q as usize;
    let c_offset = 1i64;

    let mut rows = Vec::with_capacity((k_max - 1) as usize);
    let mut prev_c: Option<Vec<f64>> = None;
    let mut prev_lam: Option<f64> = None;
    let mut prev_delta_lam: Option<f64> = None;
    let mut prev_gamma: Option<f64> = None;
    let mut prev_delta_gamma: Option<f64> = None;
    let mut peak_vec_bytes = 0usize;

    for k in 2..=k_max {
        let t0 = Instant::now();
        let level = GeneralQSpineLevel::build(q, c_offset, k);
        let n = level.n;
        let n_prev = level.n_prev;

        let mut c = vec![1.0_f64; n];
        if let Some(pc) = prev_c.as_deref() {
            assert_eq!(pc.len(), n_prev);
            for j in 0..q_usize {
                c[j * n_prev..(j + 1) * n_prev].copy_from_slice(pc);
            }
        }
        let mut cbar = vec![0.0_f64; n_prev];
        let mut y = vec![0.0_f64; n];

        let live_bytes = level.mem_bytes()
            + (c.len() + cbar.len() + y.len() + prev_c.as_ref().map_or(0, Vec::len))
                * std::mem::size_of::<f64>();
        if live_bytes > peak_vec_bytes {
            peak_vec_bytes = live_bytes;
        }
        drop(prev_c);

        let mut lo = match prev_lam {
            Some(pl) => (pl - 1e-5).max(base_lo),
            None => base_lo,
        };
        let mut hi = match (prev_lam, prev_delta_lam) {
            (Some(pl), Some(pd)) => (pl + 2.5 * pd.max(0.01)).min(lambda_crit),
            _ => lambda_crit,
        };

        if lo > base_lo {
            let (rmin, rmax) = spectral_radius_gen(
                &level, lo, &mut c, &mut cbar, &mut y, 400, 1e-12, true, threads,
            );
            if 0.5 * (rmin + rmax) < 1.0 {
                lo = base_lo;
            }
        }
        if hi < lambda_crit {
            let (rmin, rmax) = spectral_radius_gen(
                &level, hi, &mut c, &mut cbar, &mut y, 400, 1e-12, true, threads,
            );
            if 0.5 * (rmin + rmax) >= 1.0 {
                lo = hi;
                hi = lambda_crit;
            }
        }

        let bisect_tol = 1e-14;
        let polish_tol = 1e-13;
        for _ in 0..64 {
            let mid = 0.5 * (lo + hi);
            let tight = hi - lo < 1e-10;
            let max_it = if tight { 1200 } else { 400 };
            let stop_gap = if tight { polish_tol } else { 1e-12 };
            let (rmin, rmax) = spectral_radius_gen(
                &level, mid, &mut c, &mut cbar, &mut y, max_it, stop_gap, true, threads,
            );
            if 0.5 * (rmin + rmax) >= 1.0 {
                lo = mid;
            } else {
                hi = mid;
            }
            if hi - lo <= bisect_tol {
                break;
            }
        }

        let lambda_k = 0.5 * (lo + hi);
        let (rmin, rmax) = spectral_radius_gen(
            &level, lambda_k, &mut c, &mut cbar, &mut y, 2500, polish_tol, false, threads,
        );
        let eig_gap = (rmax - rmin).abs();

        let mut c_max = f64::NEG_INFINITY;
        let mut sum_c = NeumaierSum::new();
        for &v in &c {
            sum_c.add(v);
            if v > c_max {
                c_max = v;
            }
        }
        let mut sum_osc = NeumaierSum::new();
        for s in 0..n_prev {
            let mut fsum = 0.0_f64;
            let mut fmin = f64::INFINITY;
            for j in 0..q_usize {
                let v = c[s + j * n_prev];
                fsum += v;
                fmin = fmin.min(v);
            }
            sum_osc.add(fsum / q_f - fmin);
        }
        let osc_lhs = sum_osc.total() / (sum_c.total() / q_f);
        let one_minus_phi = 1.0 - phi_balance(q_f, lambda_k);
        let t5b_err = (osc_lhs - one_minus_phi).abs();

        let gamma_k = lambda_k.log2();
        let gap_gamma = gamma_crit - gamma_k;
        let delta_gamma = prev_gamma.map(|pg| gamma_k - pg);
        let step_ratio = match (delta_gamma, prev_delta_gamma) {
            (Some(dg), Some(pdg)) if pdg != 0.0 => Some(dg / pdg),
            _ => None,
        };
        let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

        rows.push(KlPrimeRow {
            k,
            n_states: n,
            lambda_k,
            gamma_k,
            gap_gamma,
            delta_gamma,
            step_ratio,
            one_minus_phi,
            c_max,
            t5b_err,
            eig_gap,
            wall_ms,
        });

        prev_delta_lam = prev_lam.map(|pl| (lambda_k - pl).abs());
        prev_lam = Some(lambda_k);
        prev_delta_gamma = delta_gamma;
        prev_gamma = Some(gamma_k);
        prev_c = Some(c);
    }

    KlPrimeFamily {
        q,
        d_q,
        c_offset,
        wieferich_rem: w_rem,
        gamma_crit,
        lambda_crit,
        rho_crit,
        alpha2_crit,
        rows,
        peak_vec_bytes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_t5b_residual_and_monotonic_ceiling_all_primes() {
        for (q, k_max) in [(5u64, 5u32), (7, 4), (11, 3), (13, 3)] {
            let fam = run_kl_prime_family(q, k_max, 2);
            let mut prev_lam = 1.0_f64;
            for row in &fam.rows {
                assert!(
                    row.lambda_k > prev_lam,
                    "Expected strict monotonicity at q={q}, k={}: {} <= {prev_lam}",
                    row.k,
                    row.lambda_k
                );
                assert!(
                    row.lambda_k < fam.lambda_crit,
                    "Expected lambda_k < lambda_crit at q={q}, k={}",
                    row.k
                );
                assert!(
                    row.t5b_err < 1e-13,
                    "Expected T5b err < 1e-13 at q={q}, k={}, got {:.3e}",
                    row.k,
                    row.t5b_err
                );
                assert!(
                    row.eig_gap < 1e-12,
                    "Expected eig_gap < 1e-12 at q={q}, k={}, got {:.3e}",
                    row.k,
                    row.eig_gap
                );
                prev_lam = row.lambda_k;
            }
        }
    }

    #[test]
    fn test_kl_operator_single_vs_4_thread_bit_parity() {
        for (q, k) in [(5u64, 5u32), (7, 4), (11, 4)] {
            let level = GeneralQSpineLevel::build(q, 1, k);
            let lam = critical_lambda_q(q as f64) * 0.99;
            let alpha_q = (q as f64).log2();
            let d_q = level.d_q as usize;
            let lmd = lam.powf(-(level.d_q as f64));
            let mut weights = vec![0.0_f64; d_q + 1];
            for (s, w) in weights.iter_mut().enumerate().skip(1) {
                *w = lam.powf(alpha_q - (s as f64));
            }
            let c: Vec<f64> = (0..level.n)
                .map(|i| 1.0 + 0.37 * ((i % 19) as f64) / 19.0)
                .collect();
            let mut cbar = vec![0.0_f64; level.n_prev];
            compute_cbar_gen(&c, &mut cbar, q as usize, level.n_prev, 1);

            let mut y_seq = vec![0.0_f64; level.n];
            let mut y_par = vec![0.0_f64; level.n];
            let r_seq =
                apply_general_q_operator_impl(&level, &c, &cbar, &mut y_seq, lmd, &weights, 1, 64);
            let r_par =
                apply_general_q_operator_impl(&level, &c, &cbar, &mut y_par, lmd, &weights, 4, 64);

            assert_eq!(
                r_seq.0.to_bits(),
                r_par.0.to_bits(),
                "rmin parity q={q} k={k}"
            );
            assert_eq!(
                r_seq.1.to_bits(),
                r_par.1.to_bits(),
                "rmax parity q={q} k={k}"
            );
            assert_eq!(
                r_seq.2.to_bits(),
                r_par.2.to_bits(),
                "min_y parity q={q} k={k}"
            );
            for i in 0..level.n {
                assert_eq!(
                    y_seq[i].to_bits(),
                    y_par[i].to_bits(),
                    "y[{i}] bit mismatch q={q} k={k}: seq={} par={}",
                    y_seq[i],
                    y_par[i]
                );
            }
        }
    }
}
