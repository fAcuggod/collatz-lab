//! `H016-b`: Exact tilted Fourier shell engine on `Z/q^r Z` and 2-step Fermat-quotient
//! orthogonality decomposition with corrected resonance congruence
//! `-2 * w_k + 2^{-n_1} - 2^{-n_2} == 0 (mod q)` (retaining the `2^{-k}` twist for `r >= 4`).

use std::f64::consts::TAU;
use std::ops::{Add, Mul, Sub};
use std::time::Instant;

use collatz_core::{mul_mod_u128, pow_mod_u128};

use crate::atom_floors::{advance_tilted_base_level, expand_full_tilted_pi, BaseMeasure};
use crate::math::{
    alpha2_q, critical_lambda_q, gamma_crit_q, inv_pow2_mod_odd, is_non_wieferich, ord_2_mod,
    pow_u64, rho_crit_q, tri1_bound, two_step_b2_and_xmax, w_dq_mod_q, wieferich_rem,
};

/// Minimal zero-dependency complex number in IEEE-754 `f64`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Complex {
    pub re: f64,
    pub im: f64,
}

impl Complex {
    #[inline]
    pub const fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    #[inline]
    pub const fn zero() -> Self {
        Self { re: 0.0, im: 0.0 }
    }

    #[inline]
    pub fn from_polar(angle: f64) -> Self {
        let (im, re) = angle.sin_cos();
        Self { re, im }
    }

    #[inline]
    pub fn scale(self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }

    #[inline]
    pub fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    #[inline]
    pub fn norm_sqr(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    #[inline]
    pub fn norm(self) -> f64 {
        self.re.hypot(self.im)
    }
}

impl Add for Complex {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self {
            re: self.re + rhs.re,
            im: self.im + rhs.im,
        }
    }
}

impl Sub for Complex {
    type Output = Self;

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self {
            re: self.re - rhs.re,
            im: self.im - rhs.im,
        }
    }
}

impl Mul for Complex {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Self {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }
}

/// Precompute table `e_mod[u] = exp(+2*pi*i * u / modulus)` for `0 <= u < modulus`.
fn exp_table(modulus: usize) -> Vec<Complex> {
    let inv_n = TAU / (modulus as f64);
    (0..modulus)
        .map(|u| Complex::from_polar((u as f64) * inv_n))
        .collect()
}

/// Exact radix-`q` Cooley-Tukey DFT: `phi[a] = sum_{y=0}^{N-1} input[y] * exp(+2*pi*i*a*y / N)`
/// for `N = q^r`.
fn dft_radix_q_complex(input: &[Complex], q: usize) -> Vec<Complex> {
    let n = input.len();
    if n == 1 {
        return vec![input[0]];
    }
    debug_assert_eq!(n % q, 0);
    let m = n / q;
    let mut sub: Vec<Vec<Complex>> = Vec::with_capacity(q);
    for j in 0..q {
        let mut slice = Vec::with_capacity(m);
        for t in 0..m {
            slice.push(input[j + q * t]);
        }
        sub.push(dft_radix_q_complex(&slice, q));
    }

    let twiddles = exp_table(n);
    let mut out = vec![Complex::zero(); n];
    for k in 0..m {
        for r_idx in 0..q {
            let a = k + r_idx * m;
            let mut acc = Complex::zero();
            for (j, sub_j) in sub.iter().enumerate() {
                acc = acc.add(sub_j[k].mul(twiddles[(a * j) % n]));
            }
            out[a] = acc;
        }
    }
    out
}

/// Exact radix-`q` DFT of a real probability vector `pi` of length `q^r`.
pub fn dft_radix_q(pi: &[f64], q: usize) -> Vec<Complex> {
    let input: Vec<Complex> = pi.iter().map(|&v| Complex::new(v, 0.0)).collect();
    dft_radix_q_complex(&input, q)
}

/// Output of the exact 2-step Fermat-quotient decomposition for a single shift `k = m * d_q`.
#[derive(Clone, Debug)]
pub struct TwoStepDecomposition {
    pub two_step_sum: Complex,
    pub diag_leakage_err: f64,
    pub abs_pair_sum: f64,
    pub cs_2step_bound: f64,
    pub abs_t_term_sum: f64,
    pub surviving_pair_count: usize,
    pub total_pair_count: usize,
}

/// Compute the exact 2-step Fermat-quotient decomposition of `shellIP(q, r, k)` over `S_{r-2}`
/// for `r >= 3` and `d_q | k` (`k = m * d_q`), using exact periodic folding over
/// `0 <= n1, n2 < L = ord_{q^{r-1}}(2)` and factoring `A_i(t), B_j(t)` per resonant class `(i, j)`
/// in `0..d_q x 0..d_q` (`-2 * w_k + 2^{-i} - 2^{-j} == 0 mod q`), retaining `2^{-k}` for `r >= 4`.
#[allow(clippy::too_many_arguments)]
pub fn compute_two_step_decomposition(
    q: u64,
    r: u32,
    k: u32,
    rho: f64,
    phi_r2: &[Complex],
    delta_l_r2: f64,
    retain_inv2k_twist: bool,
) -> TwoStepDecomposition {
    assert!(r >= 3, "2-step decomposition requires r >= 3, got {r}");
    let d_q = ord_2_mod(q) as usize;
    assert_eq!(
        (k as usize) % d_q,
        0,
        "k={k} must be a multiple of d_q={d_q}"
    );

    let q_u = q as usize;
    let q128 = q as u128;
    let mod_r = pow_u64(q, r);
    let mod_r1 = pow_u64(q, r - 1);
    let mod_r2 = pow_u64(q, r - 2);
    let mod_r1_u = mod_r1 as usize;
    let mod_r2_u = mod_r2 as usize;

    let l_period = ord_2_mod(mod_r1) as usize;
    let inv2_r1 = inv_pow2_mod_odd(1, mod_r1 as u128) as u64;
    let inv2k_r1 = inv_pow2_mod_odd(k as u64, mod_r1 as u128) as u64;

    // Exact w_k mod q^{r-1} = ((2^k mod q^r - 1) / q) % q^{r-1} with zero u128 overflow.
    let pow2k_mod_r = pow_mod_u128(2, k as u64, mod_r as u128);
    debug_assert!(pow2k_mod_r >= 1 && (pow2k_mod_r - 1).is_multiple_of(q128));
    let wk_r1 = (((pow2k_mod_r - 1) / q128) % (mod_r1 as u128)) as u64;

    // Leading phase term: (-inv2^k * w_k) mod q^{r-1}.
    let prod = mul_mod_u128(inv2k_r1 as u128, wk_r1 as u128, mod_r1 as u128) as u64;
    let term1 = if prod == 0 { 0 } else { mod_r1 - prod };

    let e_r1 = exp_table(mod_r1_u);
    let s_r2: Vec<usize> = (0..mod_r2_u).filter(|&t| t % q_u != 0).collect();
    let s_r2_len = s_r2.len();

    // Precompute inv2^{n+1} mod q^{r-1} for n in 0..L.
    let mut inv2_pows_r1 = Vec::with_capacity(l_period);
    let mut cur_p = inv2_r1;
    for _ in 0..l_period {
        inv2_pows_r1.push(cur_p);
        cur_p = mul_mod_u128(cur_p as u128, inv2_r1 as u128, mod_r1 as u128) as u64;
    }

    // Diagonal top-digit vanishing verification: max_{0 <= n < L} |sum_{j=0}^{q-1} e_{r-1}(C_rem(k,n,n) * j * q^{r-2})|.
    let mut diag_leakage_err = 0.0_f64;
    for &p_n in &inv2_pows_r1 {
        let a1 = mul_mod_u128(inv2k_r1 as u128, p_n as u128, mod_r1 as u128) as u64;
        let c_diag = (term1 + a1 + mod_r1 - p_n) % mod_r1;
        let mut top_sum = Complex::zero();
        for j_top in 0..q_u {
            let arg = ((c_diag as usize) * j_top * mod_r2_u) % mod_r1_u;
            top_sum = top_sum.add(e_r1[arg]);
        }
        diag_leakage_err = diag_leakage_err.max(top_sum.norm());
    }

    // Factored sums A_i(t) and B_j(t) over n in 0..L partitioned by i = n % d_q.
    let qb = 1.0 - rho;
    let mut a_cls = vec![vec![Complex::zero(); s_r2_len]; d_q];
    let mut b_cls = vec![vec![Complex::zero(); s_r2_len]; d_q];
    let mut w_n = 1.0_f64;
    for (n, &p2_r1) in inv2_pows_r1.iter().enumerate() {
        if w_n == 0.0 {
            break;
        }
        let cls = n % d_q;
        let p1_r1 = mul_mod_u128(inv2k_r1 as u128, p2_r1 as u128, mod_r1 as u128) as u64;
        let p1_r2 = if retain_inv2k_twist {
            (p1_r1 % mod_r2) as usize
        } else {
            (p2_r1 % mod_r2) as usize
        };
        let p2_r2 = (p2_r1 % mod_r2) as usize;
        let p1_r1_u = p1_r1 as usize;
        let p2_r1_u = p2_r1 as usize;
        let a_row = &mut a_cls[cls];
        let b_row = &mut b_cls[cls];
        for (idx, &t) in s_r2.iter().enumerate() {
            let ta = e_r1[(p1_r1_u * t) % mod_r1_u]
                .mul(phi_r2[(p1_r2 * t) % mod_r2_u])
                .scale(w_n);
            let tb = e_r1[(p2_r1_u * t) % mod_r1_u]
                .mul(phi_r2[(p2_r2 * t) % mod_r2_u])
                .scale(w_n);
            a_row[idx] = a_row[idx].add(ta);
            b_row[idx] = b_row[idx].add(tb);
        }
        w_n *= qb;
    }

    // Resonance filter mod q: (-2 * w_k + 2^{-i} - 2^{-j}) == 0 (mod q).
    let w_k_mod_q = wk_r1 % q;
    let two_wk = (2 * w_k_mod_q) % q;
    let inv2_q = q.div_ceil(2);
    let mut inv2_q_pows = Vec::with_capacity(d_q);
    let mut cur_q = 1u64;
    for _ in 0..d_q {
        inv2_q_pows.push(cur_q);
        cur_q = (cur_q * inv2_q) % q;
    }

    let one_minus_qb_l = -((l_period as f64) * (-rho).ln_1p()).exp_m1();
    let pref = ((q as f64) * (q as f64) * rho * rho) / (one_minus_qb_l * one_minus_qb_l);

    let mut phase_t = Vec::with_capacity(s_r2_len);
    for &t in &s_r2 {
        phase_t.push(e_r1[((term1 as usize) * t) % mod_r1_u]);
    }

    let mut two_step_sum = Complex::zero();
    let mut abs_pair_sum = 0.0_f64;
    let mut abs_t_term_sum = 0.0_f64;
    let mut s_res_weight = 0.0_f64;
    let mut surviving_pair_count = 0usize;

    for i in 0..d_q {
        let lhs_i = inv2_q_pows[i];
        let qb_i = qb.powi(i as i32);
        for j in 0..d_q {
            let rem = (lhs_i + 2 * q - two_wk - inv2_q_pows[j]) % q;
            if rem != 0 {
                continue;
            }
            surviving_pair_count += 1;
            s_res_weight += qb_i * qb.powi(j as i32);

            let a_row = &a_cls[i];
            let b_row = &b_cls[j];
            let mut ct = Complex::zero();
            let mut t_abs = 0.0_f64;
            for idx in 0..s_r2_len {
                let prod_ab = a_row[idx].mul(b_row[idx].conj());
                let term = phase_t[idx].mul(prod_ab);
                ct = ct.add(term);
                t_abs += prod_ab.norm();
            }
            ct = ct.scale(pref);
            two_step_sum = two_step_sum.add(ct);
            abs_pair_sum += ct.norm();
            abs_t_term_sum += pref * t_abs;
        }
    }

    let one_minus_qb_d = -((d_q as f64) * (-rho).ln_1p()).exp_m1();
    let cs_2step_bound = ((q as f64) * (q as f64) * rho * rho / (one_minus_qb_d * one_minus_qb_d))
        * s_res_weight
        * delta_l_r2;

    TwoStepDecomposition {
        two_step_sum,
        diag_leakage_err,
        abs_pair_sum,
        cs_2step_bound,
        abs_t_term_sum,
        surviving_pair_count,
        total_pair_count: d_q * d_q,
    }
}

/// Per-level record for `H016-b` exact tilted Fourier shell & 2-step decomposition (`r >= 3`).
#[derive(Clone, Debug)]
pub struct TwoStepShellRow {
    pub r: u32,
    pub mod_r: u64,
    pub l_period: u32,
    pub delta_l_r: f64,
    pub delta_l_prev: f64,
    pub delta_l_prev2: f64,
    pub delta_l_ratio: f64,
    pub fe_max_err: f64,
    pub parseval_err: f64,
    pub exact_ip_dq_re: f64,
    pub exact_ip_dq_im: f64,
    pub exact_ip_2dq_re: f64,
    pub exact_ip_2dq_im: f64,
    pub two_step_identity_err: f64,
    pub two_step_2dq_err: f64,
    pub diag_leakage_err: f64,
    pub diag_leakage_2dq_err: f64,
    pub abs_pair_sum: f64,
    pub eta_sign: f64,
    pub cs_2step_bound: f64,
    pub eta_vs_cs: f64,
    pub abs_t_term_sum: f64,
    pub surviving_pair_count: usize,
    pub surviving_pair_count_2dq: usize,
    pub total_pair_count: usize,
    pub wall_ms: f64,
}

/// Complete `H016-b` output for a single non-Wieferich prime `q` at `rho = rho_crit(q)`.
#[derive(Clone, Debug)]
pub struct TwoStepShellFamily {
    pub q: u64,
    pub d_q: u32,
    pub wieferich_rem: u128,
    pub w_dq_mod_q: u64,
    pub lambda_crit: f64,
    pub gamma_crit: f64,
    pub rho_crit: f64,
    pub alpha2_crit: f64,
    pub tri1_bound: f64,
    pub b2_bound: f64,
    pub xmax_2step: f64,
    pub rows: Vec<TwoStepShellRow>,
}

/// Run the exact `H016-b` tilted Fourier shell & 2-step Fermat-quotient decomposition
/// for non-Wieferich prime `q` across `r = 3..=r_max` at `rho = rho_crit(q)`.
pub fn run_two_step_shells_for_q(q: u64, r_max: u32, threads: usize) -> TwoStepShellFamily {
    assert!(
        is_non_wieferich(q),
        "q={q} must be a non-Wieferich odd prime >= 5"
    );
    assert!(r_max >= 3, "H016-b requires r_max >= 3, got {r_max}");

    let q_f = q as f64;
    let q_u = q as usize;
    let d_q = ord_2_mod(q);
    let w_rem = wieferich_rem(q);
    let w_dq = w_dq_mod_q(q);
    let lam_crit = critical_lambda_q(q_f);
    let gam_crit = gamma_crit_q(q_f);
    let rho = rho_crit_q(q_f);
    let qb = 1.0 - rho;
    let a2 = alpha2_q(q_f, rho);
    let tri1 = tri1_bound(q, rho);
    let (b2, xmax) = two_step_b2_and_xmax(q, rho);

    let mut prev_base = BaseMeasure::level_zero();
    let mut prev_l_spatial = 1.0_f64;
    let mut prev2_phi: Option<Vec<Complex>> = None;
    let mut prev_phi: Option<Vec<Complex>> = Some(vec![Complex::new(1.0, 0.0)]);
    let mut prev2_dl: Option<f64> = None;
    let mut prev_dl: Option<f64> = None;
    let mut rows = Vec::with_capacity((r_max - 2) as usize);

    for r in 1..=r_max {
        let t0 = Instant::now();
        let curr_base = advance_tilted_base_level(q, r, rho, &prev_base, threads);
        let pi_r = expand_full_tilted_pi(q, r, rho, &curr_base);
        let mod_r = pow_u64(q, r);
        let mod_r_u = mod_r as usize;
        let mod_r1_u = pow_u64(q, r - 1) as usize;

        let l_spatial = (mod_r as f64) * pi_r.iter().map(|&v| v * v).sum::<f64>();
        let phi_r = dft_radix_q(&pi_r, q_u);
        let delta_l_r: f64 = phi_r
            .iter()
            .enumerate()
            .filter(|&(a, _)| a % q_u != 0)
            .map(|(_, v)| v.norm_sqr())
            .sum();
        let parseval_err = (delta_l_r - (l_spatial - prev_l_spatial)).abs();

        // Check exact tilted Fourier functional equation on all of Z/q^r Z.
        let inv2_r = inv_pow2_mod_odd(1, mod_r as u128) as usize;
        let e_r = exp_table(mod_r_u);
        let p_prev = prev_phi.as_deref().expect("prev_phi present");
        let mut fe_max_err = 0.0_f64;
        for a in 0..mod_r_u {
            let a_half = (inv2_r * a) % mod_r_u;
            let lhs = phi_r[a].sub(phi_r[a_half].scale(qb));
            let rhs = e_r[a_half].mul(p_prev[a_half % mod_r1_u]).scale(rho);
            fe_max_err = fe_max_err.max(lhs.sub(rhs).norm());
        }

        if r >= 3 {
            let p_prev2 = prev2_phi.as_deref().expect("prev2_phi present for r >= 3");
            let dl_prev = prev_dl.expect("prev_dl present for r >= 3");
            let dl_prev2 = prev2_dl.expect("prev2_dl present for r >= 3");

            // Build h_r(a) = e_r(inv2 * a) * phi_{r-1}(inv2 * a mod q^{r-1}) on S_r.
            let mut h_r = vec![Complex::zero(); mod_r_u];
            for (a, slot) in h_r.iter_mut().enumerate() {
                if a % q_u != 0 {
                    let a_half = (inv2_r * a) % mod_r_u;
                    *slot = e_r[a_half].mul(p_prev[a_half % mod_r1_u]);
                }
            }

            let eval_shell_ip = |k: u32| -> Complex {
                let inv2k_r = inv_pow2_mod_odd(k as u64, mod_r as u128) as usize;
                let mut acc = Complex::zero();
                for a in 0..mod_r_u {
                    if a % q_u != 0 {
                        let a_sh = (inv2k_r * a) % mod_r_u;
                        acc = acc.add(h_r[a_sh].mul(h_r[a].conj()));
                    }
                }
                acc
            };

            let exact_ip_dq = eval_shell_ip(d_q);
            let exact_ip_2dq = eval_shell_ip(2 * d_q);

            let decomp_dq = compute_two_step_decomposition(q, r, d_q, rho, p_prev2, dl_prev2, true);
            let decomp_2dq =
                compute_two_step_decomposition(q, r, 2 * d_q, rho, p_prev2, dl_prev2, true);

            let two_step_identity_err = exact_ip_dq.sub(decomp_dq.two_step_sum).norm();
            let two_step_2dq_err = exact_ip_2dq.sub(decomp_2dq.two_step_sum).norm();
            let eta_sign = if decomp_dq.abs_pair_sum > 0.0 {
                exact_ip_dq.re.abs() / decomp_dq.abs_pair_sum
            } else {
                0.0
            };
            let eta_vs_cs = if decomp_dq.cs_2step_bound > 0.0 {
                exact_ip_dq.re.abs() / decomp_dq.cs_2step_bound
            } else {
                0.0
            };
            let l_period = ord_2_mod(pow_u64(q, r - 1));
            let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

            rows.push(TwoStepShellRow {
                r,
                mod_r,
                l_period,
                delta_l_r,
                delta_l_prev: dl_prev,
                delta_l_prev2: dl_prev2,
                delta_l_ratio: delta_l_r / dl_prev,
                fe_max_err,
                parseval_err,
                exact_ip_dq_re: exact_ip_dq.re,
                exact_ip_dq_im: exact_ip_dq.im,
                exact_ip_2dq_re: exact_ip_2dq.re,
                exact_ip_2dq_im: exact_ip_2dq.im,
                two_step_identity_err,
                two_step_2dq_err,
                diag_leakage_err: decomp_dq.diag_leakage_err,
                diag_leakage_2dq_err: decomp_2dq.diag_leakage_err,
                abs_pair_sum: decomp_dq.abs_pair_sum,
                eta_sign,
                cs_2step_bound: decomp_dq.cs_2step_bound,
                eta_vs_cs,
                abs_t_term_sum: decomp_dq.abs_t_term_sum,
                surviving_pair_count: decomp_dq.surviving_pair_count,
                surviving_pair_count_2dq: decomp_2dq.surviving_pair_count,
                total_pair_count: decomp_dq.total_pair_count,
                wall_ms,
            });
        }

        prev2_phi = prev_phi;
        prev_phi = Some(phi_r);
        prev2_dl = prev_dl;
        prev_dl = Some(delta_l_r);
        prev_l_spatial = l_spatial;
        prev_base = curr_base;
    }

    TwoStepShellFamily {
        q,
        d_q,
        wieferich_rem: w_rem,
        w_dq_mod_q: w_dq,
        lambda_crit: lam_crit,
        gamma_crit: gam_crit,
        rho_crit: rho,
        alpha2_crit: a2,
        tri1_bound: tri1,
        b2_bound: b2,
        xmax_2step: xmax,
        rows,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn naive_dft(pi: &[f64]) -> Vec<Complex> {
        let n = pi.len();
        let inv_n = TAU / (n as f64);
        let mut out = vec![Complex::zero(); n];
        for (a, slot) in out.iter_mut().enumerate() {
            let mut acc = Complex::zero();
            for (y, &val) in pi.iter().enumerate() {
                if val != 0.0 {
                    let arg = (((a * y) % n) as f64) * inv_n;
                    acc = acc.add(Complex::from_polar(arg).scale(val));
                }
            }
            *slot = acc;
        }
        out
    }

    #[test]
    fn test_radix_q_dft_matches_naive() {
        for &(q, r) in &[(5u64, 3u32), (7, 2)] {
            let rho = rho_crit_q(q as f64);
            let mut base = BaseMeasure::level_zero();
            for lvl in 1..=r {
                base = advance_tilted_base_level(q, lvl, rho, &base, 1);
            }
            let pi = expand_full_tilted_pi(q, r, rho, &base);
            let fast = dft_radix_q(&pi, q as usize);
            let slow = naive_dft(&pi);
            let max_err = fast
                .iter()
                .zip(slow.iter())
                .map(|(a, b)| a.sub(*b).norm())
                .fold(0.0_f64, f64::max);
            assert!(
                max_err < 1e-13,
                "DFT parity failed for q={q}, r={r}: max_err={max_err}"
            );
        }
    }

    #[test]
    fn test_two_step_identity_r3_r4_and_inv2k_twist_necessity() {
        for &(q, r_max) in &[(5u64, 4u32), (7, 4)] {
            let fam = run_two_step_shells_for_q(q, r_max, 2);
            for row in &fam.rows {
                assert!(
                    row.fe_max_err < 1e-13,
                    "FE error too large for q={q}, r={}: {}",
                    row.r,
                    row.fe_max_err
                );
                assert!(
                    row.parseval_err < 1e-13,
                    "Parseval error too large for q={q}, r={}: {}",
                    row.r,
                    row.parseval_err
                );
                assert!(
                    row.two_step_identity_err < 1e-13,
                    "2-step k=d_q error for q={q}, r={}: {}",
                    row.r,
                    row.two_step_identity_err
                );
                assert!(
                    row.two_step_2dq_err < 1e-13,
                    "2-step k=2*d_q error for q={q}, r={}: {}",
                    row.r,
                    row.two_step_2dq_err
                );
                assert!(
                    row.diag_leakage_err < 1e-14,
                    "Diagonal leakage too large for q={q}, r={}: {}",
                    row.r,
                    row.diag_leakage_err
                );
                assert!(
                    row.diag_leakage_2dq_err < 1e-14,
                    "Diagonal 2*d_q leakage too large for q={q}, r={}: {}",
                    row.r,
                    row.diag_leakage_2dq_err
                );
                assert!(
                    row.exact_ip_dq_re.abs() <= row.cs_2step_bound + 1e-12,
                    "CS 2-step bound violated for q={q}, r={}",
                    row.r
                );
            }
        }

        // Explicitly confirm that omitting the 2^{-k} twist breaks the identity at r = 4 (q = 5)!
        let q = 5u64;
        let r = 4u32;
        let d_q = ord_2_mod(q);
        let rho = rho_crit_q(q as f64);
        let mut base = BaseMeasure::level_zero();
        let mut phi_r2 = Vec::new();
        for lvl in 1..=2 {
            base = advance_tilted_base_level(q, lvl, rho, &base, 1);
            if lvl == 2 {
                let pi2 = expand_full_tilted_pi(q, 2, rho, &base);
                phi_r2 = dft_radix_q(&pi2, q as usize);
            }
        }
        let dl_r2: f64 = phi_r2
            .iter()
            .enumerate()
            .filter(|&(a, _)| a % (q as usize) != 0)
            .map(|(_, v)| v.norm_sqr())
            .sum();
        let with_twist = compute_two_step_decomposition(q, r, d_q, rho, &phi_r2, dl_r2, true);
        let without_twist = compute_two_step_decomposition(q, r, d_q, rho, &phi_r2, dl_r2, false);
        let twist_diff = with_twist
            .two_step_sum
            .sub(without_twist.two_step_sum)
            .norm();
        assert!(
            twist_diff > 1e-3,
            "Expected significant r=4 twist discrepancy when dropping inv2^k, got {twist_diff}"
        );
    }

    #[test]
    fn test_direct_full_diagonal_sum_vanishes_at_r3() {
        // Directly sum the full S_{r-1} diagonal (n1 == n2) without factoring top digits,
        // confirming exact vanishing (< 1e-14) for non-Wieferich q = 5, 7.
        for q in [5u64, 7] {
            let r = 3u32;
            let d_q = ord_2_mod(q);
            let rho = rho_crit_q(q as f64);
            let qb = 1.0 - rho;
            let q_u = q as usize;
            let mut base = BaseMeasure::level_zero();
            base = advance_tilted_base_level(q, 1, rho, &base, 1);
            let pi1 = expand_full_tilted_pi(q, 1, rho, &base);
            let phi1 = dft_radix_q(&pi1, q_u);

            let mod_r = pow_u64(q, r);
            let mod_r1 = pow_u64(q, r - 1);
            let mod_r1_u = mod_r1 as usize;
            let inv2_r1 = inv_pow2_mod_odd(1, mod_r1 as u128) as u64;
            let inv2k_r1 = inv_pow2_mod_odd(d_q as u64, mod_r1 as u128) as u64;
            let pow2k_r = pow_mod_u128(2, d_q as u64, mod_r as u128);
            let wk_r1 = (((pow2k_r - 1) / (q as u128)) % (mod_r1 as u128)) as u64;
            let prod = mul_mod_u128(inv2k_r1 as u128, wk_r1 as u128, mod_r1 as u128) as u64;
            let term1 = if prod == 0 { 0 } else { mod_r1 - prod };
            let l_period = ord_2_mod(mod_r1) as usize;
            let e_r1 = exp_table(mod_r1_u);

            let mut diag_total = Complex::zero();
            let mut cur_p = inv2_r1;
            let mut w = 1.0_f64;
            for _ in 0..l_period {
                let a1 = mul_mod_u128(inv2k_r1 as u128, cur_p as u128, mod_r1 as u128) as u64;
                let c_diag = ((term1 + a1 + mod_r1 - cur_p) % mod_r1) as usize;
                let p1_q = (a1 % q) as usize;
                let p2_q = (cur_p % q) as usize;
                let mut s_sum = Complex::zero();
                for s in 0..mod_r1_u {
                    if s % q_u == 0 {
                        continue;
                    }
                    let ph = e_r1[(c_diag * s) % mod_r1_u];
                    let t = ph
                        .mul(phi1[(p1_q * s) % q_u])
                        .mul(phi1[(p2_q * s) % q_u].conj());
                    s_sum = s_sum.add(t);
                }
                diag_total = diag_total.add(s_sum.scale(w));
                w *= qb * qb;
                cur_p = mul_mod_u128(cur_p as u128, inv2_r1 as u128, mod_r1 as u128) as u64;
            }
            let denom = -((2 * l_period) as f64 * (-rho).ln_1p()).exp_m1();
            let full_diag = diag_total.scale((q as f64) * rho * rho / denom);
            assert!(
                full_diag.norm() < 1e-14,
                "Full S_{{r-1}} diagonal sum did not vanish for q={q}: {}",
                full_diag.norm()
            );
        }
    }
}
