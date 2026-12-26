//! Exact non-Wieferich arithmetic, analytic thresholds, 1-step `tanh` barrier,
//! 2-step Fermat-quotient periodic bound `(B_2, x_max)`, Neumaier summation, and Linux RSS reader.

use std::fs;

use collatz_core::{mul_mod_u128, pow_mod_u128};

/// Deterministic primality test exact for all `u64` integers.
pub fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    const SMALL_PRIMES: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for p in SMALL_PRIMES {
        if n == p {
            return true;
        }
        if n.is_multiple_of(p) {
            return false;
        }
    }
    let n128 = n as u128;
    let mut d = n - 1;
    let mut s = 0u32;
    while d.is_multiple_of(2) {
        d >>= 1;
        s += 1;
    }
    for &a in &SMALL_PRIMES {
        if a >= n {
            continue;
        }
        let mut x = pow_mod_u128(a as u128, d, n128);
        if x == 1 || x == n128 - 1 {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = mul_mod_u128(x, x, n128);
            if x == n128 - 1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

/// Multiplicative order `ord_m(2)` for odd `m >= 3`.
pub fn ord_2_mod(m: u64) -> u32 {
    assert!(m >= 3 && (m & 1) == 1, "m must be odd >= 3, got {m}");
    let m128 = m as u128;
    let mut d = 1u32;
    let mut p = 2 % m128;
    while p != 1 {
        p = (p * 2) % m128;
        d += 1;
    }
    d
}

/// Exact Wieferich remainder `2^(d_q) mod q^2` for odd `q >= 3`.
pub fn wieferich_rem(q: u64) -> u128 {
    let d_q = ord_2_mod(q);
    let q2 = (q as u128)
        .checked_mul(q as u128)
        .expect("u128 overflow in q^2");
    pow_mod_u128(2, d_q as u64, q2)
}

/// Fermat quotient `w_{d_q} mod q = ((2^{d_q} mod q^2 - 1) / q) % q` without `u128` overflow.
pub fn w_dq_mod_q(q: u64) -> u64 {
    assert!(q >= 3 && (q & 1) == 1, "q must be odd >= 3, got {q}");
    let q128 = q as u128;
    let rem = wieferich_rem(q);
    debug_assert!(rem >= 1 && (rem - 1).is_multiple_of(q128));
    (((rem - 1) / q128) % q128) as u64
}

/// Check that `q` is an odd prime `>= 5` satisfying the non-Wieferich condition `2^(d_q) % q^2 != 1`.
pub fn is_non_wieferich(q: u64) -> bool {
    if q < 5 || (q & 1) == 0 || !is_prime(q) {
        return false;
    }
    wieferich_rem(q) != 1
}

/// Exact balance function `Phi_q(lam) = q * (lam - 1) / lam^(log2 q)` for real `q > 0`, `lam > 0`.
#[inline]
pub fn phi_balance(q: f64, lam: f64) -> f64 {
    assert!(q > 0.0 && lam > 0.0, "phi_balance requires q > 0, lam > 0");
    let alpha_q = q.log2();
    q * (lam - 1.0) / lam.powf(alpha_q)
}

/// Critical ceiling `lambda_crit(q) in (1, 2]` solving `Phi_q(lam) = 1` for real `q > 4`
/// (returning `2.0` for `q <= 4`).
pub fn critical_lambda_q(q: f64) -> f64 {
    assert!(q > 0.0, "critical_lambda_q requires q > 0");
    if q <= 4.0 {
        return 2.0;
    }
    let alpha_q = q.log2();
    let lam_peak = alpha_q / (alpha_q - 1.0);
    assert!(
        phi_balance(q, lam_peak) > 1.0,
        "Expected Phi_q(lam_peak) > 1 for supercritical q={q}"
    );
    let mut lo = 1.0_f64;
    let mut hi = lam_peak;
    for _ in 0..100 {
        let mid = 0.5 * (lo + hi);
        if mid == lo || mid == hi {
            break;
        }
        if phi_balance(q, mid) < 1.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Critical exponent `gamma_crit(q) = log2(lambda_crit(q))`.
#[inline]
pub fn gamma_crit_q(q: f64) -> f64 {
    critical_lambda_q(q).log2()
}

/// Critical tilt parameter `rho_crit(q) = 1 - 1 / lambda_crit(q)`.
#[inline]
pub fn rho_crit_q(q: f64) -> f64 {
    1.0 - 1.0 / critical_lambda_q(q)
}

/// Diagonal `L^2` shell multiplier `alpha_2(q, rho) = q * rho / (2 - rho)`.
#[inline]
pub fn alpha2_q(q: f64, rho: f64) -> f64 {
    q * rho / (2.0 - rho)
}

/// Exact 1-step `Lemma A3` triangle upper bound:
/// `alpha_2(q, rho) * (1 + (1 - rho)^{d_q}) / (1 - (1 - rho)^{d_q})`.
#[inline]
pub fn tri1_bound(q: u64, rho: f64) -> f64 {
    assert!(q >= 3 && (q & 1) == 1, "q must be odd >= 3, got {q}");
    assert!(rho > 0.0 && rho < 1.0, "rho must be in (0, 1), got {rho}");
    let d_q = ord_2_mod(q) as i32;
    let a = (1.0 - rho).powi(d_q);
    alpha2_q(q as f64, rho) * (1.0 + a) / (1.0 - a)
}

/// Exact 2-step Fermat-quotient Cauchy-Schwarz bound `(B_2, x_max)` using the exact periodic sum
/// over `m0 = 1..=q` with `w_m = (m0 * w_{d_q}) % q` and resonance congruence
/// `-2 * w_m + 2^{-i} - 2^{-j} == 0 (mod q)` (zero `u128` overflow).
///
/// The 2-step shell inequality reads `Delta L_r <= alpha_2 * Delta L_{r-1} + B_2 * Delta L_{r-2}`,
/// whose dominant positive characteristic root is `x_max = (alpha_2 + sqrt(alpha_2^2 + 4 B_2)) / 2`.
pub fn two_step_b2_and_xmax(q: u64, rho: f64) -> (f64, f64) {
    assert!(q >= 3 && (q & 1) == 1, "q must be odd >= 3, got {q}");
    assert!(rho > 0.0 && rho < 1.0, "rho must be in (0, 1), got {rho}");
    let d_q = ord_2_mod(q) as usize;
    let qb = 1.0 - rho;
    let q_f = q as f64;
    let a2 = alpha2_q(q_f, rho);
    let w_dq = w_dq_mod_q(q);
    let inv2_q = q.div_ceil(2);

    let mut inv2_pows = Vec::with_capacity(d_q);
    let mut cur = 1u64;
    for _ in 0..d_q {
        inv2_pows.push(cur);
        cur = (cur * inv2_q) % q;
    }

    let mut qb_pows = Vec::with_capacity(d_q);
    let mut p = 1.0_f64;
    for _ in 0..d_q {
        qb_pows.push(p);
        p *= qb;
    }
    let qb_d = p;
    let qb_qd = qb_d.powi(i32::try_from(q).expect("q exceeds i32"));

    let mut s_tot = 0.0_f64;
    let mut qb_md = qb_d;
    for m0 in 1..=q {
        let w_m = ((m0 as u128 * w_dq as u128) % (q as u128)) as u64;
        let two_wm = (2 * w_m) % q;
        let mut s_res = 0.0_f64;
        for i in 0..d_q {
            let lhs_i = inv2_pows[i];
            for j in 0..d_q {
                // (-2 * w_m + 2^{-i} - 2^{-j}) mod q == 0
                let rem = (lhs_i + 2 * q - two_wm - inv2_pows[j]) % q;
                if rem == 0 {
                    s_res += qb_pows[i] * qb_pows[j];
                }
            }
        }
        s_tot += qb_md * s_res;
        qb_md *= qb_d;
    }

    let denom = (1.0 - qb_d) * (1.0 - qb_d) * (1.0 - qb_qd);
    let b2 = (2.0 * rho / (2.0 - rho)) * (q_f * q_f * rho * rho) * s_tot / denom;
    let xmax = 0.5 * (a2 + (a2 * a2 + 4.0 * b2).sqrt());
    (b2, xmax)
}

/// Level-1 base-coset normalization constant `C_1(lam) = rho / (1 - (1 - rho)^{d_q})`.
#[inline]
pub fn c1_const(d_q: u32, rho: f64) -> f64 {
    let denom = -((d_q as f64) * (-rho).ln_1p()).exp_m1();
    rho / denom
}

/// Checked integer power `base^exp` in `u128`.
pub fn pow_u128(base: u128, mut exp: u32) -> u128 {
    let mut acc = 1u128;
    let mut cur = base;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = acc.checked_mul(cur).expect("u128 overflow in pow_u128");
        }
        exp >>= 1;
        if exp > 0 {
            cur = cur.checked_mul(cur).expect("u128 overflow in pow_u128");
        }
    }
    acc
}

/// Checked integer power `base^exp` in `u64`.
pub fn pow_u64(base: u64, exp: u32) -> u64 {
    let v = pow_u128(base as u128, exp);
    u64::try_from(v).expect("u64 overflow in pow_u64")
}

/// Compute `(2^exp)^(-1) mod m` for odd `m >= 1`.
#[inline]
pub fn inv_pow2_mod_odd(exp: u64, m: u128) -> u128 {
    if m <= 1 {
        return 0;
    }
    assert!(m % 2 == 1 && m < u128::MAX, "m must be odd and < u128::MAX");
    let inv2 = (m + 1) >> 1;
    pow_mod_u128(inv2, exp, m)
}

/// Distinct prime factors of `n >= 2`.
pub fn distinct_prime_factors(mut n: u64) -> Vec<u64> {
    let mut factors = Vec::new();
    let mut d = 2u64;
    while d * d <= n {
        if n.is_multiple_of(d) {
            factors.push(d);
            while n.is_multiple_of(d) {
                n /= d;
            }
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if n > 1 {
        factors.push(n);
    }
    factors
}

/// Check if `step_mul` has exact multiplicative order `n_base = q^{r-1}` modulo `q^r`.
pub fn is_single_base_cycle(q: u64, step_mul: u128, n_base: u64, mod_r: u128) -> bool {
    if n_base <= 1 {
        return true;
    }
    if pow_mod_u128(step_mul, n_base, mod_r) != 1 {
        return false;
    }
    for p in distinct_prime_factors(q) {
        if pow_mod_u128(step_mul, n_base / p, mod_r) == 1 {
            return false;
        }
    }
    true
}

/// Branchless halving modulo odd `m`: returns `(x * 2^{-1}) mod m` for `0 <= x < m`.
#[inline]
pub fn half_mod_odd_u64(x: u64, m: u64) -> u64 {
    let mask = 0u64.wrapping_sub(x & 1);
    (x + (m & mask)) >> 1
}

/// Branchless doubling modulo `m`: returns `(2 * x) mod m` for `0 <= x < m`.
#[inline]
pub fn double_mod_u64(x: u64, m: u64) -> u64 {
    let d = x << 1;
    if d >= m {
        d - m
    } else {
        d
    }
}

/// Neumaier compensated summation for accurate large-array reductions.
#[derive(Clone, Copy, Debug, Default)]
pub struct NeumaierSum {
    sum: f64,
    comp: f64,
}

impl NeumaierSum {
    #[inline]
    pub fn new() -> Self {
        Self {
            sum: 0.0,
            comp: 0.0,
        }
    }

    #[inline]
    pub fn add(&mut self, x: f64) {
        let t = self.sum + x;
        if self.sum.abs() >= x.abs() {
            self.comp += (self.sum - t) + x;
        } else {
            self.comp += (x - t) + self.sum;
        }
        self.sum = t;
    }

    #[inline]
    pub fn merge(&mut self, other: Self) {
        self.add(other.sum);
        self.add(other.comp);
    }

    #[inline]
    pub fn total(self) -> f64 {
        self.sum + self.comp
    }
}

/// Read peak resident set size (`VmHWM`) from `/proc/self/status` in MiB (`0.0` if unavailable).
pub fn read_peak_rss_mib() -> f64 {
    let Ok(text) = fs::read_to_string("/proc/self/status") else {
        return 0.0;
    };
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            let kib: u64 = rest
                .split_whitespace()
                .next()
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
            return (kib as f64) / 1024.0;
        }
    }
    0.0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_one_step_triangle_barrier_universal() {
        // Theorem B1: tri1_bound(q, rho) == (q/d) * (d*tanh(x/2) / tanh(d*x/2)) > q/d > 1
        // for every odd q >= 3 and every rho in (0, 1).
        for q in [3u64, 5, 7, 9, 11, 13, 15, 17, 19, 23] {
            let d_q = ord_2_mod(q) as f64;
            let q_over_d = (q as f64) / d_q;
            assert!(q_over_d > 1.0, "Expected q/d > 1 for q={q}");

            let mut rhos = vec![1e-4, 0.05, 0.25, 0.5, 0.75, 0.99];
            if q >= 5 {
                rhos.push(rho_crit_q(q as f64));
            }
            for rho in rhos {
                let bound = tri1_bound(q, rho);
                let x = -(-rho).ln_1p();
                let tanh_form = (q as f64) * (0.5 * x).tanh() / (0.5 * d_q * x).tanh();
                assert!(
                    (bound - tanh_form).abs() < 1e-12 * bound.abs().max(1.0),
                    "tanh identity mismatch for q={q}, rho={rho}: {bound} vs {tanh_form}"
                );
                assert!(
                    bound > q_over_d,
                    "Theorem B1 violated for q={q}, rho={rho}: {bound} <= {q_over_d}"
                );
                assert!(bound > 1.0);
            }
        }
    }

    #[test]
    fn test_fermat_quotient_and_two_step_periodic_sum() {
        assert_eq!(w_dq_mod_q(5), 3);
        assert_eq!(w_dq_mod_q(7), 1);
        assert_eq!(w_dq_mod_q(11), 5);
        assert_eq!(w_dq_mod_q(13), 3);
        // Wieferich primes have w_{d_q} == 0 (mod q) and fail is_non_wieferich.
        assert_eq!(w_dq_mod_q(1093), 0);
        assert!(!is_non_wieferich(1093));
        assert!(!is_non_wieferich(3511));

        for q in [5u64, 7, 11, 13] {
            assert!(is_non_wieferich(q));
            let rho = rho_crit_q(q as f64);
            let (b2, xmax) = two_step_b2_and_xmax(q, rho);
            let a2 = alpha2_q(q as f64, rho);
            assert!(b2 > 0.0);
            assert!(xmax > a2);

            // Cross-check exact periodic sum against direct sum over m = 1..=300.
            let d_q = ord_2_mod(q) as usize;
            let qb = 1.0 - rho;
            let w_dq = w_dq_mod_q(q);
            let inv2_q = q.div_ceil(2);
            let inv2_pows: Vec<u64> = (0..d_q)
                .map(|i| pow_mod_u128(inv2_q as u128, i as u64, q as u128) as u64)
                .collect();
            let mut s_direct = 0.0_f64;
            for m in 1..=300u64 {
                let w_m = (m * w_dq) % q;
                let two_wm = (2 * w_m) % q;
                let mut s_res = 0.0_f64;
                for i in 0..d_q {
                    for j in 0..d_q {
                        if (inv2_pows[i] + 2 * q - two_wm - inv2_pows[j]).is_multiple_of(q) {
                            s_res += qb.powi((i + j) as i32);
                        }
                    }
                }
                s_direct += qb.powi((m as i32) * (d_q as i32)) * s_res;
            }
            let qb_d = qb.powi(d_q as i32);
            let b2_direct =
                (2.0 * rho / (2.0 - rho)) * ((q as f64) * (q as f64) * rho * rho) * s_direct
                    / ((1.0 - qb_d) * (1.0 - qb_d));
            assert!(
                (b2 - b2_direct).abs() < 1e-13,
                "Periodic B_2 mismatch for q={q}: {b2} vs {b2_direct}"
            );
        }
    }
}
