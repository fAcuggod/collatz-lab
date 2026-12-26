//! Exact analytic thresholds, modular arithmetic, Neumaier summation, and Linux RSS reader.

use std::fs;

use collatz_core::{mul_mod_u128, pow_mod_u128};

/// Exact closed-form `L^2` diagonal threshold `q_2 = 3 + 2 * sqrt(2)`.
pub const Q2_THRESHOLD: f64 = 3.0 + 2.0 * std::f64::consts::SQRT_2;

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

/// Multiplicative order `d_q = ord_q(2)` for odd `q >= 3`.
pub fn ord_2_mod(q: u64) -> u32 {
    assert!(q >= 3 && (q & 1) == 1, "q must be odd >= 3, got {q}");
    let q128 = q as u128;
    let mut d = 1u32;
    let mut p = 2 % q128;
    while p != 1 {
        p = (p * 2) % q128;
        d += 1;
    }
    d
}

/// Exact Wieferich remainder `2^(d_q) mod q^2` for odd `q >= 3`.
pub fn wieferich_rem(q: u64) -> u128 {
    let d_q = ord_2_mod(q);
    let q2 = (q as u128) * (q as u128);
    pow_mod_u128(2, d_q as u64, q2)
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

/// Triangle-inequality off-diagonal defect upper bound `2 * (1 - rho)^{d_q} / (1 - (1 - rho)^{d_q})`.
#[inline]
pub fn tri_eps_bound(q: u64, rho: f64) -> f64 {
    let d_q = ord_2_mod(q) as i32;
    let a = (1.0 - rho).powi(d_q);
    2.0 * a / (1.0 - a)
}

/// Triangle-inequality upper growth factor `alpha_2(q, rho) * (1 + tri_eps_bound(q, rho))`.
#[inline]
pub fn tri_upper_factor(q: u64, rho: f64) -> f64 {
    alpha2_q(q as f64, rho) * (1.0 + tri_eps_bound(q, rho))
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
    fn test_non_wieferich_check_and_rejections() {
        for q in [5u64, 7, 11, 13, 17, 19, 23, 29, 31] {
            assert!(is_non_wieferich(q), "Expected q={q} to be non-Wieferich");
        }
        assert_eq!(ord_2_mod(5), 4);
        assert_eq!(ord_2_mod(7), 3);
        assert_eq!(ord_2_mod(11), 10);
        assert_eq!(ord_2_mod(13), 12);
        assert_eq!(wieferich_rem(5), 16);
        assert_eq!(wieferich_rem(7), 8);
        assert_eq!(wieferich_rem(11), 56);
        assert_eq!(wieferich_rem(13), 40);

        // Must reject q < 5, even numbers, odd composites, and Wieferich primes 1093 and 3511.
        for bad in [0u64, 1, 2, 3, 4, 6, 9, 15, 21, 25, 49, 1093, 3511] {
            assert!(!is_non_wieferich(bad), "Expected q={bad} to be rejected");
        }
        assert!(is_prime(1093));
        assert!(is_prime(3511));
        assert_eq!(wieferich_rem(1093), 1);
        assert_eq!(wieferich_rem(3511), 1);
    }

    #[test]
    fn test_q2_threshold_exact_alpha2_unity() {
        let lam = critical_lambda_q(Q2_THRESHOLD);
        let gamma = gamma_crit_q(Q2_THRESHOLD);
        let rho = rho_crit_q(Q2_THRESHOLD);
        let a2 = alpha2_q(Q2_THRESHOLD, rho);

        assert!((lam - std::f64::consts::SQRT_2).abs() < 1e-14);
        assert!((gamma - 0.5).abs() < 1e-14);
        assert!((rho - (1.0 - std::f64::consts::FRAC_1_SQRT_2)).abs() < 1e-14);
        assert!((a2 - 1.0).abs() < 1e-14);
        assert!((phi_balance(Q2_THRESHOLD, lam) - 1.0).abs() < 1e-14);

        // Verify bifurcation across q_2: q=5 gives alpha_2 > 1; q=7,11,13 give alpha_2 < 1.
        assert!(alpha2_q(5.0, rho_crit_q(5.0)) > 1.0);
        for q in [7u64, 11, 13, 17, 101] {
            assert!(alpha2_q(q as f64, rho_crit_q(q as f64)) < 1.0);
        }
    }

    #[test]
    fn test_supercritical_tilt_inequality_rho_log_q_lt_log_2() {
        let ln2 = std::f64::consts::LN_2;
        for &q in &[
            4.01_f64,
            4.5,
            5.0,
            Q2_THRESHOLD,
            7.0,
            11.0,
            13.0,
            17.0,
            100.0,
            10_000.0,
        ] {
            let rho = rho_crit_q(q);
            let lhs = rho * q.ln();
            assert!(
                lhs < ln2,
                "Expected rho_crit({q}) * ln({q}) = {lhs} < ln(2) = {ln2}"
            );
            let tol = 1e-14 * q.max(1.0);
            assert!(
                (phi_balance(q, critical_lambda_q(q)) - 1.0).abs() < tol,
                "Expected |Phi_{q}(lam_crit) - 1| < {tol:.3e}"
            );
        }
    }
}
