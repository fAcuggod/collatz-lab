//! Exact non-Wieferich arithmetic, H018 entropic phase thresholds (`gamma_crit`, `rho_crit`,
//! `rho_H`, `rho_drift`), Neumaier compensated summation, and Linux `VmHWM` reader.

use std::f64::consts::LN_2;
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

/// Check that `q` is an odd prime `>= 5` satisfying the non-Wieferich condition `2^(d_q) % q^2 != 1`.
pub fn is_non_wieferich(q: u64) -> bool {
    if q < 5 || (q & 1) == 0 || !is_prime(q) {
        return false;
    }
    wieferich_rem(q) != 1
}

/// Shannon entropy of `Geom(rho)` supported on `{1, 2, 3, ...}` (`P(a) = rho * (1 - rho)^(a - 1)`):
/// `H(Geom(rho)) = -ln(rho) - ((1 - rho) / rho) * ln(1 - rho)`.
#[inline]
pub fn h_geom(rho: f64) -> f64 {
    assert!(
        rho > 0.0 && rho < 1.0,
        "h_geom requires rho in (0, 1), got {rho}"
    );
    -rho.ln() - ((1.0 - rho) / rho) * (-rho).ln_1p()
}

/// Critical exponent `gamma_crit(q) in (0, 1)` solving `2^g - 1 = q^(g - 1)` for `q > 4`,
/// computed to full `f64` precision via bisection on `(0, g_peak)`.
pub fn gamma_crit_q(q: f64) -> f64 {
    assert!(q > 4.0, "gamma_crit_q requires q > 4.0, got {q}");
    let alpha_q = q.log2();
    let lam_peak = alpha_q / (alpha_q - 1.0);
    let g_peak = lam_peak.log2();
    let log_q = q.ln();

    let eval_diff = |g: f64| -> f64 { (g * LN_2).exp_m1() - ((g - 1.0) * log_q).exp() };
    assert!(
        eval_diff(g_peak) > 0.0,
        "Expected 2^g_peak - 1 > q^(g_peak - 1) for q={q}"
    );

    let mut lo = 0.0_f64;
    let mut hi = g_peak;
    for _ in 0..120 {
        let mid = 0.5 * (lo + hi);
        if mid == lo || mid == hi {
            break;
        }
        if eval_diff(mid) < 0.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Critical tilt `rho_crit(q) = 1 - 2^(-gamma_crit(q))` for `q > 4`,
/// computed without cancellation via `-(-g * ln 2).exp_m1()`.
pub fn rho_crit_q(q: f64) -> f64 {
    let g = gamma_crit_q(q);
    -(-g * LN_2).exp_m1()
}

/// Drift threshold `rho_drift(q) = ln(2) / ln(q)` for `q > 4`.
#[inline]
pub fn rho_drift_q(q: f64) -> f64 {
    assert!(q > 4.0, "rho_drift_q requires q > 4.0, got {q}");
    LN_2 / q.ln()
}

/// Entropic phase threshold `rho_H(q) in (rho_crit(q), rho_drift(q))` solving
/// `H(Geom(rho_H(q))) = ln(q)` for `q > 4`, computed to full `f64` precision via bisection.
pub fn rho_h_q(q: f64) -> f64 {
    assert!(q > 4.0, "rho_h_q requires q > 4.0, got {q}");
    let log_q = q.ln();
    let mut lo = rho_crit_q(q);
    let mut hi = rho_drift_q(q).min(0.5);
    assert!(
        h_geom(lo) > log_q && h_geom(hi) < log_q,
        "Bracket failure for rho_H(q={q}): H(lo)={}, H(hi)={}, ln(q)={log_q}",
        h_geom(lo),
        h_geom(hi)
    );
    for _ in 0..120 {
        let mid = 0.5 * (lo + hi);
        if mid == lo || mid == hi {
            break;
        }
        if h_geom(mid) > log_q {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Level-1 base-coset normalization constant `C_1(q, rho) = rho / (1 - (1 - rho)^(d_q))`.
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

/// Checked exact binomial coefficient `C(n, k)` in `u128`.
pub fn binom_u128(n: usize, k: usize) -> u128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut acc = 1u128;
    for i in 1..=k {
        let num = (n - k + i) as u128;
        let den = i as u128;
        let g = collatz_core::gcd_u128(acc, den);
        acc = (acc / g)
            .checked_mul(num / (den / g))
            .expect("u128 overflow in binom_u128");
    }
    acc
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

/// Check if `step_mul` has exact multiplicative order `n_base = q^(r-1)` modulo `q^r`.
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

/// Branchless halving modulo odd `m`: returns `(x * 2^(-1)) mod m` for `0 <= x < m`.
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

/// Read peak resident set size (`VmHWM`) from `/proc/self/status` in bytes (`0` if unavailable).
pub fn read_vm_hwm_bytes() -> u64 {
    let Ok(text) = fs::read_to_string("/proc/self/status") else {
        return 0;
    };
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            let kib: u64 = rest
                .split_whitespace()
                .next()
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
            return kib.saturating_mul(1024);
        }
    }
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_d1_identity_and_four_threshold_chain() {
        for q_u64 in [5u64, 7, 11, 13, 17, 19, 101] {
            let q = q_u64 as f64;
            let log_q = q.ln();
            let gamma = gamma_crit_q(q);
            let rho_c = rho_crit_q(q);
            let rho_h = rho_h_q(q);
            let rho_d = rho_drift_q(q);

            // Check root equations to full f64 precision.
            let eq_g = ((gamma * LN_2).exp_m1() - ((gamma - 1.0) * log_q).exp()).abs();
            assert!(
                eq_g <= 1e-14,
                "gamma_crit residual too large for q={q}: {eq_g}"
            );
            let eq_h = (h_geom(rho_h) - log_q).abs();
            assert!(eq_h <= 1e-14, "rho_H residual too large for q={q}: {eq_h}");

            // Pillar D1 exact 3-line algebraic identity:
            // rho_crit * (H(Geom(rho_crit)) - ln q) == gamma_crit * (ln 2 - rho_crit * ln q)
            let lhs = rho_c * (h_geom(rho_c) - log_q);
            let rhs = gamma * (LN_2 - rho_c * log_q);
            assert!(
                (lhs - rhs).abs() <= 1e-14,
                "D1 identity mismatch for q={q}: lhs={lhs:.17e}, rhs={rhs:.17e}, diff={:.3e}",
                (lhs - rhs).abs()
            );
            assert!(
                lhs > 0.0,
                "Expected strictly positive entropy excess at rho_crit"
            );

            // Strict 4-threshold chain: 1/q < rho_crit < rho_H < ln(2)/ln(q) < 1/2
            assert!(1.0 / q < rho_c);
            assert!(rho_c < rho_h);
            assert!(rho_h < rho_d);
            assert!(rho_d < 0.5);
        }
    }
}
