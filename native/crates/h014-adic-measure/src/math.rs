//! Exact modular arithmetic helpers, Neumaier summation, and Linux VmHWM reader.

use std::fs;

use collatz_core::{gcd_u128, pow_mod_u128};

/// Multiplicative order `ord_m(base)` for `gcd(base, m) = 1`.
pub fn ord_mod(base: u64, m: u64) -> u64 {
    assert!(m >= 2, "Modulus must be >= 2, got {m}");
    assert_eq!(
        gcd_u128(base as u128, m as u128),
        1,
        "Expected gcd({base}, {m}) = 1"
    );
    let mut cur = (base % m) as u128;
    let mut d = 1u64;
    let m128 = m as u128;
    let b128 = (base % m) as u128;
    while cur != 1 {
        cur = (cur * b128) % m128;
        d += 1;
    }
    d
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
    fn test_ord_mod_and_single_cycle_predicate() {
        assert_eq!(ord_mod(2, 3), 2);
        assert_eq!(ord_mod(2, 5), 4);
        assert_eq!(ord_mod(2, 7), 3);
        assert_eq!(ord_mod(2, 9), 6);
        assert_eq!(ord_mod(2, 15), 4);
        assert_eq!(ord_mod(2, 21), 6);

        // q in {3, 5, 7}: single cycle for all r >= 1
        for (q, r) in [(3u64, 5u32), (5, 4), (7, 3)] {
            let d_q = ord_mod(2, q);
            let mod_r = pow_u128(q as u128, r);
            let n_base = pow_u64(q, r - 1);
            let step = pow_mod_u128(2, d_q, mod_r);
            assert!(is_single_base_cycle(q, step, n_base, mod_r));
        }

        // q = 21, r = 2: 2^6 = 64 has order 7 mod 441, so 3 disjoint cycles of length 7
        let step_21 = pow_mod_u128(2, 6, 441);
        assert!(!is_single_base_cycle(21, step_21, 21, 441));
    }

    #[test]
    fn test_half_and_double_mod() {
        for m in [3u64, 5, 7, 9, 27, 125] {
            for x in 0..m {
                let h = half_mod_odd_u64(x, m);
                assert_eq!((2 * h) % m, x);
                let d = double_mod_u64(x, m);
                assert_eq!(d, (2 * x) % m);
            }
        }
    }
}
