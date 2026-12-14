//! Shared exact arithmetic, `U256`, `SplitMix64`, binomial tables, and summary statistics for `h011-duality`.

use collatz_core::{inv2_pow_mod_pow3_u128, mul_mod_u128, pow3_u128, pow_mod_u128};

/// Deterministic SplitMix64 PRNG for unit ensembles and `D_u < 2^V` barrier sampling.
#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[inline]
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Rejection-sampled uniform integer in `0..upper` (`upper > 0`).
    #[inline]
    pub fn gen_range_u64(&mut self, upper: u64) -> u64 {
        debug_assert!(upper > 0);
        let limit = u64::MAX - (u64::MAX % upper);
        loop {
            let x = self.next_u64();
            if x < limit {
                return x % upper;
            }
        }
    }

    /// Sample a uniform unit in `(Z / 3^s Z)^x` (`1 <= s <= 39`).
    pub fn sample_unit_mod_pow3(&mut self, s: u32) -> u64 {
        assert!((1..=39).contains(&s));
        let n_half = pow3_u128(s - 1) as u64;
        let n_units = 2 * n_half;
        let idx = self.gen_range_u64(n_units);
        let q = idx >> 1;
        let r = (idx & 1) + 1;
        3 * q + r
    }
}

/// Exact unsigned 256-bit integer `[lo, hi]` for overflow-free `D_u < 2^V` checks up to `V <= 120`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct U256 {
    pub lo: u128,
    pub hi: u128,
}

impl U256 {
    #[inline]
    pub const fn from_u128(v: u128) -> Self {
        Self { lo: v, hi: 0 }
    }

    #[inline]
    pub fn checked_shl(self, shift: u32) -> Option<Self> {
        if shift == 0 {
            return Some(self);
        }
        if shift >= 256 {
            return if self.lo == 0 && self.hi == 0 {
                Some(Self::default())
            } else {
                None
            };
        }
        if shift >= 128 {
            if self.hi != 0 {
                return None;
            }
            let s = shift - 128;
            if s > 0 && (self.lo >> (128 - s)) != 0 {
                return None;
            }
            Some(Self {
                lo: 0,
                hi: self.lo << s,
            })
        } else {
            let carry_top = self.hi >> (128 - shift);
            if carry_top != 0 {
                return None;
            }
            let lo = self.lo << shift;
            let hi = (self.hi << shift) | (self.lo >> (128 - shift));
            Some(Self { lo, hi })
        }
    }

    #[inline]
    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        let (lo, carry) = self.lo.overflowing_add(rhs.lo);
        let hi = self.hi.checked_add(rhs.hi)?.checked_add(u128::from(carry))?;
        Some(Self { lo, hi })
    }

    #[inline]
    pub fn lt_pow2(self, exp: u32) -> bool {
        if exp == 0 {
            return self.hi == 0 && self.lo == 0;
        }
        if exp >= 256 {
            return true;
        }
        if exp < 128 {
            self.hi == 0 && self.lo < (1u128 << exp)
        } else {
            self.hi < (1u128 << (exp - 128))
        }
    }
}

/// Neumaier-Kahan compensated `f64` summation.
#[derive(Clone, Copy, Debug, Default)]
pub struct NeumaierSum {
    sum: f64,
    c: f64,
}

impl NeumaierSum {
    #[inline]
    pub fn add(&mut self, x: f64) {
        let t = self.sum + x;
        if self.sum.abs() >= x.abs() {
            self.c += (self.sum - t) + x;
        } else {
            self.c += (x - t) + self.sum;
        }
        self.sum = t;
    }

    #[inline]
    pub fn total(self) -> f64 {
        self.sum + self.c
    }
}

/// Precomputed exact Pascal triangle in `u128` up to `max_n <= 128`.
#[derive(Clone, Debug)]
pub struct BinomTable {
    max_n: usize,
    data: Vec<u128>,
}

impl BinomTable {
    pub fn new(max_n: usize) -> Self {
        assert!(max_n <= 128, "binom(128, 64) fits in u128");
        let stride = max_n + 1;
        let mut data = vec![0u128; stride * stride];
        for n in 0..=max_n {
            data[n * stride] = 1;
            data[n * stride + n] = 1;
            for k in 1..n {
                let a = data[(n - 1) * stride + (k - 1)];
                let b = data[(n - 1) * stride + k];
                data[n * stride + k] = a.checked_add(b).expect("u128 overflow in BinomTable");
            }
        }
        Self { max_n, data }
    }

    #[inline]
    pub fn get(&self, n: usize, k: usize) -> u128 {
        if k > n {
            return 0;
        }
        debug_assert!(n <= self.max_n);
        self.data[n * (self.max_n + 1) + k]
    }

    /// Number of compositions of `total` into `parts` positive integers (`parts >= 0`).
    #[inline]
    pub fn compositions(&self, parts: usize, total: usize) -> u128 {
        if parts == 0 {
            u128::from(total == 0)
        } else if total < parts {
            0
        } else {
            self.get(total - 1, parts - 1)
        }
    }
}

/// Compute `3^(-s) mod 2^K` for `1 <= K <= 32`.
#[inline]
pub fn inv_pow3_mod_pow2(s: usize, k_bits: u32) -> u64 {
    debug_assert!((1..=32).contains(&k_bits));
    let mask = (1u64 << k_bits) - 1;
    // Euler totient phi(2^K) = 2^{K-1}, and 3^(-1) mod 2^K = 3^(2^{K-1} - 1) mod 2^K.
    let mut base = 1u64;
    let mut cur = 3u64 & mask;
    let mut exp = s as u64;
    while exp > 0 {
        if (exp & 1) == 1 {
            base = (base.wrapping_mul(cur)) & mask;
        }
        exp >>= 1;
        if exp > 0 {
            cur = (cur.wrapping_mul(cur)) & mask;
        }
    }
    // Now base = 3^s mod 2^K; invert via base^(2^{K-1} - 1) mod 2^K.
    let inv_exp = (1u64 << (k_bits - 1)) - 1;
    let mut res = 1u64;
    let mut b = base;
    let mut e = inv_exp;
    while e > 0 {
        if (e & 1) == 1 {
            res = (res.wrapping_mul(b)) & mask;
        }
        e >>= 1;
        if e > 0 {
            b = (b.wrapping_mul(b)) & mask;
        }
    }
    debug_assert_eq!((base.wrapping_mul(res)) & mask, 1 & mask);
    res
}

/// Compute `a_u = sum_{k=1}^s 3^{k-1} 2^{-U_k} mod 3^r` (`1 <= r <= s`).
pub fn compute_a_u_mod(u: &[u32], r: u32) -> u128 {
    let mod3 = pow3_u128(r);
    let mut acc = 0u128;
    let mut u_sum = 0u32;
    let limit = (r as usize).min(u.len());
    for (idx, &uk) in u.iter().take(limit).enumerate() {
        u_sum += uk;
        let term = mul_mod_u128(
            pow3_u128(idx as u32),
            inv2_pow_mod_pow3_u128(u_sum, mod3),
            mod3,
        );
        acc = (acc + term) % mod3;
    }
    acc
}

/// Compute `m_u(K)` satisfying `3^s * m_u(K) == 2^V - D_u (mod 2^K)`.
pub fn compute_m_u_mod2k(u: &[u32], v: u32, k_bits: u32) -> u64 {
    let mask = (1u64 << k_bits) - 1;
    let s = u.len();
    let inv3 = inv_pow3_mod_pow2(1, k_bits);
    let mut pow3_cur = 1u64;
    for _ in 1..s {
        pow3_cur = pow3_cur.wrapping_mul(3) & mask;
    }
    let mut d_mod = 0u64;
    let mut w = 0u32;
    for &uk in u.iter().rev() {
        if w >= k_bits {
            break;
        }
        let term = (pow3_cur << w) & mask;
        d_mod = (d_mod + term) & mask;
        w += uk;
        pow3_cur = pow3_cur.wrapping_mul(inv3) & mask;
    }
    let two_v = if v >= k_bits { 0 } else { (1u64 << v) & mask };
    let rhs = two_v.wrapping_sub(d_mod) & mask;
    let inv3s = inv_pow3_mod_pow2(s, k_bits);
    rhs.wrapping_mul(inv3s) & mask
}

/// Compute `D_u` as `U256`, returning `None` if it overflows 256 bits.
pub fn compute_d_u_u256(u: &[u32]) -> Option<U256> {
    let mut acc = U256::default();
    let mut pow3_cur = 1u128;
    for &uk in u {
        acc = acc.checked_shl(uk)?.checked_add(U256::from_u128(pow3_cur))?;
        pow3_cur = pow3_cur.checked_mul(3)?;
    }
    Some(acc)
}

/// Compute Pearson `chi2` and Total Variation `TV` on 16 odd classes mod 32 against probability vector `q`.
pub fn chi2_and_tv_16(counts: &[u128; 16], q: &[f64; 16]) -> (f64, f64) {
    let total: u128 = counts.iter().sum();
    if total == 0 {
        return (0.0, 0.0);
    }
    let total_f = total as f64;
    let mut chi2 = 0.0_f64;
    let mut l1 = 0.0_f64;
    for j in 0..16 {
        let p = (counts[j] as f64) / total_f;
        let qj = q[j];
        l1 += (p - qj).abs();
        if qj > 0.0 {
            let diff = p - qj;
            chi2 += total_f * (diff * diff) / qj;
        }
    }
    (chi2, 0.5 * l1)
}

/// Exact OLS slope of `y_vals` vs `x_vals` in log-log coordinates.
pub fn ols_log_log_slope(x_vals: &[f64], y_vals: &[f64]) -> f64 {
    assert_eq!(x_vals.len(), y_vals.len());
    let n = x_vals.len();
    assert!(n >= 2);
    let mut sx = 0.0;
    let mut sy = 0.0;
    for i in 0..n {
        sx += x_vals[i].ln();
        sy += y_vals[i].ln();
    }
    let mx = sx / (n as f64);
    let my = sy / (n as f64);
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..n {
        let dx = x_vals[i].ln() - mx;
        let dy = y_vals[i].ln() - my;
        num += dx * dy;
        den += dx * dx;
    }
    num / den
}

/// Exact modular exponentiation `(base^exp) % m` for `u128`.
#[inline]
pub fn pow_mod(base: u128, exp: u64, m: u128) -> u128 {
    pow_mod_u128(base, exp, m)
}
