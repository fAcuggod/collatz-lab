//! Exact generalized affine arithmetic helpers (zero external dependencies).

use collatz_core::{gcd_u128, mul_mod_u128, pow_mod_u128};

/// Multiplicative order `ord_m(a)` for `gcd(a, m) = 1`.
pub fn ord_mod(a: u64, m: u64) -> u64 {
    if m <= 1 {
        return 1;
    }
    assert_eq!(
        gcd_u128(a as u128, m as u128),
        1,
        "Expected gcd({a}, {m}) = 1"
    );
    let mut x = a % m;
    let mut k = 1u64;
    while x != 1 {
        x = ((x as u128 * a as u128) % m as u128) as u64;
        k += 1;
    }
    k
}

/// Lifting valuation `e_q = v_q(2^{d_q} - 1)`.
pub fn lifting_val(q: u64, d_q: u64) -> u32 {
    assert!(d_q < 127, "2^{d_q} overflows u128");
    let mut val = (1u128 << d_q) - 1;
    assert!(
        val > 0 && val.is_multiple_of(q as u128),
        "q={q} does not divide 2^{d_q} - 1"
    );
    let mut e = 0u32;
    while val.is_multiple_of(q as u128) {
        val /= q as u128;
        e += 1;
    }
    e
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

/// Convert signed `c` to canonical residue in `0..m`.
#[inline]
pub fn c_mod_u128(c: i64, m: u128) -> u128 {
    assert!(m > 0, "Modulus must be positive");
    if c >= 0 {
        (c as u128) % m
    } else {
        let mag = (c as i128).unsigned_abs() % m;
        if mag == 0 {
            0
        } else {
            m - mag
        }
    }
}

/// Modular inverse `a^(-1) mod m` for full-range `u128` using unsigned extended Euclid.
pub fn inv_mod_u128(a: u128, m: u128) -> u128 {
    assert!(m > 1, "Modulus must be > 1");
    let mut r0 = m;
    let mut r1 = a % m;
    assert!(r1 != 0, "Element {a} is not invertible mod {m}");
    // Track t as magnitude + sign bit: (-1)^t1_neg * t1 ≡ r1 (mod m)
    let mut t0 = 0u128;
    let mut t0_neg = false;
    let mut t1 = 1u128;
    let mut t1_neg = false;

    while r1 != 0 {
        let q = r0 / r1;
        let r2 = r0 - q * r1;
        let qt1 = mul_mod_u128(q, t1, m);
        // Compute t2 = t0 - q * t1 (mod m)
        let (t2, t2_neg) = if t0_neg == t1_neg {
            // Same sign: magnitude diff
            if t0 >= qt1 {
                (t0 - qt1, t0_neg)
            } else {
                (qt1 - t0, !t0_neg)
            }
        } else {
            // Opposite sign: add mod m
            let sum = if t0 >= m - qt1 {
                t0 - (m - qt1)
            } else {
                t0 + qt1
            };
            (sum, t0_neg)
        };
        r0 = r1;
        r1 = r2;
        t0 = t1;
        t0_neg = t1_neg;
        t1 = t2;
        t1_neg = t2_neg;
    }
    assert_eq!(r0, 1, "gcd({a}, {m}) = {r0} != 1");
    if t0_neg && t0 != 0 {
        m - t0
    } else {
        t0
    }
}

/// Compute `(2^exp)^(-1) mod m` for odd `m > 0`.
#[inline]
pub fn inv_pow2_mod_odd(exp: u64, m: u128) -> u128 {
    if m <= 1 {
        return 0;
    }
    assert!(m % 2 == 1 && m < u128::MAX, "m must be odd and < u128::MAX");
    let inv2 = (m + 1) >> 1;
    pow_mod_u128(inv2, exp, m)
}

/// Universal `v = 1` fixed point `m_* = c / (2 - q) mod m`.
pub fn m_star_mod(q: u64, c: i64, m: u128) -> u128 {
    assert!(q >= 3 && (q & 1) == 1 && q <= i64::MAX as u64, "Invalid q={q} for m_star_mod");
    let cm = c_mod_u128(c, m);
    let denom = c_mod_u128(2 - (q as i64), m);
    let inv = inv_mod_u128(denom, m);
    mul_mod_u128(cm, inv, m)
}

/// Integer matched density slope `alpha_q = (q + 1) / 2`.
#[inline]
pub fn matched_alpha(q: u64) -> u32 {
    assert!(q >= 3 && (q & 1) == 1, "Expected odd q >= 3, got {q}");
    q.div_ceil(2) as u32
}

/// Lookup table `v_0[y mod q]` in `1..=d_q`, or `-1` for depth-0 dead leaves.
pub fn v0_table(q: u64, c: i64) -> Vec<i32> {
    let d_q = ord_mod(2, q);
    let mut table = vec![-1i32; q as usize];
    let cm = c_mod_u128(c, q as u128);
    for v in 1..=d_q {
        let inv2v = inv_pow2_mod_odd(v, q as u128);
        let ym = mul_mod_u128(cm, inv2v, q as u128) as usize;
        table[ym] = v as i32;
    }
    table
}

/// Exact overflow-safe binomial coefficient `C(n, k)` in `u128`.
pub fn comb_u128(n: u32, k: u32) -> u128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    if k == 0 {
        return 1;
    }
    let mut num = 1u128;
    let mut den = 1u128;
    for i in 1..=k {
        let mut a = (n - k + i) as u128;
        let mut b = i as u128;
        let g1 = gcd_u128(a, den);
        a /= g1;
        den /= g1;
        let g2 = gcd_u128(num, b);
        num /= g2;
        b /= g2;
        num = num.checked_mul(a).expect("u128 overflow in comb_u128 num");
        den = den.checked_mul(b).expect("u128 overflow in comb_u128 den");
    }
    debug_assert_eq!(num % den, 0);
    num / den
}

/// Pearson `chi^2_{32}` against the uniform null over the 16 odd classes mod 32.
pub fn chi2_odd_mod32(bins: &[u128; 16]) -> Option<f64> {
    let total: u128 = bins.iter().sum();
    if total == 0 {
        return None;
    }
    let exp = (total as f64) / 16.0;
    let mut acc = 0.0f64;
    for &cnt in bins {
        let diff = (cnt as f64) - exp;
        acc += (diff * diff) / exp;
    }
    Some(acc)
}

/// Pure-std OLS slope of `log(y)` against `log(x)`.
pub fn ols_log_log_slope(xs: &[f64], ys: &[f64]) -> f64 {
    assert!(
        xs.len() == ys.len() && xs.len() >= 2,
        "Need at least two paired positive observations for OLS"
    );
    let n = xs.len() as f64;
    let lx: Vec<f64> = xs.iter().map(|v| v.ln()).collect();
    let ly: Vec<f64> = ys.iter().map(|v| v.ln()).collect();
    let mx: f64 = lx.iter().sum::<f64>() / n;
    let my: f64 = ly.iter().sum::<f64>() / n;
    let mut num = 0.0f64;
    let mut den = 0.0f64;
    for (&a, &b) in lx.iter().zip(ly.iter()) {
        let da = a - mx;
        num += da * (b - my);
        den += da * da;
    }
    assert!(den != 0.0, "Degenerate x-values in OLS");
    num / den
}
