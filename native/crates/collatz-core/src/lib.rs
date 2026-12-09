//! Exact arithmetic primitives and packed bitsets for `collatz-lab` (zero external dependencies).

/// Apply one accelerated Terras step `T(n)` with checked `u128` arithmetic.
#[inline]
pub fn step_terras_u128(n: u128) -> u128 {
    if (n & 1) == 0 {
        n >> 1
    } else {
        let raised = n
            .checked_mul(3)
            .and_then(|v| v.checked_add(1))
            .expect("u128 overflow in step_terras_u128");
        raised >> 1
    }
}

/// Apply one accelerated Terras step `T(n)` returning `None` if `(3n + 1)` would overflow `u64`.
#[inline]
pub fn step_terras_u64_checked(n: u64) -> Option<u64> {
    if (n & 1) == 0 {
        Some(n >> 1)
    } else if n <= (u64::MAX - 1) / 3 {
        Some((3 * n + 1) >> 1)
    } else {
        None
    }
}

/// Compute exact `3^e` in `u128` (`e <= 80`).
pub fn pow3_u128(e: u32) -> u128 {
    assert!(e <= 80, "3^{e} overflows u128 (max supported exponent is 80)");
    let mut acc = 1u128;
    for _ in 0..e {
        acc = acc.checked_mul(3).expect("u128 overflow in pow3_u128");
    }
    acc
}

/// Compute exact `3^e` in `u64` (`e <= 40`).
pub fn pow3_u64(e: u32) -> u64 {
    assert!(e <= 40, "3^{e} overflows u64 (max supported exponent is 40)");
    let mut acc = 1u64;
    for _ in 0..e {
        acc = acc.checked_mul(3).expect("u64 overflow in pow3_u64");
    }
    acc
}

/// Compute `(a * b) % m` without overflowing `u128`.
#[inline]
pub fn mul_mod_u128(a: u128, b: u128, m: u128) -> u128 {
    assert!(m > 0, "Modulus must be positive");
    let mut x = a % m;
    let mut y = b % m;
    if let Some(prod) = x.checked_mul(y) {
        return prod % m;
    }
    let mut res = 0u128;
    while y > 0 {
        if (y & 1) == 1 {
            res = if res >= m - x { res - (m - x) } else { res + x };
        }
        y >>= 1;
        if y > 0 {
            x = if x >= m - x { x - (m - x) } else { x + x };
        }
    }
    res
}

/// Compute `(base^exp) % m` without overflowing `u128`.
pub fn pow_mod_u128(base: u128, mut exp: u64, m: u128) -> u128 {
    assert!(m > 0, "Modulus must be positive");
    if m == 1 {
        return 0;
    }
    let mut acc = 1u128;
    let mut cur = base % m;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = mul_mod_u128(acc, cur, m);
        }
        exp >>= 1;
        if exp > 0 {
            cur = mul_mod_u128(cur, cur, m);
        }
    }
    acc
}

/// Compute `(2^j)^(-1) mod 3^e` using `2^(-1) = (3^e + 1) / 2`.
pub fn inv2_pow_mod_pow3_u128(j: u32, mod3: u128) -> u128 {
    if mod3 <= 1 {
        return 0;
    }
    assert!(mod3 % 2 == 1 && mod3 <= u128::MAX - 1, "mod3 must be odd and < u128::MAX");
    let inv2 = (mod3 + 1) >> 1;
    pow_mod_u128(inv2, j as u64, mod3)
}

/// Exact GCD of two `u128` integers.
#[inline]
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Packed `u64` bitset for residue classes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitSet {
    words: Vec<u64>,
    len: usize,
}

impl BitSet {
    /// Allocate a zero-initialized bitset of `len` bits.
    pub fn new_zeros(len: usize) -> Self {
        let n_words = len.div_ceil(64);
        Self {
            words: vec![0u64; n_words],
            len,
        }
    }

    /// Return the total bit capacity.
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Return true if capacity is zero.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Read bit at `idx`.
    #[inline]
    pub fn get(&self, idx: usize) -> bool {
        debug_assert!(idx < self.len);
        let w = self.words[idx >> 6];
        ((w >> (idx & 63)) & 1) != 0
    }

    /// Set bit at `idx` to 1, returning `true` if the bit transitioned from 0 to 1.
    #[inline]
    pub fn set(&mut self, idx: usize) -> bool {
        debug_assert!(idx < self.len);
        let word_idx = idx >> 6;
        let mask = 1u64 << (idx & 63);
        let prev = self.words[word_idx];
        if (prev & mask) != 0 {
            false
        } else {
            self.words[word_idx] = prev | mask;
            true
        }
    }

    /// Count all set bits cleanly.
    pub fn count_ones(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    /// Heap size in bytes.
    pub fn memory_bytes(&self) -> usize {
        self.words.len() * std::mem::size_of::<u64>()
    }

    /// Underlying packed `u64` words slice.
    #[inline]
    pub fn words(&self) -> &[u64] {
        &self.words
    }

    /// Mutable underlying packed `u64` words slice (crate-internal to preserve clean tail invariant).
    #[inline]
    fn words_mut(&mut self) -> &mut [u64] {
        &mut self.words
    }

    /// Clear all bits to zero without reallocating.
    pub fn clear(&mut self) {
        self.words.fill(0);
    }
}

/// OR a contiguous range of `bit_len` bits from `src[src_start..]` into `dst[dst_start..]`.
#[inline]
fn or_copy_bits(
    src: &[u64],
    dst: &mut [u64],
    src_start: usize,
    dst_start: usize,
    bit_len: usize,
) {
    let mut pos = 0usize;
    while pos < bit_len {
        let take = (bit_len - pos).min(64);
        let s_idx = src_start + pos;
        let sw = s_idx >> 6;
        let sb = s_idx & 63;
        let mut chunk = src[sw] >> sb;
        if sb != 0 && take > 64 - sb {
            chunk |= src[sw + 1] << (64 - sb);
        }
        if take < 64 {
            chunk &= (1u64 << take) - 1;
        }
        if chunk != 0 {
            let d_idx = dst_start + pos;
            let dw = d_idx >> 6;
            let db = d_idx & 63;
            dst[dw] |= chunk << db;
            if db != 0 {
                let hi = chunk >> (64 - db);
                if hi != 0 {
                    dst[dw + 1] |= hi;
                }
            }
        }
        pos += take;
    }
}

/// Set `dst[(r + shift) % modulus] |= src[r]` for all `0 <= r < modulus` using word-level ops.
pub fn or_rotate_add_mod(src: &BitSet, dst: &mut BitSet, shift: usize, modulus: usize) {
    assert_eq!(src.len(), modulus, "src length must match modulus");
    assert_eq!(dst.len(), modulus, "dst length must match modulus");
    if modulus == 0 {
        return;
    }
    let s = shift % modulus;
    if s == 0 {
        for (d, &v) in dst.words_mut().iter_mut().zip(src.words().iter()) {
            *d |= v;
        }
        return;
    }
    let len1 = modulus - s;
    or_copy_bits(src.words(), dst.words_mut(), 0, s, len1);
    or_copy_bits(src.words(), dst.words_mut(), len1, 0, s);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_terras_and_checked_overflow() {
        assert_eq!(step_terras_u128(27), 41);
        assert_eq!(step_terras_u128(41), 62);
        assert_eq!(step_terras_u128(62), 31);
        assert_eq!(step_terras_u64_checked(u64::MAX), None);
        assert_eq!(step_terras_u64_checked(u64::MAX - 1), Some((u64::MAX - 1) / 2));
    }

    #[test]
    fn test_mul_mod_u128_beyond_64_bits() {
        let m = pow3_u128(45);
        assert!(m > u64::MAX as u128);
        let a = m - 123_456_789_012_345_u128;
        let b = m - 987_654_321_098_765_u128;
        // (-x) * (-y) == x * y mod m
        assert_eq!(mul_mod_u128(a, b, m), (123_456_789_012_345_u128 * 987_654_321_098_765_u128) % m);
    }

    #[test]
    fn test_inv2_pow_mod_pow3() {
        for e in 1..=25 {
            let m = pow3_u128(e);
            for j in [0u32, 1, 5, 19, 40] {
                let inv = inv2_pow_mod_pow3_u128(j, m);
                let prod = mul_mod_u128(1u128 << j, inv, m);
                assert_eq!(prod, 1 % m);
            }
        }
    }

    #[test]
    fn test_bitset_ops() {
        let mut bs = BitSet::new_zeros(200);
        assert!(!bs.get(199));
        assert!(bs.set(199));
        assert!(!bs.set(199));
        assert!(bs.set(0));
        assert!(bs.set(64));
        assert_eq!(bs.count_ones(), 3);
    }

    #[test]
    fn test_or_rotate_add_mod_exhaustive_boundaries() {
        for &m in &[1usize, 5, 63, 64, 65, 127, 128, 129, 295] {
            let mut src = BitSet::new_zeros(m);
            for i in (0..m).step_by(3) {
                src.set(i);
            }
            if m > 1 {
                src.set(m - 1);
            }
            let step = if m <= 130 { 1 } else { 7 };
            for shift in (0..m).step_by(step) {
                let mut dst = BitSet::new_zeros(m);
                let mut expected = BitSet::new_zeros(m);
                dst.set(0);
                expected.set(0);
                or_rotate_add_mod(&src, &mut dst, shift, m);
                for r in 0..m {
                    if src.get(r) {
                        expected.set((r + shift) % m);
                    }
                }
                assert_eq!(dst, expected, "Rotation mismatch at m={m}, shift={shift}");
            }
        }
    }
}
