//! Zero-dependency single-bridge ballot spectrum, Feshbach-Schur R-coupling,
//! and primitive synthetic (k, -m)-cylinder engine for H008.

use std::collections::{HashSet, VecDeque};
use std::f64::consts::PI;
use std::ops::{Add, Div, Mul, Sub};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use collatz_core::gcd_u128;

/// Minimal complex scalar over `f64` (zero external crates).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct C64 {
    pub re: f64,
    pub im: f64,
}

impl C64 {
    #[inline]
    pub const fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    #[inline]
    pub const fn zero() -> Self {
        Self { re: 0.0, im: 0.0 }
    }

    #[inline]
    pub const fn one() -> Self {
        Self { re: 1.0, im: 0.0 }
    }

    #[inline]
    pub fn from_polar(r: f64, theta: f64) -> Self {
        let (s, c) = theta.sin_cos();
        Self {
            re: r * c,
            im: r * s,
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
    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    #[inline]
    pub fn norm(self) -> f64 {
        self.re.hypot(self.im)
    }

    #[inline]
    pub fn scale(self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }

    /// Complex square root picking the principal branch.
    pub fn sqrt(self) -> Self {
        let r = self.norm();
        if r == 0.0 {
            return Self::zero();
        }
        let half_angle = 0.5 * self.im.atan2(self.re);
        Self::from_polar(r.sqrt(), half_angle)
    }
}

impl Add for C64 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self {
            re: self.re + rhs.re,
            im: self.im + rhs.im,
        }
    }
}

impl Sub for C64 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self {
            re: self.re - rhs.re,
            im: self.im - rhs.im,
        }
    }
}

impl Mul for C64 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Self {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }
}

impl Div for C64 {
    type Output = Self;
    #[inline]
    fn div(self, rhs: Self) -> Self {
        let den = rhs.norm_sq();
        Self {
            re: (self.re * rhs.re + self.im * rhs.im) / den,
            im: (self.im * rhs.re - self.re * rhs.im) / den,
        }
    }
}

/// Compact `f32` complex scalar (8 bytes) for DRAM-bandwidth-bound `O(d)` power iterations.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct C32 {
    pub re: f32,
    pub im: f32,
}

impl C32 {
    #[inline]
    pub const fn zero() -> Self {
        Self { re: 0.0, im: 0.0 }
    }
    #[inline]
    pub fn from_c64(z: C64) -> Self {
        Self {
            re: z.re as f32,
            im: z.im as f32,
        }
    }
}

/// Exact GCD of two `u64` integers.
#[inline]
pub fn gcd_u64(a: u64, b: u64) -> u64 {
    gcd_u128(a as u128, b as u128) as u64
}

/// Exact modular inverse `x^{-1} mod m` via extended Euclidean algorithm (`gcd(x, m) = 1`).
pub fn mod_inv_u64(x: u64, m: u64) -> u64 {
    assert!(m > 1, "Modulus must exceed 1");
    let (mut t, mut new_t) = (0i128, 1i128);
    let (mut r, mut new_r) = (m as i128, (x % m) as i128);
    while new_r != 0 {
        let q = r / new_r;
        (t, new_t) = (new_t, t - q * new_t);
        (r, new_r) = (new_r, r - q * new_r);
    }
    assert!(r == 1, "Expected gcd({x}, {m}) = 1, got {r}");
    if t < 0 {
        t += m as i128;
    }
    t as u64
}

/// Deterministic SplitMix64 PRNG step.
#[inline]
pub fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

#[inline]
pub fn splitmix64_unit_f64(state: &mut u64) -> f64 {
    let x = splitmix64(state);
    ((x >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
}

/// Compute `m_1 = floor(k / log_2 3) = max { m >= 0 : 3^m < 2^k }` using checked `u128`.
pub fn tight_m(k: u32) -> u32 {
    assert!((1..=80).contains(&k));
    let pow2 = 1u128 << k;
    let mut m = 0u32;
    let mut pow3 = 1u128;
    while let Some(next) = pow3.checked_mul(3) {
        if next < pow2 {
            pow3 = next;
            m += 1;
        } else {
            break;
        }
    }
    m
}

/// Compute exact `D_3(k, m) = 2^k - 3^m` in `u64` (`k <= 63`, checked `u128`).
pub fn d3_val(k: u32, m: u32) -> u64 {
    assert!(k <= 63);
    let p2 = 1u128 << k;
    let mut p3 = 1u128;
    for _ in 0..m {
        p3 = p3.checked_mul(3).expect("u128 overflow in d3_val");
    }
    assert!(p2 > p3, "2^{k} must exceed 3^{m}");
    u64::try_from(p2 - p3).expect("D_3(k, m) exceeds u64")
}

/// Exact `3^e` in `u128` (`e <= 80`).
#[inline]
pub fn pow3_u128(e: u32) -> u128 {
    collatz_core::pow3_u128(e)
}

/// Return true iff `x >= 1` is `{2, 3}`-smooth (`x = 2^u 3^w`).
#[inline]
pub fn is_smooth_2_3(mut x: usize) -> bool {
    if x == 0 {
        return false;
    }
    while (x & 1) == 0 {
        x >>= 1;
    }
    while x % 3 == 0 {
        x /= 3;
    }
    x == 1
}

/// Primality check for `u64`.
pub fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n % 2 == 0 {
        return n == 2;
    }
    if n % 3 == 0 {
        return n == 3;
    }
    let mut d = 5u64;
    while d.saturating_mul(d) <= n {
        if n % d == 0 || n % (d + 2) == 0 {
            return false;
        }
        d += 6;
    }
    true
}

/// Degree-2 shift operator `(1 - theta) U_0 + theta e^{-i phi} diag(phases) U_1`.
#[derive(Clone, Debug)]
pub struct ShiftOp {
    pub n: usize,
    pub j0: Vec<u32>,
    pub j1: Vec<u32>,
    pub phases: Vec<C64>,
}

impl ShiftOp {
    #[inline]
    pub fn dim(&self) -> usize {
        self.n
    }

    /// Build dense `m x m` matrix (optionally restricted to `active_indices` for `A_RR`).
    pub fn dense_matrix(
        &self,
        theta: f64,
        phi: f64,
        active_indices: Option<&[u32]>,
    ) -> Vec<Vec<C64>> {
        let c0 = 1.0 - theta;
        let rot1 = C64::from_polar(theta, -phi);
        match active_indices {
            None => {
                let n = self.n;
                let mut mat = vec![vec![C64::zero(); n]; n];
                for i in 0..n {
                    let row = &mut mat[i];
                    let j0 = self.j0[i] as usize;
                    let j1 = self.j1[i] as usize;
                    row[j0] = row[j0] + C64::new(c0, 0.0);
                    row[j1] = row[j1] + self.phases[i] * rot1;
                }
                mat
            }
            Some(act) => {
                let mut map = vec![u32::MAX; self.n];
                for (local_idx, &orig_idx) in act.iter().enumerate() {
                    map[orig_idx as usize] = local_idx as u32;
                }
                let m = act.len();
                let mut mat = vec![vec![C64::zero(); m]; m];
                for (r, &orig_i) in act.iter().enumerate() {
                    let i = orig_i as usize;
                    let c0_idx = map[self.j0[i] as usize];
                    if c0_idx != u32::MAX {
                        mat[r][c0_idx as usize] = mat[r][c0_idx as usize] + C64::new(c0, 0.0);
                    }
                    let c1_idx = map[self.j1[i] as usize];
                    if c1_idx != u32::MAX {
                        mat[r][c1_idx as usize] =
                            mat[r][c1_idx as usize] + self.phases[i] * rot1;
                    }
                }
                mat
            }
        }
    }

    /// Full sparse matvec `out = A v`.
    pub fn matvec(&self, theta: f64, phi: f64, v: &[C64], out: &mut [C64]) {
        let c0 = 1.0 - theta;
        let rot1 = C64::from_polar(theta, -phi);
        let n = self.n;
        assert_eq!(v.len(), n);
        assert_eq!(out.len(), n);
        for i in 0..n {
            // SAFETY: `j0[i], j1[i] < n` enforced at construction; lengths asserted above.
            let v0 = unsafe { *v.get_unchecked(*self.j0.get_unchecked(i) as usize) };
            let v1 = unsafe { *v.get_unchecked(*self.j1.get_unchecked(i) as usize) };
            let ph = unsafe { *self.phases.get_unchecked(i) } * rot1;
            unsafe {
                *out.get_unchecked_mut(i) = C64::new(
                    c0 * v0.re + ph.re * v1.re - ph.im * v1.im,
                    c0 * v0.im + ph.re * v1.im + ph.im * v1.re,
                );
            }
        }
    }

    /// Masked sparse matvec `out = P_R A P_R v` (caller guarantees `v` is 0 on `B_k`).
    pub fn matvec_active(&self, theta: f64, phi: f64, active_indices: &[u32], v: &[C64], out: &mut [C64]) {
        let c0 = 1.0 - theta;
        let rot1 = C64::from_polar(theta, -phi);
        assert_eq!(v.len(), self.n);
        assert_eq!(out.len(), self.n);
        out.fill(C64::zero());
        for &idx_u32 in active_indices {
            let i = idx_u32 as usize;
            let v0 = unsafe { *v.get_unchecked(*self.j0.get_unchecked(i) as usize) };
            let v1 = unsafe { *v.get_unchecked(*self.j1.get_unchecked(i) as usize) };
            let ph = unsafe { *self.phases.get_unchecked(i) } * rot1;
            unsafe {
                *out.get_unchecked_mut(i) = C64::new(
                    c0 * v0.re + ph.re * v1.re - ph.im * v1.im,
                    c0 * v0.im + ph.re * v1.im + ph.im * v1.re,
                );
            }
        }
    }
}

/// Compact primitive-subspace Collatz operator `A_{theta, phi}|_{W_prim(d)}`.
#[derive(Clone, Debug)]
pub struct PrimOp {
    pub d: usize,
    pub a: u64,
    pub z_vals: Vec<u32>,
    pub in_smooth_s5: Vec<bool>,
    pub shift: ShiftOp,
}

impl PrimOp {
    /// Build compact primitive-subspace operator for odd `d >= 3` with `gcd(d, 2*a) == 1`.
    /// Uses a fast prime-factor sieve so construction on `d ~ 6.8M` completes in milliseconds.
    pub fn new(d: usize, a: u64) -> Self {
        let d64 = d as u64;
        assert!(d >= 3 && d64 % 2 == 1 && gcd_u64(d64, 2 * a) == 1);

        // Sieve out multiples of prime factors of `d` to identify `(Z/dZ)^*` in O(d log log d).
        let mut is_coprime = vec![true; d];
        is_coprime[0] = false;
        let mut rem = d64;
        let mut p = 3u64;
        while p.saturating_mul(p) <= rem {
            if rem % p == 0 {
                while rem % p == 0 {
                    rem /= p;
                }
                let p_us = p as usize;
                let mut m = p_us;
                while m < d {
                    is_coprime[m] = false;
                    m += p_us;
                }
            }
            p += 2;
        }
        if rem > 1 && (rem as usize) < d {
            let p_us = rem as usize;
            let mut m = p_us;
            while m < d {
                is_coprime[m] = false;
                m += p_us;
            }
        }

        // Order even residues before odd residues so j0 and j1 form monotonic sequential streams.
        let mut even_z = Vec::new();
        let mut odd_z = Vec::new();
        for z in 1..d {
            if is_coprime[z] {
                if (z & 1) == 0 {
                    even_z.push(z as u32);
                } else {
                    odd_z.push(z as u32);
                }
            }
        }
        let mut z_vals = even_z;
        z_vals.extend_from_slice(&odd_z);

        let n = z_vals.len();
        let mut z_to_idx = vec![u32::MAX; d];
        for (idx, &z) in z_vals.iter().enumerate() {
            z_to_idx[z as usize] = idx as u32;
        }

        let inv2 = mod_inv_u64(2, d64) as u128;
        let inv2a = (inv2 * (a as u128)) % (d as u128);
        let d_u128 = d as u128;
        let two_pi_over_d = 2.0 * PI / (d as f64);

        let mut j0 = Vec::with_capacity(n);
        let mut j1 = Vec::with_capacity(n);
        let mut phases = Vec::with_capacity(n);
        let mut in_smooth_s5 = Vec::with_capacity(n);

        for &z_u32 in &z_vals {
            let z = z_u32 as usize;
            let r0 = ((inv2 * (z as u128)) % d_u128) as usize;
            let r1 = ((inv2a * (z as u128)) % d_u128) as usize;
            let idx0 = z_to_idx[r0];
            let idx1 = z_to_idx[r1];
            debug_assert!(idx0 != u32::MAX && idx1 != u32::MAX);
            j0.push(idx0);
            j1.push(idx1);
            phases.push(C64::from_polar(1.0, two_pi_over_d * (r0 as f64)));
            let bal = z.min(d - z);
            in_smooth_s5.push(bal * 5 < d && is_smooth_2_3(bal));
        }

        Self {
            d,
            a,
            z_vals,
            in_smooth_s5,
            shift: ShiftOp { n, j0, j1, phases },
        }
    }

    #[inline]
    pub fn dim(&self) -> usize {
        self.shift.n
    }

    /// Map a subset of residues `B_k` onto `(in_bk_mask, r_indices)` over `0..self.dim()`.
    pub fn bk_mask_and_r_indices(&self, bk_residues: &[usize]) -> (Vec<bool>, Vec<u32>) {
        let bk_set: HashSet<u32> = bk_residues.iter().map(|&z| z as u32).collect();
        let n = self.dim();
        let mut in_bk = vec![false; n];
        let mut r_indices = Vec::with_capacity(n.saturating_sub(bk_residues.len()));
        for (idx, &z) in self.z_vals.iter().enumerate() {
            if bk_set.contains(&z) {
                in_bk[idx] = true;
            } else {
                r_indices.push(idx as u32);
            }
        }
        (in_bk, r_indices)
    }
}

/// Exact `|H_d|` for `H_d = <2, 3> <= (Z/dZ)^*` via BFS.
pub fn subgroup_hd_order(d: usize, a: u64) -> usize {
    let mut in_hd = vec![false; d];
    let mut q = VecDeque::new();
    in_hd[1] = true;
    q.push_back(1usize);
    let mut order = 0usize;
    while let Some(u) = q.pop_front() {
        order += 1;
        for g in [2usize, a as usize] {
            let nxt = ((u as u128 * g as u128) % (d as u128)) as usize;
            if !in_hd[nxt] {
                in_hd[nxt] = true;
                q.push_back(nxt);
            }
        }
    }
    order
}

/// Single-bridge ballot construction `B_k = B_0(k) \cup {b_1, ..., b_{c-1}}` and structural audit.
#[derive(Clone, Debug)]
pub struct BallotBridge {
    pub k: u32,
    pub m: u32,
    pub d: usize,
    pub c_bridge: usize,
    pub bk_residues: Vec<usize>,
    pub b_size: usize,
    pub disjoint: bool,
    pub zero_back_edges: bool,
    pub disjoint_and_clean: bool,
    pub bk_valid: bool,
    pub unique_odd_v_star: bool,
}

/// Compute `c_k = ceil(log2(9 k / 2))` for loose `d_k` (Theorem 1).
#[inline]
pub fn c_bridge_loose(k: u32) -> usize {
    ((9.0 * (k as f64) / 2.0).log2().ceil() as usize).max(1)
}

/// Compute `c_k = ceil(log2(3 k / gamma))` for tight `d_k`.
#[inline]
pub fn c_bridge_tight(k: u32, d: u64) -> usize {
    let gamma = (d as f64) / ((1u128 << k) as f64);
    ((3.0 * (k as f64) / gamma).log2().ceil() as usize).max(1)
}

/// Build `B_k = B_0(k) \cup {b_1, ..., b_{c-1}}` and verify disjointness, unique odd exit,
/// and zero bridge back-edges.
pub fn build_ballot_bridge(
    k: u32,
    m: u32,
    d: usize,
    c_bridge: usize,
    strict_lt_m: bool,
) -> BallotBridge {
    let invalid = BallotBridge {
        k,
        m,
        d,
        c_bridge,
        bk_residues: Vec::new(),
        b_size: 0,
        disjoint: false,
        zero_back_edges: false,
        disjoint_and_clean: false,
        bk_valid: false,
        unique_odd_v_star: false,
    };

    if c_bridge == 0 || k < 2 {
        return invalid;
    }
    let m_us = m as usize;
    let k_us = k as usize;
    if strict_lt_m {
        if c_bridge >= m_us {
            return invalid;
        }
    } else if c_bridge > m_us {
        return invalid;
    }
    if c_bridge > k_us {
        return invalid;
    }

    let d_u128 = d as u128;
    let d64 = d as u64;
    if gcd_u64(d64, 6) != 1 {
        return invalid;
    }

    let max_t = k_us - c_bridge;
    let max_w = m_us - c_bridge;
    let max_tw = k_us - m_us;

    let mut b0_set = HashSet::new();
    let mut b0_vec = Vec::new();
    let mut odd_count = 0usize;
    let mut v_star_present = false;
    let v_star_exact = pow3_u128(max_w as u32);
    let mut all_in_range = true;

    for t in 0..=max_t {
        let pow2_t = 1u128 << t;
        let pow2_rem = 1u128 << (max_t - t);
        let w_cap = max_w.min(t);
        for w in 0..=w_cap {
            if t - w > max_tw {
                continue;
            }
            let pow3_w = pow3_u128(w as u32);
            if pow3_w > pow2_t {
                break;
            }
            let val = pow2_rem
                .checked_mul(pow3_w)
                .expect("u128 overflow in B_0(k) construction");
            if val == 0 || val >= d_u128 {
                all_in_range = false;
            }
            let z = (val % d_u128) as usize;
            if (z & 1) == 1 {
                odd_count += 1;
            }
            if val == v_star_exact {
                v_star_present = true;
            }
            if b0_set.insert(z) {
                b0_vec.push(z);
            }
        }
    }

    let v_star = (v_star_exact % d_u128) as usize;
    let z_star = ((1u128 << max_t) % d_u128) as usize;
    let unique_odd_v_star =
        all_in_range && odd_count == 1 && v_star_present && b0_set.contains(&z_star);

    let inv2 = mod_inv_u64(2, d64) as u128;
    let inv2_mul3 = (inv2 * 3) % d_u128;
    let mut bridge = Vec::with_capacity(c_bridge - 1);
    let mut bridge_set = HashSet::with_capacity(c_bridge - 1);
    let mut cur = v_star as u128;
    let mut disjoint_bridge = true;
    for _ in 1..c_bridge {
        cur = (cur * inv2_mul3) % d_u128;
        let b_j = cur as usize;
        if b0_set.contains(&b_j) || !bridge_set.insert(b_j) {
            disjoint_bridge = false;
        }
        bridge.push(b_j);
    }

    // Verify end of bridge lands at z_star.
    let end_step1 = ((cur * inv2_mul3) % d_u128) as usize;
    let bridge_lands = end_step1 == z_star;
    let disjoint = unique_odd_v_star && disjoint_bridge && bridge_lands;

    let mut bk_set = b0_set.clone();
    for &b_j in &bridge {
        bk_set.insert(b_j);
    }

    // Check zero 0-step back-edges from v_* or b_j into B_k, and zero 1-step shortcuts from b_j.
    let mut zero_back_edges = true;
    let v_star_s0 = ((v_star as u128 * inv2) % d_u128) as usize;
    if bk_set.contains(&v_star_s0) {
        zero_back_edges = false;
    }
    if c_bridge == 1 {
        // v_* -> z_* directly; check v_*'s 1-step only lands at z_*.
        if end_step1 != z_star {
            zero_back_edges = false;
        }
    } else {
        // Check v_* -> b_1 (and no other B_k target is hit since step1 is deterministic).
        for (idx, &b_j) in bridge.iter().enumerate() {
            let s0 = ((b_j as u128 * inv2) % d_u128) as usize;
            let s1 = ((b_j as u128 * inv2_mul3) % d_u128) as usize;
            if bk_set.contains(&s0) {
                zero_back_edges = false;
            }
            let expected_s1 = if idx + 1 < bridge.len() {
                bridge[idx + 1]
            } else {
                z_star
            };
            if bk_set.contains(&s1) && s1 != expected_s1 {
                zero_back_edges = false;
            }
        }
    }

    let mut bk_residues = b0_vec;
    for b_j in bridge {
        if !b0_set.contains(&b_j) {
            bk_residues.push(b_j);
        }
    }
    let b_size = bk_residues.len();
    let disjoint_and_clean = disjoint && zero_back_edges;

    BallotBridge {
        k,
        m,
        d,
        c_bridge,
        bk_residues,
        b_size,
        disjoint,
        zero_back_edges,
        disjoint_and_clean,
        bk_valid: disjoint_and_clean,
        unique_odd_v_star,
    }
}

/// Exact `O(k^2)` dynamic program computing `rho(A_{BB})` inside `B_0(k)` + single bridge.
pub fn rho_abb_dp(k: u32, m: u32, d: usize, c_bridge: usize, theta: f64) -> f64 {
    let k_us = k as usize;
    let m_us = m as usize;
    assert!(c_bridge >= 1 && c_bridge <= m_us && k_us >= m_us);
    let max_t = k_us - c_bridge;
    let max_w = m_us - c_bridge;
    let max_tw = k_us - m_us;
    let d_u128 = d as u128;
    let two_pi_over_d = 2.0 * PI / (d as f64);
    let c0 = 1.0 - theta;

    let mut cur = vec![C64::zero(); max_w + 1];
    let mut nxt = vec![C64::zero(); max_w + 1];
    cur[0] = C64::one();

    for t in 0..max_t {
        nxt.fill(C64::zero());
        let pow2_rem_half = 1u128 << (max_t - t - 1);
        let pow2_next = 1u128 << (t + 1);
        let w_cap = max_w.min(t);
        for w in 0..=w_cap {
            let val = cur[w];
            if val.re == 0.0 && val.im == 0.0 {
                continue;
            }
            if (t + 1) - w <= max_tw {
                nxt[w] = nxt[w] + val.scale(c0);
            }
            if w + 1 <= max_w {
                let pow3_next = pow3_u128((w + 1) as u32);
                if pow3_next <= pow2_next {
                    let pow3_w = pow3_u128(w as u32);
                    let half_z = ((pow2_rem_half * pow3_w) % d_u128) as f64;
                    let ph = C64::from_polar(theta, two_pi_over_d * half_z);
                    nxt[w + 1] = nxt[w + 1] + val * ph;
                }
            }
        }
        std::mem::swap(&mut cur, &mut nxt);
    }

    let mu_abs = cur[max_w].norm() * theta.powi(c_bridge as i32);
    mu_abs.powf(1.0 / (k as f64))
}

#[inline]
fn vec_norm(v: &[C64]) -> f64 {
    v.iter().map(|x| x.norm_sq()).sum::<f64>().sqrt()
}

#[inline]
fn dot_conj(a: &[C64], b: &[C64]) -> C64 {
    let mut re = 0.0f64;
    let mut im = 0.0f64;
    for (x, y) in a.iter().zip(b.iter()) {
        re += x.re * y.re + x.im * y.im;
        im += x.re * y.im - x.im * y.re;
    }
    C64::new(re, im)
}

/// Zero-dependency complex upper-Hessenberg QR eigensolver with Wilkinson shift.
pub fn complex_eigenvalues(mat: &[Vec<C64>]) -> Vec<C64> {
    let n = mat.len();
    if n == 0 {
        return Vec::new();
    }
    if n == 1 {
        return vec![mat[0][0]];
    }
    let mut h = mat.to_vec();
    for k in 0..n.saturating_sub(2) {
        let mut norm_sq = 0.0f64;
        for row in &h[(k + 1)..n] {
            norm_sq += row[k].norm_sq();
        }
        if norm_sq <= 1e-30 {
            continue;
        }
        let mut x: Vec<C64> = (k + 1..n).map(|i| h[i][k]).collect();
        let x0_norm = x[0].norm();
        let alpha = if x0_norm > 0.0 {
            C64::new(x[0].re / x0_norm, x[0].im / x0_norm).scale(norm_sq.sqrt())
        } else {
            C64::new(norm_sq.sqrt(), 0.0)
        };
        x[0] = x[0] + alpha;
        let v_norm = vec_norm(&x);
        if v_norm < 1e-15 {
            continue;
        }
        for v_i in &mut x {
            *v_i = v_i.scale(1.0 / v_norm);
        }
        for j in k..n {
            let mut s = C64::zero();
            for (idx, row) in h[(k + 1)..n].iter().enumerate() {
                s = s + x[idx].conj() * row[j];
            }
            let two_s = s.scale(2.0);
            for (idx, row) in h[(k + 1)..n].iter_mut().enumerate() {
                row[j] = row[j] - x[idx] * two_s;
            }
        }
        for row in &mut h {
            let mut s = C64::zero();
            for (idx, v_i) in x.iter().enumerate() {
                s = s + row[k + 1 + idx] * (*v_i);
            }
            let two_s = s.scale(2.0);
            for (idx, v_i) in x.iter().enumerate() {
                row[k + 1 + idx] = row[k + 1 + idx] - two_s * v_i.conj();
            }
        }
    }

    let mut eigs = Vec::with_capacity(n);
    let mut m = n;
    let mut iter_count = 0usize;
    while m > 0 {
        if m == 1 {
            eigs.push(h[0][0]);
            break;
        }
        if m == 2 {
            let tr = h[0][0] + h[1][1];
            let det = h[0][0] * h[1][1] - h[0][1] * h[1][0];
            let disc = (tr * tr - det.scale(4.0)).sqrt();
            eigs.push((tr + disc).scale(0.5));
            eigs.push((tr - disc).scale(0.5));
            break;
        }
        let mut l = m - 1;
        while l > 0 {
            let scale = h[l - 1][l - 1].norm() + h[l][l].norm();
            let tol = 1e-14 * scale.max(1e-15);
            if h[l][l - 1].norm() <= tol {
                h[l][l - 1] = C64::zero();
                break;
            }
            l -= 1;
        }
        if l == m - 1 {
            eigs.push(h[m - 1][m - 1]);
            m -= 1;
            iter_count = 0;
            continue;
        }
        if l == m - 2 {
            let a11 = h[m - 2][m - 2];
            let a12 = h[m - 2][m - 1];
            let a21 = h[m - 1][m - 2];
            let a22 = h[m - 1][m - 1];
            let tr = a11 + a22;
            let det = a11 * a22 - a12 * a21;
            let disc = (tr * tr - det.scale(4.0)).sqrt();
            eigs.push((tr + disc).scale(0.5));
            eigs.push((tr - disc).scale(0.5));
            m -= 2;
            iter_count = 0;
            continue;
        }
        iter_count += 1;
        if iter_count > 120 * m {
            for idx in 0..m {
                eigs.push(h[idx][idx]);
            }
            break;
        }
        let shift = if iter_count % 12 == 0 {
            let s = h[m - 1][m - 2].norm() + h[m - 2][m - 3].norm();
            C64::from_polar(s, 0.71 * (iter_count as f64))
        } else {
            let a11 = h[m - 2][m - 2];
            let a12 = h[m - 2][m - 1];
            let a21 = h[m - 1][m - 2];
            let a22 = h[m - 1][m - 1];
            let tr = a11 + a22;
            let det = a11 * a22 - a12 * a21;
            let disc = (tr * tr - det.scale(4.0)).sqrt();
            let l1 = (tr + disc).scale(0.5);
            let l2 = (tr - disc).scale(0.5);
            if (l1 - a22).norm_sq() <= (l2 - a22).norm_sq() {
                l1
            } else {
                l2
            }
        };

        for idx in l..m {
            h[idx][idx] = h[idx][idx] - shift;
        }
        let mut p_vec = Vec::with_capacity(m - 1 - l);
        let mut q_vec = Vec::with_capacity(m - 1 - l);
        for k in l..(m - 1) {
            let a = h[k][k];
            let b = h[k + 1][k];
            let r = a.norm().hypot(b.norm());
            if r == 0.0 {
                p_vec.push(C64::one());
                q_vec.push(C64::zero());
                continue;
            }
            let p = a.scale(1.0 / r);
            let q = b.scale(1.0 / r);
            p_vec.push(p);
            q_vec.push(q);
            for j in k..m {
                let x = h[k][j];
                let y = h[k + 1][j];
                h[k][j] = p.conj() * x + q.conj() * y;
                h[k + 1][j] = C64::zero() - q * x + p * y;
            }
        }
        for k in l..(m - 1) {
            let p = p_vec[k - l];
            let q = q_vec[k - l];
            let row_end = (k + 3).min(m);
            for i in l..row_end {
                let x = h[i][k];
                let y = h[i][k + 1];
                h[i][k] = x * p + y * q;
                h[i][k + 1] = C64::zero() - x * q.conj() + y * p.conj();
            }
        }
        for idx in l..m {
            h[idx][idx] = h[idx][idx] + shift;
        }
    }
    eigs
}

fn solve_shifted_linear(mat: &[Vec<C64>], shift: C64, rhs: &[C64]) -> Option<Vec<C64>> {
    let n = mat.len();
    let mut a = mat.to_vec();
    for i in 0..n {
        a[i][i] = a[i][i] - shift;
    }
    let mut b = rhs.to_vec();
    for col in 0..n {
        let mut piv = col;
        let mut best = a[col][col].norm_sq();
        for row in (col + 1)..n {
            let val = a[row][col].norm_sq();
            if val > best {
                best = val;
                piv = row;
            }
        }
        if best < 1e-36 {
            return None;
        }
        if piv != col {
            a.swap(col, piv);
            b.swap(col, piv);
        }
        let diag = a[col][col];
        for row in (col + 1)..n {
            let factor = a[row][col] / diag;
            a[row][col] = C64::zero();
            for j in (col + 1)..n {
                a[row][j] = a[row][j] - factor * a[col][j];
            }
            b[row] = b[row] - factor * b[col];
        }
    }
    let mut x = vec![C64::zero(); n];
    for row in (0..n).rev() {
        let mut s = b[row];
        for j in (row + 1)..n {
            s = s - a[row][j] * x[j];
        }
        x[row] = s / a[row][row];
    }
    Some(x)
}

/// Return dominant eigenpair `(lam, eigenvector)` of dense `m x m` matrix `H`.
pub fn dominant_eigenpair_small(h: &[Vec<C64>]) -> (C64, Vec<C64>) {
    let m = h.len();
    let eigs = complex_eigenvalues(h);
    let mut best_lam = eigs[0];
    let mut best_abs = best_lam.norm_sq();
    for &lam in &eigs[1..] {
        if lam.norm_sq() > best_abs {
            best_abs = lam.norm_sq();
            best_lam = lam;
        }
    }
    let mut y: Vec<C64> = (0..m)
        .map(|i| C64::from_polar(1.0 / ((i + 1) as f64), 0.37 * (i as f64)))
        .collect();
    let nrm0 = vec_norm(&y);
    for yi in &mut y {
        *yi = yi.scale(1.0 / nrm0);
    }
    for step in 0..4 {
        let eps = 1e-11 * (best_lam.norm().max(1.0)) * (0.1f64.powi(step.min(2)));
        let shift = best_lam + C64::new(eps, 0.3 * eps);
        if let Some(mut next_y) = solve_shifted_linear(h, shift, &y) {
            let nrm = vec_norm(&next_y);
            if nrm > 0.0 && nrm.is_finite() {
                for yi in &mut next_y {
                    *yi = yi.scale(1.0 / nrm);
                }
                y = next_y;
            }
        } else {
            break;
        }
    }
    (best_lam, y)
}

#[derive(Clone, Debug)]
pub struct SpectralResult {
    pub abs_lambda: f64,
    pub residual: Option<f64>,
    pub conv_delta: f64,
}

/// Exact dense Hessenberg QR spectral radius and dominant right eigenvector (`n <= 350`).
pub fn dense_qr_top_eigenpair(
    op: &ShiftOp,
    theta: f64,
    phi: f64,
    active_indices: Option<&[u32]>,
) -> (SpectralResult, Vec<C64>) {
    let mat = op.dense_matrix(theta, phi, active_indices);
    let (lam, v_sub) = dominant_eigenpair_small(&mat);
    let m = mat.len();
    let mut res_sq = 0.0f64;
    for r in 0..m {
        let mut av_r = C64::zero();
        for c in 0..m {
            av_r = av_r + mat[r][c] * v_sub[c];
        }
        res_sq += (av_r - lam * v_sub[r]).norm_sq();
    }
    let v_full = match active_indices {
        None => v_sub,
        Some(act) => {
            let mut full = vec![C64::zero(); op.n];
            for (&orig_i, &val) in act.iter().zip(v_sub.iter()) {
                full[orig_i as usize] = val;
            }
            full
        }
    };
    (
        SpectralResult {
            abs_lambda: lam.norm(),
            residual: Some(res_sq.sqrt()),
            conv_delta: 0.0,
        },
        v_full,
    )
}

/// Explicitly restarted Arnoldi targeting the dominant eigenpair (`350 < n <= 3500`).
pub fn arnoldi_top_eigenpair(
    op: &ShiftOp,
    theta: f64,
    phi: f64,
    active_indices: Option<&[u32]>,
    m_krylov: usize,
    restarts: usize,
) -> (SpectralResult, Vec<C64>) {
    let n = op.n;
    let sub_dim = active_indices.map_or(n, |a| a.len());
    assert!(sub_dim >= 1, "Empty subspace in arnoldi_top_eigenpair");
    let m = m_krylov.min(sub_dim);

    let mut v0 = vec![C64::zero(); n];
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    match active_indices {
        None => {
            for i in 0..n {
                let ang = 2.0 * PI * splitmix64_unit_f64(&mut seed);
                v0[i] = C64::from_polar(1.0, ang);
            }
        }
        Some(act) => {
            for &idx_u32 in act {
                let ang = 2.0 * PI * splitmix64_unit_f64(&mut seed);
                v0[idx_u32 as usize] = C64::from_polar(1.0, ang);
            }
        }
    }
    let nrm_init = vec_norm(&v0);
    for x in &mut v0 {
        *x = x.scale(1.0 / nrm_init);
    }

    let mut best_res = f64::INFINITY;
    let mut best_lam = C64::zero();
    let mut best_v = v0.clone();
    let mut w = vec![C64::zero(); n];

    for _ in 0..restarts {
        let mut q_basis: Vec<Vec<C64>> = Vec::with_capacity(m + 1);
        q_basis.push(v0.clone());
        let mut h_mat = vec![vec![C64::zero(); m]; m];
        let mut actual_m = m;
        for j in 0..m {
            match active_indices {
                None => op.matvec(theta, phi, &q_basis[j], &mut w),
                Some(act) => op.matvec_active(theta, phi, act, &q_basis[j], &mut w),
            }
            for _ in 0..2 {
                for i in 0..=j {
                    let h = dot_conj(&q_basis[i], &w);
                    h_mat[i][j] = h_mat[i][j] + h;
                    for (wi, &qi) in w.iter_mut().zip(q_basis[i].iter()) {
                        *wi = *wi - h * qi;
                    }
                }
            }
            let beta = vec_norm(&w);
            if beta < 1e-13 {
                actual_m = j + 1;
                break;
            }
            if j + 1 < m {
                h_mat[j + 1][j] = C64::new(beta, 0.0);
            }
            let inv_b = 1.0 / beta;
            q_basis.push(w.iter().map(|&x| x.scale(inv_b)).collect());
        }
        let h_sub: Vec<Vec<C64>> = h_mat[..actual_m]
            .iter()
            .map(|row| row[..actual_m].to_vec())
            .collect();
        let (dom_lam, y) = dominant_eigenpair_small(&h_sub);
        let mut v_next = vec![C64::zero(); n];
        for (idx, &yi) in y.iter().enumerate() {
            for (dst, &q_ij) in v_next.iter_mut().zip(q_basis[idx].iter()) {
                *dst = *dst + yi * q_ij;
            }
        }
        let nrm = vec_norm(&v_next);
        if nrm > 0.0 {
            for x in &mut v_next {
                *x = x.scale(1.0 / nrm);
            }
        }
        match active_indices {
            None => op.matvec(theta, phi, &v_next, &mut w),
            Some(act) => op.matvec_active(theta, phi, act, &v_next, &mut w),
        }
        let mut res_sq = 0.0f64;
        for (wi, &vi) in w.iter().zip(v_next.iter()) {
            res_sq += (*wi - dom_lam * vi).norm_sq();
        }
        let cur_res = res_sq.sqrt();
        if cur_res < best_res {
            best_res = cur_res;
            best_lam = dom_lam;
            best_v = v_next.clone();
            v0 = v_next;
        } else if best_res < 1e-7 && cur_res > best_res * 10.0 {
            break;
        } else {
            v0 = v_next;
        }
        if best_res < 1e-10 {
            break;
        }
    }

    (
        SpectralResult {
            abs_lambda: best_lam.norm(),
            residual: Some(best_res),
            conv_delta: 0.0,
        },
        best_v,
    )
}

/// Read-only shared slice access + disjoint per-index writes for `SpinBarrier` steps.
/// Never creates multi-threaded `&mut [T]` aliases.
struct SharedBufPtr(*mut C64);
unsafe impl Send for SharedBufPtr {}
unsafe impl Sync for SharedBufPtr {}
impl SharedBufPtr {
    #[inline]
    unsafe fn as_slice(&self, len: usize) -> &[C64] {
        std::slice::from_raw_parts(self.0, len)
    }
    #[inline]
    unsafe fn write_at(&self, idx: usize, val: C64) {
        self.0.add(idx).write(val);
    }
}

/// 64-byte aligned block of 16 `f32` values for non-temporal `_mm_stream_ps` buffers.
#[repr(C, align(64))]
#[derive(Clone, Copy)]
struct Align64([f32; 16]);

struct SharedF32Ptr(*mut f32);
unsafe impl Send for SharedF32Ptr {}
unsafe impl Sync for SharedF32Ptr {}
impl SharedF32Ptr {
    #[inline]
    unsafe fn as_slice(&self, len: usize) -> &[f32] {
        std::slice::from_raw_parts(self.0, len)
    }
    #[cfg(not(target_arch = "x86_64"))]
    #[inline]
    unsafe fn write_at(&self, idx: usize, val: f32) {
        self.0.add(idx).write(val);
    }
}

/// Low-latency generation-based spin barrier for `<= 8` threads.
struct SpinBarrier {
    n_threads: usize,
    count: AtomicUsize,
    gen: AtomicUsize,
}

impl SpinBarrier {
    fn new(n_threads: usize) -> Self {
        Self {
            n_threads,
            count: AtomicUsize::new(0),
            gen: AtomicUsize::new(0),
        }
    }

    #[inline]
    fn wait(&self) {
        let g = self.gen.load(Ordering::Acquire);
        let prev = self.count.fetch_add(1, Ordering::AcqRel);
        if prev + 1 == self.n_threads {
            self.count.store(0, Ordering::Release);
            self.gen.fetch_add(1, Ordering::Release);
        } else {
            let mut spins = 0u32;
            while self.gen.load(Ordering::Acquire) == g {
                spins = spins.wrapping_add(1);
                if spins < 4096 {
                    std::hint::spin_loop();
                } else {
                    std::thread::yield_now();
                }
            }
        }
    }
}

/// Initialize deterministic starting vector over `active_indices` (or all `0..n`).
fn init_power_vec(n: usize, active_indices: Option<&[u32]>) -> Vec<C64> {
    let mut v = vec![C64::zero(); n];
    let mut seed = 0xD1B5_4A32_D192_ED03u64;
    let mut norm_sq = 0.0f64;
    match active_indices {
        None => {
            for (i, slot) in v.iter_mut().enumerate() {
                let amp = if i < 64 { 2.0 } else { 0.5 };
                let ang = 2.0 * PI * splitmix64_unit_f64(&mut seed);
                let val = C64::from_polar(amp, ang);
                norm_sq += val.norm_sq();
                *slot = val;
            }
        }
        Some(act) => {
            for (pos, &idx_u32) in act.iter().enumerate() {
                let amp = if pos < 64 { 2.0 } else { 0.5 };
                let ang = 2.0 * PI * splitmix64_unit_f64(&mut seed);
                let val = C64::from_polar(amp, ang);
                norm_sq += val.norm_sq();
                v[idx_u32 as usize] = val;
            }
        }
    }
    let inv = 1.0 / norm_sq.sqrt();
    for x in &mut v {
        *x = x.scale(inv);
    }
    v
}

#[inline]
fn window_rate_from_logs(logs: &[f64]) -> (f64, f64) {
    let steps = logs.len();
    let mid = steps / 2;
    let tail = (steps - mid) / 2;
    let r1 = (logs[mid..(mid + tail)].iter().sum::<f64>() / (tail as f64)).exp();
    let r2 = (logs[(mid + tail)..steps].iter().sum::<f64>() / ((steps - mid - tail) as f64)).exp();
    (r2, (r2 - r1).abs())
}

/// Parallel `f64` power iteration for a single `(phi, phase_set)` returning `(SpectralResult, normalized v)`.
pub fn power_f64_single_parallel(
    op: &ShiftOp,
    theta: f64,
    phi: f64,
    custom_phases: Option<&[C64]>,
    active_indices: Option<&[u32]>,
    steps: usize,
    threads: usize,
) -> (SpectralResult, Vec<C64>) {
    assert!(steps >= 100);
    let n = op.n;
    let mut buf0 = init_power_vec(n, active_indices);
    let mut buf1 = vec![C64::zero(); n];
    let ph_arr = custom_phases.unwrap_or(&op.phases);
    let base_rot1 = C64::from_polar(theta, -phi);
    let c0_base = 1.0 - theta;

    let work_len = active_indices.map_or(n, |a| a.len());
    let w_threads = threads.clamp(1, 8).min(work_len.max(1));
    let barrier = SpinBarrier::new(w_threads);
    let partial_sq: Vec<AtomicU64> = (0..w_threads).map(|_| AtomicU64::new(0)).collect();
    let inv_norm = AtomicU64::new(1.0f64.to_bits());

    let ptr0 = SharedBufPtr(buf0.as_mut_ptr());
    let ptr1 = SharedBufPtr(buf1.as_mut_ptr());
    let partial_ref = &partial_sq;
    let inv_ref = &inv_norm;

    let logs: Vec<f64> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(w_threads);
        for tid in 0..w_threads {
            let start = (tid * work_len) / w_threads;
            let end = ((tid + 1) * work_len) / w_threads;
            let barrier_ref = &barrier;
            let p0 = &ptr0;
            let p1 = &ptr1;
            let mut logs_opt = if tid == 0 {
                Some(Vec::with_capacity(steps))
            } else {
                None
            };
            handles.push(s.spawn(move || {
                for step in 0..steps {
                    let (src, dst) = if (step & 1) == 0 {
                        (unsafe { p0.as_slice(n) }, p1)
                    } else {
                        (unsafe { p1.as_slice(n) }, p0)
                    };
                    let s_scale = f64::from_bits(inv_ref.load(Ordering::Relaxed));
                    let c0 = c0_base * s_scale;
                    let rot1 = base_rot1.scale(s_scale);
                    let mut sq = 0.0f64;

                    if let Some(act) = active_indices {
                        for &idx_u32 in &act[start..end] {
                            let i = idx_u32 as usize;
                            let a = unsafe { *src.get_unchecked(*op.j0.get_unchecked(i) as usize) };
                            let b = unsafe { *src.get_unchecked(*op.j1.get_unchecked(i) as usize) };
                            let r = unsafe { *ph_arr.get_unchecked(i) } * rot1;
                            let re = c0 * a.re + r.re * b.re - r.im * b.im;
                            let im = c0 * a.im + r.re * b.im + r.im * b.re;
                            unsafe {
                                dst.write_at(i, C64::new(re, im));
                            }
                            sq += re * re + im * im;
                        }
                    } else {
                        for i in start..end {
                            let a = unsafe { *src.get_unchecked(*op.j0.get_unchecked(i) as usize) };
                            let b = unsafe { *src.get_unchecked(*op.j1.get_unchecked(i) as usize) };
                            let r = unsafe { *ph_arr.get_unchecked(i) } * rot1;
                            let re = c0 * a.re + r.re * b.re - r.im * b.im;
                            let im = c0 * a.im + r.re * b.im + r.im * b.re;
                            unsafe {
                                dst.write_at(i, C64::new(re, im));
                            }
                            sq += re * re + im * im;
                        }
                    }
                    partial_ref[tid].store(sq.to_bits(), Ordering::Relaxed);
                    barrier_ref.wait();
                    if let Some(ref mut logs_vec) = logs_opt {
                        let mut sum_sq = 0.0f64;
                        for t in 0..w_threads {
                            sum_sq += f64::from_bits(partial_ref[t].load(Ordering::Relaxed));
                        }
                        let nrm = sum_sq.sqrt();
                        assert!(nrm > 0.0, "Collapsed norm in power_f64_single_parallel");
                        logs_vec.push(nrm.ln());
                        inv_ref.store((1.0 / nrm).to_bits(), Ordering::Relaxed);
                    }
                    barrier_ref.wait();
                }
                logs_opt
            }));
        }
        let mut out = None;
        for h in handles {
            if let Some(l) = h.join().unwrap() {
                out = Some(l);
            }
        }
        out.expect("Thread 0 must return logs")
    });

    let inv_final = f64::from_bits(inv_norm.load(Ordering::Relaxed));
    let mut final_vec = if (steps & 1) == 0 { buf0 } else { buf1 };
    for x in &mut final_vec {
        *x = x.scale(inv_final);
    }
    let (r2, conv_delta) = window_rate_from_logs(&logs);
    (
        SpectralResult {
            abs_lambda: r2,
            residual: None,
            conv_delta,
        },
        final_vec,
    )
}

/// Batched `f64` multi-lane power iteration (`P` phases or `S` seeds) with optional extraction of best lane's vector.
pub fn power_f64_batched_lanes<const L: usize>(
    op: &ShiftOp,
    theta: f64,
    lane_phis: &[f64],
    lane_phases: &[&[C64]],
    active_indices: Option<&[u32]>,
    steps: usize,
    threads: usize,
) -> (Vec<SpectralResult>, Vec<Vec<C64>>) {
    assert_eq!(lane_phis.len(), L);
    assert_eq!(lane_phases.len(), L);
    assert!(steps >= 100 && L >= 1);
    let n = op.n;
    let total_len = n * L;
    let init = init_power_vec(n, active_indices);
    let mut buf0 = vec![C64::zero(); total_len];
    let mut buf1 = vec![C64::zero(); total_len];
    for (i, &val) in init.iter().enumerate() {
        let base = i * L;
        for l in 0..L {
            buf0[base + l] = val;
        }
    }

    let mut base_rot1 = [C64::zero(); L];
    for l in 0..L {
        base_rot1[l] = C64::from_polar(theta, -lane_phis[l]);
    }
    let c0_base = 1.0 - theta;

    let work_len = active_indices.map_or(n, |a| a.len());
    let w_threads = threads.clamp(1, 8).min(work_len.max(1));
    let barrier = SpinBarrier::new(w_threads);
    let partial_sq: Vec<[AtomicU64; L]> = (0..w_threads)
        .map(|_| std::array::from_fn(|_| AtomicU64::new(0)))
        .collect();
    let inv_norm: [AtomicU64; L] = std::array::from_fn(|_| AtomicU64::new(1.0f64.to_bits()));

    let ptr0 = SharedBufPtr(buf0.as_mut_ptr());
    let ptr1 = SharedBufPtr(buf1.as_mut_ptr());
    let partial_ref = &partial_sq;
    let inv_ref = &inv_norm;

    let logs: Vec<Vec<f64>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(w_threads);
        for tid in 0..w_threads {
            let start = (tid * work_len) / w_threads;
            let end = ((tid + 1) * work_len) / w_threads;
            let barrier_ref = &barrier;
            let p0 = &ptr0;
            let p1 = &ptr1;
            let mut logs_opt = if tid == 0 {
                Some((0..L).map(|_| Vec::with_capacity(steps)).collect::<Vec<Vec<f64>>>())
            } else {
                None
            };
            handles.push(s.spawn(move || {
                for step in 0..steps {
                    let (src, dst) = if (step & 1) == 0 {
                        (unsafe { p0.as_slice(total_len) }, p1)
                    } else {
                        (unsafe { p1.as_slice(total_len) }, p0)
                    };
                    let mut c0_scaled = [0.0f64; L];
                    let mut rot1_scaled = [C64::zero(); L];
                    for l in 0..L {
                        let s_l = f64::from_bits(inv_ref[l].load(Ordering::Relaxed));
                        c0_scaled[l] = c0_base * s_l;
                        rot1_scaled[l] = base_rot1[l].scale(s_l);
                    }
                    let mut sq = [0.0f64; L];

                    let mut run_row = |i: usize| {
                        let b0 = (*unsafe { op.j0.get_unchecked(i) } as usize) * L;
                        let b1 = (*unsafe { op.j1.get_unchecked(i) } as usize) * L;
                        let out_base = i * L;
                        for l in 0..L {
                            let a = unsafe { *src.get_unchecked(b0 + l) };
                            let b = unsafe { *src.get_unchecked(b1 + l) };
                            let ph = unsafe { *lane_phases[l].get_unchecked(i) };
                            let r = ph * rot1_scaled[l];
                            let re = c0_scaled[l] * a.re + r.re * b.re - r.im * b.im;
                            let im = c0_scaled[l] * a.im + r.re * b.im + r.im * b.re;
                            unsafe {
                                dst.write_at(out_base + l, C64::new(re, im));
                            }
                            sq[l] += re * re + im * im;
                        }
                    };

                    if let Some(act) = active_indices {
                        for &idx_u32 in &act[start..end] {
                            run_row(idx_u32 as usize);
                        }
                    } else {
                        for i in start..end {
                            run_row(i);
                        }
                    }
                    for l in 0..L {
                        partial_ref[tid][l].store(sq[l].to_bits(), Ordering::Relaxed);
                    }
                    barrier_ref.wait();
                    if let Some(ref mut logs_vec) = logs_opt {
                        for l in 0..L {
                            let mut sum_sq = 0.0f64;
                            for t in 0..w_threads {
                                sum_sq += f64::from_bits(partial_ref[t][l].load(Ordering::Relaxed));
                            }
                            let nrm = sum_sq.sqrt();
                            assert!(nrm > 0.0, "Collapsed norm in power_f64_batched_lanes");
                            logs_vec[l].push(nrm.ln());
                            inv_ref[l].store((1.0 / nrm).to_bits(), Ordering::Relaxed);
                        }
                    }
                    barrier_ref.wait();
                }
                logs_opt
            }));
        }
        let mut out = None;
        for h in handles {
            if let Some(l) = h.join().unwrap() {
                out = Some(l);
            }
        }
        out.expect("Thread 0 must return logs")
    });

    let inv_final: [f64; L] = std::array::from_fn(|l| f64::from_bits(inv_norm[l].load(Ordering::Relaxed)));
    let final_buf = if (steps & 1) == 0 { &buf0 } else { &buf1 };
    let mut vecs: Vec<Vec<C64>> = (0..L).map(|_| vec![C64::zero(); n]).collect();
    for i in 0..n {
        let base = i * L;
        for l in 0..L {
            vecs[l][i] = final_buf[base + l].scale(inv_final[l]);
        }
    }
    let results = (0..L)
        .map(|l| {
            let (r2, conv_delta) = window_rate_from_logs(&logs[l]);
            SpectralResult {
                abs_lambda: r2,
                residual: None,
                conv_delta,
            }
        })
        .collect();
    (results, vecs)
}

#[inline]
fn write_align64_f32(buf: &mut [Align64], flat_idx: usize, val: f32) {
    buf[flat_idx >> 4].0[flat_idx & 15] = val;
}

#[inline]
fn read_align64_f32(buf: &[Align64], flat_idx: usize) -> f32 {
    buf[flat_idx >> 4].0[flat_idx & 15]
}

/// SSE2 `_mm_stream_ps` kernel for `L_ACT <= L_PAD` complex lanes (`L_PAD` even, 16-byte aligned).
#[cfg(target_arch = "x86_64")]
#[inline]
unsafe fn step_lanes_f32_sse2<const L_PAD: usize>(
    op: &ShiftOp,
    ph_packed: &[C32],
    s_active: usize,
    p_active: usize,
    src: &[f32],
    dst: &SharedF32Ptr,
    start: usize,
    end: usize,
    active_indices: Option<&[u32]>,
    c0_scaled: &[f32; L_PAD],
    rot1_re: &[f32; L_PAD],
    rot1_im: &[f32; L_PAD],
    sq_out: &mut [f64; L_PAD],
) {
    use std::arch::x86_64::{
        _mm_add_pd, _mm_add_ps, _mm_cvtps_pd, _mm_load_ps, _mm_mul_ps, _mm_prefetch, _mm_set_ps,
        _mm_setzero_pd, _mm_sfence, _mm_shuffle_ps, _mm_storeu_pd, _mm_stream_ps, _MM_HINT_T0,
    };
    debug_assert!(L_PAD % 2 == 0);
    let stride = 2 * L_PAD;
    let pairs = L_PAD / 2;
    let mut sq_acc = [_mm_setzero_pd(); L_PAD]; // first `pairs` entries used
    let sp = src.as_ptr();
    let dp = dst.0;

    let mut run_row = |i: usize| {
        let b0_i = (*op.j0.get_unchecked(i) as usize) * stride;
        let b1_i = (*op.j1.get_unchecked(i) as usize) * stride;
        let out_i = i * stride;
        let ph_base = i * s_active;
        for k in 0..pairs {
            let l0 = 2 * k;
            let l1 = l0 + 1;
            let sd0 = l0 / p_active;
            let sd1 = l1 / p_active;
            let ph0 = if sd0 < s_active {
                *ph_packed.get_unchecked(ph_base + sd0)
            } else {
                C32::zero()
            };
            let ph1 = if sd1 < s_active {
                *ph_packed.get_unchecked(ph_base + sd1)
            } else {
                C32::zero()
            };

            let c0_v = _mm_set_ps(c0_scaled[l1], c0_scaled[l1], c0_scaled[l0], c0_scaled[l0]);
            let r_re0 = ph0.re * rot1_re[l0] - ph0.im * rot1_im[l0];
            let r_im0 = ph0.re * rot1_im[l0] + ph0.im * rot1_re[l0];
            let r_re1 = ph1.re * rot1_re[l1] - ph1.im * rot1_im[l1];
            let r_im1 = ph1.re * rot1_im[l1] + ph1.im * rot1_re[l1];
            let rr_v = _mm_set_ps(r_re1, r_re1, r_re0, r_re0);
            let ris_v = _mm_set_ps(r_im1, -r_im1, r_im0, -r_im0);

            let a = _mm_load_ps(sp.add(b0_i + 4 * k));
            let b = _mm_load_ps(sp.add(b1_i + 4 * k));
            let b_sw = _mm_shuffle_ps(b, b, 0b10_11_00_01);
            let res = _mm_add_ps(
                _mm_mul_ps(c0_v, a),
                _mm_add_ps(_mm_mul_ps(rr_v, b), _mm_mul_ps(ris_v, b_sw)),
            );
            _mm_stream_ps(dp.add(out_i + 4 * k), res);

            let res2 = _mm_mul_ps(res, res);
            let res2_sw = _mm_shuffle_ps(res2, res2, 0b10_11_00_01);
            let nsq = _mm_add_ps(res2, res2_sw);
            let pair_nsq = _mm_shuffle_ps(nsq, nsq, 0b10_00_10_00);
            sq_acc[k] = _mm_add_pd(sq_acc[k], _mm_cvtps_pd(pair_nsq));
        }
    };

    if let Some(act) = active_indices {
        let slice = &act[start..end];
        for idx in 0..slice.len() {
            if idx + 16 < slice.len() {
                let nxt = *slice.get_unchecked(idx + 16) as usize;
                let nb1 = (*op.j1.get_unchecked(nxt) as usize) * stride;
                _mm_prefetch(sp.add(nb1) as *const i8, _MM_HINT_T0);
            }
            run_row(*slice.get_unchecked(idx) as usize);
        }
    } else {
        for i in start..end {
            if i + 16 < end {
                let nb1 = (*op.j1.get_unchecked(i + 16) as usize) * stride;
                _mm_prefetch(sp.add(nb1) as *const i8, _MM_HINT_T0);
            }
            run_row(i);
        }
    }
    _mm_sfence();
    let mut tmp_pair = [0.0f64; 2];
    for k in 0..pairs {
        _mm_storeu_pd(tmp_pair.as_mut_ptr(), sq_acc[k]);
        sq_out[2 * k] = tmp_pair[0];
        sq_out[2 * k + 1] = tmp_pair[1];
    }
}

/// Core `f32` padded multi-seed / multi-phase power iteration returning `(SpectralResult, ipr, top200_mass)` per lane.
/// `L_PAD` must be even and `>= S * P`.
pub fn power_f32_batched_padded<const S: usize, const P: usize, const L_PAD: usize>(
    op: &ShiftOp,
    theta: f64,
    phis: &[f64],
    phase_sets: [&[C64]; S],
    active_indices: Option<&[u32]>,
    steps: usize,
    threads: usize,
    compute_vec_stats: bool,
) -> (Vec<SpectralResult>, Vec<f64>, Vec<f64>) {
    let l_active = S * P;
    assert_eq!(phis.len(), P);
    assert!(L_PAD >= l_active && L_PAD % 2 == 0 && steps >= 100);
    let n = op.n;
    let stride = 2 * L_PAD;
    let total_floats = n * stride;
    let n_blocks = total_floats.div_ceil(16);
    let mut buf0 = vec![Align64([0.0f32; 16]); n_blocks];
    let mut buf1 = vec![Align64([0.0f32; 16]); n_blocks];

    let init = init_power_vec(n, active_indices);
    for (i, &val) in init.iter().enumerate() {
        let re = val.re as f32;
        let im = val.im as f32;
        let base = i * stride;
        for l in 0..l_active {
            write_align64_f32(&mut buf0, base + 2 * l, re);
            write_align64_f32(&mut buf0, base + 2 * l + 1, im);
        }
    }

    let mut ph_packed = vec![C32::zero(); n * S];
    for i in 0..n {
        for sd in 0..S {
            ph_packed[i * S + sd] = C32::from_c64(phase_sets[sd][i]);
        }
    }

    let mut base_rot1 = [C64::zero(); P];
    for p in 0..P {
        base_rot1[p] = C64::from_polar(theta, -phis[p]);
    }
    let c0_base = 1.0 - theta;

    let work_len = active_indices.map_or(n, |a| a.len());
    // Cap streaming f32 bandwidth kernels at 6 threads (<= 8 cap).
    let w_threads = threads.clamp(1, 6).min(work_len.max(1));
    let barrier = SpinBarrier::new(w_threads);
    let partial_sq: Vec<[AtomicU64; L_PAD]> = (0..w_threads)
        .map(|_| std::array::from_fn(|_| AtomicU64::new(0)))
        .collect();
    let inv_norm: [AtomicU64; L_PAD] = std::array::from_fn(|_| AtomicU64::new(1.0f64.to_bits()));

    let ptr0 = SharedF32Ptr(buf0.as_mut_ptr() as *mut f32);
    let ptr1 = SharedF32Ptr(buf1.as_mut_ptr() as *mut f32);
    let ph_ref = &ph_packed;
    let partial_ref = &partial_sq;
    let inv_ref = &inv_norm;

    let logs: Vec<Vec<f64>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(w_threads);
        for tid in 0..w_threads {
            let start = (tid * work_len) / w_threads;
            let end = ((tid + 1) * work_len) / w_threads;
            let barrier_ref = &barrier;
            let p0 = &ptr0;
            let p1 = &ptr1;
            let mut logs_opt = if tid == 0 {
                Some(
                    (0..l_active)
                        .map(|_| Vec::with_capacity(steps))
                        .collect::<Vec<Vec<f64>>>(),
                )
            } else {
                None
            };
            handles.push(s.spawn(move || {
                for step in 0..steps {
                    let (src, dst) = if (step & 1) == 0 {
                        (unsafe { p0.as_slice(total_floats) }, p1)
                    } else {
                        (unsafe { p1.as_slice(total_floats) }, p0)
                    };

                    let mut c0_scaled = [0.0f32; L_PAD];
                    let mut rot1_re = [0.0f32; L_PAD];
                    let mut rot1_im = [0.0f32; L_PAD];
                    for sd in 0..S {
                        for p in 0..P {
                            let l = sd * P + p;
                            let s_l = f64::from_bits(inv_ref[l].load(Ordering::Relaxed));
                            c0_scaled[l] = (c0_base * s_l) as f32;
                            let r1 = base_rot1[p].scale(s_l);
                            rot1_re[l] = r1.re as f32;
                            rot1_im[l] = r1.im as f32;
                        }
                    }

                    let mut sq = [0.0f64; L_PAD];
                    #[cfg(target_arch = "x86_64")]
                    unsafe {
                        step_lanes_f32_sse2::<L_PAD>(
                            op,
                            ph_ref,
                            S,
                            P,
                            src,
                            dst,
                            start,
                            end,
                            active_indices,
                            &c0_scaled,
                            &rot1_re,
                            &rot1_im,
                            &mut sq,
                        );
                    }
                    #[cfg(not(target_arch = "x86_64"))]
                    {
                        let mut run_row = |i: usize| {
                            let b0_i = (*unsafe { op.j0.get_unchecked(i) } as usize) * stride;
                            let b1_i = (*unsafe { op.j1.get_unchecked(i) } as usize) * stride;
                            let out_i = i * stride;
                            for sd in 0..S {
                                let ph = unsafe { *ph_ref.get_unchecked(i * S + sd) };
                                for p in 0..P {
                                    let l = sd * P + p;
                                    let ar = unsafe { *src.get_unchecked(b0_i + 2 * l) };
                                    let ai = unsafe { *src.get_unchecked(b0_i + 2 * l + 1) };
                                    let br = unsafe { *src.get_unchecked(b1_i + 2 * l) };
                                    let bi = unsafe { *src.get_unchecked(b1_i + 2 * l + 1) };
                                    let r_re = ph.re * rot1_re[l] - ph.im * rot1_im[l];
                                    let r_im = ph.re * rot1_im[l] + ph.im * rot1_re[l];
                                    let re = c0_scaled[l] * ar + r_re * br - r_im * bi;
                                    let im = c0_scaled[l] * ai + r_re * bi + r_im * br;
                                    unsafe {
                                        dst.write_at(out_i + 2 * l, re);
                                        dst.write_at(out_i + 2 * l + 1, im);
                                    }
                                    let re64 = re as f64;
                                    let im64 = im as f64;
                                    sq[l] += re64 * re64 + im64 * im64;
                                }
                            }
                        };
                        if let Some(act) = active_indices {
                            for &idx_u32 in &act[start..end] {
                                run_row(idx_u32 as usize);
                            }
                        } else {
                            for i in start..end {
                                run_row(i);
                            }
                        }
                    }

                    for l in 0..l_active {
                        partial_ref[tid][l].store(sq[l].to_bits(), Ordering::Relaxed);
                    }
                    barrier_ref.wait();
                    if let Some(ref mut logs_vec) = logs_opt {
                        for l in 0..l_active {
                            let mut sum_sq = 0.0f64;
                            for t in 0..w_threads {
                                sum_sq += f64::from_bits(partial_ref[t][l].load(Ordering::Relaxed));
                            }
                            let nrm = sum_sq.sqrt();
                            assert!(nrm > 0.0, "Collapsed norm in power_f32_batched_padded");
                            logs_vec[l].push(nrm.ln());
                            inv_ref[l].store((1.0 / nrm).to_bits(), Ordering::Relaxed);
                        }
                    }
                    barrier_ref.wait();
                }
                logs_opt
            }));
        }
        let mut out = None;
        for h in handles {
            if let Some(l) = h.join().unwrap() {
                out = Some(l);
            }
        }
        out.expect("Thread 0 must return logs")
    });

    let mut iprs = vec![0.0f64; l_active];
    let mut top200s = vec![0.0f64; l_active];
    if compute_vec_stats {
        let final_buf = if (steps & 1) == 0 { &buf0 } else { &buf1 };
        let inv_sq: Vec<f64> = (0..l_active)
            .map(|l| {
                let s = f64::from_bits(inv_norm[l].load(Ordering::Relaxed));
                s * s
            })
            .collect();
        let mut probs = vec![0.0f64; n];
        for l in 0..l_active {
            let mut ipr = 0.0f64;
            let sc = inv_sq[l];
            for i in 0..n {
                let base = i * stride + 2 * l;
                let re = read_align64_f32(final_buf, base) as f64;
                let im = read_align64_f32(final_buf, base + 1) as f64;
                let p = (re * re + im * im) * sc;
                probs[i] = p;
                ipr += p * p;
            }
            iprs[l] = ipr;
            top200s[l] = top_k_sum(&mut probs, 200);
        }
    }

    let results = (0..l_active)
        .map(|l| {
            let (r2, conv_delta) = window_rate_from_logs(&logs[l]);
            SpectralResult {
                abs_lambda: r2,
                residual: None,
                conv_delta,
            }
        })
        .collect();
    (results, iprs, top200s)
}

/// Exact O(n) sum of the `k` largest non-negative values in `vals`.
pub fn top_k_sum(vals: &mut [f64], k: usize) -> f64 {
    let n = vals.len();
    if n == 0 || k == 0 {
        return 0.0;
    }
    if n <= k {
        return vals.iter().sum();
    }
    let idx = n - k;
    vals.select_nth_unstable_by(idx, |a, b| a.total_cmp(b));
    vals[idx..].iter().sum()
}

/// Post-convergence eigenvector diagnostics for Component A.
#[derive(Clone, Debug)]
pub struct EigMetrics {
    pub mass_b: Option<f64>,
    pub mass_smooth_s5: f64,
    pub cos_alpha_r: Option<f64>,
    pub ipr: f64,
    pub top200_mass: f64,
}

/// Compute `mass_b`, `mass_smooth_s5`, `cos_alpha_r`, `ipr`, and `top200_mass` from normalized right eigenvector `v`.
pub fn compute_eig_metrics(
    prim: &PrimOp,
    theta: f64,
    phi: f64,
    v: &[C64],
    in_bk: Option<&[bool]>,
) -> EigMetrics {
    let n = prim.dim();
    assert_eq!(v.len(), n);
    let nrm_sq: f64 = v.iter().map(|x| x.norm_sq()).sum();
    assert!(nrm_sq > 0.0);
    let inv_sq = 1.0 / nrm_sq;

    let mut mass_smooth_s5 = 0.0f64;
    let mut ipr = 0.0f64;
    let mut probs = vec![0.0f64; n];

    for i in 0..n {
        let p = v[i].norm_sq() * inv_sq;
        probs[i] = p;
        ipr += p * p;
        if prim.in_smooth_s5[i] {
            mass_smooth_s5 += p;
        }
    }
    let top200_mass = top_k_sum(&mut probs, 200);

    let (mass_b, cos_alpha_r) = match in_bk {
        None => (None, None),
        Some(bk) => {
            assert_eq!(bk.len(), n);
            let mut mb = 0.0f64;
            let c0 = 1.0 - theta;
            let rot1 = C64::from_polar(theta, -phi);
            let mut dot_re = 0.0f64;
            let mut n_bb_sq = 0.0f64;
            let mut n_br_sq = 0.0f64;

            for i in 0..n {
                if !bk[i] {
                    continue;
                }
                mb += v[i].norm_sq() * inv_sq;
                let j0 = prim.shift.j0[i] as usize;
                let j1 = prim.shift.j1[i] as usize;
                let term0 = v[j0].scale(c0);
                let term1 = (prim.shift.phases[i] * rot1) * v[j1];

                let mut abb_i = C64::zero();
                let mut abr_i = C64::zero();
                if bk[j0] {
                    abb_i = abb_i + term0;
                } else {
                    abr_i = abr_i + term0;
                }
                if bk[j1] {
                    abb_i = abb_i + term1;
                } else {
                    abr_i = abr_i + term1;
                }
                dot_re += abb_i.re * abr_i.re + abb_i.im * abr_i.im;
                n_bb_sq += abb_i.norm_sq();
                n_br_sq += abr_i.norm_sq();
            }

            let n_bb_norm = n_bb_sq * inv_sq;
            let n_br_norm = n_br_sq * inv_sq;
            let cos_val = if mb < 1e-8 || n_bb_norm < 1e-12 || n_br_norm < 1e-12 {
                None
            } else {
                Some((dot_re / (n_bb_sq * n_br_sq).sqrt()).clamp(-1.0, 1.0))
            };
            (Some(mb), cos_val)
        }
    };

    EigMetrics {
        mass_b,
        mass_smooth_s5,
        cos_alpha_r,
        ipr,
        top200_mass,
    }
}

/// Shortest non-zero integer vector `(x, y)` solving `x * s0 + y * s1 == 0 (mod N)` in L1 norm `|x| + |y| <= max_search`.
pub fn shortest_relation_len(s0: usize, s1: usize, n: usize, max_search: usize) -> Option<usize> {
    assert!(n >= 2 && s0 < n && s1 < n);
    assert_eq!(gcd_u64(s0 as u64, n as u64), 1, "Expected gcd(s0, N) == 1");
    let inv_s0 = mod_inv_u64(s0 as u64, n as u64) as u128;
    let n128 = n as u128;
    let s1_128 = s1 as u128;

    let mut best: Option<usize> = if n <= max_search { Some(n) } else { None };
    let y_cap = max_search.min(n - 1);
    for y in 1..=y_cap {
        let rhs = (n128 - ((y as u128 * s1_128) % n128)) % n128;
        let x0 = ((rhs * inv_s0) % n128) as usize;
        let x_abs = x0.min(n - x0);
        let l1 = x_abs + y;
        if l1 <= max_search {
            best = Some(best.map_or(l1, |b| b.min(l1)));
        }
    }
    best
}

/// Build synthetic degree-2 shift operator on `Z/NZ` with shifts `s0, s1` and 3 deterministic SplitMix64 random phase vectors.
pub fn build_synthetic_shifts_and_phases(
    n: usize,
    s0: usize,
    s1: usize,
    seeds: [u64; 3],
) -> (ShiftOp, [Vec<C64>; 3]) {
    assert!(n >= 2 && s0 < n && s1 < n);
    let mut j0 = Vec::with_capacity(n);
    let mut j1 = Vec::with_capacity(n);
    for z in 0..n {
        let n0 = z + s0;
        j0.push((if n0 >= n { n0 - n } else { n0 }) as u32);
        let n1 = z + s1;
        j1.push((if n1 >= n { n1 - n } else { n1 }) as u32);
    }
    let phase_sets: [Vec<C64>; 3] = std::array::from_fn(|sd| {
        let mut st = seeds[sd];
        (0..n)
            .map(|_| {
                let ang = 2.0 * PI * splitmix64_unit_f64(&mut st);
                C64::from_polar(1.0, ang)
            })
            .collect()
    });
    let op = ShiftOp {
        n,
        j0,
        j1,
        phases: phase_sets[0].clone(),
    };
    (op, phase_sets)
}

/// Find prime `N <= cap` nearest to `target` satisfying `gcd(m, N) == 1` and `shortest_relation_len == k`.
pub fn nearest_valid_prime(k: u32, m: u32, target: u64, cap: u64) -> u64 {
    let k_us = k as usize;
    let m_us = m as usize;
    let start = target.min(cap);
    for delta in 0..=2000u64 {
        for cand in [start.saturating_sub(delta), start + delta] {
            if cand <= cap
                && cand > k as u64
                && is_prime_u64(cand)
                && gcd_u64(m as u64, cand) == 1
            {
                let n = cand as usize;
                let s0 = m_us % n;
                let s1 = (n - (k_us - m_us) % n) % n;
                if shortest_relation_len(s0, s1, n, k_us + 1) == Some(k_us) {
                    return cand;
                }
            }
        }
    }
    panic!("No valid prime found near {target} for ({k}, {m})");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn th3() -> f64 {
        1.0 / 3.0f64.log2()
    }

    #[test]
    fn test_loose_disjoint_and_zero_back_edges_k12_to_24() {
        for k in 12..=24u32 {
            let m = tight_m(k) - 1;
            let d = d3_val(k, m);
            assert!(d > (1u64 << (k - 1)), "Loose d_{k} must exceed 2^{{k-1}}");
            assert_eq!(gcd_u64(d, 6), 1);
            let c = c_bridge_loose(k);
            let bk = build_ballot_bridge(k, m, d as usize, c, false);
            assert!(bk.bk_valid, "Loose k={k} must have valid B_k");
            assert!(bk.disjoint, "Loose k={k} must be disjoint");
            assert!(bk.zero_back_edges, "Loose k={k} must have zero bridge back-edges");
            assert!(bk.disjoint_and_clean, "Loose k={k} must be disjoint_and_clean");
            assert!(bk.unique_odd_v_star, "Loose k={k} must have unique odd v_*");
        }
    }

    #[test]
    fn test_tight_validity_and_d3_27_17() {
        // Tight k=12,13 have c_k == m_k, so strict_lt_m=true rejects them cleanly.
        for k in 12..=13u32 {
            let m = tight_m(k);
            let d = d3_val(k, m);
            let c = c_bridge_tight(k, d);
            let bk = build_ballot_bridge(k, m, d as usize, c, true);
            assert!(!bk.bk_valid, "Tight k={k} with c={c}==m={m} must set bk_valid=false");
        }
        // Tight k=14..24 and D3(27,17) must be valid & disjoint_and_clean.
        for k in 14..=24u32 {
            let m = tight_m(k);
            let d = d3_val(k, m);
            let c = c_bridge_tight(k, d);
            let bk = build_ballot_bridge(k, m, d as usize, c, true);
            assert!(bk.bk_valid && bk.disjoint_and_clean, "Tight k={k} must be clean");
        }
        let d27 = d3_val(27, 17);
        assert_eq!(d27, 5_077_565);
        let c27 = c_bridge_tight(27, d27);
        let bk27 = build_ballot_bridge(27, 17, d27 as usize, c27, true);
        assert!(bk27.bk_valid && bk27.disjoint_and_clean);
    }

    #[test]
    fn test_dp_rho_abb_matches_dense_eigvals_k12_k14_k15() {
        let th = th3();
        for &(k, m, loose) in &[(12u32, 6u32, true), (14, 7, true), (14, 8, false), (15, 9, false)] {
            let d = d3_val(k, m) as usize;
            let c = if loose {
                c_bridge_loose(k)
            } else {
                c_bridge_tight(k, d as u64)
            };
            let bk = build_ballot_bridge(k, m, d, c, !loose);
            assert!(bk.bk_valid);
            let rho_dp = rho_abb_dp(k, m, d, c, th);

            // Build exact dense |B_k| x |B_k| submatrix of A_{theta, phi=0.41}.
            let n = bk.bk_residues.len();
            let mut idx_map = std::collections::HashMap::new();
            for (idx, &z) in bk.bk_residues.iter().enumerate() {
                idx_map.insert(z, idx);
            }
            let d64 = d as u64;
            let inv2 = mod_inv_u64(2, d64) as u128;
            let inv2_3 = (inv2 * 3) % (d as u128);
            let rot1 = C64::from_polar(th, -0.41);
            let two_pi_d = 2.0 * PI / (d as f64);
            let mut mat = vec![vec![C64::zero(); n]; n];
            for (r, &z) in bk.bk_residues.iter().enumerate() {
                let r0 = ((z as u128 * inv2) % (d as u128)) as usize;
                let r1 = ((z as u128 * inv2_3) % (d as u128)) as usize;
                let ph = C64::from_polar(1.0, two_pi_d * (r0 as f64));
                if let Some(&c0_idx) = idx_map.get(&r0) {
                    mat[r][c0_idx] = mat[r][c0_idx] + C64::new(1.0 - th, 0.0);
                }
                if let Some(&c1_idx) = idx_map.get(&r1) {
                    mat[r][c1_idx] = mat[r][c1_idx] + rot1 * ph;
                }
            }
            let eigs = complex_eigenvalues(&mat);
            let rho_dense = eigs.iter().map(|e| e.norm()).fold(0.0f64, f64::max);
            assert!(
                (rho_dp - rho_dense).abs() < 1e-11,
                "k={k} m={m} rho_dp={rho_dp} vs rho_dense={rho_dense}"
            );
        }
    }

    #[test]
    fn test_arr_masking_zeros_bk_rows_and_cols() {
        // 1. Exact dense vs matvec_active + Arnoldi masked check on D3(10,6)=295 (n=232).
        let th = th3();
        let phi = 0.25;
        let prim_small = PrimOp::new(295, 3);
        let small_mask: Vec<usize> = vec![1, 2, 4, 8, 16, 32, 64, 128];
        let (in_small, r_small) = prim_small.bk_mask_and_r_indices(&small_mask);
        let mat_r = prim_small.shift.dense_matrix(th, phi, Some(&r_small));
        // Verify matvec_active matches dense restricted matrix to machine precision.
        let mut x_full = vec![C64::zero(); prim_small.dim()];
        let mut x_sub = Vec::with_capacity(r_small.len());
        for (pos, &orig_i) in r_small.iter().enumerate() {
            let val = C64::from_polar(1.0 / ((pos + 1) as f64), 0.19 * (pos as f64));
            x_full[orig_i as usize] = val;
            x_sub.push(val);
        }
        let mut y_active = vec![C64::zero(); prim_small.dim()];
        prim_small
            .shift
            .matvec_active(th, phi, &r_small, &x_full, &mut y_active);
        for (i, &is_b) in in_small.iter().enumerate() {
            if is_b {
                assert_eq!(y_active[i], C64::zero());
            }
        }
        for (row_idx, &orig_i) in r_small.iter().enumerate() {
            let mut y_dense = C64::zero();
            for (col_idx, &xv) in x_sub.iter().enumerate() {
                y_dense = y_dense + mat_r[row_idx][col_idx] * xv;
            }
            assert!((y_active[orig_i as usize] - y_dense).norm() < 1e-13);
        }

        let (res_dense, _) = dense_qr_top_eigenpair(&prim_small.shift, th, phi, Some(&r_small));
        let (res_arn_s, v_arn_s) =
            arnoldi_top_eigenpair(&prim_small.shift, th, phi, Some(&r_small), 120, 20);
        for (i, &is_b) in in_small.iter().enumerate() {
            if is_b {
                assert_eq!(v_arn_s[i], C64::zero());
            }
        }
        assert!(
            (res_dense.abs_lambda - res_arn_s.abs_lambda).abs() < 1e-8,
            "dense masked {} vs arnoldi masked {}",
            res_dense.abs_lambda,
            res_arn_s.abs_lambda
        );

        // 2. B_{12} masking on D3(12,6)=3367: Arnoldi vs parallel f64 power iteration.
        let k = 12u32;
        let m = 6u32;
        let d = d3_val(k, m) as usize;
        let c = c_bridge_loose(k);
        let bk = build_ballot_bridge(k, m, d, c, false);
        let prim = PrimOp::new(d, 3);
        let (in_bk, r_indices) = prim.bk_mask_and_r_indices(&bk.bk_residues);
        assert_eq!(r_indices.len() + bk.b_size, prim.dim());

        let (est_arn, v_arn) = arnoldi_top_eigenpair(&prim.shift, th, phi, Some(&r_indices), 80, 10);
        let (est_pow, v_pow) =
            power_f64_single_parallel(&prim.shift, th, phi, None, Some(&r_indices), 480, 2);
        for (i, &is_b) in in_bk.iter().enumerate() {
            if is_b {
                assert_eq!(v_arn[i], C64::zero());
                assert_eq!(v_pow[i], C64::zero());
            }
        }
        assert!(
            (est_arn.abs_lambda - est_pow.abs_lambda).abs() < 5e-4,
            "arnoldi masked {} vs power masked {}",
            est_arn.abs_lambda,
            est_pow.abs_lambda
        );
    }

    #[test]
    fn test_cos_alpha_r_pythagorean_identity_consistency() {
        let k = 13u32;
        let m = 7u32;
        let d = d3_val(k, m) as usize; // 6005
        let c = c_bridge_loose(k);
        let bk = build_ballot_bridge(k, m, d, c, false);
        let prim = PrimOp::new(d, 3);
        let (in_bk, _) = prim.bk_mask_and_r_indices(&bk.bk_residues);
        let th = th3();
        let phi = 0.0;
        let (est, v) = power_f64_single_parallel(&prim.shift, th, phi, None, None, 480, 2);
        let metrics = compute_eig_metrics(&prim, th, phi, &v, Some(&in_bk));

        // Verify exact identity on B_k: ||(A v)_B||^2 == ||A_BB v_B||^2 + ||A_BR v_R||^2 + 2 cos_alpha_r ||A_BB v_B|| ||A_BR v_R||.
        let mut av = vec![C64::zero(); prim.dim()];
        prim.shift.matvec(th, phi, &v, &mut av);
        let mut av_b_sq = 0.0f64;
        let mut abb_sq = 0.0f64;
        let mut abr_sq = 0.0f64;
        let c0 = 1.0 - th;
        let rot1 = C64::from_polar(th, -phi);
        for i in 0..prim.dim() {
            if !in_bk[i] {
                continue;
            }
            av_b_sq += av[i].norm_sq();
            let j0 = prim.shift.j0[i] as usize;
            let j1 = prim.shift.j1[i] as usize;
            let t0 = v[j0].scale(c0);
            let t1 = (prim.shift.phases[i] * rot1) * v[j1];
            let mut abb = C64::zero();
            let mut abr = C64::zero();
            if in_bk[j0] { abb = abb + t0; } else { abr = abr + t0; }
            if in_bk[j1] { abb = abb + t1; } else { abr = abr + t1; }
            abb_sq += abb.norm_sq();
            abr_sq += abr.norm_sq();
        }
        let cos_r = metrics.cos_alpha_r.unwrap();
        let recon = abb_sq + abr_sq + 2.0 * cos_r * (abb_sq * abr_sq).sqrt();
        assert!((av_b_sq - recon).abs() < 1e-12, "av_b_sq={av_b_sq} recon={recon}");
        assert!(metrics.mass_b.unwrap() > 0.0 && metrics.mass_smooth_s5 >= metrics.mass_b.unwrap() - 1e-12);
        assert!(est.abs_lambda > 0.5 && est.abs_lambda < 1.0);
    }

    #[test]
    fn test_synthetic_shortest_relation_against_brute_force() {
        for &(k, m, n) in &[(16usize, 9usize, 1009usize), (21, 13, 6491), (11, 6, 1319)] {
            let s0 = m % n;
            let s1 = (n - (k - m) % n) % n;
            let sr = shortest_relation_len(s0, s1, n, k + 2);
            assert_eq!(sr, Some(k));

            // Independent brute-force check over all |x| + |y| < k.
            for x in -(k as isize)..(k as isize) {
                for y in -(k as isize)..(k as isize) {
                    let l1 = x.unsigned_abs() + y.unsigned_abs();
                    if l1 == 0 || l1 >= k {
                        continue;
                    }
                    let val = (x * (s0 as isize) + y * (s1 as isize)).rem_euclid(n as isize);
                    assert_ne!(val, 0, "Unexpected shorter relation ({x},{y}) mod {n}");
                }
            }
        }
        // Generic prime control 6491 must satisfy shortest_relation_len >= 30.
        let n = 6491usize;
        let s0 = 4011usize;
        let s1 = 2039usize;
        let sr = shortest_relation_len(s0, s1, n, 500).unwrap();
        assert!(sr >= 30, "Control 6491 had sr={sr}");
    }

    #[test]
    fn test_fused_3seed_parity_f32_and_f64_below_1e6() {
        let n = 6491usize;
        let s0 = 9usize;
        let s1 = n - 7;
        let seeds = [
            0x9E37_79B9_7F4A_7C15u64,
            0xBF58_476D_1CE4_E5B9u64,
            0x94D0_49BB_1331_11EBu64,
        ];
        let (op, phase_sets) = build_synthetic_shifts_and_phases(n, s0, s1, seeds);
        let th = th3();
        let steps = 400;

        // Single-seed f64 reference
        let mut ref_res = Vec::new();
        let mut ref_iprs = Vec::new();
        for sd in 0..3 {
            let (est, v) = power_f64_single_parallel(&op, th, 0.0, Some(&phase_sets[sd]), None, steps, 2);
            ref_res.push(est.abs_lambda);
            ref_iprs.push(v.iter().map(|x| x.norm_sq().powi(2)).sum::<f64>());
        }

        // Fused 3-seed f64
        let phis = [0.0, 0.0, 0.0];
        let p_refs = [phase_sets[0].as_slice(), phase_sets[1].as_slice(), phase_sets[2].as_slice()];
        let (f64_res, f64_vecs) = power_f64_batched_lanes::<3>(&op, th, &phis, &p_refs, None, steps, 2);
        for sd in 0..3 {
            assert!((f64_res[sd].abs_lambda - ref_res[sd]).abs() < 1e-12);
            let ipr = f64_vecs[sd].iter().map(|x| x.norm_sq().powi(2)).sum::<f64>();
            assert!((ipr - ref_iprs[sd]).abs() < 1e-12);
        }

        // Fused 3-seed f32 padded (S=3, P=1, L_PAD=4)
        let (f32_res, f32_iprs, _) = power_f32_batched_padded::<3, 1, 4>(
            &op,
            th,
            &[0.0],
            p_refs,
            None,
            steps,
            2,
            true,
        );
        for sd in 0..3 {
            assert!(
                (f32_res[sd].abs_lambda - ref_res[sd]).abs() < 1e-6,
                "f32={} vs ref={}",
                f32_res[sd].abs_lambda,
                ref_res[sd]
            );
            assert!((f32_iprs[sd] - ref_iprs[sd]).abs() < 1e-5);
        }
    }

    #[test]
    fn test_prim_op_sieve_matches_gcd_and_smooth_s5() {
        // Composite modulus D3(15,8)=26207? Wait: 15*1747+2; test D3(27,17)? Too big for unit test; use 3367 = 7*13*37 and 6005 = 5*1201.
        for &d in &[3367usize, 6005usize, 9823usize] {
            let op = PrimOp::new(d, 3);
            let mut expected = 0usize;
            for z in 1..d {
                if gcd_u64(z as u64, d as u64) == 1 {
                    expected += 1;
                }
            }
            assert_eq!(op.dim(), expected);
            for (i, &z_u32) in op.z_vals.iter().enumerate() {
                let z = z_u32 as usize;
                let bal = z.min(d - z);
                assert_eq!(op.in_smooth_s5[i], bal * 5 < d && is_smooth_2_3(bal));
            }
        }
    }

    #[test]
    fn test_f32_batched_p6_matches_f64_single_for_large_chunk_path() {
        let d = 9823usize;
        let op = PrimOp::new(d, 3);
        let th = th3();
        let phis: Vec<f64> = (0..6).map(|i| 2.0 * PI * (i as f64) / 12.0).collect();
        let (res_f32, _, _) = power_f32_batched_padded::<1, 6, 6>(
            &op.shift,
            th,
            &phis,
            [&op.shift.phases],
            None,
            400,
            2,
            false,
        );
        for (p, &phi) in phis.iter().enumerate() {
            let (res_f64, _) = power_f64_single_parallel(&op.shift, th, phi, None, None, 400, 2);
            assert!(
                (res_f32[p].abs_lambda - res_f64.abs_lambda).abs() < 1e-6,
                "p={p} f32={} f64={}",
                res_f32[p].abs_lambda,
                res_f64.abs_lambda
            );
        }
    }

    #[test]
    fn test_cos_alpha_r_null_when_vb_zero() {
        let k = 12u32;
        let m = 6u32;
        let d = d3_val(k, m) as usize;
        let c = c_bridge_loose(k);
        let bk = build_ballot_bridge(k, m, d, c, false);
        let prim = PrimOp::new(d, 3);
        let (in_bk, r_indices) = prim.bk_mask_and_r_indices(&bk.bk_residues);
        let mut v = vec![C64::zero(); prim.dim()];
        for &idx in &r_indices {
            v[idx as usize] = C64::from_polar(1.0, 0.13 * (idx as f64));
        }
        let metrics = compute_eig_metrics(&prim, th3(), 0.0, &v, Some(&in_bk));
        assert_eq!(metrics.mass_b, Some(0.0));
        assert_eq!(metrics.cos_alpha_r, None);

        // Also assert None when mass_b is tiny (< 1e-8) residual noise.
        let nrm = v.iter().map(|x| x.norm_sq()).sum::<f64>().sqrt();
        for x in &mut v {
            *x = x.scale(1.0 / nrm);
        }
        for (i, &is_b) in in_bk.iter().enumerate() {
            if is_b {
                v[i] = C64::new(1e-6, 0.0);
            }
        }
        let metrics_tiny = compute_eig_metrics(&prim, th3(), 0.0, &v, Some(&in_bk));
        assert!(metrics_tiny.mass_b.unwrap() < 1e-8);
        assert_eq!(metrics_tiny.cos_alpha_r, None);
    }
}
