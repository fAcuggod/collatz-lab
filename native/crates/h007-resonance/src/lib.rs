//! Zero-dependency spectral ablation, DAG nilpotency, rolling DP, and Bluestein FFT engine for H007.

use std::collections::VecDeque;
use std::f64::consts::PI;
use std::ops::{Add, Div, Mul, Sub};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use collatz_core::{gcd_u128, pow_mod_u128};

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

/// Compute `m_1 = floor(k / log_2 3) = max { m >= 0 : 3^m < 2^k }` using exact `u128`.
pub fn tight_m(k: u32) -> u32 {
    assert!(k >= 1 && k <= 80);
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

/// Compute exact `D_3(k, m) = 2^k - 3^m` in `u64` (`k <= 63`).
pub fn d3_val(k: u32, m: u32) -> u64 {
    let p2 = 1u128 << k;
    let mut p3 = 1u128;
    for _ in 0..m {
        p3 = p3.checked_mul(3).expect("u128 overflow in d3_val");
    }
    assert!(p2 > p3, "2^{k} must exceed 3^{m}");
    u64::try_from(p2 - p3).expect("D_3(k, m) exceeds u64")
}

/// Exact binomial coefficient `C(n, k)` in `u128`.
pub fn binom_u128(n: u32, k: u32) -> u128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut res = 1u128;
    for i in 0..k {
        res = res
            .checked_mul((n - i) as u128)
            .expect("u128 overflow in binom_u128")
            / ((i + 1) as u128);
    }
    res
}

/// Compute `C_a(v) = sum_{j=0..k} v_j * 2^j * a^{sum_{i>j} v_i}` in `u128`.
pub fn compute_c_word(a: u64, v: &[u8]) -> u128 {
    let mut sum = 0u128;
    let mut pow_a = 1u128;
    for (j, &bit) in v.iter().enumerate().rev() {
        if bit == 1 {
            sum = sum
                .checked_add((1u128 << j).checked_mul(pow_a).expect("u128 overflow"))
                .expect("u128 overflow");
            pow_a = pow_a.checked_mul(a as u128).expect("u128 overflow");
        }
    }
    sum
}

/// Compact representation of `A_{theta, phi}|_{W_prim(d)}` indexed directly over `(Z/dZ)^*`.
#[derive(Clone, Debug)]
pub struct PrimOp {
    pub d: usize,
    pub a: u64,
    pub z_vals: Vec<u32>,
    pub j0: Vec<u32>,
    pub j1: Vec<u32>,
    pub phases: Vec<C64>,
    pub in_s5: Vec<bool>,
    pub in_s13: Vec<bool>,
    pub m5_indices: Vec<u32>,
}

impl PrimOp {
    /// Build compact primitive-subspace operator for odd `d >= 3` with `gcd(d, 2*a) == 1`.
    pub fn new(d: usize, a: u64) -> Self {
        assert!(d >= 3 && (d as u64) % 2 == 1 && gcd_u64(d as u64, 2 * a) == 1);
        let d64 = d as u64;
        let inv2 = mod_inv_u64(2, d64) as usize;
        let inv2a = (((inv2 as u128) * (a as u128)) % (d as u128)) as usize;

        let mut z_vals = Vec::new();
        // Order even residues before odd residues so j0 and j1 form monotonic sequential streams.
        for parity in [0usize, 1usize] {
            for z in (1..d).filter(|&z| (z & 1) == parity) {
                if gcd_u64(z as u64, d64) == 1 {
                    z_vals.push(z as u32);
                }
            }
        }
        let mut z_to_idx = vec![u32::MAX; d];
        for (idx, &z) in z_vals.iter().enumerate() {
            z_to_idx[z as usize] = idx as u32;
        }
        let n = z_vals.len();
        let mut j0 = Vec::with_capacity(n);
        let mut j1 = Vec::with_capacity(n);
        let mut phases = Vec::with_capacity(n);
        let mut in_s5 = Vec::with_capacity(n);
        let mut in_s13 = Vec::with_capacity(n);
        let mut m5_indices = Vec::with_capacity(n);
        let two_pi_over_d = 2.0 * PI / (d as f64);

        for (idx, &z_u32) in z_vals.iter().enumerate() {
            let z = z_u32 as usize;
            let r0 = ((inv2 as u128 * z as u128) % (d as u128)) as usize;
            let r1 = ((inv2a as u128 * z as u128) % (d as u128)) as usize;
            let idx0 = z_to_idx[r0];
            let idx1 = z_to_idx[r1];
            debug_assert!(idx0 != u32::MAX && idx1 != u32::MAX);
            j0.push(idx0);
            j1.push(idx1);
            phases.push(C64::from_polar(1.0, two_pi_over_d * (r0 as f64)));

            let bal = z.min(d - z);
            let s5 = bal * 5 < d;
            in_s5.push(s5);
            in_s13.push(bal * 13 < d);
            if !s5 {
                m5_indices.push(idx as u32);
            }
        }

        Self {
            d,
            a,
            z_vals,
            j0,
            j1,
            phases,
            in_s5,
            in_s13,
            m5_indices,
        }
    }

    #[inline]
    pub fn dim(&self) -> usize {
        self.z_vals.len()
    }

    /// Build phases vector with `phases[z] = 1.0` inside `S(1/5)` and true phases in `M(1/5)`.
    pub fn phases_omega1_s(&self) -> Vec<C64> {
        self.phases
            .iter()
            .zip(self.in_s5.iter())
            .map(|(&ph, &s5)| if s5 { C64::one() } else { ph })
            .collect()
    }

    /// Build phases vector with SplitMix64 random unit phases in `M(1/5)` and true phases in `S(1/5)`.
    pub fn phases_rand_m(&self, seed: u64) -> Vec<C64> {
        let mut state = seed;
        self.phases
            .iter()
            .zip(self.in_s5.iter())
            .map(|(&ph, &s5)| {
                if s5 {
                    ph
                } else {
                    let angle = 2.0 * PI * splitmix64_unit_f64(&mut state);
                    C64::from_polar(1.0, angle)
                }
            })
            .collect()
    }

    /// Build phases vector with SplitMix64 random unit phases on ALL `i in 0..n`.
    pub fn phases_rand_all(&self, seed: u64) -> Vec<C64> {
        let mut state = seed;
        (0..self.dim())
            .map(|_| {
                let angle = 2.0 * PI * splitmix64_unit_f64(&mut state);
                C64::from_polar(1.0, angle)
            })
            .collect()
    }

    /// Build phases vector with SplitMix64 random unit phases ONLY in `S(1/5)` and true phases in `M(1/5)`.
    pub fn phases_rand_s(&self, seed: u64) -> Vec<C64> {
        let mut state = seed;
        self.phases
            .iter()
            .zip(self.in_s5.iter())
            .map(|(&ph, &s5)| {
                if s5 {
                    let angle = 2.0 * PI * splitmix64_unit_f64(&mut state);
                    C64::from_polar(1.0, angle)
                } else {
                    ph
                }
            })
            .collect()
    }

    /// Sparse matrix-vector product over full `W_prim(d)`.
    pub fn matvec(
        &self,
        theta: f64,
        phi: f64,
        custom_phases: Option<&[C64]>,
        v: &[C64],
        out: &mut [C64],
    ) {
        let ph_arr = custom_phases.unwrap_or(&self.phases);
        let c0 = 1.0 - theta;
        let rot1 = C64::from_polar(theta, -phi);
        let n = self.dim();
        debug_assert_eq!(ph_arr.len(), n);
        debug_assert_eq!(v.len(), n);
        debug_assert_eq!(out.len(), n);
        for i in 0..n {
            // SAFETY: j0[i], j1[i] < n verified at construction; lengths asserted above.
            let v0 = unsafe { *v.get_unchecked(*self.j0.get_unchecked(i) as usize) };
            let v1 = unsafe { *v.get_unchecked(*self.j1.get_unchecked(i) as usize) };
            let ph = unsafe { *ph_arr.get_unchecked(i) } * rot1;
            unsafe {
                *out.get_unchecked_mut(i) = C64::new(
                    c0 * v0.re + ph.re * v1.re - ph.im * v1.im,
                    c0 * v0.im + ph.re * v1.im + ph.im * v1.re,
                );
            }
        }
    }

    /// Sparse matrix-vector product restricted to `M(1/5)` (caller ensures `v` & `out` are 0 on `S(1/5)`).
    pub fn matvec_mm(&self, theta: f64, phi: f64, v: &[C64], out: &mut [C64]) {
        let c0 = 1.0 - theta;
        let rot1 = C64::from_polar(theta, -phi);
        debug_assert_eq!(v.len(), self.dim());
        debug_assert_eq!(out.len(), self.dim());
        for &idx_u32 in &self.m5_indices {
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

    /// Build dense matrix for `d <= 350` (`W_prim(d)` or `M(1/5)`).
    pub fn dense_matrix(
        &self,
        theta: f64,
        phi: f64,
        custom_phases: Option<&[C64]>,
        mm_only: bool,
    ) -> Vec<Vec<C64>> {
        let ph_arr = custom_phases.unwrap_or(&self.phases);
        let c0 = C64::new(1.0 - theta, 0.0);
        let rot1 = C64::from_polar(theta, -phi);
        if !mm_only {
            let n = self.dim();
            let mut mat = vec![vec![C64::zero(); n]; n];
            for i in 0..n {
                let col0 = self.j0[i] as usize;
                let col1 = self.j1[i] as usize;
                mat[i][col0] = mat[i][col0] + c0;
                mat[i][col1] = mat[i][col1] + ph_arr[i] * rot1;
            }
            mat
        } else {
            let m = self.m5_indices.len();
            let mut pos_in_m = vec![u32::MAX; self.dim()];
            for (pos, &orig) in self.m5_indices.iter().enumerate() {
                pos_in_m[orig as usize] = pos as u32;
            }
            let mut mat = vec![vec![C64::zero(); m]; m];
            for (row, &orig_i) in self.m5_indices.iter().enumerate() {
                let i = orig_i as usize;
                let c0_pos = pos_in_m[self.j0[i] as usize];
                if c0_pos != u32::MAX {
                    mat[row][c0_pos as usize] = mat[row][c0_pos as usize] + c0;
                }
                let c1_pos = pos_in_m[self.j1[i] as usize];
                if c1_pos != u32::MAX {
                    mat[row][c1_pos as usize] = mat[row][c1_pos as usize] + ph_arr[i] * rot1;
                }
            }
            mat
        }
    }
}

#[inline]
fn dot_conj(x: &[C64], y: &[C64]) -> C64 {
    let mut re = 0.0f64;
    let mut im = 0.0f64;
    for (a, b) in x.iter().zip(y.iter()) {
        re += a.re * b.re + a.im * b.im;
        im += a.re * b.im - a.im * b.re;
    }
    C64::new(re, im)
}

#[inline]
fn vec_norm(x: &[C64]) -> f64 {
    let mut s = 0.0f64;
    for a in x {
        s += a.re * a.re + a.im * a.im;
    }
    s.sqrt()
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

/// Return dominant eigenvalue `(lam, eigenvector)` of dense `m x m` matrix `H`.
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

/// Spectral estimate from dense QR, restarted Arnoldi, or `power_rate_windows`.
#[derive(Clone, Debug)]
pub struct SpectralEstimate {
    pub abs_lambda: f64,
    pub residual: f64,
    pub conv_delta: f64,
    pub small_mass_1_5: f64,
    pub small_mass_1_13: f64,
}

/// Exact dense Hessenberg QR spectral radius and eigenvector localization (`d <= 350`).
pub fn dense_qr_top_eigenpair(
    op: &PrimOp,
    theta: f64,
    phi: f64,
    custom_phases: Option<&[C64]>,
    mm_only: bool,
) -> SpectralEstimate {
    let mat = op.dense_matrix(theta, phi, custom_phases, mm_only);
    let (lam, v) = dominant_eigenpair_small(&mat);
    let m = mat.len();
    let mut res_sq = 0.0f64;
    for r in 0..m {
        let mut av_r = C64::zero();
        for c in 0..m {
            av_r = av_r + mat[r][c] * v[c];
        }
        res_sq += (av_r - lam * v[r]).norm_sq();
    }
    let (mut mass_5, mut mass_13) = (0.0f64, 0.0f64);
    if !mm_only {
        for i in 0..m {
            let p = v[i].norm_sq();
            if op.in_s5[i] {
                mass_5 += p;
            }
            if op.in_s13[i] {
                mass_13 += p;
            }
        }
    }
    SpectralEstimate {
        abs_lambda: lam.norm(),
        residual: res_sq.sqrt(),
        conv_delta: 0.0,
        small_mass_1_5: mass_5,
        small_mass_1_13: mass_13,
    }
}

/// Explicitly restarted Arnoldi targeting the dominant eigenvalue on `W_prim(d)` or `M(1/5)`.
pub fn arnoldi_top_eigenpair(
    op: &PrimOp,
    theta: f64,
    phi: f64,
    custom_phases: Option<&[C64]>,
    mm_only: bool,
    m_krylov: usize,
    restarts: usize,
) -> SpectralEstimate {
    let n = op.dim();
    let sub_dim = if mm_only { op.m5_indices.len() } else { n };
    assert!(sub_dim >= 1, "Empty subspace in arnoldi_top_eigenpair");
    let m = m_krylov.min(sub_dim);

    let mut v0 = vec![C64::zero(); n];
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    for i in 0..n {
        if mm_only && op.in_s5[i] {
            continue;
        }
        let z = op.z_vals[i] as usize;
        let bal = z.min(op.d - z);
        let amp = if bal * 16 < op.d { 3.0 } else { 0.5 };
        let ang = 2.0 * PI * splitmix64_unit_f64(&mut seed);
        v0[i] = C64::from_polar(amp, ang);
    }
    let nrm_init = vec_norm(&v0);
    for x in &mut v0 {
        *x = x.scale(1.0 / nrm_init);
    }

    let mut best_res = f64::INFINITY;
    let mut best_lam = C64::zero();
    let mut best_v = v0.clone();
    let mut w = vec![C64::zero(); n];

    for _r in 0..restarts {
        let mut q_basis: Vec<Vec<C64>> = Vec::with_capacity(m + 1);
        q_basis.push(v0.clone());
        let mut h_mat = vec![vec![C64::zero(); m]; m];
        let mut actual_m = m;
        for j in 0..m {
            if mm_only {
                op.matvec_mm(theta, phi, &q_basis[j], &mut w);
            } else {
                op.matvec(theta, phi, custom_phases, &q_basis[j], &mut w);
            }
            for _pass in 0..2 {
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
        if mm_only {
            op.matvec_mm(theta, phi, &v_next, &mut w);
        } else {
            op.matvec(theta, phi, custom_phases, &v_next, &mut w);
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

    let (mut mass_5, mut mass_13) = (0.0f64, 0.0f64);
    for i in 0..n {
        let p = best_v[i].norm_sq();
        if op.in_s5[i] {
            mass_5 += p;
        }
        if op.in_s13[i] {
            mass_13 += p;
        }
    }
    SpectralEstimate {
        abs_lambda: best_lam.norm(),
        residual: best_res,
        conv_delta: 0.0,
        small_mass_1_5: mass_5,
        small_mass_1_13: mass_13,
    }
}

/// Long-horizon `O(d)` power iteration growth rates across `[steps/2 .. 3*steps/4]` and `[3*steps/4 .. steps]`.
pub fn power_rate_windows(
    op: &PrimOp,
    theta: f64,
    phi: f64,
    custom_phases: Option<&[C64]>,
    mm_only: bool,
    steps: usize,
) -> SpectralEstimate {
    assert!(steps >= 100);
    let n = op.dim();
    let mut v = vec![C64::zero(); n];
    let mut seed = 0xD1B5_4A32_D192_ED03u64;
    let cut = (op.d / 32).max(16);
    for i in 0..n {
        if mm_only && op.in_s5[i] {
            continue;
        }
        let z = op.z_vals[i] as usize;
        let bal = z.min(op.d - z);
        let amp = if mm_only {
            if bal * 4 < op.d { 2.0 } else { 0.5 }
        } else if bal < cut {
            3.0
        } else {
            0.2
        };
        let ang = 2.0 * PI * splitmix64_unit_f64(&mut seed);
        v[i] = C64::from_polar(amp, ang);
    }
    let nrm0 = vec_norm(&v);
    assert!(nrm0 > 0.0);
    for x in &mut v {
        *x = x.scale(1.0 / nrm0);
    }

    let mut w = vec![C64::zero(); n];
    let mut logs = Vec::with_capacity(steps);
    for _ in 0..steps {
        if mm_only {
            op.matvec_mm(theta, phi, &v, &mut w);
        } else {
            op.matvec(theta, phi, custom_phases, &v, &mut w);
        }
        let nrm = vec_norm(&w);
        assert!(nrm > 0.0, "Collapsed vector norm in power_rate_windows");
        let inv = 1.0 / nrm;
        for (dst, &src) in v.iter_mut().zip(w.iter()) {
            *dst = src.scale(inv);
        }
        logs.push(nrm.ln());
    }

    let (mut mass_5, mut mass_13) = (0.0f64, 0.0f64);
    for i in 0..n {
        let p = v[i].norm_sq();
        if op.in_s5[i] {
            mass_5 += p;
        }
        if op.in_s13[i] {
            mass_13 += p;
        }
    }
    let mid = steps / 2;
    let tail = (steps - mid) / 2;
    let r1 = (logs[mid..(mid + tail)].iter().sum::<f64>() / (tail as f64)).exp();
    let r2 = (logs[(mid + tail)..steps].iter().sum::<f64>() / ((steps - mid - tail) as f64)).exp();
    SpectralEstimate {
        abs_lambda: r2,
        residual: f64::NAN,
        conv_delta: (r2 - r1).abs(),
        small_mass_1_5: mass_5,
        small_mass_1_13: mass_13,
    }
}

/// Wrapper for disjoint per-index writes and read-only shared access across `SpinBarrier` steps.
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

/// Low-latency generation-based spin barrier for `<= 8` threads (avoids futex sleep overhead).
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

/// Batched multi-phase `O(d * P)` power iteration with fused `inv_norm` scaling and `SpinBarrier` parallelism.
/// Computes all `P` Cauchy phases simultaneously using a single pass over `PrimOp` indices per step.
pub fn power_windows_batched<const P: usize>(
    op: &PrimOp,
    theta: f64,
    phis: &[f64],
    custom_phases: Option<&[C64]>,
    mm_only: bool,
    steps: usize,
    threads: usize,
) -> Vec<SpectralEstimate> {
    assert_eq!(phis.len(), P);
    assert!(steps >= 100 && P >= 1);
    let n = op.dim();
    let total_len = n * P;
    let mut buf0 = vec![C64::zero(); total_len];
    let mut buf1 = vec![C64::zero(); total_len];

    // Initialize identical normalized starting vector per phase
    let mut seed = 0xD1B5_4A32_D192_ED03u64;
    let cut = (op.d / 32).max(16);
    let mut norm0_sq = 0.0f64;
    for i in 0..n {
        if mm_only && op.in_s5[i] {
            continue;
        }
        let z = op.z_vals[i] as usize;
        let bal = z.min(op.d - z);
        let amp = if mm_only {
            if bal * 4 < op.d { 2.0 } else { 0.5 }
        } else if bal < cut {
            3.0
        } else {
            0.2
        };
        let ang = 2.0 * PI * splitmix64_unit_f64(&mut seed);
        let val = C64::from_polar(amp, ang);
        norm0_sq += val.norm_sq();
        let base = i * P;
        for p in 0..P {
            buf0[base + p] = val;
        }
    }
    let inv0 = 1.0 / norm0_sq.sqrt();
    for x in &mut buf0 {
        *x = x.scale(inv0);
    }

    let ph_arr = custom_phases.unwrap_or(&op.phases);
    let mut base_rot1 = [C64::zero(); P];
    for p in 0..P {
        base_rot1[p] = C64::from_polar(theta, -phis[p]);
    }
    let c0_base = 1.0 - theta;

    let work_len = if mm_only { op.m5_indices.len() } else { n };
    let w_threads = threads.clamp(1, 8).min(work_len.max(1));
    let barrier = SpinBarrier::new(w_threads);
    let partial_sq: Vec<[AtomicU64; P]> = (0..w_threads)
        .map(|_| std::array::from_fn(|_| AtomicU64::new(0)))
        .collect();
    let inv_norm: [AtomicU64; P] = std::array::from_fn(|_| AtomicU64::new(1.0f64.to_bits()));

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
                Some((0..P).map(|_| Vec::with_capacity(steps)).collect::<Vec<Vec<f64>>>())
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

                    let mut c0_scaled = [0.0f64; P];
                    let mut rot1_scaled = [C64::zero(); P];
                    for p in 0..P {
                        let s_p = f64::from_bits(inv_ref[p].load(Ordering::Relaxed));
                        c0_scaled[p] = c0_base * s_p;
                        rot1_scaled[p] = base_rot1[p].scale(s_p);
                    }

                    let mut sq = [0.0f64; P];
                    if mm_only {
                        for &idx_u32 in &op.m5_indices[start..end] {
                            let i = idx_u32 as usize;
                            let b0 = (*unsafe { op.j0.get_unchecked(i) } as usize) * P;
                            let b1 = (*unsafe { op.j1.get_unchecked(i) } as usize) * P;
                            let ph = unsafe { *ph_arr.get_unchecked(i) };
                            let out_base = i * P;
                            for p in 0..P {
                                let a = unsafe { *src.get_unchecked(b0 + p) };
                                let b = unsafe { *src.get_unchecked(b1 + p) };
                                let r = ph * rot1_scaled[p];
                                let re = c0_scaled[p] * a.re + r.re * b.re - r.im * b.im;
                                let im = c0_scaled[p] * a.im + r.re * b.im + r.im * b.re;
                                // SAFETY: `out_base + p` is unique to `i` in `m5_indices[start..end]`.
                                unsafe {
                                    dst.write_at(out_base + p, C64::new(re, im));
                                }
                                sq[p] += re * re + im * im;
                            }
                        }
                    } else {
                        for i in start..end {
                            let b0 = (*unsafe { op.j0.get_unchecked(i) } as usize) * P;
                            let b1 = (*unsafe { op.j1.get_unchecked(i) } as usize) * P;
                            let ph = unsafe { *ph_arr.get_unchecked(i) };
                            let out_base = i * P;
                            for p in 0..P {
                                let a = unsafe { *src.get_unchecked(b0 + p) };
                                let b = unsafe { *src.get_unchecked(b1 + p) };
                                let r = ph * rot1_scaled[p];
                                let re = c0_scaled[p] * a.re + r.re * b.re - r.im * b.im;
                                let im = c0_scaled[p] * a.im + r.re * b.im + r.im * b.re;
                                // SAFETY: `out_base + p` is unique to `i` in `start..end`.
                                unsafe {
                                    dst.write_at(out_base + p, C64::new(re, im));
                                }
                                sq[p] += re * re + im * im;
                            }
                        }
                    }
                    for p in 0..P {
                        partial_ref[tid][p].store(sq[p].to_bits(), Ordering::Relaxed);
                    }
                    barrier_ref.wait();
                    if let Some(ref mut logs_vec) = logs_opt {
                        for p in 0..P {
                            let mut sum_sq = 0.0f64;
                            for t in 0..w_threads {
                                sum_sq += f64::from_bits(partial_ref[t][p].load(Ordering::Relaxed));
                            }
                            let nrm = sum_sq.sqrt();
                            assert!(nrm > 0.0, "Collapsed vector norm in power_windows_batched");
                            logs_vec[p].push(nrm.ln());
                            inv_ref[p].store((1.0 / nrm).to_bits(), Ordering::Relaxed);
                        }
                    }
                    barrier_ref.wait();
                }
                logs_opt
            }));
        }
        let mut final_logs = None;
        for h in handles {
            if let Some(l) = h.join().unwrap() {
                final_logs = Some(l);
            }
        }
        final_logs.expect("Thread 0 must return logs")
    });

    let inv_final: [f64; P] = std::array::from_fn(|p| f64::from_bits(inv_norm[p].load(Ordering::Relaxed)));
    let final_buf = if (steps & 1) == 0 { &buf0 } else { &buf1 };
    let mut mass_5 = [0.0f64; P];
    let mut mass_13 = [0.0f64; P];
    for i in 0..n {
        let base = i * P;
        let s5 = op.in_s5[i];
        let s13 = op.in_s13[i];
        if s5 || s13 {
            for p in 0..P {
                let nsq = final_buf[base + p].norm_sq() * inv_final[p] * inv_final[p];
                if s5 {
                    mass_5[p] += nsq;
                }
                if s13 {
                    mass_13[p] += nsq;
                }
            }
        }
    }

    let mid = steps / 2;
    let tail = (steps - mid) / 2;
    (0..P)
        .map(|p| {
            let r1 = (logs[p][mid..(mid + tail)].iter().sum::<f64>() / (tail as f64)).exp();
            let r2 = (logs[p][(mid + tail)..steps].iter().sum::<f64>()
                / ((steps - mid - tail) as f64))
                .exp();
            SpectralEstimate {
                abs_lambda: r2,
                residual: f64::NAN,
                conv_delta: (r2 - r1).abs(),
                small_mass_1_5: mass_5[p],
                small_mass_1_13: mass_13[p],
            }
        })
        .collect()
}

/// Compact `f32` complex scalar (8 bytes) for DRAM-bandwidth-bound `O(d)` power iterations (`d > 100k`).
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

/// Inner step kernel for `L = S * P` complex lanes (`L` even) using SSE2 `_mm_stream_ps` + `f64x2` norm accumulation.
#[cfg(target_arch = "x86_64")]
#[inline]
unsafe fn step_lanes_f32_sse2<const P: usize, const S: usize, const L: usize>(
    op: &PrimOp,
    ph_packed: &[C32],
    src: &[f32],
    dst: &SharedF32Ptr,
    start: usize,
    end: usize,
    mm_only: bool,
    c0_scaled: &[f32; L],
    rot1_re: &[f32; L],
    rot1_im: &[f32; L],
    sq_out: &mut [f64; L],
) {
    use std::arch::x86_64::{
        _mm_add_pd, _mm_add_ps, _mm_cvtps_pd, _mm_load_ps, _mm_mul_ps, _mm_prefetch, _mm_set1_ps,
        _mm_set_ps, _mm_setzero_pd, _mm_sfence, _mm_shuffle_ps, _mm_storeu_pd, _mm_stream_ps,
        _MM_HINT_T0,
    };
    debug_assert_eq!(L, S * P);
    debug_assert!(L % 2 == 0);
    let stride = 2 * L;
    let pairs = L / 2;
    let mut sq_acc = [_mm_setzero_pd(); L]; // only first `pairs` entries used
    let sp = src.as_ptr();
    let dp = dst.0;

    let mut run_row = |i: usize| {
        let b0_i = (*op.j0.get_unchecked(i) as usize) * stride;
        let b1_i = (*op.j1.get_unchecked(i) as usize) * stride;
        let out_i = i * stride;
        for sd in 0..S {
            let ph = *ph_packed.get_unchecked(i * S + sd);
            let p_base = sd * P;
            let k_start = p_base / 2;
            let k_end = (p_base + P) / 2;
            for k in k_start..k_end {
                let l0 = 2 * k;
                let l1 = l0 + 1;
                let c0_v = _mm_set_ps(c0_scaled[l1], c0_scaled[l1], c0_scaled[l0], c0_scaled[l0]);
                let r_re0 = ph.re * rot1_re[l0] - ph.im * rot1_im[l0];
                let r_im0 = ph.re * rot1_im[l0] + ph.im * rot1_re[l0];
                let r_re1 = ph.re * rot1_re[l1] - ph.im * rot1_im[l1];
                let r_im1 = ph.re * rot1_im[l1] + ph.im * rot1_re[l1];
                let rr_v = _mm_set_ps(r_re1, r_re1, r_re0, r_re0);
                let ris_v = _mm_set_ps(r_im1, -r_im1, r_im0, -r_im0);

                let a = _mm_load_ps(sp.add(b0_i + 4 * k));
                let b = _mm_load_ps(sp.add(b1_i + 4 * k));
                let b_sw = _mm_shuffle_ps(b, b, 0b10_11_00_01);
                let res = _mm_add_ps(_mm_mul_ps(c0_v, a), _mm_add_ps(_mm_mul_ps(rr_v, b), _mm_mul_ps(ris_v, b_sw)));
                _mm_stream_ps(dp.add(out_i + 4 * k), res);

                let res2 = _mm_mul_ps(res, res);
                let res2_sw = _mm_shuffle_ps(res2, res2, 0b10_11_00_01);
                let nsq = _mm_add_ps(res2, res2_sw);
                let pair_nsq = _mm_shuffle_ps(nsq, nsq, 0b10_00_10_00);
                sq_acc[k] = _mm_add_pd(sq_acc[k], _mm_cvtps_pd(pair_nsq));
            }
        }
    };

    if mm_only {
        let slice = &op.m5_indices[start..end];
        for idx in 0..slice.len() {
            if idx + 16 < slice.len() {
                let nxt = *slice.get_unchecked(idx + 16) as usize;
                let nb1 = (*op.j1.get_unchecked(nxt) as usize) * stride;
                _mm_prefetch(sp.add(nb1) as *const i8, _MM_HINT_T0);
            }
            run_row(*slice.get_unchecked(idx) as usize);
        }
    } else if S == 1 || P % 2 == 0 {
        for i in start..end {
            if i + 16 < end {
                let nb1 = (*op.j1.get_unchecked(i + 16) as usize) * stride;
                _mm_prefetch(sp.add(nb1) as *const i8, _MM_HINT_T0);
            }
            run_row(i);
        }
    } else {
        // General odd-P multi-seed case: scalar fallback inside `step_lanes_f32_sse2` not needed since P is always even (2,4,12,16).
        let _ = _mm_set1_ps(0.0);
        unreachable!("P must be even");
    }
    _mm_sfence();
    let mut tmp_pair = [0.0f64; 2];
    for k in 0..pairs {
        _mm_storeu_pd(tmp_pair.as_mut_ptr(), sq_acc[k]);
        sq_out[2 * k] = tmp_pair[0];
        sq_out[2 * k + 1] = tmp_pair[1];
    }
}

/// Core multi-seed batched `f32` power iteration with SSE2 non-temporal streaming and `SpinBarrier` sync.
pub fn power_windows_batched_f32_multi<const P: usize, const S: usize, const L: usize>(
    op: &PrimOp,
    theta: f64,
    phis: &[f64],
    phase_sets: [&[C64]; S],
    mm_only: bool,
    steps: usize,
    threads: usize,
) -> [[SpectralEstimate; P]; S] {
    assert_eq!(phis.len(), P);
    assert_eq!(L, S * P);
    assert!(L % 2 == 0 && P % 2 == 0 && steps >= 100 && P >= 2);
    let n = op.dim();
    let stride = 2 * L;
    let total_floats = n * stride;
    let n_blocks = total_floats.div_ceil(16);
    let mut buf0 = vec![Align64([0.0f32; 16]); n_blocks];
    let mut buf1 = vec![Align64([0.0f32; 16]); n_blocks];
    let b0_slice = unsafe { std::slice::from_raw_parts_mut(buf0.as_mut_ptr() as *mut f32, total_floats) };

    let mut seed = 0xD1B5_4A32_D192_ED03u64;
    let cut = (op.d / 32).max(16);
    let mut norm0_sq = 0.0f64;
    for i in 0..n {
        if mm_only && op.in_s5[i] {
            continue;
        }
        let z = op.z_vals[i] as usize;
        let bal = z.min(op.d - z);
        let amp = if mm_only {
            if bal * 4 < op.d { 2.0 } else { 0.5 }
        } else if bal < cut {
            3.0
        } else {
            0.2
        };
        let ang = 2.0 * PI * splitmix64_unit_f64(&mut seed);
        let val64 = C64::from_polar(amp, ang);
        norm0_sq += val64.norm_sq();
        let re = val64.re as f32;
        let im = val64.im as f32;
        let base = i * stride;
        for l in 0..L {
            b0_slice[base + 2 * l] = re;
            b0_slice[base + 2 * l + 1] = im;
        }
    }
    let inv0 = (1.0 / norm0_sq.sqrt()) as f32;
    for x in b0_slice.iter_mut() {
        *x *= inv0;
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

    let work_len = if mm_only { op.m5_indices.len() } else { n };
    // Clamp to 6 physical cores on Ryzen for memory-bound streaming kernels (`<= 8` cap).
    let w_threads = threads.clamp(1, 6).min(work_len.max(1));
    let barrier = SpinBarrier::new(w_threads);
    let partial_sq: Vec<[AtomicU64; L]> = (0..w_threads)
        .map(|_| std::array::from_fn(|_| AtomicU64::new(0)))
        .collect();
    let inv_norm: [AtomicU64; L] = std::array::from_fn(|_| AtomicU64::new(1.0f64.to_bits()));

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
                Some((0..L).map(|_| Vec::with_capacity(steps)).collect::<Vec<Vec<f64>>>())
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

                    let mut c0_scaled = [0.0f32; L];
                    let mut rot1_re = [0.0f32; L];
                    let mut rot1_im = [0.0f32; L];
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

                    let mut sq = [0.0f64; L];
                    #[cfg(target_arch = "x86_64")]
                    unsafe {
                        step_lanes_f32_sse2::<P, S, L>(
                            op,
                            ph_ref,
                            src,
                            dst,
                            start,
                            end,
                            mm_only,
                            &c0_scaled,
                            &rot1_re,
                            &rot1_im,
                            &mut sq,
                        );
                    }
                    #[cfg(not(target_arch = "x86_64"))]
                    {
                        let mut run_row_scalar = |i: usize| {
                            let b0_i = unsafe { *op.j0.get_unchecked(i) as usize } * stride;
                            let b1_i = unsafe { *op.j1.get_unchecked(i) as usize } * stride;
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
                        if mm_only {
                            for &idx_u32 in &op.m5_indices[start..end] {
                                run_row_scalar(idx_u32 as usize);
                            }
                        } else {
                            for i in start..end {
                                run_row_scalar(i);
                            }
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
                            assert!(nrm > 0.0, "Collapsed norm in power_windows_batched_f32_multi");
                            logs_vec[l].push(nrm.ln());
                            inv_ref[l].store((1.0 / nrm).to_bits(), Ordering::Relaxed);
                        }
                    }
                    barrier_ref.wait();
                }
                logs_opt
            }));
        }
        let mut final_logs = None;
        for h in handles {
            if let Some(l) = h.join().unwrap() {
                final_logs = Some(l);
            }
        }
        final_logs.expect("Thread 0 must return logs")
    });

    let inv_final: [f64; L] = std::array::from_fn(|l| f64::from_bits(inv_norm[l].load(Ordering::Relaxed)));
    let final_slice = if (steps & 1) == 0 {
        unsafe { std::slice::from_raw_parts(buf0.as_ptr() as *const f32, total_floats) }
    } else {
        unsafe { std::slice::from_raw_parts(buf1.as_ptr() as *const f32, total_floats) }
    };
    let mut mass_5 = [0.0f64; L];
    let mut mass_13 = [0.0f64; L];
    for i in 0..n {
        let base = i * stride;
        let s5 = op.in_s5[i];
        let s13 = op.in_s13[i];
        if s5 || s13 {
            for l in 0..L {
                let re = final_slice[base + 2 * l] as f64;
                let im = final_slice[base + 2 * l + 1] as f64;
                let nsq = (re * re + im * im) * inv_final[l] * inv_final[l];
                if s5 {
                    mass_5[l] += nsq;
                }
                if s13 {
                    mass_13[l] += nsq;
                }
            }
        }
    }

    let mid = steps / 2;
    let tail = (steps - mid) / 2;
    std::array::from_fn(|sd| {
        std::array::from_fn(|p| {
            let l = sd * P + p;
            let r1 = (logs[l][mid..(mid + tail)].iter().sum::<f64>() / (tail as f64)).exp();
            let r2 = (logs[l][(mid + tail)..steps].iter().sum::<f64>()
                / ((steps - mid - tail) as f64))
                .exp();
            SpectralEstimate {
                abs_lambda: r2,
                residual: f64::NAN,
                conv_delta: (r2 - r1).abs(),
                small_mass_1_5: mass_5[l],
                small_mass_1_13: mass_13[l],
            }
        })
    })
}

/// DRAM-halved `f32`-vector batched multi-phase power iteration with `f64` norm accumulation.
pub fn power_windows_batched_f32<const P: usize>(
    op: &PrimOp,
    theta: f64,
    phis: &[f64],
    custom_phases: Option<&[C64]>,
    mm_only: bool,
    steps: usize,
    threads: usize,
) -> Vec<SpectralEstimate> {
    let ph_arr = custom_phases.unwrap_or(&op.phases);
    let res = power_windows_batched_f32_multi::<P, 1, P>(
        op,
        theta,
        phis,
        [ph_arr],
        mm_only,
        steps,
        threads,
    );
    res[0].to_vec()
}

/// Simultaneous 3-seed x `P`-phase batched `f32` power iteration (`L = 3 * P` lanes) sharing `j0, j1`.
pub fn power_windows_batched_f32_3seeds<const P: usize, const L: usize>(
    op: &PrimOp,
    theta: f64,
    phis: &[f64],
    phase_sets: [&[C64]; 3],
    steps: usize,
    threads: usize,
) -> [[SpectralEstimate; P]; 3] {
    power_windows_batched_f32_multi::<P, 3, L>(op, theta, phis, phase_sets, false, steps, threads)
}

/// Simultaneous 9-seed (`rand_m`, `rand_all`, `rand_s` x 3) x `P`-phase batched `f32` power iteration (`L = 9 * P`).
pub fn power_windows_batched_f32_9seeds<const P: usize, const L: usize>(
    op: &PrimOp,
    theta: f64,
    phis: &[f64],
    phase_sets: [&[C64]; 9],
    steps: usize,
    threads: usize,
) -> [[SpectralEstimate; P]; 9] {
    power_windows_batched_f32_multi::<P, 9, L>(op, theta, phis, phase_sets, false, steps, threads)
}

/// Fused 9-seed single-phase (`phi = best_phi`) batched `f32` power iteration (`9` active lanes, `10`-lane 16B-aligned stride).
pub fn power_windows_batched_f32_9seeds_single_phi(
    op: &PrimOp,
    theta: f64,
    phi: f64,
    phase_sets: [&[C64]; 9],
    steps: usize,
    threads: usize,
) -> [SpectralEstimate; 9] {
    assert!(steps >= 100);
    const S: usize = 9;
    const L_PAD: usize = 10; // 20 floats = 80 bytes per row -> 16-byte aligned for _mm_stream_ps
    const STRIDE: usize = 20;
    let n = op.dim();
    let total_floats = n * STRIDE;
    let n_blocks = total_floats.div_ceil(16);
    let mut buf0 = vec![Align64([0.0f32; 16]); n_blocks];
    let mut buf1 = vec![Align64([0.0f32; 16]); n_blocks];
    let b0_slice = unsafe { std::slice::from_raw_parts_mut(buf0.as_mut_ptr() as *mut f32, total_floats) };

    let mut seed = 0xD1B5_4A32_D192_ED03u64;
    let cut = (op.d / 32).max(16);
    let mut norm0_sq = 0.0f64;
    for i in 0..n {
        let z = op.z_vals[i] as usize;
        let bal = z.min(op.d - z);
        let amp = if bal < cut { 3.0 } else { 0.2 };
        let ang = 2.0 * PI * splitmix64_unit_f64(&mut seed);
        let val64 = C64::from_polar(amp, ang);
        norm0_sq += val64.norm_sq();
        let re = val64.re as f32;
        let im = val64.im as f32;
        let base = i * STRIDE;
        for l in 0..S {
            b0_slice[base + 2 * l] = re;
            b0_slice[base + 2 * l + 1] = im;
        }
    }
    let inv0 = (1.0 / norm0_sq.sqrt()) as f32;
    for x in b0_slice.iter_mut() {
        *x *= inv0;
    }

    let mut ph_packed = vec![C32::zero(); n * S];
    for i in 0..n {
        for sd in 0..S {
            ph_packed[i * S + sd] = C32::from_c64(phase_sets[sd][i]);
        }
    }
    let base_rot1 = C64::from_polar(theta, -phi);
    let c0_base = 1.0 - theta;

    let w_threads = threads.clamp(1, 6).min(n.max(1));
    let barrier = SpinBarrier::new(w_threads);
    let partial_sq: Vec<[AtomicU64; S]> = (0..w_threads)
        .map(|_| std::array::from_fn(|_| AtomicU64::new(0)))
        .collect();
    let inv_norm: [AtomicU64; S] = std::array::from_fn(|_| AtomicU64::new(1.0f64.to_bits()));

    let ptr0 = SharedF32Ptr(buf0.as_mut_ptr() as *mut f32);
    let ptr1 = SharedF32Ptr(buf1.as_mut_ptr() as *mut f32);
    let ph_ref = &ph_packed;
    let partial_ref = &partial_sq;
    let inv_ref = &inv_norm;

    let logs: Vec<Vec<f64>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(w_threads);
        for tid in 0..w_threads {
            let start = (tid * n) / w_threads;
            let end = ((tid + 1) * n) / w_threads;
            let barrier_ref = &barrier;
            let p0 = &ptr0;
            let p1 = &ptr1;
            let mut logs_opt = if tid == 0 {
                Some((0..S).map(|_| Vec::with_capacity(steps)).collect::<Vec<Vec<f64>>>())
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
                    for l in 0..S {
                        let s_l = f64::from_bits(inv_ref[l].load(Ordering::Relaxed));
                        c0_scaled[l] = (c0_base * s_l) as f32;
                        let r1 = base_rot1.scale(s_l);
                        rot1_re[l] = r1.re as f32;
                        rot1_im[l] = r1.im as f32;
                    }

                    let mut sq = [0.0f64; S];
                    #[cfg(target_arch = "x86_64")]
                    unsafe {
                        use std::arch::x86_64::{
                            _mm_add_pd, _mm_add_ps, _mm_cvtps_pd, _mm_load_ps, _mm_mul_ps,
                            _mm_prefetch, _mm_set_ps, _mm_setzero_pd, _mm_sfence, _mm_shuffle_ps,
                            _mm_storeu_pd, _mm_stream_ps, _MM_HINT_T0,
                        };
                        let mut sq_acc = [_mm_setzero_pd(); 5];
                        let sp = src.as_ptr();
                        let dp = dst.0;
                        for i in start..end {
                            if i + 16 < end {
                                let nb1 = (*op.j1.get_unchecked(i + 16) as usize) * STRIDE;
                                _mm_prefetch(sp.add(nb1) as *const i8, _MM_HINT_T0);
                            }
                            let b0_i = (*op.j0.get_unchecked(i) as usize) * STRIDE;
                            let b1_i = (*op.j1.get_unchecked(i) as usize) * STRIDE;
                            let out_i = i * STRIDE;
                            let ph_base = i * S;
                            for k in 0..5usize {
                                let l0 = 2 * k;
                                let l1 = l0 + 1;
                                let ph0 = *ph_ref.get_unchecked(ph_base + l0);
                                let ph1 = if l1 < S {
                                    *ph_ref.get_unchecked(ph_base + l1)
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
                        }
                        _mm_sfence();
                        let mut tmp_pair = [0.0f64; 2];
                        for k in 0..4usize {
                            _mm_storeu_pd(tmp_pair.as_mut_ptr(), sq_acc[k]);
                            sq[2 * k] = tmp_pair[0];
                            sq[2 * k + 1] = tmp_pair[1];
                        }
                        _mm_storeu_pd(tmp_pair.as_mut_ptr(), sq_acc[4]);
                        sq[8] = tmp_pair[0];
                    }
                    #[cfg(not(target_arch = "x86_64"))]
                    {
                        for i in start..end {
                            let b0_i = unsafe { *op.j0.get_unchecked(i) as usize } * STRIDE;
                            let b1_i = unsafe { *op.j1.get_unchecked(i) as usize } * STRIDE;
                            let out_i = i * STRIDE;
                            for l in 0..S {
                                let ph = unsafe { *ph_ref.get_unchecked(i * S + l) };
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
                    }

                    for l in 0..S {
                        partial_ref[tid][l].store(sq[l].to_bits(), Ordering::Relaxed);
                    }
                    barrier_ref.wait();
                    if let Some(ref mut logs_vec) = logs_opt {
                        for l in 0..S {
                            let mut sum_sq = 0.0f64;
                            for t in 0..w_threads {
                                sum_sq += f64::from_bits(partial_ref[t][l].load(Ordering::Relaxed));
                            }
                            let nrm = sum_sq.sqrt();
                            assert!(nrm > 0.0, "Collapsed norm in power_windows_batched_f32_9seeds_single_phi");
                            logs_vec[l].push(nrm.ln());
                            inv_ref[l].store((1.0 / nrm).to_bits(), Ordering::Relaxed);
                        }
                    }
                    barrier_ref.wait();
                }
                logs_opt
            }));
        }
        let mut final_logs = None;
        for h in handles {
            if let Some(l) = h.join().unwrap() {
                final_logs = Some(l);
            }
        }
        final_logs.expect("Thread 0 must return logs")
    });

    let inv_final: [f64; S] = std::array::from_fn(|l| f64::from_bits(inv_norm[l].load(Ordering::Relaxed)));
    let final_slice = if (steps & 1) == 0 {
        unsafe { std::slice::from_raw_parts(buf0.as_ptr() as *const f32, total_floats) }
    } else {
        unsafe { std::slice::from_raw_parts(buf1.as_ptr() as *const f32, total_floats) }
    };
    let mut mass_5 = [0.0f64; S];
    let mut mass_13 = [0.0f64; S];
    for i in 0..n {
        let base = i * STRIDE;
        let s5 = op.in_s5[i];
        let s13 = op.in_s13[i];
        if s5 || s13 {
            for l in 0..S {
                let re = final_slice[base + 2 * l] as f64;
                let im = final_slice[base + 2 * l + 1] as f64;
                let nsq = (re * re + im * im) * inv_final[l] * inv_final[l];
                if s5 {
                    mass_5[l] += nsq;
                }
                if s13 {
                    mass_13[l] += nsq;
                }
            }
        }
    }

    let mid = steps / 2;
    let tail = (steps - mid) / 2;
    std::array::from_fn(|l| {
        let r1 = (logs[l][mid..(mid + tail)].iter().sum::<f64>() / (tail as f64)).exp();
        let r2 = (logs[l][(mid + tail)..steps].iter().sum::<f64>()
            / ((steps - mid - tail) as f64))
            .exp();
        SpectralEstimate {
            abs_lambda: r2,
            residual: f64::NAN,
            conv_delta: (r2 - r1).abs(),
            small_mass_1_5: mass_5[l],
            small_mass_1_13: mass_13[l],
        }
    })
}

/// Exact DAG nilpotency verification on `S(delta)` (`|z|_d < (num/den) * d`) via Kahn's topological sort.
#[derive(Clone, Debug)]
pub struct DagCheckResult {
    pub d: usize,
    pub delta_num: u64,
    pub delta_den: u64,
    pub s_size: usize,
    pub has_cycle: bool,
    pub longest_path_len: usize,
    pub theoretical_bound: usize,
    pub within_bound: bool,
}

pub fn ass_dag_check(d: usize, a: u64, delta_num: u64, delta_den: u64) -> DagCheckResult {
    assert!(d >= 3 && (d as u64) % 2 == 1 && gcd_u64(d as u64, 2 * a) == 1);
    let d64 = d as u64;
    let inv2 = mod_inv_u64(2, d64) as u128;
    let inv2a = (inv2 * (a as u128)) % (d as u128);

    let mut s_nodes = Vec::new();
    let mut z_to_s = vec![u32::MAX; d];
    for z in 1..d {
        let bal = z.min(d - z) as u128;
        if bal * (delta_den as u128) < (d as u128) * (delta_num as u128)
            && gcd_u64(z as u64, d64) == 1
        {
            z_to_s[z] = s_nodes.len() as u32;
            s_nodes.push(z);
        }
    }
    let m = s_nodes.len();
    let bound = if m == 0 {
        0
    } else {
        ((d as f64) * (delta_num as f64) / (delta_den as f64))
            .log2()
            .floor() as usize
            + 1
    };
    if m == 0 {
        return DagCheckResult {
            d,
            delta_num,
            delta_den,
            s_size: 0,
            has_cycle: false,
            longest_path_len: 0,
            theoretical_bound: 0,
            within_bound: true,
        };
    }

    let mut edges = vec![[u32::MAX; 2]; m];
    let mut indeg = vec![0u32; m];
    for (u, &z) in s_nodes.iter().enumerate() {
        let r0 = ((inv2 * (z as u128)) % (d as u128)) as usize;
        let r1 = ((inv2a * (z as u128)) % (d as u128)) as usize;
        let v0 = z_to_s[r0];
        let v1 = z_to_s[r1];
        if v0 != u32::MAX {
            edges[u][0] = v0;
            indeg[v0 as usize] += 1;
        }
        if v1 != u32::MAX && v1 != v0 {
            edges[u][1] = v1;
            indeg[v1 as usize] += 1;
        }
    }

    let mut queue = VecDeque::new();
    let mut dp = vec![1usize; m];
    for (u, &deg) in indeg.iter().enumerate() {
        if deg == 0 {
            queue.push_back(u);
        }
    }
    let mut visited = 0usize;
    let mut max_len = 0usize;
    while let Some(u) = queue.pop_front() {
        visited += 1;
        max_len = max_len.max(dp[u]);
        for &v_u32 in &edges[u] {
            if v_u32 == u32::MAX {
                continue;
            }
            let v = v_u32 as usize;
            dp[v] = dp[v].max(dp[u] + 1);
            indeg[v] -= 1;
            if indeg[v] == 0 {
                queue.push_back(v);
            }
        }
    }

    let has_cycle = visited < m;
    DagCheckResult {
        d,
        delta_num,
        delta_den,
        s_size: m,
        has_cycle,
        longest_path_len: max_len,
        theoretical_bound: bound,
        within_bound: !has_cycle && max_len <= bound,
    }
}

/// Exact `O(k m d)` rolling DP computing weight-`m` residue histogram `#{v in {0,1}^k : |v|=m, C_a(v) % d = c}`.
pub fn rolling_c_histogram_u64(d: usize, a: u64, k: usize, m: usize) -> Vec<u64> {
    assert!(d >= 1 && m <= k);
    let mut dp = vec![0u64; (m + 1) * d];
    dp[0] = 1;
    let mut shift = 1usize % d;
    let a_mod = (a as usize) % d;
    for t in 0..k {
        let w_max = t.min(m.saturating_sub(1));
        let w_min = (m + t).saturating_sub(k);
        if m > 0 && w_min <= w_max {
            for w in (w_min..=w_max).rev() {
                let (head, tail) = dp.split_at_mut((w + 1) * d);
                let src = &head[(w * d)..((w + 1) * d)];
                let dst = &mut tail[0..d];
                let mut c = shift;
                for &cnt in src {
                    if cnt != 0 {
                        dst[c] = dst[c].checked_add(cnt).expect("u64 overflow in DP");
                    }
                    c += a_mod;
                    while c >= d {
                        c -= d;
                    }
                }
            }
        }
        shift = (shift * 2) % d;
    }
    dp[(m * d)..((m + 1) * d)].to_vec()
}

/// Exact `u128` rolling DP for multi-cycle Schur bottleneck (`n*k <= 64`).
pub fn rolling_c_histogram_u128(d: usize, a: u64, k: usize, m: usize) -> Vec<u128> {
    assert!(d >= 1 && m <= k);
    let mut dp = vec![0u128; (m + 1) * d];
    dp[0] = 1;
    let mut shift = 1usize % d;
    let a_mod = (a as usize) % d;
    for t in 0..k {
        let w_max = t.min(m.saturating_sub(1));
        let w_min = (m + t).saturating_sub(k);
        if m > 0 && w_min <= w_max {
            for w in (w_min..=w_max).rev() {
                let (head, tail) = dp.split_at_mut((w + 1) * d);
                let src = &head[(w * d)..((w + 1) * d)];
                let dst = &mut tail[0..d];
                let mut c = shift;
                for &cnt in src {
                    if cnt != 0 {
                        dst[c] = dst[c].checked_add(cnt).expect("u128 overflow in DP");
                    }
                    c += a_mod;
                    while c >= d {
                        c -= d;
                    }
                }
            }
        }
        shift = (shift * 2) % d;
    }
    dp[(m * d)..((m + 1) * d)].to_vec()
}

/// Iterative in-place radix-2 Cooley-Tukey FFT (`len = n` must be a power of 2).
pub fn radix2_fft(buf: &mut [C64], inverse: bool) {
    let n = buf.len();
    assert!(n.is_power_of_two(), "FFT length must be a power of two");
    if n <= 1 {
        return;
    }
    // Bit-reversal permutation
    let mut j = 0usize;
    for i in 1..n {
        let mut bit = n >> 1;
        while (j & bit) != 0 {
            j ^= bit;
            bit >>= 1;
        }
        j ^= bit;
        if i < j {
            buf.swap(i, j);
        }
    }

    let sign = if inverse { 2.0 } else { -2.0 };
    let mut len = 2usize;
    while len <= n {
        let half = len >> 1;
        let ang_step = sign * PI / (len as f64);
        let wlen = C64::from_polar(1.0, ang_step);
        for start in (0..n).step_by(len) {
            let mut w = C64::one();
            for k in 0..half {
                if (k & 63) == 0 && k > 0 {
                    w = C64::from_polar(1.0, ang_step * (k as f64));
                }
                let u = buf[start + k];
                let t = w * buf[start + k + half];
                buf[start + k] = u + t;
                buf[start + k + half] = u - t;
                w = w * wlen;
            }
        }
        len <<= 1;
    }

    if inverse {
        let inv_n = 1.0 / (n as f64);
        for x in buf.iter_mut() {
            *x = x.scale(inv_n);
        }
    }
}

/// Zero-dependency Bluestein chirp-z DFT computing `X[z] = sum_{r=0}^{d-1} x[r] * exp(+2*pi*i * z * r / d)`.
pub fn bluestein_dft(x: &[f64]) -> Vec<C64> {
    let d = x.len();
    if d == 0 {
        return Vec::new();
    }
    if d == 1 {
        return vec![C64::new(x[0], 0.0)];
    }
    let n = (2 * d - 1).next_power_of_two();
    let two_d = (2 * d) as u64;
    let pi_over_d = PI / (d as f64);

    let mut chirp = Vec::with_capacity(d);
    for k in 0..d {
        let k2 = ((k as u64) * (k as u64)) % two_d;
        chirp.push(C64::from_polar(1.0, pi_over_d * (k2 as f64)));
    }

    let mut a_buf = vec![C64::zero(); n];
    let mut b_buf = vec![C64::zero(); n];
    for r in 0..d {
        a_buf[r] = chirp[r].scale(x[r]);
    }
    b_buf[0] = chirp[0].conj();
    for k in 1..d {
        let c = chirp[k].conj();
        b_buf[k] = c;
        b_buf[n - k] = c;
    }

    radix2_fft(&mut a_buf, false);
    radix2_fft(&mut b_buf, false);
    for i in 0..n {
        a_buf[i] = a_buf[i] * b_buf[i];
    }
    radix2_fft(&mut a_buf, true);

    let mut out = Vec::with_capacity(d);
    for z in 0..d {
        out.push(chirp[z] * a_buf[z]);
    }
    out
}

/// Compute `S(z_0) = sum_{|v|=m} exp(2*pi*i * z_0 * 2^{-k} * C_a(v) / d)` for all `z_0 in 0..d` in `O(d log d)`.
pub fn exponential_sums_bluestein(counts: &[u64], k: u32) -> Vec<C64> {
    let d = counts.len();
    if d == 1 {
        return vec![C64::new(counts[0] as f64, 0.0)];
    }
    let inv2 = mod_inv_u64(2, d as u64) as u128;
    let inv2k = pow_mod_u128(inv2, k as u64, d as u128) as usize;
    let mut perm = vec![0.0f64; d];
    for (c, &cnt) in counts.iter().enumerate() {
        if cnt != 0 {
            let r = ((inv2k as u128 * c as u128) % (d as u128)) as usize;
            perm[r] = cnt as f64;
        }
    }
    bluestein_dft(&perm)
}

/// Generate membership vector for subgroup `H_d = <2, a> <= (Z/dZ)^*` and return `(in_hd, h_order)`.
pub fn subgroup_hd(d: usize, a: u64) -> (Vec<bool>, usize) {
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
    (in_hd, order)
}

/// Check if balanced lift `z0` or `-(d - z0)` is an exact unwrapped `{2, 3}`-smooth integer `+- 2^u 3^w`.
pub fn smooth_rep_2_3(z0: usize, d: usize) -> Option<(i32, u32, u32)> {
    for (sign, val0) in [(1i32, z0), (-1i32, d - z0)] {
        if val0 == 0 {
            continue;
        }
        let mut x = val0;
        let mut u = 0u32;
        while x % 2 == 0 {
            x /= 2;
            u += 1;
        }
        let mut w = 0u32;
        while x % 3 == 0 {
            x /= 3;
            w += 1;
        }
        if x == 1 {
            return Some((sign, u, w));
        }
    }
    None
}

/// Mobius function `mu(n)` for positive `n`.
pub fn mobius(mut n: u64) -> i64 {
    if n == 1 {
        return 1;
    }
    let mut primes = 0i64;
    let mut f = 2u64;
    while f * f <= n {
        if n % f == 0 {
            n /= f;
            if n % f == 0 {
                return 0;
            }
            primes += 1;
        }
        f += if f == 2 { 1 } else { 2 };
    }
    if n > 1 {
        primes += 1;
    }
    if primes % 2 == 0 {
        1
    } else {
        -1
    }
}

/// Euler totient `phi(n)` for positive `n`.
pub fn euler_phi(mut n: u64) -> u64 {
    let mut res = n;
    let mut f = 2u64;
    while f * f <= n {
        if n % f == 0 {
            while n % f == 0 {
                n /= f;
            }
            res -= res / f;
        }
        f += if f == 2 { 1 } else { 2 };
    }
    if n > 1 {
        res -= res / n;
    }
    res
}

/// All divisors of `n` in ascending order.
pub fn divisors(n: u64) -> Vec<u64> {
    let mut small = Vec::new();
    let mut large = Vec::new();
    let mut i = 1u64;
    while i * i <= n {
        if n % i == 0 {
            small.push(i);
            if i * i != n {
                large.push(n / i);
            }
        }
        i += 1;
    }
    small.extend(large.into_iter().rev());
    small
}

/// Exact Theorem 2 Mobius trace integral on `W_prim(d)` for `(n*k, n*m)`:
/// returns `(mobius_sum, integral_val, schur_lb, ceiling_2_inv_n)`.
pub fn schur_trace_mobius(
    d: usize,
    a: u64,
    k: usize,
    m: usize,
    n: usize,
    theta: f64,
) -> (i128, f64, f64, f64) {
    let nk = n * k;
    let nm = n * m;
    assert!(nk <= 64, "n*k exceeds 64");
    let counts = rolling_c_histogram_u128(d, a, nk, nm);
    let binom = binom_u128(nk as u32, nm as u32) as i128;

    let mut mobius_sum = 0i128;
    for g in divisors(d as u64) {
        let mu = mobius(g);
        if mu == 0 {
            continue;
        }
        let step = (d as u64 / g) as usize;
        let mut n0_sub = 0u128;
        let mut idx = 0usize;
        while idx < d {
            n0_sub += counts[idx];
            idx += step;
        }
        let term = (step as i128) * (n0_sub as i128) - binom;
        mobius_sum += (mu as i128) * term;
    }

    let log_w = ((nk - nm) as f64) * (1.0 - theta).ln() + (nm as f64) * theta.ln();
    let integral_val = log_w.exp() * (mobius_sum as f64);
    let phi_d = euler_phi(d as u64) as f64;
    let schur_lb = if mobius_sum != 0 {
        let log_abs = log_w + (mobius_sum.unsigned_abs() as f64).ln() - phi_d.ln();
        (log_abs / (nk as f64)).exp()
    } else {
        0.0
    };
    let ceiling = 2.0f64.powf(-1.0 / (n as f64));
    (mobius_sum, integral_val, schur_lb, ceiling)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dense_qr_and_arnoldi_match_canonical_h006() {
        let th3 = 1.0 / 3.0f64.log2();
        // D3(8, 5) = 13: exact dense QR vs Arnoldi
        let op13 = PrimOp::new(13, 3);
        let qr13 = dense_qr_top_eigenpair(&op13, th3, PI / 3.0, None, false);
        let ar13 = arnoldi_top_eigenpair(&op13, th3, PI / 3.0, None, false, 12, 5);
        assert!((qr13.abs_lambda - 0.770186).abs() < 2e-5);
        assert!((qr13.abs_lambda - ar13.abs_lambda).abs() < 1e-10);
        assert!(qr13.residual < 1e-10);

        // D3(10, 6) = 295 (composite 5 * 59): dense QR vs Arnoldi on W_prim(295)
        let op295 = PrimOp::new(295, 3);
        let qr295 = dense_qr_top_eigenpair(&op295, th3, PI, None, false);
        let ar295 = arnoldi_top_eigenpair(&op295, th3, PI, None, false, 150, 12);
        assert!(qr295.residual < 1e-12);
        assert!(
            (qr295.abs_lambda - ar295.abs_lambda).abs() < 1e-5,
            "qr295={qr295:?} vs ar295={ar295:?}"
        );

        // D3(16, 10) = 6487: Arnoldi converges to < 5e-8 residual around ~0.790
        let op6487 = PrimOp::new(6487, 3);
        let ar6487 = arnoldi_top_eigenpair(&op6487, th3, PI, None, false, 80, 12);
        assert!(ar6487.abs_lambda > 0.785 && ar6487.abs_lambda < 0.795, "ar6487={ar6487:?}");
        assert!(ar6487.residual < 5e-8, "ar6487={ar6487:?}");
    }

    #[test]
    fn test_power_rate_windows_matches_arnoldi() {
        let th3 = 1.0 / 3.0f64.log2();
        let op = PrimOp::new(6487, 3);
        let ar = arnoldi_top_eigenpair(&op, th3, PI, None, false, 80, 12);
        let pw = power_rate_windows(&op, th3, PI, None, false, 320);
        assert!(
            (ar.abs_lambda - pw.abs_lambda).abs() < 2e-3,
            "Arnoldi {} vs power {}",
            ar.abs_lambda,
            pw.abs_lambda
        );
        assert!(pw.conv_delta < 1e-3);

        let ar_mm = arnoldi_top_eigenpair(&op, th3, PI, None, true, 80, 12);
        let pw_mm = power_rate_windows(&op, th3, PI, None, true, 320);
        assert!(
            (ar_mm.abs_lambda - pw_mm.abs_lambda).abs() < 5e-3,
            "MM Arnoldi {} vs power {}",
            ar_mm.abs_lambda,
            pw_mm.abs_lambda
        );

        let phis4 = [0.0, PI / 2.0, PI, 1.5 * PI];
        let batched = power_windows_batched::<4>(&op, th3, &phis4, None, false, 320, 4);
        assert!((batched[2].abs_lambda - pw.abs_lambda).abs() < 1e-11);
        assert!((batched[2].small_mass_1_5 - pw.small_mass_1_5).abs() < 1e-11);
        let batched_mm = power_windows_batched::<4>(&op, th3, &phis4, None, true, 320, 4);
        assert!((batched_mm[2].abs_lambda - pw_mm.abs_lambda).abs() < 1e-11);

        let batched32 = power_windows_batched_f32::<4>(&op, th3, &phis4, None, false, 320, 4);
        assert!((batched32[2].abs_lambda - pw.abs_lambda).abs() < 1e-6);
        assert!((batched32[2].small_mass_1_5 - pw.small_mass_1_5).abs() < 1e-5);
        let batched32_mm = power_windows_batched_f32::<4>(&op, th3, &phis4, None, true, 320, 4);
        assert!((batched32_mm[2].abs_lambda - pw_mm.abs_lambda).abs() < 1e-6);
    }

    #[test]
    fn test_ass_dag_nilpotency_and_p19_counterexample() {
        for &d in &[13usize, 175, 295, 1909, 6487, 84997] {
            let res = ass_dag_check(d, 3, 1, 5);
            assert!(!res.has_cycle, "Unexpected cycle in S(1/5) for d={d}");
            assert!(
                res.within_bound,
                "Path {} exceeded bound {} for d={d}",
                res.longest_path_len, res.theoretical_bound
            );
        }
        // Sharpness witness: p = 19, delta = 0.27 MUST contain the 5 -> 17 -> 16 -> 5 3-cycle!
        let res19 = ass_dag_check(19, 3, 27, 100);
        assert!(res19.has_cycle, "Expected 3-cycle in S(0.27) for p=19");
        let res19_safe = ass_dag_check(19, 3, 1, 5);
        assert!(!res19_safe.has_cycle);
        assert!(res19_safe.within_bound);

        // d = 5 sharpness witness: delta = 0.201 admits 1 <-> 4 2-cycle; delta = 1/5 is acyclic.
        let res5_cyc = ass_dag_check(5, 3, 201, 1000);
        assert!(res5_cyc.has_cycle, "Expected 2-cycle in S(0.201) for d=5");
        let res5_safe = ass_dag_check(5, 3, 1, 5);
        assert!(!res5_safe.has_cycle);
        assert!(res5_safe.within_bound);
    }

    #[test]
    fn test_rolling_dp_matches_exhaustive_enumeration() {
        // Exhaustively check (k=10, m=6, d=295) and (k=12, m=7, d=1909)
        for &(k, m, d) in &[(10usize, 6usize, 295usize), (12, 7, 1909)] {
            let dp_counts = rolling_c_histogram_u64(d, 3, k, m);
            let mut exact = vec![0u64; d];
            let mut word = vec![0u8; k];
            for mask in 0usize..(1usize << k) {
                if mask.count_ones() as usize != m {
                    continue;
                }
                for b in 0..k {
                    word[b] = ((mask >> b) & 1) as u8;
                }
                let c = (compute_c_word(3, &word) % (d as u128)) as usize;
                exact[c] += 1;
            }
            assert_eq!(dp_counts, exact, "DP mismatch for k={k}, m={m}, d={d}");
            assert_eq!(
                dp_counts.iter().sum::<u64>() as u128,
                binom_u128(k as u32, m as u32)
            );
        }
    }

    #[test]
    fn test_bluestein_dft_matches_naive_and_parseval() {
        // Direct DFT parity on non-power-of-two d = 173
        let d = 173usize;
        let mut x = vec![0.0f64; d];
        let mut seed = 0x1234_5678_9ABC_DEF0u64;
        for xi in &mut x {
            *xi = splitmix64_unit_f64(&mut seed) * 10.0 - 5.0;
        }
        let fast = bluestein_dft(&x);
        for z in 0..d {
            let mut naive = C64::zero();
            for r in 0..d {
                let ang = 2.0 * PI * ((z * r) as f64) / (d as f64);
                naive = naive + C64::from_polar(x[r], ang);
            }
            assert!(
                (fast[z] - naive).norm() < 1e-10,
                "Bluestein mismatch at z={z}: {:?} vs {:?}",
                fast[z],
                naive
            );
        }

        // Parseval identities on D3(12, 7) = 1909
        let (k, m, d2) = (12usize, 7usize, 1909usize);
        let counts = rolling_c_histogram_u64(d2, 3, k, m);
        let s_vals = exponential_sums_bluestein(&counts, k as u32);
        let binom = binom_u128(k as u32, m as u32) as f64;
        let n0 = counts[0] as f64;
        let e_coll: u128 = counts.iter().map(|&c| (c as u128) * (c as u128)).sum();
        let sum_nz = s_vals[1..].iter().copied().fold(C64::zero(), |a, b| a + b);
        let rhs1 = (d2 as f64) * n0 - binom;
        let err1 = (sum_nz - C64::new(rhs1, 0.0)).norm() / ((d2 as f64) * binom);
        let sum_sq: f64 = s_vals.iter().map(|s| s.norm_sq()).sum();
        let rhs2 = (d2 as f64) * (e_coll as f64);
        let err2 = (sum_sq - rhs2).abs() / rhs2;
        assert!(err1 < 1e-11, "Parseval err1 = {err1}");
        assert!(err2 < 1e-11, "Parseval err2 = {err2}");
    }

    #[test]
    fn test_theorem2_mobius_trace_vs_exact_quadrature() {
        let th3 = 1.0 / 3.0f64.log2();
        // Verify on (8, 5) = 13 for n = 1 and n = 2, and (10, 6) = 295 for n = 1
        for &(k, m, d, n) in &[(8usize, 5usize, 13usize, 1usize), (8, 5, 13, 2), (10, 6, 295, 1)] {
            let (_msum, formula_val, lb, _ceil) = schur_trace_mobius(d, 3, k, m, n, th3);
            assert!(lb >= 0.0 && lb < 1.0, "lb={lb}");

            let op = PrimOp::new(d, 3);
            let nk = n * k;
            let nm = n * m;
            let n_quad = nk + 6;
            let mut quad_acc = C64::zero();
            for p_idx in 0..n_quad {
                let phi = 2.0 * PI * (p_idx as f64) / (n_quad as f64);
                let mat = op.dense_matrix(th3, phi, None, false);
                let dim = mat.len();
                // Matrix power mat^nk trace via column propagation
                let mut tr = C64::zero();
                let mut col = vec![C64::zero(); dim];
                let mut tmp = vec![C64::zero(); dim];
                for j in 0..dim {
                    col.fill(C64::zero());
                    col[j] = C64::one();
                    for _ in 0..nk {
                        op.matvec(th3, phi, None, &col, &mut tmp);
                        std::mem::swap(&mut col, &mut tmp);
                    }
                    tr = tr + col[j];
                }
                quad_acc = quad_acc + C64::from_polar(1.0, (nm as f64) * phi) * tr;
            }
            let quad_val = quad_acc.scale(1.0 / (n_quad as f64));
            assert!(
                (quad_val.re - formula_val).abs() < 1e-11 && quad_val.im.abs() < 1e-11,
                "Mobius trace mismatch at d={d}, n={n}: quad={quad_val:?}, formula={formula_val}"
            );
        }
    }

    #[test]
    fn test_ablations_and_smooth_anchor_witness() {
        let th3 = 1.0 / 3.0f64.log2();
        // Smooth anchor witness on D3(16, 10) = 6487: z0 = 243 = 3^5; reject wrapped control (795, 6481).
        assert_eq!(smooth_rep_2_3(243, 6487), Some((1, 0, 5)));
        assert_eq!(smooth_rep_2_3(6487 - 243, 6487), Some((-1, 0, 5)));
        assert_eq!(smooth_rep_2_3(795, 6481), None);

        // Ablation invariants on d = 295: A_MM matches zeroed S(1/5), deterministic SplitMix64 is repeatable
        let op = PrimOp::new(295, 3);
        let mm_qr = dense_qr_top_eigenpair(&op, th3, PI, None, true);
        let mm_ar = arnoldi_top_eigenpair(&op, th3, PI, None, true, 90, 10);
        assert!((mm_qr.abs_lambda - mm_ar.abs_lambda).abs() < 1e-7);

        let ph1 = op.phases_rand_m(0x9E37_79B9_7F4A_7C15);
        let ph2 = op.phases_rand_m(0x9E37_79B9_7F4A_7C15);
        assert_eq!(ph1, ph2);
        let r_rand = dense_qr_top_eigenpair(&op, th3, PI, Some(&ph1), false);
        assert!(r_rand.abs_lambda > 0.0 && r_rand.abs_lambda <= 1.0);

        // Check phases_rand_all & phases_rand_s unit norms and S/M preservation
        let ph_all = op.phases_rand_all(0xBF58_476D_1CE4_E5B9);
        let ph_s = op.phases_rand_s(0x94D0_49BB_1331_11EB);
        assert_eq!(ph_all.len(), op.dim());
        assert_eq!(ph_s.len(), op.dim());
        let mut s_changed = false;
        let mut all_m_changed = true;
        for i in 0..op.dim() {
            assert!((ph_all[i].norm() - 1.0).abs() < 1e-12);
            assert!((ph_s[i].norm() - 1.0).abs() < 1e-12);
            if op.in_s5[i] {
                if (ph_s[i] - op.phases[i]).norm() > 1e-9 {
                    s_changed = true;
                }
            } else {
                assert!((ph_s[i] - op.phases[i]).norm() < 1e-12);
                if (ph_all[i] - op.phases[i]).norm() < 1e-12 {
                    all_m_changed = false;
                }
            }
        }
        assert!(s_changed && all_m_changed);
    }

    #[test]
    fn test_power_windows_matches_dense_qr_d295() {
        let th3 = 1.0 / 3.0f64.log2();
        let op = PrimOp::new(295, 3);
        let phis = [0.0, PI / 2.0, PI, 1.5 * PI];
        let b64 = power_windows_batched::<4>(&op, th3, &phis, None, false, 480, 4);
        let b32 = power_windows_batched_f32::<4>(&op, th3, &phis, None, false, 480, 4);
        for (idx, &phi) in phis.iter().enumerate() {
            let qr = dense_qr_top_eigenpair(&op, th3, phi, None, false);
            assert!(
                (b64[idx].abs_lambda - qr.abs_lambda).abs() < 3e-3,
                "d=295 f64 vs QR at phi={phi}: {} vs {}",
                b64[idx].abs_lambda,
                qr.abs_lambda
            );
            assert!(
                (b32[idx].abs_lambda - qr.abs_lambda).abs() < 3e-3,
                "d=295 f32 vs QR at phi={phi}: {} vs {}",
                b32[idx].abs_lambda,
                qr.abs_lambda
            );
            assert!((b32[idx].abs_lambda - b64[idx].abs_lambda).abs() < 1e-5);
        }

        // Also test 3-seed kernel matches single-seed power_windows_batched_f32
        let p0 = op.phases_rand_all(0x9E37_79B9_7F4A_7C15);
        let p1 = op.phases_rand_all(0xBF58_476D_1CE4_E5B9);
        let p2 = op.phases_rand_all(0x94D0_49BB_1331_11EB);
        let ph2 = [0.0, PI];
        let multi = power_windows_batched_f32_3seeds::<2, 6>(&op, th3, &ph2, [&p0, &p1, &p2], 480, 4);
        let s1 = power_windows_batched_f32::<2>(&op, th3, &ph2, Some(&p1), false, 480, 4);
        assert!((multi[1][0].abs_lambda - s1[0].abs_lambda).abs() < 1e-6);
        assert!((multi[1][1].abs_lambda - s1[1].abs_lambda).abs() < 1e-6);

        let pm0 = op.phases_rand_m(1);
        let ps0 = op.phases_rand_s(2);
        let single9 = power_windows_batched_f32_9seeds_single_phi(
            &op,
            th3,
            PI,
            [&pm0, &p0, &p1, &p1, &p2, &p0, &ps0, &p1, &p2],
            480,
            4,
        );
        assert!((single9[2].abs_lambda - s1[1].abs_lambda).abs() < 1e-6);
    }
}
