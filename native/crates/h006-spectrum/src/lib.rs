//! Zero-dependency sparse complex Krylov/Hessenberg QR and exact structural theorem suite for H006.

use std::f64::consts::PI;
use std::ops::{Add, Div, Mul, Sub};

use collatz_core::{gcd_u128, mul_mod_u128, pow_mod_u128};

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
        Self {
            re: r * theta.cos(),
            im: r * theta.sin(),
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

    /// Complex square root picking principal branch.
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

#[inline]
pub fn gcd_u64(a: u64, b: u64) -> u64 {
    gcd_u128(a as u128, b as u128) as u64
}

/// Multiplicative order of `base mod p` (prime `p`, `gcd(base, p) = 1`).
pub fn multiplicative_order(base: u64, p: u64) -> u64 {
    assert!(p >= 2 && gcd_u64(base, p) == 1);
    let mut cur = base % p;
    let mut ord = 1u64;
    while cur != 1 {
        cur = mul_mod_u128(cur as u128, base as u128, p as u128) as u64;
        ord += 1;
        if ord > p {
            panic!("Infinite loop in multiplicative_order");
        }
    }
    ord
}

/// Compute `sum_{j in 0..k} v_j * 2^j * a^{sum_{i>j} v_i}` in `u128`.
pub fn compute_c_word(a: u64, v: &[u8]) -> u128 {
    let mut sum = 0u128;
    let mut pow_a = 1u128;
    for (j, &bit) in v.iter().enumerate().rev() {
        if bit == 1 {
            sum += (1u128 << j) * pow_a;
            pow_a *= a as u128;
        }
    }
    sum
}

/// Sparse representation of complex operator `A_{theta, phi}` on `V_0`:
/// `(A v)[z] = (1 - theta) v[2^{-1} z] + theta e^{-i phi} omega^{2^{-1} z} v[2^{-1} a z]`.
#[derive(Clone, Debug)]
pub struct FourierOp {
    pub d: usize,
    pub a: u64,
    pub theta: f64,
    pub j0: Vec<u32>,
    pub j1: Vec<u32>,
    pub phases: Vec<C64>,
}

impl FourierOp {
    /// Precompute index permutations `j0, j1` and Fourier phase roots `omega^{2^{-1} z}` for `z in 1..d`.
    pub fn new(d: usize, a: u64, theta: f64) -> Self {
        assert!(d >= 3 && (d as u64) % 2 == 1 && gcd_u64(d as u64, 2 * a) == 1);
        let d64 = d as u64;
        let inv2 = mod_inv_u64(2, d64) as usize;
        let inv2a = (((inv2 as u128) * (a as u128)) % (d as u128)) as usize;
        let n = d - 1;
        let mut j0 = Vec::with_capacity(n);
        let mut j1 = Vec::with_capacity(n);
        let mut phases = Vec::with_capacity(n);
        let two_pi_over_d = 2.0 * PI / (d as f64);
        for z in 1..d {
            let r0 = ((inv2 as u128 * z as u128) % (d as u128)) as usize;
            let r1 = ((inv2a as u128 * z as u128) % (d as u128)) as usize;
            j0.push((r0 - 1) as u32);
            j1.push((r1 - 1) as u32);
            phases.push(C64::from_polar(1.0, two_pi_over_d * (r0 as f64)));
        }
        Self {
            d,
            a,
            theta,
            j0,
            j1,
            phases,
        }
    }

    #[inline]
    pub fn dim(&self) -> usize {
        self.d - 1
    }

    /// Matrix-vector product `out = A_{theta, phi} * v` with optional index mask.
    pub fn matvec(&self, phi: f64, v: &[C64], mask: Option<&[bool]>, out: &mut [C64]) {
        let c0 = 1.0 - self.theta;
        let rot1 = C64::from_polar(self.theta, -phi);
        let n = self.dim();
        debug_assert_eq!(v.len(), n);
        debug_assert_eq!(out.len(), n);
        match mask {
            None => {
                for i in 0..n {
                    let v0 = unsafe { *v.get_unchecked(*self.j0.get_unchecked(i) as usize) };
                    let v1 = unsafe { *v.get_unchecked(*self.j1.get_unchecked(i) as usize) };
                    let ph = unsafe { *self.phases.get_unchecked(i) } * rot1;
                    out[i] = C64::new(
                        c0 * v0.re + ph.re * v1.re - ph.im * v1.im,
                        c0 * v0.im + ph.re * v1.im + ph.im * v1.re,
                    );
                }
            }
            Some(m) => {
                debug_assert_eq!(m.len(), n);
                for i in 0..n {
                    if !unsafe { *m.get_unchecked(i) } {
                        out[i] = C64::zero();
                        continue;
                    }
                    let v0 = unsafe { *v.get_unchecked(*self.j0.get_unchecked(i) as usize) };
                    let v1 = unsafe { *v.get_unchecked(*self.j1.get_unchecked(i) as usize) };
                    let ph = unsafe { *self.phases.get_unchecked(i) } * rot1;
                    out[i] = C64::new(
                        c0 * v0.re + ph.re * v1.re - ph.im * v1.im,
                        c0 * v0.im + ph.re * v1.im + ph.im * v1.re,
                    );
                }
            }
        }
    }

    /// Build mask selecting primitive subspace `W_prim(d)`: `gcd(z, d) == 1`.
    pub fn primitive_mask(&self) -> Vec<bool> {
        (1..self.d).map(|z| gcd_u64(z as u64, self.d as u64) == 1).collect()
    }

    /// Partition `(Z/dZ)^*` into multiplicative cosets of `H_d = <2, a>`, returning one boolean mask per coset.
    pub fn coset_masks(&self) -> Vec<(u64, usize, Vec<bool>)> {
        let d64 = self.d as u64;
        let mut h_elems = Vec::new();
        let mut visited = vec![false; self.d];
        let mut queue = std::collections::VecDeque::new();
        visited[1] = true;
        queue.push_back(1usize);
        while let Some(u) = queue.pop_front() {
            h_elems.push(u);
            for g in [2usize, self.a as usize] {
                let nxt = ((u as u128 * g as u128) % (self.d as u128)) as usize;
                if !visited[nxt] {
                    visited[nxt] = true;
                    queue.push_back(nxt);
                }
            }
        }
        let mut cosets = Vec::new();
        let mut seen_unit = vec![false; self.d];
        for c in 1..self.d {
            if seen_unit[c] || gcd_u64(c as u64, d64) != 1 {
                continue;
            }
            let mut mask = vec![false; self.d - 1];
            for &h in &h_elems {
                let z = ((c as u128 * h as u128) % (self.d as u128)) as usize;
                seen_unit[z] = true;
                mask[z - 1] = true;
            }
            cosets.push((c as u64, h_elems.len(), mask));
        }
        cosets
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
/// Returns all eigenvalues of an `m x m` matrix (reduced to Hessenberg first if needed).
pub fn complex_eigenvalues(mat: &[Vec<C64>]) -> Vec<C64> {
    let n = mat.len();
    if n == 0 {
        return Vec::new();
    }
    if n == 1 {
        return vec![mat[0][0]];
    }
    let mut h = mat.to_vec();
    // Reduce to upper Hessenberg via Householder reflections if subdiagonal entries are non-zero.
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
        // Left multiply: H[k+1..n, k..n] -= 2 x (x^H H[k+1..n, k..n])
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
        // Right multiply: H[0..n, k+1..n] -= 2 (H[0..n, k+1..n] x) x^H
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
        // Check deflation along subdiagonal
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
            // Fallback: return remaining diagonal estimates cleanly if ever stalled
            for idx in 0..m {
                eigs.push(h[idx][idx]);
            }
            break;
        }
        // Compute Wilkinson shift on trailing 2x2 block (with exceptional shift every 12 iters)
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
        // Perform clean Givens pass storing p_vec and q_vec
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
            // Apply R = [[p*, q*], [-q, p]] from left on rows k, k+1, cols k..m
            for j in k..m {
                let x = h[k][j];
                let y = h[k + 1][j];
                h[k][j] = p.conj() * x + q.conj() * y;
                h[k + 1][j] = C64::zero() - q * x + p * y;
            }
        }
        // Apply R^H = [[p, -q*], [q, p*]] from right on rows l..=min(k+2, m-1)? Wait: full rows 0..m needed if extracting later? Only l..m matters for eigenvalues!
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

/// Solve `(mat - shift * I) x = rhs` via partial-pivoted Gaussian elimination (`n x n`).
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

/// Return dominant eigenvalue `(lam, eigenvector_in_C^m)` of small `m x m` matrix `H`.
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
    // Inverse iteration from deterministic multi-frequency seed to recover true eigenvector.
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
pub struct ArnoldiResult {
    pub abs_lambda: f64,
    pub lambda: C64,
    pub residual: f64,
    pub small_zone_mass: f64,
    pub primitive_mass: f64,
}

/// Explicitly restarted Arnoldi targeting the largest-magnitude eigenvalue on the masked subspace.
pub fn arnoldi_top_eigenpair(
    op: &FourierOp,
    phi: f64,
    mask: Option<&[bool]>,
    m_krylov: usize,
    restarts: usize,
) -> ArnoldiResult {
    let n = op.dim();
    let sub_dim = match mask {
        None => n,
        Some(ms) => ms.iter().filter(|&&b| b).count(),
    };
    assert!(sub_dim >= 1, "Empty subspace in arnoldi_top_eigenpair");
    let m = m_krylov.min(sub_dim);

    // Deterministic complex starting vector supported on the masked subspace (biased toward small |z|_d).
    let mut v0 = vec![C64::zero(); n];
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    for i in 0..n {
        if mask.is_none_or(|ms| ms[i]) {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let z = i + 1;
            let bal = z.min(op.d - z);
            let amp = if bal * 16 < op.d { 3.0 } else { 0.5 };
            let ang = 2.0 * PI * ((seed >> 11) as f64) / ((1u64 << 53) as f64);
            v0[i] = C64::from_polar(amp, ang);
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
    for _r in 0..restarts {
        let mut q_basis: Vec<Vec<C64>> = Vec::with_capacity(m + 1);
        q_basis.push(v0.clone());
        let mut h_mat = vec![vec![C64::zero(); m]; m];
        let mut actual_m = m;
        for j in 0..m {
            op.matvec(phi, &q_basis[j], mask, &mut w);
            // 2-pass Modified Gram-Schmidt for orthogonality.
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
            let next_q: Vec<C64> = w.iter().map(|&x| x.scale(inv_b)).collect();
            q_basis.push(next_q);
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
        op.matvec(phi, &v_next, mask, &mut w);
        let mut res_sq = 0.0f64;
        for (wi, &vi) in w.iter().zip(v_next.iter()) {
            let diff = *wi - dom_lam * vi;
            res_sq += diff.norm_sq();
        }
        let cur_res = res_sq.sqrt();
        if cur_res < best_res {
            best_res = cur_res;
            best_lam = dom_lam;
            best_v = v_next.clone();
            v0 = v_next;
        } else if best_res < 1e-7 && cur_res > best_res * 10.0 {
            // Once already converged near machine noise, stop instead of chasing ghost Ritz values.
            break;
        } else {
            v0 = v_next;
        }
        if best_res < 1e-10 {
            break;
        }
    }

    op.matvec(phi, &best_v, mask, &mut w);
    let mut res_sq = 0.0f64;
    let mut small_mass = 0.0f64;
    let mut prim_mass = 0.0f64;
    for i in 0..n {
        let diff = w[i] - best_lam * best_v[i];
        res_sq += diff.norm_sq();
        let p = best_v[i].norm_sq();
        let z = i + 1;
        let bal = z.min(op.d - z);
        if bal * 13 < op.d {
            small_mass += p;
        }
        if gcd_u64(z as u64, op.d as u64) == 1 {
            prim_mass += p;
        }
    }

    ArnoldiResult {
        abs_lambda: best_lam.norm(),
        lambda: best_lam,
        residual: res_sq.sqrt(),
        small_zone_mass: small_mass,
        primitive_mass: prim_mass,
    }
}

/// Long-horizon power iteration growth rates across two late step windows (`[w1..w2]`, `[w2..steps]`).
pub fn power_rate_windows(
    op: &FourierOp,
    phi: f64,
    mask: Option<&[bool]>,
    steps: usize,
) -> (f64, f64, f64) {
    assert!(steps >= 100);
    let n = op.dim();
    let mut v = vec![C64::zero(); n];
    let cut = (op.d / 32).max(16);
    for i in 0..n {
        if mask.is_none_or(|ms| ms[i]) {
            let z = i + 1;
            let bal = z.min(op.d - z);
            if bal < cut {
                v[i] = C64::one();
            }
        }
    }
    let mut nrm0 = vec_norm(&v);
    if nrm0 == 0.0 {
        for i in 0..n {
            if mask.is_none_or(|ms| ms[i]) {
                v[i] = C64::one();
            }
        }
        nrm0 = vec_norm(&v);
    }
    for x in &mut v {
        *x = x.scale(1.0 / nrm0);
    }
    let mut w = vec![C64::zero(); n];
    let mut logs = Vec::with_capacity(steps);
    for _ in 0..steps {
        op.matvec(phi, &v, mask, &mut w);
        let nrm = vec_norm(&w);
        assert!(nrm > 0.0);
        let inv = 1.0 / nrm;
        for (dst, &src) in v.iter_mut().zip(w.iter()) {
            *dst = src.scale(inv);
        }
        logs.push(nrm.ln());
    }
    let mut small_mass = 0.0f64;
    for i in 0..n {
        let z = i + 1;
        let bal = z.min(op.d - z);
        if bal * 13 < op.d {
            small_mass += v[i].norm_sq();
        }
    }
    let mid = steps / 2;
    let tail = (steps - mid) / 2;
    let r1 = (logs[mid..(mid + tail)].iter().sum::<f64>() / (tail as f64)).exp();
    let r2 = (logs[(mid + tail)..steps].iter().sum::<f64>() / ((steps - mid - tail) as f64)).exp();
    (r1, r2, small_mass)
}

/// Theorem 1 verification: compute exact `||A^n v_0||_2` vs analytical lower bound `sqrt(1 - 1/K)(1 - pi * delta)`.
pub fn verify_theorem1_wavepacket(
    d: usize,
    a: u64,
    theta: f64,
    phi: f64,
    n: u32,
    k_mul: u32,
) -> (f64, f64, f64) {
    assert!(k_mul >= 2 && n >= 1);
    let r_len = (k_mul * n) as usize;
    let pow2_n = 1u128 << n;
    let pow_a_r = (a as u128).pow(r_len as u32);
    let lhs = pow2_n * pow_a_r;
    let delta = ((n as f64) * (lhs as f64)) / (d as f64);
    assert!(delta < 1.0, "Wavepacket hypothesis 2^n * a^(K*n) < d/n violated");
    let lb = (1.0 - 1.0 / (k_mul as f64)).sqrt() * (1.0 - PI * delta);

    let op = FourierOp::new(d, a, theta);
    let mut v = vec![C64::zero(); op.dim()];
    let amp = (r_len as f64).sqrt().recip();
    for r in 0..r_len {
        let z = (pow_mod_u128(a as u128, r as u64, d as u128)) as usize;
        v[z - 1] = C64::from_polar(amp, (r as f64) * phi);
    }
    let mut w = vec![C64::zero(); op.dim()];
    for _ in 0..n {
        op.matvec(phi, &v, None, &mut w);
        std::mem::swap(&mut v, &mut w);
    }
    let actual_norm = vec_norm(&v);
    (actual_norm, lb, delta)
}

/// Exact combinatorial collision count `E_coll(t, j; p)` and Theorem 3(b) HS^2 identity check.
pub fn exact_hs_and_collisions_on_prime(
    p: usize,
    a: u64,
    theta: f64,
    phi: f64,
    t: usize,
) -> (f64, f64, Vec<(usize, u64, u64)>) {
    assert!(t <= 14 && gcd_u64(p as u64, 2 * a) == 1);
    // Count E_coll(t, j; p) for j in 0..=t by grouping words by (j, C_a(u) mod p).
    let mut buckets: Vec<std::collections::HashMap<u64, u64>> =
        vec![std::collections::HashMap::new(); t + 1];
    let total_words = 1usize << t;
    let mut word = vec![0u8; t];
    for mask in 0..total_words {
        let mut wt = 0usize;
        for b in 0..t {
            let bit = ((mask >> b) & 1) as u8;
            word[b] = bit;
            wt += bit as usize;
        }
        let c_val = (compute_c_word(a, &word) % (p as u128)) as u64;
        *buckets[wt].entry(c_val).or_insert(0) += 1;
    }

    // Binomial C(t, j)
    let mut binom = vec![0u64; t + 1];
    binom[0] = 1;
    for i in 1..=t {
        for j in (1..=i).rev() {
            binom[j] += binom[j - 1];
        }
    }

    let mut formula_hs_sq = 0.0f64;
    let mut collision_summary = Vec::with_capacity(t + 1);
    for j in 0..=t {
        let e_coll: u64 = buckets[j].values().map(|&cnt| cnt * cnt).sum();
        let b = binom[j];
        collision_summary.push((j, b, e_coll));
        let w = (1.0 - theta).powi((2 * (t - j)) as i32) * theta.powi((2 * j) as i32);
        formula_hs_sq += w * ((p as f64) * (e_coll as f64) - (b as f64) * (b as f64));
    }

    // Now compute exact ||A^t||_HS^2 by applying A^t to every basis vector e_i in V_0!
    let op = FourierOp::new(p, a, theta);
    let n = op.dim();
    let mut actual_hs_sq = 0.0f64;
    let mut col = vec![C64::zero(); n];
    let mut tmp = vec![C64::zero(); n];
    for i in 0..n {
        col.fill(C64::zero());
        col[i] = C64::one();
        for _ in 0..t {
            op.matvec(phi, &col, None, &mut tmp);
            std::mem::swap(&mut col, &mut tmp);
        }
        for x in &col {
            actual_hs_sq += x.norm_sq();
        }
    }
    (actual_hs_sq, formula_hs_sq, collision_summary)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_hessenberg_qr_vs_known_matrices() {
        // 3x3 cyclic permutation scaled by 0.8 -> eigenvalues 0.8, 0.8*e^{2pi i/3}, 0.8*e^{4pi i/3}
        let mat = vec![
            vec![C64::zero(), C64::new(0.8, 0.0), C64::zero()],
            vec![C64::zero(), C64::zero(), C64::new(0.8, 0.0)],
            vec![C64::new(0.8, 0.0), C64::zero(), C64::zero()],
        ];
        let mut eigs = complex_eigenvalues(&mat);
        eigs.sort_by(|a, b| a.re.partial_cmp(&b.re).unwrap());
        for lam in &eigs {
            assert!((lam.norm() - 0.8).abs() < 1e-11, "bad eig: {lam:?}");
        }
        let sum_re: f64 = eigs.iter().map(|x| x.re).sum();
        assert!(sum_re.abs() < 1e-11);
    }

    #[test]
    fn test_arnoldi_matches_canonical_h005_primes_and_d3_16_10() {
        let th = 1.0 / 3.0f64.log2();
        // Compare known H005 values: d=5 at phi=pi -> ~0.835897, d=13 at phi=pi/3 -> ~0.770186
        let op5 = FourierOp::new(5, 3, th);
        let r5 = arnoldi_top_eigenpair(&op5, PI, None, 4, 4);
        assert!((r5.abs_lambda - 0.835897).abs() < 2e-5);
        assert!(r5.residual < 1e-12);

        let op13 = FourierOp::new(13, 3, th);
        let r13 = arnoldi_top_eigenpair(&op13, PI / 3.0, None, 12, 5);
        assert!((r13.abs_lambda - 0.770186).abs() < 2e-5);
        assert!(r13.residual < 1e-12);

        // Large D3(16, 10) = 6487 must converge to machine precision residual < 1e-9!
        let op6487 = FourierOp::new(6487, 3, th);
        let prim = op6487.primitive_mask();
        let r6487 = arnoldi_top_eigenpair(&op6487, PI, Some(&prim), 80, 12);
        assert!(r6487.abs_lambda > 0.785 && r6487.abs_lambda < 0.795);
        assert!(r6487.residual < 1e-9, "residual was {}", r6487.residual);
    }

    #[test]
    fn test_theorem1_universal_l2_wavepacket_bound() {
        let th = 1.0 / 3.0f64.log2();
        for &(d, n, k_mul) in &[(257usize, 1u32, 2u32), (1009, 2, 2), (10007, 2, 3), (20011, 3, 2)] {
            for &phi in &[0.0, 1.3, PI] {
                let (actual, lb, delta) = verify_theorem1_wavepacket(d, 3, th, phi, n, k_mul);
                assert!(delta < 1.0);
                assert!(
                    actual + 1e-12 >= lb,
                    "d={d}, n={n}: actual {actual} < lb {lb}"
                );
            }
        }
    }

    #[test]
    fn test_theorem2_exact_phase_sum_congruence() {
        // Exhaustively check for k=10, m=6, d=295, z0=17
        let (k, m, a, d, z0) = (10usize, 6usize, 3u64, 295u64, 17u64);
        let inv2 = mod_inv_u64(2, d);
        let inv2k = pow_mod_u128(inv2 as u128, k as u64, d as u128) as u64;
        let mut checked = 0usize;
        for mask in 0usize..(1usize << k) {
            if mask.count_ones() as usize != m {
                continue;
            }
            let mut w = vec![0u8; k];
            let mut rev = vec![0u8; k];
            let mut s_t = 0u32;
            let mut phase_sum_mod = 0u64;
            let mut phase_sum_nat = 0u128;
            for t in 0..k {
                let bit = ((mask >> t) & 1) as u8;
                w[t] = bit;
                rev[k - 1 - t] = bit;
                let z_t = mul_mod_u128(
                    z0 as u128,
                    mul_mod_u128(
                        pow_mod_u128(inv2 as u128, t as u64, d as u128),
                        pow_mod_u128(a as u128, s_t as u64, d as u128),
                        d as u128,
                    ),
                    d as u128,
                ) as u64;
                if bit == 1 {
                    let term_mod = mul_mod_u128(inv2 as u128, z_t as u128, d as u128) as u64;
                    phase_sum_mod = (phase_sum_mod + term_mod) % d;
                    phase_sum_nat += (1u128 << (k - 1 - t)) * ((a as u128).pow(s_t));
                    s_t += 1;
                }
            }
            let c_rev = compute_c_word(a, &rev);
            assert_eq!(phase_sum_nat, c_rev);
            let rhs_mod = mul_mod_u128(
                z0 as u128,
                mul_mod_u128(inv2k as u128, c_rev % (d as u128), d as u128),
                d as u128,
            ) as u64;
            assert_eq!(phase_sum_mod, rhs_mod);
            checked += 1;
        }
        assert_eq!(checked, 210);
    }

    #[test]
    fn test_theorem3_hs_bulk_phi_independence_and_injectivity() {
        let th = 1.0 / 3.0f64.log2();
        // Prime p = 83: ord_83(3) = 41, and 3^4 = 81 <= 83 -> collision-free for t <= 4!
        let ord83 = multiplicative_order(3, 83);
        assert_eq!(ord83, 41);
        let (hs0, f0, cols4) = exact_hs_and_collisions_on_prime(83, 3, th, 0.0, 4);
        let (hs1, _, _) = exact_hs_and_collisions_on_prime(83, 3, th, 1.7, 4);
        assert!((hs0 - f0).abs() < 1e-10);
        assert!((hs0 - hs1).abs() < 1e-10, "Must be strictly phi-independent for t=4 < ord");
        for &(_j, binom_j, e_coll) in &cols4 {
            assert_eq!(e_coll, binom_j, "3^4 <= 83 guarantees zero off-diagonal collisions");
        }

        // Prime p = 13: ord_13(3) = 3 -> t = 2 < 3 is phi-independent, while t = 3 breaks phi-independence!
        let (h2_0, f2, _) = exact_hs_and_collisions_on_prime(13, 3, th, 0.0, 2);
        let (h2_1, _, _) = exact_hs_and_collisions_on_prime(13, 3, th, 1.1, 2);
        assert!((h2_0 - f2).abs() < 1e-10);
        assert!((h2_0 - h2_1).abs() < 1e-10);
        let (h3_0, _, _) = exact_hs_and_collisions_on_prime(13, 3, th, 0.0, 3);
        let (h3_1, _, _) = exact_hs_and_collisions_on_prime(13, 3, th, 1.1, 3);
        assert!((h3_0 - h3_1).abs() > 1e-3, "t = ord_13(3) introduces phi dependence");
    }

    #[test]
    fn test_theorem4_prime_power_and_coset_decomposition() {
        let th = 1.0 / 3.0f64.log2();
        // d = 5^2 = 25: max(W_prim(5), W_prim(25)) must equal full V_0(25)!
        let op5 = FourierOp::new(5, 3, th);
        let op25 = FourierOp::new(25, 3, th);
        let prim25 = op25.primitive_mask();
        let phi = 3.141592653589793;
        let r_full = arnoldi_top_eigenpair(&op25, phi, None, 20, 6).abs_lambda;
        let r_5 = arnoldi_top_eigenpair(&op5, phi, None, 4, 4).abs_lambda;
        let r_prim25 = arnoldi_top_eigenpair(&op25, phi, Some(&prim25), 18, 6).abs_lambda;
        assert!((r_full - r_5.max(r_prim25)).abs() < 1e-7);

        // Coset decomposition on D_3(12, 7) = 1909 (= 23 * 83)
        let op1909 = FourierOp::new(1909, 3, th);
        let r_prim = arnoldi_top_eigenpair(&op1909, 4.189, Some(&op1909.primitive_mask()), 50, 6).abs_lambda;
        let cosets = op1909.coset_masks();
        assert_eq!(cosets.len(), 2); // Euler phi(1909) = 22*82 = 1804, |H| = 902 -> 2 cosets!
        let max_coset = cosets
            .iter()
            .map(|(_, _, msk)| arnoldi_top_eigenpair(&op1909, 4.189, Some(msk), 50, 6).abs_lambda)
            .fold(0.0f64, f64::max);
        assert!((r_prim - max_coset).abs() < 1e-6);
    }
}
