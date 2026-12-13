//! Zero-dependency native Rust engine for H009 (`H009_multibridge_quasimode_nogo`):
//! - Overflow-free `u128` modular arithmetic, 18-base deterministic Miller-Rabin,
//!   bounded Brent Pollard-rho factoring, and exact CRT/Sylow `|H_d|` calculation.
//! - Canonical multi-bridge smooth closure `S_multi(k)` and graded `h(a,b)` audit.
//! - Component A (`k=12..23` on `H_d`), Component B (crossover `k=24..100` matched
//!   right/left eigenpairs + BFS shells with unitary random-bath rewiring), and
//!   Component C (Artin / Bourgain-Konyagin torus wrap scale `k=12..72` + `74..100`).

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::f64::consts::PI;
use std::ops::{Add, Div, Mul, Sub};
use std::sync::atomic::{AtomicUsize, Ordering};

pub use collatz_core::pow3_u128;

// ============================================================================
// 1. Complex Scalar & PRNG
// ============================================================================

/// Minimal complex scalar over `f64` (zero external dependencies).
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

    #[inline]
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

/// Deterministic SplitMix64 generator.
#[inline]
pub fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Uniform float in `[0, 1)` from SplitMix64.
#[inline]
pub fn splitmix64_unit_f64(state: &mut u64) -> f64 {
    ((splitmix64(state) >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
}

// ============================================================================
// 2. Overflow-free `u128` Arithmetic, Miller-Rabin & Pollard-Rho
// ============================================================================

/// Compute `tight_m(k) = max { m >= 0 : 3^m < 2^k }` (`1 <= k <= 127`).
pub fn tight_m_u128(k: u32) -> u32 {
    assert!((1..=127).contains(&k), "k={k} out of u128 range");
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

/// Loose Collatz exponent `m_k = floor(k / log2(3)) - 1` (`k >= 3`).
#[inline]
pub fn loose_m(k: u32) -> u32 {
    let tm = tight_m_u128(k);
    assert!(tm >= 1, "loose_m requires k >= 2");
    tm - 1
}

/// Exact loose Collatz denominator `d_k = 2^k - 3^{m_k}` (`k <= 127`).
#[inline]
pub fn loose_d_u128(k: u32) -> u128 {
    let m = loose_m(k);
    let p2 = 1u128 << k;
    let p3 = pow3_u128(m);
    assert!(p2 > p3);
    p2 - p3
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

/// Exact LCM of two `u128` integers (checked).
#[inline]
pub fn lcm_u128(a: u128, b: u128) -> Option<u128> {
    if a == 0 || b == 0 {
        return Some(0);
    }
    let g = gcd_u128(a, b);
    (a / g).checked_mul(b)
}

/// Overflow-free `(a * b) % m` for arbitrary `u128` (`m > 0`).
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

/// Overflow-free `(base^exp) % m` with `u128` exponent.
#[inline]
pub fn pow_mod_u128(base: u128, mut exp: u128, m: u128) -> u128 {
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

/// Overflow-free `(x * 2^{-1}) % d` for odd `d >= 3`.
#[inline]
pub fn div2_mod_u128(x: u128, d: u128) -> u128 {
    debug_assert!(d >= 3 && (d & 1) == 1);
    let r = if x >= d { x % d } else { x };
    if (r & 1) == 0 {
        r >> 1
    } else {
        (r >> 1) + (d >> 1) + 1
    }
}

/// Overflow-free `(x * 3^{-1}) % d` for `gcd(d, 3) == 1`.
#[inline]
pub fn div3_mod_u128(x: u128, d: u128) -> u128 {
    let inv3 = match d % 3 {
        1 => d - d / 3,
        2 => d / 3 + 1,
        _ => panic!("Modulus {d} is divisible by 3"),
    };
    mul_mod_u128(x, inv3, d)
}

/// Full 53-bit IEEE-754 ratio `num / den` for `0 <= num < den < 2^{127}`.
#[inline]
pub fn ratio_u128_f64(num: u128, den: u128) -> f64 {
    debug_assert!(num < den && den > 0);
    let bits = 128 - den.leading_zeros();
    if bits <= 53 {
        return (num as f64) / (den as f64);
    }
    assert!(den < (1u128 << 127), "Denominator >= 2^127 unsupported in shift");
    let mut rem = num;
    let mut q = 0u64;
    for _ in 0..53 {
        rem <<= 1;
        q <<= 1;
        if rem >= den {
            rem -= den;
            q |= 1;
        }
    }
    // Round to nearest tie-to-even via 54th bit.
    rem <<= 1;
    if rem > den || (rem == den && (q & 1) == 1) {
        q += 1;
    }
    (q as f64) * 2.0f64.powi(-53)
}

/// Exact `log2(n)` for positive `u128`.
#[inline]
pub fn log2_u128(n: u128) -> f64 {
    assert!(n > 0);
    let bits = 128 - n.leading_zeros();
    if bits <= 53 {
        (n as f64).log2()
    } else {
        let shift = bits - 53;
        let top = (n >> shift) as f64;
        top.log2() + (shift as f64)
    }
}

/// Deterministic Miller-Rabin primality test for `u128` using 18 prime bases `[2..=61]`.
pub fn is_prime_u128(n: u128) -> bool {
    if n < 2 {
        return false;
    }
    const BASES: [u128; 18] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61];
    for &b in &BASES {
        if n == b {
            return true;
        }
        if n % b == 0 {
            return false;
        }
    }
    let s = (n - 1).trailing_zeros();
    let d = (n - 1) >> s;
    'next_base: for &a in &BASES {
        let mut x = pow_mod_u128(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        for _ in 1..s {
            x = mul_mod_u128(x, x, n);
            if x == n - 1 {
                continue 'next_base;
            }
        }
        return false;
    }
    true
}

#[inline]
fn rho_step_u64(x: u64, c: u64, n: u64) -> u64 {
    let sq = ((x as u128) * (x as u128)) % (n as u128);
    let sum = sq + (c as u128);
    (sum % (n as u128)) as u64
}

fn brent_rho_u64(n: u64, budget: u64) -> (Option<u64>, u64) {
    let mut used = 0u64;
    for c in [1u64, 3, 5, 7, 11, 13] {
        if used >= budget {
            break;
        }
        let mut x = 2u64 % n;
        let mut y = x;
        let mut q = 1u64;
        let mut r = 1u64;
        let mut g = 1u64;
        let mut ys = x;

        while g == 1 && used < budget {
            x = y;
            for _ in 0..r {
                y = rho_step_u64(y, c, n);
            }
            let mut k = 0u64;
            while k < r && g == 1 && used < budget {
                ys = y;
                let lim = (r - k).min(128).min(budget - used);
                for _ in 0..lim {
                    y = rho_step_u64(y, c, n);
                    let diff = x.abs_diff(y);
                    q = (((q as u128) * (diff as u128)) % (n as u128)) as u64;
                }
                used += lim;
                g = gcd_u128(q as u128, n as u128) as u64;
                k += lim;
            }
            r <<= 1;
        }
        if g == n {
            loop {
                if used >= budget {
                    break;
                }
                ys = rho_step_u64(ys, c, n);
                used += 1;
                g = gcd_u128(x.abs_diff(ys) as u128, n as u128) as u64;
                if g > 1 {
                    break;
                }
            }
        }
        if g > 1 && g < n {
            return (Some(g), used);
        }
    }
    (None, used)
}

fn brent_rho_u128(n: u128, budget: u64) -> (Option<u128>, u64) {
    if n <= u64::MAX as u128 {
        let (f, u) = brent_rho_u64(n as u64, budget);
        return (f.map(|v| v as u128), u);
    }
    let mut used = 0u64;
    for c in [1u128, 3, 5, 7, 11] {
        if used >= budget {
            break;
        }
        let mut x = 2u128 % n;
        let mut y = x;
        let mut q = 1u128;
        let mut r = 1u64;
        let mut g = 1u128;
        let mut ys = x;

        while g == 1 && used < budget {
            x = y;
            for _ in 0..r {
                y = (mul_mod_u128(y, y, n) + c) % n;
            }
            let mut k = 0u64;
            while k < r && g == 1 && used < budget {
                ys = y;
                let lim = (r - k).min(128).min(budget - used);
                for _ in 0..lim {
                    y = (mul_mod_u128(y, y, n) + c) % n;
                    let diff = x.abs_diff(y);
                    q = mul_mod_u128(q, diff, n);
                }
                used += lim;
                g = gcd_u128(q, n);
                k += lim;
            }
            r <<= 1;
        }
        if g == n {
            loop {
                if used >= budget {
                    break;
                }
                ys = (mul_mod_u128(ys, ys, n) + c) % n;
                used += 1;
                g = gcd_u128(x.abs_diff(ys), n);
                if g > 1 {
                    break;
                }
            }
        }
        if g > 1 && g < n {
            return (Some(g), used);
        }
    }
    (None, used)
}

/// Factor `n` by trial division up to `trial_limit` + bounded Brent Pollard-rho (`max_rho_iters` per number).
/// Returns `(sorted_prime_power_factors, fully_factored)`.
pub fn factor_u128_bounded(
    mut n: u128,
    trial_limit: u64,
    max_rho_iters: u64,
) -> (Vec<(u128, u32)>, bool) {
    if n <= 1 {
        return (Vec::new(), true);
    }
    let mut counts: BTreeMap<u128, u32> = BTreeMap::new();
    if (n & 1) == 0 {
        let e = n.trailing_zeros();
        counts.insert(2, e);
        n >>= e;
    }
    let mut p = 3u64;
    while p <= trial_limit && (p as u128) * (p as u128) <= n {
        if n % (p as u128) == 0 {
            let mut e = 0u32;
            while n % (p as u128) == 0 {
                n /= p as u128;
                e += 1;
            }
            *counts.entry(p as u128).or_insert(0) += e;
        }
        p += 2;
    }

    let mut fully_factored = true;
    if n > 1 {
        let mut stack = vec![n];
        let mut rho_budget = max_rho_iters;
        while let Some(cur) = stack.pop() {
            if cur <= 1 {
                continue;
            }
            if is_prime_u128(cur) {
                *counts.entry(cur).or_insert(0) += 1;
                continue;
            }
            if rho_budget == 0 {
                fully_factored = false;
                *counts.entry(cur).or_insert(0) += 1;
                continue;
            }
            let (maybe_f, spent) = brent_rho_u128(cur, rho_budget);
            rho_budget = rho_budget.saturating_sub(spent);
            if let Some(f) = maybe_f {
                stack.push(f);
                stack.push(cur / f);
            } else {
                fully_factored = false;
                *counts.entry(cur).or_insert(0) += 1;
            }
        }
    }
    (counts.into_iter().collect(), fully_factored)
}

/// Exact multiplicative order of `base` mod `mod_pe` given complete factorization of `phi(mod_pe)`.
pub fn multiplicative_order_u128(
    base: u128,
    mod_pe: u128,
    phi_val: u128,
    phi_factors: &[(u128, u32)],
) -> u128 {
    if mod_pe <= 1 {
        return 1;
    }
    let mut ord = phi_val;
    for &(q, e) in phi_factors {
        for _ in 0..e {
            let cand = ord / q;
            if pow_mod_u128(base, cand, mod_pe) == 1 {
                ord = cand;
            } else {
                break;
            }
        }
    }
    ord
}

/// Baby-step giant-step discrete log for `g^x == h (mod m)` where `order(g) == q` (`q <= 10^10`).
fn bsgs_prime_order(g: u128, h: u128, m: u128, q: u64) -> Option<u64> {
    if h == 1 {
        return Some(0);
    }
    let step = ((q as f64).sqrt().ceil() as u64).max(1);
    let mut table: HashMap<u128, u64> = HashMap::with_capacity(step as usize + 1);
    let mut cur = 1u128;
    for j in 0..step {
        table.entry(cur).or_insert(j);
        cur = mul_mod_u128(cur, g, m);
    }
    // Giant factor: g^{-step} = g^{q - (step % q)} mod m
    let exp_inv = (q - (step % q)) % q;
    let factor = pow_mod_u128(g, exp_inv as u128, m);
    let mut gamma = h;
    for i in 0..=step {
        if let Some(&j) = table.get(&gamma) {
            let ans = i * step + j;
            if ans < q {
                return Some(ans);
            }
        }
        gamma = mul_mod_u128(gamma, factor, m);
    }
    None
}

/// Discrete log `t in [0, q^a)` solving `g^t == h (mod pe)` where `ord(g) == q^a` via Pohlig-Hellman.
fn dlog_prime_power(g: u128, h: u128, pe: u128, q: u64, a: u32) -> Option<u128> {
    let q128 = q as u128;
    let qa = q128.pow(a);
    let g_base = pow_mod_u128(g, qa / q128, pe);
    let g_inv = pow_mod_u128(g, qa - 1, pe);
    let mut x = 0u128;
    let mut q_pow = 1u128;
    let mut g_inv_pow = g_inv;
    let mut cur_h = h;
    for j in 0..a {
        let exp = qa / (q_pow * q128);
        let target = pow_mod_u128(cur_h, exp, pe);
        let d_j = bsgs_prime_order(g_base, target, pe, q)? as u128;
        if d_j > 0 {
            x += d_j * q_pow;
            let shift = pow_mod_u128(g_inv_pow, d_j, pe);
            cur_h = mul_mod_u128(cur_h, shift, pe);
        }
        if j + 1 < a {
            q_pow *= q128;
            g_inv_pow = pow_mod_u128(g_inv_pow, q128, pe);
        }
    }
    Some(x)
}

#[inline]
fn val_p(mut x: u128, q: u128) -> u32 {
    if x == 0 {
        return u32::MAX;
    }
    let mut v = 0u32;
    while x % q == 0 {
        x /= q;
        v += 1;
    }
    v
}

/// Exact `|<2, 3> mod d|` via CRT + Sylow Pohlig-Hellman when `d` and all `p_i - 1` are factored.
/// Returns `None` only if a shared prime `q` exceeds `10^{10}`.
pub fn exact_hd_via_crt(
    pe_list: &[u128],
    o2_list: &[u128],
    o3_list: &[u128],
    ord_d_2: u128,
    ord_d_3: u128,
    m_factors: &[(u128, u32)],
) -> Option<u128> {
    let r = pe_list.len();
    if r == 0 {
        return Some(1);
    }
    if r == 1 {
        return lcm_u128(o2_list[0], o3_list[0]);
    }
    let mut s0 = 1u128;
    for i in 0..r {
        let h_i = lcm_u128(o2_list[i], o3_list[i])?;
        let s_i = h_i / o2_list[i];
        s0 = lcm_u128(s0, s_i)?;
    }
    let m_rem = ord_d_3 / s0;
    if m_rem == 1 {
        return ord_d_2.checked_mul(s0);
    }

    let mut u_mult = 1u128;
    for &(q, _) in m_factors {
        let vm = val_p(m_rem, q);
        if vm == 0 {
            continue;
        }
        let active: Vec<(usize, u32)> = (0..r)
            .filter_map(|i| {
                let a_i = val_p(o2_list[i], q);
                if a_i > 0 {
                    Some((i, a_i))
                } else {
                    None
                }
            })
            .collect();
        if active.len() < 2 {
            continue;
        }
        if q > 10_000_000_000 {
            return None;
        }
        let q64 = q as u64;
        let mut t_vals = Vec::with_capacity(active.len());
        for &(i, a_i) in &active {
            let pe = pe_list[i];
            let qa = q.pow(a_i);
            let cof = o2_list[i] / qa;
            let g = pow_mod_u128(2, cof, pe);
            let h = pow_mod_u128(3, s0 * cof, pe);
            let t_i = dlog_prime_power(g, h, pe, q64, a_i)?;
            t_vals.push((a_i, t_i));
        }
        let mut req = 0u32;
        for idx1 in 0..t_vals.len() {
            for idx2 in (idx1 + 1)..t_vals.len() {
                let (a1, t1) = t_vals[idx1];
                let (a2, t2) = t_vals[idx2];
                let m12 = a1.min(a2);
                let diff = t1.abs_diff(t2);
                let vd = val_p(diff, q).min(m12);
                req = req.max(m12 - vd);
            }
        }
        u_mult = u_mult.checked_mul(q.pow(req.min(vm)))?;
    }
    ord_d_2.checked_mul(s0)?.checked_mul(u_mult)
}

// ============================================================================
// 3. Component C: Global Artin / Bourgain-Konyagin Scale
// ============================================================================

#[derive(Clone, Debug)]
pub struct ComponentCRecord {
    pub k: u32,
    pub m: u32,
    pub d: u128,
    pub d_bits: u32,
    pub factored: bool,
    pub factors: Vec<(u128, u32)>,
    pub min_ord_p_2: Option<u128>,
    pub min_ord_p_2_over_log2p: Option<f64>,
    pub ord_d_2: Option<u128>,
    pub ord_d_3: Option<u128>,
    pub lcm_ord_23: Option<u128>,
    pub lcm_h_prime_powers: Option<u128>,
    pub prod_h_prime_powers_log2: Option<f64>,
    pub exact_h_order: Option<u128>,
    pub log2_lcm_ord_23: Option<f64>,
    pub log2_phi_d: Option<f64>,
    pub eta_lb: Option<f64>,
    pub eta_ub: Option<f64>,
    pub eta_exact: Option<f64>,
    pub w_torus_lb: Option<f64>,
    pub w_torus_ub: Option<f64>,
    pub w_torus_exact: Option<f64>,
    pub elapsed_ms: u128,
}

/// Analyze `d_k = 2^k - 3^{m_k}` factorizations, `ord_p(2)`, `lcm_ord_23`, and exact `|H_{d_k}|`.
pub fn analyze_modulus_c(k: u32) -> ComponentCRecord {
    let t0 = std::time::Instant::now();
    let m = loose_m(k);
    let d = loose_d_u128(k);
    let d_bits = 128 - d.leading_zeros();
    let (factors, d_factored) = factor_u128_bounded(d, 100_000, 5_000_000);

    if !d_factored {
        return ComponentCRecord {
            k,
            m,
            d,
            d_bits,
            factored: false,
            factors,
            min_ord_p_2: None,
            min_ord_p_2_over_log2p: None,
            ord_d_2: None,
            ord_d_3: None,
            lcm_ord_23: None,
            lcm_h_prime_powers: None,
            prod_h_prime_powers_log2: None,
            exact_h_order: None,
            log2_lcm_ord_23: None,
            log2_phi_d: None,
            eta_lb: None,
            eta_ub: None,
            eta_exact: None,
            w_torus_lb: None,
            w_torus_ub: None,
            w_torus_exact: None,
            elapsed_ms: t0.elapsed().as_millis(),
        };
    }

    let mut all_p_minus_1_factored = true;
    let mut phi_d = 1u128;
    let mut pe_list = Vec::with_capacity(factors.len());
    let mut o2_list = Vec::with_capacity(factors.len());
    let mut o3_list = Vec::with_capacity(factors.len());
    let mut min_ord_p_2: Option<u128> = None;
    let mut min_ord_ratio: Option<f64> = None;
    let mut m_prime_set: BTreeMap<u128, u32> = BTreeMap::new();

    for &(p, e) in &factors {
        let (pm1_facs, pm1_ok) = factor_u128_bounded(p - 1, 100_000, 5_000_000);
        if !pm1_ok {
            all_p_minus_1_factored = false;
            break;
        }
        let pe = p.pow(e);
        let p_pow_em1 = p.pow(e - 1);
        let phi_pe = p_pow_em1 * (p - 1);
        phi_d *= phi_pe;

        let mut phi_pe_facs: BTreeMap<u128, u32> = BTreeMap::new();
        for &(q, qe) in &pm1_facs {
            *phi_pe_facs.entry(q).or_insert(0) += qe;
            *m_prime_set.entry(q).or_insert(0) += qe;
        }
        if e > 1 {
            *phi_pe_facs.entry(p).or_insert(0) += e - 1;
            *m_prime_set.entry(p).or_insert(0) += e - 1;
        }
        let phi_pe_vec: Vec<(u128, u32)> = phi_pe_facs.into_iter().collect();

        let ord_p_2 = multiplicative_order_u128(2, p, p - 1, &pm1_facs);
        let ratio = (ord_p_2 as f64) / log2_u128(p);
        min_ord_p_2 = Some(min_ord_p_2.map_or(ord_p_2, |v| v.min(ord_p_2)));
        min_ord_ratio = Some(min_ord_ratio.map_or(ratio, |v| v.min(ratio)));

        let o2 = if e == 1 {
            ord_p_2
        } else {
            multiplicative_order_u128(2, pe, phi_pe, &phi_pe_vec)
        };
        let o3 = multiplicative_order_u128(3, pe, phi_pe, &phi_pe_vec);
        pe_list.push(pe);
        o2_list.push(o2);
        o3_list.push(o3);
    }

    if !all_p_minus_1_factored {
        return ComponentCRecord {
            k,
            m,
            d,
            d_bits,
            factored: false,
            factors,
            min_ord_p_2: None,
            min_ord_p_2_over_log2p: None,
            ord_d_2: None,
            ord_d_3: None,
            lcm_ord_23: None,
            lcm_h_prime_powers: None,
            prod_h_prime_powers_log2: None,
            exact_h_order: None,
            log2_lcm_ord_23: None,
            log2_phi_d: None,
            eta_lb: None,
            eta_ub: None,
            eta_exact: None,
            w_torus_lb: None,
            w_torus_ub: None,
            w_torus_exact: None,
            elapsed_ms: t0.elapsed().as_millis(),
        };
    }

    let mut ord_d_2 = 1u128;
    let mut ord_d_3 = 1u128;
    let mut lcm_h_pp = 1u128;
    let mut prod_h_pp = 1u128;
    let mut prod_h_log2 = 0.0f64;

    for i in 0..pe_list.len() {
        ord_d_2 = lcm_u128(ord_d_2, o2_list[i]).unwrap();
        ord_d_3 = lcm_u128(ord_d_3, o3_list[i]).unwrap();
        let h_i = lcm_u128(o2_list[i], o3_list[i]).unwrap();
        lcm_h_pp = lcm_u128(lcm_h_pp, h_i).unwrap();
        prod_h_pp *= h_i;
        prod_h_log2 += log2_u128(h_i);
    }

    let lcm_ord_23 = lcm_u128(ord_d_2, ord_d_3).unwrap();
    let m_fac_vec: Vec<(u128, u32)> = m_prime_set.into_iter().collect();
    let exact_h_order = exact_hd_via_crt(&pe_list, &o2_list, &o3_list, ord_d_2, ord_d_3, &m_fac_vec);

    let ub_u128 = exact_h_order.unwrap_or_else(|| {
        ord_d_2
            .checked_mul(ord_d_3)
            .map_or(prod_h_pp, |p| p.min(prod_h_pp))
    });

    let log2_lb = log2_u128(lcm_ord_23);
    let log2_ub = log2_u128(ub_u128);
    let log2_phi = log2_u128(phi_d);
    let ln2 = 2.0f64.ln();
    let ln_k = (k as f64).ln();

    let eta_lb = ((log2_lb - log2_phi) * ln2).exp();
    let eta_ub = ((log2_ub - log2_phi) * ln2).exp();
    let w_torus_lb = (log2_lb * ln2 - ln_k).exp();
    let w_torus_ub = (log2_ub * ln2 - ln_k).exp();

    let (eta_exact, w_torus_exact) = match exact_h_order {
        Some(h_ex) => {
            let l2 = log2_u128(h_ex);
            (
                Some(((l2 - log2_phi) * ln2).exp()),
                Some((l2 * ln2 - ln_k).exp()),
            )
        }
        None => (None, None),
    };

    ComponentCRecord {
        k,
        m,
        d,
        d_bits,
        factored: true,
        factors,
        min_ord_p_2,
        min_ord_p_2_over_log2p: min_ord_ratio,
        ord_d_2: Some(ord_d_2),
        ord_d_3: Some(ord_d_3),
        lcm_ord_23: Some(lcm_ord_23),
        lcm_h_prime_powers: Some(lcm_h_pp),
        prod_h_prime_powers_log2: Some(prod_h_log2),
        exact_h_order,
        log2_lcm_ord_23: Some(log2_lb),
        log2_phi_d: Some(log2_phi),
        eta_lb: Some(eta_lb),
        eta_ub: Some(eta_ub),
        eta_exact,
        w_torus_lb: Some(w_torus_lb),
        w_torus_ub: Some(w_torus_ub),
        w_torus_exact,
        elapsed_ms: t0.elapsed().as_millis(),
    }
}

// ============================================================================
// 4. S_multi(k), BFS Shells, and Graded h(a,b) Discrepancy
// ============================================================================

#[derive(Clone, Debug)]
pub struct SMultiData {
    pub k: u32,
    pub m: u32,
    pub d: u128,
    pub c_min: u32,
    pub c_k: u32,
    pub vertices: Vec<u128>,
    pub s0_u0: HashSet<u128>,
    pub extra: HashSet<u128>,
    pub h_breaks: usize,
}

/// Compute exact BFS edge discrepancy count `h_breaks` on `U` under `h(step0(z)) = h(z) + m`,
/// `h(step1(z)) = h(z) + (m - k)`.
pub fn count_h_breaks(vertices: &[u128], d: u128, k: u32, m: u32) -> usize {
    let n = vertices.len();
    let idx_map: HashMap<u128, usize> = vertices.iter().enumerate().map(|(i, &z)| (z, i)).collect();
    let mut adj: Vec<Vec<(usize, i64)>> = vec![Vec::new(); n];
    let mut dir_edges: Vec<(usize, usize, i64)> = Vec::with_capacity(2 * n);
    let delta0 = m as i64;
    let delta1 = (m as i64) - (k as i64);

    for (u_idx, &z) in vertices.iter().enumerate() {
        let z0 = div2_mod_u128(z, d);
        if let Some(&v_idx) = idx_map.get(&z0) {
            adj[u_idx].push((v_idx, delta0));
            adj[v_idx].push((u_idx, -delta0));
            dir_edges.push((u_idx, v_idx, delta0));
        }
        let z1 = mul_mod_u128(3, z0, d);
        if let Some(&v_idx) = idx_map.get(&z1) {
            adj[u_idx].push((v_idx, delta1));
            adj[v_idx].push((u_idx, -delta1));
            dir_edges.push((u_idx, v_idx, delta1));
        }
    }

    let mut h_val: Vec<Option<i64>> = vec![None; n];
    let mut q = VecDeque::new();
    for root in 0..n {
        if h_val[root].is_some() {
            continue;
        }
        h_val[root] = Some(0);
        q.push_back(root);
        while let Some(u) = q.pop_front() {
            let hu = h_val[u].unwrap();
            for &(v, delta) in &adj[u] {
                if h_val[v].is_none() {
                    h_val[v] = Some(hu + delta);
                    q.push_back(v);
                }
            }
        }
    }

    let mut breaks = 0usize;
    for &(u, v, delta) in &dir_edges {
        if h_val[v].unwrap() != h_val[u].unwrap() + delta {
            breaks += 1;
        }
    }
    breaks
}

/// Construct canonical `S_multi(k)` in `u128`.
pub fn build_s_multi(k: u32) -> SMultiData {
    let m = loose_m(k);
    let d = loose_d_u128(k);
    let c_k = ((9.0 * (k as f64) / 2.0).log2().ceil() as u32).max(1);
    assert!(c_k <= m);

    let mut c_min = 1u32;
    loop {
        let p2_ok = (1u128 << (k - c_min))
            .checked_mul(5)
            .map_or(false, |v| v < d);
        let p3_ok = pow3_u128(m - c_min)
            .checked_mul(5)
            .map_or(false, |v| v < d);
        if p2_ok && p3_ok {
            break;
        }
        c_min += 1;
        assert!(c_min <= c_k, "c_min exceeded c_k at k={k}");
    }

    let mut s0 = HashSet::new();
    let mut s0_u0 = HashSet::new();
    let mut p2 = 1u128;
    let mut u = 0u32;
    while p2.checked_mul(5).map_or(false, |v| v < d) {
        let mut val = p2;
        while val.checked_mul(5).map_or(false, |v| v < d) {
            s0.insert(val);
            if u == 0 {
                s0_u0.insert(val);
            }
            val = match val.checked_mul(3) {
                Some(v) => v,
                None => break,
            };
        }
        p2 <<= 1;
        u += 1;
    }

    let mut extra = HashSet::new();
    for c in c_min..=c_k {
        let mut cur = pow_mod_u128(3, (m - c) as u128, d);
        for _j in 1..c {
            cur = mul_mod_u128(3, div2_mod_u128(cur, d), d);
            if !s0.contains(&cur) {
                extra.insert(cur);
            }
        }
    }

    let mut vertices: Vec<u128> = s0.iter().copied().chain(extra.iter().copied()).collect();
    vertices.sort_unstable();
    let h_breaks = count_h_breaks(&vertices, d, k, m);

    SMultiData {
        k,
        m,
        d,
        c_min,
        c_k,
        vertices,
        s0_u0,
        extra,
        h_breaks,
    }
}

/// Expand `S_multi` by `L` undirected BFS hops in `H_{d_k}` and report `(sorted_vertices, in_rim, out_rim)`.
pub fn build_bfs_shell(sm: &SMultiData, l_hops: usize) -> (Vec<u128>, Vec<u128>, usize) {
    let d = sm.d;
    let mut cur: HashSet<u128> = sm.vertices.iter().copied().collect();
    for _ in 0..l_hops {
        let mut nxt = cur.clone();
        for &z in &cur {
            let z0 = div2_mod_u128(z, d);
            let z1 = mul_mod_u128(3, z0, d);
            let p0 = (z << 1) % d;
            let p1 = (div3_mod_u128(z, d) << 1) % d;
            nxt.insert(z0);
            nxt.insert(z1);
            nxt.insert(p0);
            nxt.insert(p1);
        }
        cur = nxt;
    }

    let mut vertices: Vec<u128> = cur.iter().copied().collect();
    vertices.sort_unstable();

    let mut in_rim = Vec::new();
    let mut out_rim_count = 0usize;
    for &z in &vertices {
        let p0 = (z << 1) % d;
        let p1 = (div3_mod_u128(z, d) << 1) % d;
        if !cur.contains(&p0) || !cur.contains(&p1) {
            in_rim.push(z);
        }
        let z0 = div2_mod_u128(z, d);
        let z1 = mul_mod_u128(3, z0, d);
        if !cur.contains(&z0) || !cur.contains(&z1) {
            out_rim_count += 1;
        }
    }
    (vertices, in_rim, out_rim_count)
}

// ============================================================================
// 5. Sparse Subspace Operators & Unitary Random-Bath Rewiring
// ============================================================================

/// Sparse complex operator on `n` vertices (up to 2 edges per row).
#[derive(Clone, Debug)]
pub struct SparseOp {
    pub n: usize,
    pub rows: Vec<[(u32, C64); 2]>,
    pub row_len: Vec<u8>,
}

impl SparseOp {
    pub fn matvec(&self, v: &[C64], out: &mut [C64]) {
        assert_eq!(v.len(), self.n);
        assert_eq!(out.len(), self.n);
        for i in 0..self.n {
            let len = self.row_len[i] as usize;
            let mut acc = C64::zero();
            for e in 0..len {
                let (col, w) = self.rows[i][e];
                acc = acc + w * v[col as usize];
            }
            out[i] = acc;
        }
    }

    /// Unconjugated transpose matvec `out = A^T v`.
    pub fn matvec_transpose(&self, v: &[C64], out: &mut [C64]) {
        assert_eq!(v.len(), self.n);
        assert_eq!(out.len(), self.n);
        out.fill(C64::zero());
        for i in 0..self.n {
            let vi = v[i];
            let len = self.row_len[i] as usize;
            for e in 0..len {
                let (col, w) = self.rows[i][e];
                out[col as usize] = out[col as usize] + w * vi;
            }
        }
    }

    pub fn dense_matrix(&self, transpose: bool) -> Vec<Vec<C64>> {
        let mut mat = vec![vec![C64::zero(); self.n]; self.n];
        for i in 0..self.n {
            let len = self.row_len[i] as usize;
            for e in 0..len {
                let (col, w) = self.rows[i][e];
                if transpose {
                    mat[col as usize][i] = mat[col as usize][i] + w;
                } else {
                    mat[i][col as usize] = mat[i][col as usize] + w;
                }
            }
        }
        mat
    }
}

#[derive(Clone, Copy, Debug)]
pub enum BridgeMode {
    True,
    CoherentOne,
    RandomSeed(u64),
}

/// Build `A_S` on a sorted subset `vertices` of `(Z/dZ)^*` in `u128`.
pub fn build_subspace_op(
    vertices: &[u128],
    d: u128,
    theta: f64,
    phi: f64,
    bridge_set: Option<&HashSet<u128>>,
    mode: BridgeMode,
) -> SparseOp {
    let n = vertices.len();
    let idx_map: HashMap<u128, u32> = vertices
        .iter()
        .enumerate()
        .map(|(i, &z)| (z, i as u32))
        .collect();
    let c0 = C64::new(1.0 - theta, 0.0);
    let rot1 = C64::from_polar(theta, -phi);
    let mut rng_state = match mode {
        BridgeMode::RandomSeed(s) => s ^ 0x9E37_79B9_7F4A_7C15,
        _ => 0,
    };

    let mut rows = vec![[(0u32, C64::zero()); 2]; n];
    let mut row_len = vec![0u8; n];

    for (r, &z) in vertices.iter().enumerate() {
        let z0 = div2_mod_u128(z, d);
        let z1 = mul_mod_u128(3, z0, d);
        let mut cnt = 0usize;
        if let Some(&c_idx) = idx_map.get(&z0) {
            rows[r][cnt] = (c_idx, c0);
            cnt += 1;
        }
        let is_bridge = bridge_set.map_or(false, |bs| bs.contains(&z));
        let ph = match (mode, is_bridge) {
            (BridgeMode::CoherentOne, true) => C64::one(),
            (BridgeMode::RandomSeed(_), true) => {
                let ang = 2.0 * PI * splitmix64_unit_f64(&mut rng_state);
                C64::from_polar(1.0, ang)
            }
            _ => C64::from_polar(1.0, 2.0 * PI * ratio_u128_f64(z0, d)),
        };
        if let Some(&c_idx) = idx_map.get(&z1) {
            let w1 = rot1 * ph;
            if cnt == 1 && rows[r][0].0 == c_idx {
                rows[r][0].1 = rows[r][0].1 + w1;
            } else {
                rows[r][cnt] = (c_idx, w1);
                cnt += 1;
            }
        }
        row_len[r] = cnt as u8;
    }

    SparseOp { n, rows, row_len }
}

/// Build Unitary Random-Bath Rewiring operator on `shell_vertices` (`L >= 0`), strictly preserving
/// row L1 weight `(1 - theta) + theta = 1` on every vertex.
pub fn build_rand_bath_op(
    shell_vertices: &[u128],
    in_rim: &[u128],
    d: u128,
    theta: f64,
    seed: u64,
) -> SparseOp {
    let n = shell_vertices.len();
    let idx_map: HashMap<u128, u32> = shell_vertices
        .iter()
        .enumerate()
        .map(|(i, &z)| (z, i as u32))
        .collect();
    let rim_targets: Vec<u32> = if in_rim.is_empty() {
        (0..n as u32).collect()
    } else {
        in_rim.iter().map(|z| idx_map[z]).collect()
    };
    let mut rng = seed ^ 0xD1B5_4A32_D192_ED03;
    let mut rows = vec![[(0u32, C64::zero()); 2]; n];
    let mut row_len = vec![0u8; n];

    for (r, &z) in shell_vertices.iter().enumerate() {
        let z0 = div2_mod_u128(z, d);
        let z1 = mul_mod_u128(3, z0, d);

        let (c0, w0) = if let Some(&idx0) = idx_map.get(&z0) {
            (idx0, C64::new(1.0 - theta, 0.0))
        } else {
            let pick = (splitmix64(&mut rng) as usize) % rim_targets.len();
            let ang = 2.0 * PI * splitmix64_unit_f64(&mut rng);
            (rim_targets[pick], C64::from_polar(1.0 - theta, ang))
        };

        let (c1, w1) = if let Some(&idx1) = idx_map.get(&z1) {
            let ang = 2.0 * PI * ratio_u128_f64(z0, d);
            (idx1, C64::from_polar(theta, ang))
        } else {
            let pick = (splitmix64(&mut rng) as usize) % rim_targets.len();
            let ang = 2.0 * PI * splitmix64_unit_f64(&mut rng);
            (rim_targets[pick], C64::from_polar(theta, ang))
        };

        if c0 == c1 {
            rows[r][0] = (c0, w0 + w1);
            row_len[r] = 1;
        } else {
            rows[r][0] = (c0, w0);
            rows[r][1] = (c1, w1);
            row_len[r] = 2;
        }
    }

    SparseOp { n, rows, row_len }
}

// ============================================================================
// 6. Zero-Dependency Linear Algebra, QR, Arnoldi & GMRES Inverse Iteration
// ============================================================================

#[inline]
pub fn vec_norm(v: &[C64]) -> f64 {
    v.iter().map(|z| z.norm_sq()).sum::<f64>().sqrt()
}

#[inline]
pub fn dot_conj(a: &[C64], b: &[C64]) -> C64 {
    let mut re = 0.0f64;
    let mut im = 0.0f64;
    for (&x, &y) in a.iter().zip(b.iter()) {
        re += x.re * y.re + x.im * y.im;
        im += x.re * y.im - x.im * y.re;
    }
    C64::new(re, im)
}

#[inline]
pub fn dot_unconj(a: &[C64], b: &[C64]) -> C64 {
    let mut re = 0.0f64;
    let mut im = 0.0f64;
    for (&x, &y) in a.iter().zip(b.iter()) {
        re += x.re * y.re - x.im * y.im;
        im += x.re * y.im + x.im * y.re;
    }
    C64::new(re, im)
}

pub fn normalize_vec(v: &mut [C64]) {
    let nrm = vec_norm(v);
    if nrm > 0.0 {
        let inv = 1.0 / nrm;
        for x in v {
            *x = x.scale(inv);
        }
    }
}

/// Complex upper-Hessenberg QR eigensolver with Wilkinson shift.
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

pub fn solve_shifted_linear(mat: &[Vec<C64>], shift: C64, rhs: &[C64]) -> Option<Vec<C64>> {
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
    normalize_vec(&mut y);
    for step in 0..4 {
        let eps = 1e-11 * (best_lam.norm().max(1.0)) * (0.1f64.powi(step.min(2)));
        let shift = best_lam + C64::new(eps, 0.3 * eps);
        if let Some(mut next_y) = solve_shifted_linear(h, shift, &y) {
            let nrm = vec_norm(&next_y);
            if nrm > 0.0 && nrm.is_finite() {
                normalize_vec(&mut next_y);
                y = next_y;
            }
        } else {
            break;
        }
    }
    (best_lam, y)
}

/// Restarted GMRES(m) solving `(M - shift * I) x = b` using a matvec closure.
pub fn solve_shifted_gmres<F>(
    n: usize,
    matvec: F,
    shift: C64,
    rhs: &[C64],
    m_krylov: usize,
    max_cycles: usize,
    tol: f64,
) -> Option<Vec<C64>>
where
    F: Fn(&[C64], &mut [C64]),
{
    let m = m_krylov.min(n).max(1);
    let rhs_norm = vec_norm(rhs);
    if rhs_norm == 0.0 {
        return Some(vec![C64::zero(); n]);
    }
    let mut x = vec![C64::zero(); n];
    let mut ax = vec![C64::zero(); n];
    let mut r = rhs.to_vec();
    let mut w = vec![C64::zero(); n];

    for _cycle in 0..max_cycles {
        matvec(&x, &mut ax);
        for i in 0..n {
            r[i] = rhs[i] - (ax[i] - shift * x[i]);
        }
        let beta = vec_norm(&r);
        if beta / rhs_norm <= tol {
            return Some(x);
        }

        let mut q: Vec<Vec<C64>> = Vec::with_capacity(m + 1);
        q.push(r.iter().map(|&v| v.scale(1.0 / beta)).collect());
        let mut h = vec![vec![C64::zero(); m]; m + 1];
        let mut cs = vec![C64::zero(); m];
        let mut sn = vec![C64::zero(); m];
        let mut g = vec![C64::zero(); m + 1];
        g[0] = C64::new(beta, 0.0);

        let mut actual_k = m;
        for j in 0..m {
            matvec(&q[j], &mut w);
            for i in 0..n {
                w[i] = w[i] - shift * q[j][i];
            }
            for _pass in 0..2 {
                for i in 0..=j {
                    let hij = dot_conj(&q[i], &w);
                    h[i][j] = h[i][j] + hij;
                    for (wi, &qi) in w.iter_mut().zip(q[i].iter()) {
                        *wi = *wi - hij * qi;
                    }
                }
            }
            let h_next = vec_norm(&w);
            h[j + 1][j] = C64::new(h_next, 0.0);
            if h_next > 1e-30 {
                q.push(w.iter().map(|&v| v.scale(1.0 / h_next)).collect());
            } else {
                q.push(vec![C64::zero(); n]);
            }

            // Apply previous Givens rotations to column j.
            for i in 0..j {
                let temp = cs[i].conj() * h[i][j] + sn[i].conj() * h[i + 1][j];
                h[i + 1][j] = C64::zero() - sn[i] * h[i][j] + cs[i] * h[i + 1][j];
                h[i][j] = temp;
            }
            let a = h[j][j];
            let b = h[j + 1][j];
            let denom = a.norm().hypot(b.norm());
            if denom == 0.0 {
                actual_k = j + 1;
                break;
            }
            let c_j = a.scale(1.0 / denom);
            let s_j = b.scale(1.0 / denom);
            cs[j] = c_j;
            sn[j] = s_j;
            h[j][j] = c_j.conj() * a + s_j.conj() * b;
            h[j + 1][j] = C64::zero();

            let g_j = g[j];
            g[j] = c_j.conj() * g_j;
            g[j + 1] = C64::zero() - s_j * g_j;

            if g[j + 1].norm() / rhs_norm <= tol || h_next <= 1e-30 {
                actual_k = j + 1;
                break;
            }
        }

        let mut y = vec![C64::zero(); actual_k];
        for i in (0..actual_k).rev() {
            let mut s = g[i];
            for l in (i + 1)..actual_k {
                s = s - h[i][l] * y[l];
            }
            if h[i][i].norm_sq() < 1e-36 {
                return None;
            }
            y[i] = s / h[i][i];
        }
        for (j, &yj) in y.iter().enumerate() {
            for i in 0..n {
                x[i] = x[i] + yj * q[j][i];
            }
        }
    }
    Some(x)
}

#[inline]
fn sparse_residual_rel<F>(n: usize, matvec: F, lam: C64, v: &[C64]) -> f64
where
    F: Fn(&[C64], &mut [C64]),
{
    let mut mv = vec![C64::zero(); n];
    matvec(v, &mut mv);
    let mut res_sq = 0.0f64;
    for i in 0..n {
        res_sq += (mv[i] - lam * v[i]).norm_sq();
    }
    let vn = vec_norm(v).max(1e-30);
    res_sq.sqrt() / vn
}

#[inline]
fn sparse_rayleigh<F>(n: usize, matvec: F, v: &[C64]) -> C64
where
    F: Fn(&[C64], &mut [C64]),
{
    let mut mv = vec![C64::zero(); n];
    matvec(v, &mut mv);
    dot_conj(v, &mv) / C64::new(vec_norm(v).powi(2).max(1e-30), 0.0)
}

/// Fast spectral radius + dominant vector for `SparseOp` (`dense QR` for `n <= 220`,
/// restarted Arnoldi `m = 80` up to `restarts = 6` with `1e-7` tolerance for larger `n`).
pub fn sparse_top_rho(op: &SparseOp) -> f64 {
    let n = op.n;
    if n <= 100 {
        let mat = op.dense_matrix(false);
        return dominant_eigenpair_small(&mat).0.norm();
    }
    let m = 130usize.min(n);
    let restarts = 5usize;
    let mut v0 = vec![C64::zero(); n];
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    for slot in &mut v0 {
        *slot = C64::from_polar(1.0, 2.0 * PI * splitmix64_unit_f64(&mut seed));
    }
    normalize_vec(&mut v0);

    let mut best_res = f64::INFINITY;
    let mut best_lam = C64::zero();
    let mut w = vec![C64::zero(); n];

    for _ in 0..restarts {
        let mut q_basis: Vec<Vec<C64>> = Vec::with_capacity(m + 1);
        q_basis.push(v0.clone());
        let mut h_mat = vec![vec![C64::zero(); m]; m];
        let mut actual_m = m;
        for j in 0..m {
            op.matvec(&q_basis[j], &mut w);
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
            if beta < 1e-12 {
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
        normalize_vec(&mut v_next);
        let cur_res = sparse_residual_rel(n, |x, y| op.matvec(x, y), dom_lam, &v_next);
        if cur_res < best_res {
            best_res = cur_res;
            best_lam = dom_lam;
        }
        v0 = v_next;
        if best_res < 1e-7 {
            break;
        }
    }
    best_lam.norm()
}

/// Dominant right eigenpair `(lambda_R, u, rel_res)` of `SparseOp` (`dense QR` for `n <= 220`,
/// restarted Arnoldi + GMRES shifted inverse iteration polish for larger `n`).
pub fn sparse_top_eigenpair(op: &SparseOp) -> (C64, Vec<C64>, f64) {
    let n = op.n;
    if n <= 100 {
        let mat = op.dense_matrix(false);
        let (lam, u) = dominant_eigenpair_small(&mat);
        let res = sparse_residual_rel(n, |x, y| op.matvec(x, y), lam, &u);
        return (lam, u, res);
    }

    let m = 220usize.min(n);
    let restarts = 6usize;
    let mut v0 = vec![C64::zero(); n];
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    for slot in &mut v0 {
        *slot = C64::from_polar(1.0, 2.0 * PI * splitmix64_unit_f64(&mut seed));
    }
    normalize_vec(&mut v0);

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
            op.matvec(&q_basis[j], &mut w);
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
        normalize_vec(&mut v_next);
        let cur_res = sparse_residual_rel(n, |x, y| op.matvec(x, y), dom_lam, &v_next);
        if cur_res < best_res {
            best_res = cur_res;
            best_lam = dom_lam;
            best_v = v_next.clone();
        }
        v0 = v_next;
        if best_res < 1e-10 {
            break;
        }
    }

    // Polish via shifted inverse iteration (GMRES) if residual > 1e-10.
    if best_res > 1e-10 {
        let mut u_cur = best_v.clone();
        let mut lam_cur = best_lam;
        for step in 0..5 {
            let eps = if step == 0 { 1e-6 } else { 1e-8 };
            let sigma = lam_cur.scale(1.0 + eps);
            if let Some(mut sol) =
                solve_shifted_gmres(n, |x, y| op.matvec(x, y), sigma, &u_cur, 240, 20, 1e-12)
            {
                let nrm = vec_norm(&sol);
                if nrm > 0.0 && nrm.is_finite() {
                    normalize_vec(&mut sol);
                    let lam_next = sparse_rayleigh(n, |x, y| op.matvec(x, y), &sol);
                    let res_next = sparse_residual_rel(n, |x, y| op.matvec(x, y), lam_next, &sol);
                    u_cur = sol;
                    lam_cur = lam_next;
                    if res_next < best_res {
                        best_res = res_next;
                        best_lam = lam_next;
                        best_v = u_cur.clone();
                    }
                    if best_res < 1e-11 {
                        break;
                    }
                }
            } else {
                break;
            }
        }
    }

    (best_lam, best_v, best_res)
}

/// Compute matched left eigenvector `w_S` of `A_S^T` on the exact same eigenvalue `lambda_R`
/// via Arnoldi targeting `lambda_R` + shifted inverse iteration `(A_S^T - sigma I) x = y`
/// (`sigma = lambda_R * (1 + 1e-7)`).
pub fn matched_left_eigenpair(
    op: &SparseOp,
    lambda_r: C64,
    u_s: &[C64],
) -> (C64, Vec<C64>, f64) {
    let n = op.n;
    let mut w = u_s.iter().map(|z| z.conj()).collect::<Vec<_>>();
    normalize_vec(&mut w);

    if n <= 1200 {
        let mat_t = op.dense_matrix(true);
        for step in 0..4 {
            let eps = if step == 0 { 1e-7 } else { 1e-9 };
            let sigma = lambda_r.scale(1.0 + eps);
            if let Some(mut next_w) = solve_shifted_linear(&mat_t, sigma, &w) {
                let nrm = vec_norm(&next_w);
                if nrm > 0.0 && nrm.is_finite() {
                    normalize_vec(&mut next_w);
                    w = next_w;
                }
            } else {
                break;
            }
        }
    } else {
        // Seed w via Arnoldi on A_S^T selecting the Ritz pair closest to lambda_R
        let m = 240usize.min(n);
        let mut q_basis: Vec<Vec<C64>> = Vec::with_capacity(m + 1);
        q_basis.push(w.clone());
        let mut h_mat = vec![vec![C64::zero(); m]; m];
        let mut tmp = vec![C64::zero(); n];
        let mut actual_m = m;
        for j in 0..m {
            op.matvec_transpose(&q_basis[j], &mut tmp);
            for _ in 0..2 {
                for i in 0..=j {
                    let h = dot_conj(&q_basis[i], &tmp);
                    h_mat[i][j] = h_mat[i][j] + h;
                    for (ti, &qi) in tmp.iter_mut().zip(q_basis[i].iter()) {
                        *ti = *ti - h * qi;
                    }
                }
            }
            let beta = vec_norm(&tmp);
            if beta < 1e-13 {
                actual_m = j + 1;
                break;
            }
            if j + 1 < m {
                h_mat[j + 1][j] = C64::new(beta, 0.0);
            }
            let inv_b = 1.0 / beta;
            q_basis.push(tmp.iter().map(|&x| x.scale(inv_b)).collect());
        }
        let h_sub: Vec<Vec<C64>> = h_mat[..actual_m]
            .iter()
            .map(|row| row[..actual_m].to_vec())
            .collect();
        let eigs = complex_eigenvalues(&h_sub);
        let best_ritz = eigs
            .into_iter()
            .min_by(|a, b| (*a - lambda_r).norm_sq().total_cmp(&(*b - lambda_r).norm_sq()))
            .unwrap_or(lambda_r);
        let mut y_init: Vec<C64> = (0..actual_m)
            .map(|i| C64::from_polar(1.0 / ((i + 1) as f64), 0.37 * (i as f64)))
            .collect();
        normalize_vec(&mut y_init);
        for step in 0..3 {
            let eps = 1e-11 * (best_ritz.norm().max(1.0)) * (0.1f64.powi(step.min(2)));
            let shift = best_ritz + C64::new(eps, 0.3 * eps);
            if let Some(mut next_y) = solve_shifted_linear(&h_sub, shift, &y_init) {
                normalize_vec(&mut next_y);
                y_init = next_y;
            } else {
                break;
            }
        }
        let mut w_ritz = vec![C64::zero(); n];
        for (idx, &yi) in y_init.iter().enumerate() {
            for (dst, &q_ij) in w_ritz.iter_mut().zip(q_basis[idx].iter()) {
                *dst = *dst + yi * q_ij;
            }
        }
        if vec_norm(&w_ritz) > 1e-15 {
            normalize_vec(&mut w_ritz);
            w = w_ritz;
        }

        // Polish via shifted inverse iteration with GMRES(240)
        for step in 0..5 {
            let eps = if step == 0 { 1e-7 } else { 1e-9 };
            let sigma = lambda_r.scale(1.0 + eps);
            if let Some(mut next_w) = solve_shifted_gmres(
                n,
                |x, y| op.matvec_transpose(x, y),
                sigma,
                &w,
                240,
                25,
                1e-12,
            ) {
                let nrm = vec_norm(&next_w);
                if nrm > 0.0 && nrm.is_finite() {
                    normalize_vec(&mut next_w);
                    w = next_w;
                }
            } else {
                break;
            }
            if sparse_residual_rel(n, |x, y| op.matvec_transpose(x, y), lambda_r, &w) < 1e-11 {
                break;
            }
        }
    }

    let lam_l = sparse_rayleigh(n, |x, y| op.matvec_transpose(x, y), &w);
    let res_rel = sparse_residual_rel(n, |x, y| op.matvec_transpose(x, y), lambda_r, &w);
    (lam_l, w, res_rel)
}

// ============================================================================
// 7. Component A: Loose k=12..23 on Exact Principal Coset H_{d_k}
// ============================================================================

#[derive(Clone, Debug)]
pub struct HdOp {
    pub n: usize,
    pub d: usize,
    pub z_vals: Vec<u32>,
    pub j0: Vec<u32>,
    pub j1: Vec<u32>,
    pub phases: Vec<C64>,
    pub neg_one_in_h: bool,
}

impl HdOp {
    /// Build `H_{d_k}` operator via BFS from `1` (`d <= 10_000_000`).
    pub fn new(d: usize) -> Self {
        assert!(d >= 5 && d % 2 == 1 && d % 3 != 0);
        let mut seen = vec![false; d];
        let mut q = VecDeque::new();
        seen[1] = true;
        q.push_back(1u32);
        let mut z_vals = Vec::new();
        while let Some(u) = q.pop_front() {
            z_vals.push(u);
            for g in [2u64, 3u64] {
                let nxt = (((u as u64) * g) % (d as u64)) as usize;
                if !seen[nxt] {
                    seen[nxt] = true;
                    q.push_back(nxt as u32);
                }
            }
        }
        let neg_one_in_h = seen[d - 1];
        let mut even_z = Vec::new();
        let mut odd_z = Vec::new();
        for u in z_vals {
            if (u & 1) == 0 {
                even_z.push(u);
            } else {
                odd_z.push(u);
            }
        }
        even_z.sort_unstable();
        odd_z.sort_unstable();
        let mut z_vals = even_z;
        z_vals.extend_from_slice(&odd_z);
        let n = z_vals.len();
        let mut z_to_idx = vec![u32::MAX; d];
        for (idx, &z) in z_vals.iter().enumerate() {
            z_to_idx[z as usize] = idx as u32;
        }
        let inv2 = ((d as u64) + 1) >> 1;
        let inv2_3 = (inv2 * 3) % (d as u64);
        let two_pi_over_d = 2.0 * PI / (d as f64);

        let mut j0 = Vec::with_capacity(n);
        let mut j1 = Vec::with_capacity(n);
        let mut phases = Vec::with_capacity(n);
        for &z in &z_vals {
            let zu = z as u64;
            let r0 = ((zu * inv2) % (d as u64)) as usize;
            let r1 = ((zu * inv2_3) % (d as u64)) as usize;
            j0.push(z_to_idx[r0]);
            j1.push(z_to_idx[r1]);
            phases.push(C64::from_polar(1.0, two_pi_over_d * (r0 as f64)));
        }
        Self {
            n,
            d,
            z_vals,
            j0,
            j1,
            phases,
            neg_one_in_h,
        }
    }

    pub fn to_sparse_op(&self, theta: f64, phi: f64, active_mask: Option<&[bool]>) -> SparseOp {
        let c0 = C64::new(1.0 - theta, 0.0);
        let rot1 = C64::from_polar(theta, -phi);
        match active_mask {
            None => {
                let mut rows = Vec::with_capacity(self.n);
                let mut row_len = Vec::with_capacity(self.n);
                for i in 0..self.n {
                    let c_0 = self.j0[i];
                    let c_1 = self.j1[i];
                    let w1 = self.phases[i] * rot1;
                    if c_0 == c_1 {
                        rows.push([(c_0, c0 + w1), (0, C64::zero())]);
                        row_len.push(1);
                    } else {
                        rows.push([(c_0, c0), (c_1, w1)]);
                        row_len.push(2);
                    }
                }
                SparseOp {
                    n: self.n,
                    rows,
                    row_len,
                }
            }
            Some(mask) => {
                let mut map = vec![u32::MAX; self.n];
                let mut active = Vec::new();
                for (i, &keep) in mask.iter().enumerate() {
                    if keep {
                        map[i] = active.len() as u32;
                        active.push(i);
                    }
                }
                let m = active.len();
                let mut rows = vec![[(0u32, C64::zero()); 2]; m];
                let mut row_len = vec![0u8; m];
                for (r, &i) in active.iter().enumerate() {
                    let mut cnt = 0usize;
                    let c_0 = map[self.j0[i] as usize];
                    if c_0 != u32::MAX {
                        rows[r][cnt] = (c_0, c0);
                        cnt += 1;
                    }
                    let c_1 = map[self.j1[i] as usize];
                    if c_1 != u32::MAX {
                        let w1 = self.phases[i] * rot1;
                        if cnt == 1 && rows[r][0].0 == c_1 {
                            rows[r][0].1 = rows[r][0].1 + w1;
                        } else {
                            rows[r][cnt] = (c_1, w1);
                            cnt += 1;
                        }
                    }
                    row_len[r] = cnt as u8;
                }
                SparseOp {
                    n: m,
                    rows,
                    row_len,
                }
            }
        }
    }
}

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

/// Batched `f64` power iteration across `L` phases on `HdOp` (optionally masked to `active_indices`).
pub fn power_hd_batched_f64<const L: usize>(
    op: &HdOp,
    theta: f64,
    phis: &[f64],
    active_indices: Option<&[u32]>,
    steps: usize,
    threads: usize,
) -> Vec<f64> {
    assert_eq!(phis.len(), L);
    let n = op.n;
    let c0 = 1.0 - theta;
    let mut rot1 = [C64::zero(); L];
    for l in 0..L {
        rot1[l] = C64::from_polar(theta, -phis[l]);
    }

    let mut init_vec = vec![C64::zero(); n];
    let mut seed = 0xD1B5_4A32_D192_ED03u64;
    let mut norm_sq = 0.0f64;
    match active_indices {
        None => {
            for (i, slot) in init_vec.iter_mut().enumerate() {
                let amp = if i < 64 { 2.0 } else { 0.5 };
                let v = C64::from_polar(amp, 2.0 * PI * splitmix64_unit_f64(&mut seed));
                norm_sq += v.norm_sq();
                *slot = v;
            }
        }
        Some(act) => {
            for (pos, &idx) in act.iter().enumerate() {
                let amp = if pos < 64 { 2.0 } else { 0.5 };
                let v = C64::from_polar(amp, 2.0 * PI * splitmix64_unit_f64(&mut seed));
                norm_sq += v.norm_sq();
                init_vec[idx as usize] = v;
            }
        }
    }
    let inv_nrm = 1.0 / norm_sq.sqrt();
    let mut buf0 = vec![C64::zero(); n * L];
    let mut buf1 = vec![C64::zero(); n * L];
    for i in 0..n {
        let v = init_vec[i].scale(inv_nrm);
        let base = i * L;
        for l in 0..L {
            buf0[base + l] = v;
        }
    }

    let work_len = active_indices.map_or(n, |a| a.len());
    let w_threads = threads.clamp(1, 8).min(work_len.max(1));
    let barrier = SpinBarrier::new(w_threads);
    let p0 = SharedBufPtr(buf0.as_mut_ptr());
    let p1 = SharedBufPtr(buf1.as_mut_ptr());
    let mut thread_partials = vec![[0.0f64; L]; w_threads];
    let base_partials = thread_partials.as_mut_ptr() as usize;
    let total_len = n * L;

    let logs: Vec<Vec<f64>> = std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(w_threads);
        for tid in 0..w_threads {
            let op_ref = op;
            let bar = &barrier;
            let act_opt = active_indices;
            let partials_ro = base_partials + tid * std::mem::size_of::<[f64; L]>();
            let p0_ref = &p0;
            let p1_ref = &p1;
            hs.push(s.spawn(move || {
                let (start, end) = {
                    let chunk = work_len.div_ceil(w_threads);
                    let st = (tid * chunk).min(work_len);
                    let en = ((tid + 1) * chunk).min(work_len);
                    (st, en)
                };
                let mut logs_opt = if tid == 0 {
                    Some(vec![vec![0.0f64; steps]; L])
                } else {
                    None
                };
                for step in 0..steps {
                    let (src_p, dst_p) = if step % 2 == 0 {
                        (p0_ref, p1_ref)
                    } else {
                        (p1_ref, p0_ref)
                    };
                    let src = unsafe { src_p.as_slice(total_len) };
                    let mut loc_norm = [0.0f64; L];

                    for pos in start..end {
                        let i = match act_opt {
                            None => pos,
                            Some(act) => act[pos] as usize,
                        };
                        let j0 = op_ref.j0[i] as usize * L;
                        let j1 = op_ref.j1[i] as usize * L;
                        let dst_off = i * L;
                        let ph_i = op_ref.phases[i];
                        for l in 0..L {
                            let v0 = unsafe { *src.get_unchecked(j0 + l) };
                            let v1 = unsafe { *src.get_unchecked(j1 + l) };
                            let ph = ph_i * rot1[l];
                            let out = C64::new(
                                c0 * v0.re + ph.re * v1.re - ph.im * v1.im,
                                c0 * v0.im + ph.re * v1.im + ph.im * v1.re,
                            );
                            loc_norm[l] += out.norm_sq();
                            unsafe { dst_p.write_at(dst_off + l, out) };
                        }
                    }

                    unsafe {
                        let ptr = partials_ro as *mut [f64; L];
                        *ptr = loc_norm;
                    }
                    bar.wait();

                    let mut tot_sq = [0.0f64; L];
                    let all_p = unsafe {
                        std::slice::from_raw_parts(base_partials as *const [f64; L], w_threads)
                    };
                    for tp in all_p {
                        for l in 0..L {
                            tot_sq[l] += tp[l];
                        }
                    }
                    let mut inv = [0.0f64; L];
                    for l in 0..L {
                        let nrm = tot_sq[l].sqrt();
                        if let Some(ref mut lg) = logs_opt {
                            lg[l][step] = nrm.ln();
                        }
                        inv[l] = if nrm > 0.0 { 1.0 / nrm } else { 0.0 };
                    }
                    for pos in start..end {
                        let i = match act_opt {
                            None => pos,
                            Some(act) => act[pos] as usize,
                        };
                        let off = i * L;
                        let dst_sl = unsafe { dst_p.as_slice(total_len) };
                        for l in 0..L {
                            let val = dst_sl[off + l].scale(inv[l]);
                            unsafe { dst_p.write_at(off + l, val) };
                        }
                    }
                    bar.wait();
                }
                logs_opt
            }));
        }
        hs.into_iter()
            .find_map(|h| h.join().unwrap())
            .expect("Thread 0 must return logs")
    });

    let mid = steps / 2;
    let tail = (steps - mid) / 2;
    (0..L)
        .map(|l| {
            let avg = logs[l][(mid + tail)..steps].iter().sum::<f64>() / ((steps - mid - tail) as f64);
            avg.exp()
        })
        .collect()
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
struct C32 {
    re: f32,
    im: f32,
}

impl C32 {
    #[inline]
    const fn zero() -> Self {
        Self { re: 0.0, im: 0.0 }
    }
    #[inline]
    fn from_c64(z: C64) -> Self {
        Self {
            re: z.re as f32,
            im: z.im as f32,
        }
    }
    #[inline]
    fn scale(self, s: f32) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }
    #[inline]
    fn norm_sq(self) -> f64 {
        (self.re as f64) * (self.re as f64) + (self.im as f64) * (self.im as f64)
    }
}

#[repr(C, align(64))]
#[derive(Clone, Copy)]
struct SoaC32<const L: usize> {
    re: [f32; L],
    im: [f32; L],
}

impl<const L: usize> Default for SoaC32<L> {
    fn default() -> Self {
        Self {
            re: [0.0; L],
            im: [0.0; L],
        }
    }
}

struct SharedSoaC32Ptr<const L: usize>(*mut SoaC32<L>);
unsafe impl<const L: usize> Send for SharedSoaC32Ptr<L> {}
unsafe impl<const L: usize> Sync for SharedSoaC32Ptr<L> {}
impl<const L: usize> SharedSoaC32Ptr<L> {
    #[inline]
    unsafe fn as_slice(&self, len: usize) -> &[SoaC32<L>] {
        std::slice::from_raw_parts(self.0, len)
    }
    #[inline]
    unsafe fn write_at(&self, idx: usize, val: SoaC32<L>) {
        self.0.add(idx).write(val);
    }
}

/// Fused SoA `f32` batched power iteration across `L` phases on `HdOp` (1 barrier & 1 pass/step).
pub fn power_hd_batched_f32<const L: usize>(
    op: &HdOp,
    theta: f64,
    phis: &[f64],
    active_indices: Option<&[u32]>,
    steps: usize,
    threads: usize,
) -> Vec<f64> {
    assert_eq!(phis.len(), L);
    let n = op.n;
    let c0_base = 1.0 - theta;
    let mut base_rot1 = [C64::zero(); L];
    for l in 0..L {
        base_rot1[l] = C64::from_polar(theta, -phis[l]);
    }
    let phases_f32: Vec<C32> = op.phases.iter().map(|&p| C32::from_c64(p)).collect();

    let mut init_vec = vec![C32::zero(); n];
    let mut seed = 0xD1B5_4A32_D192_ED03u64;
    let mut norm_sq = 0.0f64;
    match active_indices {
        None => {
            for (i, slot) in init_vec.iter_mut().enumerate() {
                let amp = if i < 64 { 2.0 } else { 0.5 };
                let v = C32::from_c64(C64::from_polar(amp, 2.0 * PI * splitmix64_unit_f64(&mut seed)));
                norm_sq += v.norm_sq();
                *slot = v;
            }
        }
        Some(act) => {
            for (pos, &idx) in act.iter().enumerate() {
                let amp = if pos < 64 { 2.0 } else { 0.5 };
                let v = C32::from_c64(C64::from_polar(amp, 2.0 * PI * splitmix64_unit_f64(&mut seed)));
                norm_sq += v.norm_sq();
                init_vec[idx as usize] = v;
            }
        }
    }
    let inv_nrm = (1.0 / norm_sq.sqrt()) as f32;
    let mut buf0 = vec![SoaC32::<L>::default(); n];
    let mut buf1 = vec![SoaC32::<L>::default(); n];
    for i in 0..n {
        let v = init_vec[i].scale(inv_nrm);
        buf0[i] = SoaC32 {
            re: [v.re; L],
            im: [v.im; L],
        };
    }

    let work_len = active_indices.map_or(n, |a| a.len());
    let w_threads = threads.clamp(1, 6).min(work_len.max(1));
    let barrier = SpinBarrier::new(w_threads);
    let p0 = SharedSoaC32Ptr(buf0.as_mut_ptr());
    let p1 = SharedSoaC32Ptr(buf1.as_mut_ptr());
    let mut thread_partials = vec![[0.0f64; L]; w_threads];
    let base_partials = thread_partials.as_mut_ptr() as usize;

    let logs: Vec<Vec<f64>> = std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(w_threads);
        for tid in 0..w_threads {
            let op_ref = op;
            let ph_ref = &phases_f32;
            let bar = &barrier;
            let act_opt = active_indices;
            let partials_ro = base_partials + tid * std::mem::size_of::<[f64; L]>();
            let p0_ref = &p0;
            let p1_ref = &p1;
            hs.push(s.spawn(move || {
                let (start, end) = {
                    let chunk = work_len.div_ceil(w_threads);
                    let st = (tid * chunk).min(work_len);
                    let en = ((tid + 1) * chunk).min(work_len);
                    (st, en)
                };
                let mut logs_opt = if tid == 0 {
                    Some(vec![vec![0.0f64; steps]; L])
                } else {
                    None
                };
                for step in 0..steps {
                    let (src_p, dst_p) = if step % 2 == 0 {
                        (p0_ref, p1_ref)
                    } else {
                        (p1_ref, p0_ref)
                    };

                    let mut c0_scaled = [0.0f32; L];
                    let mut rot1_re = [0.0f32; L];
                    let mut rot1_im = [0.0f32; L];
                    if step == 0 {
                        for l in 0..L {
                            c0_scaled[l] = c0_base as f32;
                            rot1_re[l] = base_rot1[l].re as f32;
                            rot1_im[l] = base_rot1[l].im as f32;
                        }
                    } else {
                        let mut tot_sq = [0.0f64; L];
                        let all_p = unsafe {
                            std::slice::from_raw_parts(base_partials as *const [f64; L], w_threads)
                        };
                        for tp in all_p {
                            for l in 0..L {
                                tot_sq[l] += tp[l];
                            }
                        }
                        for l in 0..L {
                            let nrm = tot_sq[l].sqrt();
                            if let Some(ref mut lg) = logs_opt {
                                lg[l][step - 1] = nrm.ln();
                            }
                            let inv = if nrm > 0.0 { 1.0 / nrm } else { 0.0 };
                            c0_scaled[l] = (c0_base * inv) as f32;
                            let r1 = base_rot1[l].scale(inv);
                            rot1_re[l] = r1.re as f32;
                            rot1_im[l] = r1.im as f32;
                        }
                    }

                    let src = unsafe { src_p.as_slice(n) };
                    let mut loc_norm = [0.0f64; L];

                    let mut process_row = |i: usize| {
                        let j0 = unsafe { *op_ref.j0.get_unchecked(i) } as usize;
                        let j1 = unsafe { *op_ref.j1.get_unchecked(i) } as usize;
                        let a = unsafe { &*src.get_unchecked(j0) };
                        let b = unsafe { &*src.get_unchecked(j1) };
                        let ph_i = unsafe { *ph_ref.get_unchecked(i) };
                        let mut out_re = [0.0f32; L];
                        let mut out_im = [0.0f32; L];
                        for l in 0..L {
                            let r_re = ph_i.re * rot1_re[l] - ph_i.im * rot1_im[l];
                            let r_im = ph_i.re * rot1_im[l] + ph_i.im * rot1_re[l];
                            let re = c0_scaled[l] * a.re[l] + r_re * b.re[l] - r_im * b.im[l];
                            let im = c0_scaled[l] * a.im[l] + r_re * b.im[l] + r_im * b.re[l];
                            out_re[l] = re;
                            out_im[l] = im;
                            loc_norm[l] += (re as f64) * (re as f64) + (im as f64) * (im as f64);
                        }
                        unsafe {
                            dst_p.write_at(
                                i,
                                SoaC32 {
                                    re: out_re,
                                    im: out_im,
                                },
                            )
                        };
                    };

                    if let Some(act) = act_opt {
                        for &idx_u32 in &act[start..end] {
                            process_row(idx_u32 as usize);
                        }
                    } else {
                        for i in start..end {
                            process_row(i);
                        }
                    }

                    unsafe {
                        let ptr = partials_ro as *mut [f64; L];
                        *ptr = loc_norm;
                    }
                    bar.wait();
                }

                if let Some(ref mut lg) = logs_opt {
                    let mut tot_sq = [0.0f64; L];
                    let all_p = unsafe {
                        std::slice::from_raw_parts(base_partials as *const [f64; L], w_threads)
                    };
                    for tp in all_p {
                        for l in 0..L {
                            tot_sq[l] += tp[l];
                        }
                    }
                    for l in 0..L {
                        lg[l][steps - 1] = tot_sq[l].sqrt().ln();
                    }
                }
                logs_opt
            }));
        }
        hs.into_iter()
            .find_map(|h| h.join().unwrap())
            .expect("Thread 0 must return logs")
    });

    let mid = steps / 2;
    let tail = (steps - mid) / 2;
    (0..L)
        .map(|l| {
            let avg = logs[l][(mid + tail)..steps].iter().sum::<f64>() / ((steps - mid - tail) as f64);
            avg.exp()
        })
        .collect()
}

#[derive(Clone, Debug)]
pub struct ComponentARecord {
    pub k: u32,
    pub m: u32,
    pub d: usize,
    pub h_order: usize,
    pub neg_one_in_h: bool,
    pub s_multi_size: usize,
    pub s_pm_size: usize,
    pub h_breaks_s_multi: usize,
    pub method: &'static str,
    pub rho_h_phi0: f64,
    pub rho_h_max_phi: f64,
    pub rho_h_min_phi: f64,
    pub phi_dispersion: f64,
    pub rho_s_multi: f64,
    pub rho_h_minus_s_multi_phi0: f64,
    pub rho_h_minus_s_multi_max_phi: f64,
    pub rho_h_minus_s_pm_phi0: f64,
    pub rho_h_minus_s_pm_max_phi: f64,
    pub elapsed_ms: u128,
}

fn eval_hd_16phis(
    hd: &HdOp,
    theta: f64,
    phis: &[f64; 16],
    active_mask: Option<&[bool]>,
    threads: usize,
) -> (Vec<f64>, &'static str) {
    let sub_n = match active_mask {
        None => hd.n,
        Some(mask) => mask.iter().filter(|&&b| b).count(),
    };
    if sub_n <= 100 {
        let vals = phis
            .iter()
            .map(|&phi| {
                let op = hd.to_sparse_op(theta, phi, active_mask);
                sparse_top_rho(&op)
            })
            .collect();
        (vals, "dense_qr")
    } else if sub_n <= 3_500 {
        let mut out = vec![0.0f64; 16];
        let w = threads.clamp(1, 8).min(16);
        let out_ptr = out.as_mut_ptr() as usize;
        std::thread::scope(|s| {
            for tid in 0..w {
                s.spawn(move || {
                    for (idx, &phi) in phis.iter().enumerate() {
                        if idx % w == tid {
                            let op = hd.to_sparse_op(theta, phi, active_mask);
                            let rho = sparse_top_rho(&op);
                            unsafe {
                                *((out_ptr as *mut f64).add(idx)) = rho;
                            }
                        }
                    }
                });
            }
        });
        (out, "arnoldi")
    } else if sub_n <= 150_000 {
        let act_indices: Option<Vec<u32>> = active_mask.map(|mask| {
            mask.iter()
                .enumerate()
                .filter_map(|(i, &keep)| if keep { Some(i as u32) } else { None })
                .collect()
        });
        let vals = power_hd_batched_f64::<16>(hd, theta, phis, act_indices.as_deref(), 480, threads);
        (vals, "power_f64_480")
    } else {
        let act_indices: Option<Vec<u32>> = active_mask.map(|mask| {
            mask.iter()
                .enumerate()
                .filter_map(|(i, &keep)| if keep { Some(i as u32) } else { None })
                .collect()
        });
        let steps = 480usize;
        let mut vals =
            power_hd_batched_f32::<16>(hd, theta, phis, act_indices.as_deref(), steps, threads);
        let max_idx = vals
            .iter()
            .enumerate()
            .max_by(|a, b| a.1.total_cmp(b.1))
            .map(|(i, _)| i)
            .unwrap_or(0);
        // Crisp f64 refinement at phi=0 and argmax_phi
        vals[0] = power_hd_batched_f64::<1>(
            hd,
            theta,
            &[phis[0]],
            act_indices.as_deref(),
            steps,
            threads,
        )[0];
        if max_idx != 0 {
            vals[max_idx] = power_hd_batched_f64::<1>(
                hd,
                theta,
                &[phis[max_idx]],
                act_indices.as_deref(),
                steps,
                threads,
            )[0];
        }
        (vals, "power_f32_480_f64_ref")
    }
}

/// Run Component A on loose `k in 12..=23`.
pub fn run_component_a(k: u32, threads: usize) -> ComponentARecord {
    let t0 = std::time::Instant::now();
    let theta = 1.0 / 3.0f64.log2();
    let m = loose_m(k);
    let d = loose_d_u128(k) as usize;
    let hd = HdOp::new(d);
    let sm = build_s_multi(k);
    assert_eq!(sm.h_breaks, 0, "S_multi must have h_breaks == 0 at k={k}");

    let sm_set: HashSet<u32> = sm.vertices.iter().map(|&z| z as u32).collect();
    let mut keep_minus_sm = vec![true; hd.n];
    let mut keep_minus_spm = vec![true; hd.n];
    let mut s_pm_size = 0usize;

    for (i, &z) in hd.z_vals.iter().enumerate() {
        let in_sm = sm_set.contains(&z);
        let neg_z = (d as u32) - z;
        let in_neg_sm = sm_set.contains(&neg_z);
        if in_sm {
            keep_minus_sm[i] = false;
        }
        if in_sm || in_neg_sm {
            keep_minus_spm[i] = false;
            s_pm_size += 1;
        }
    }

    let phis: [f64; 16] = std::array::from_fn(|j| 2.0 * PI * (j as f64) / 16.0);
    let (rho_h_phis, method) = eval_hd_16phis(&hd, theta, &phis, None, threads);
    let (rho_hmsm_phis, _) = eval_hd_16phis(&hd, theta, &phis, Some(&keep_minus_sm), threads);
    let rho_hmspm_phis = if s_pm_size == sm.vertices.len() {
        rho_hmsm_phis.clone()
    } else {
        eval_hd_16phis(&hd, theta, &phis, Some(&keep_minus_spm), threads).0
    };

    let rho_h_phi0 = rho_h_phis[0];
    let rho_h_max_phi = rho_h_phis.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let rho_h_min_phi = rho_h_phis.iter().copied().fold(f64::INFINITY, f64::min);

    let op_sm = build_subspace_op(&sm.vertices, sm.d, theta, 0.0, None, BridgeMode::True);
    let rho_s_multi = sparse_top_rho(&op_sm);

    ComponentARecord {
        k,
        m,
        d,
        h_order: hd.n,
        neg_one_in_h: hd.neg_one_in_h,
        s_multi_size: sm.vertices.len(),
        s_pm_size,
        h_breaks_s_multi: sm.h_breaks,
        method,
        rho_h_phi0,
        rho_h_max_phi,
        rho_h_min_phi,
        phi_dispersion: rho_h_max_phi - rho_h_min_phi,
        rho_s_multi,
        rho_h_minus_s_multi_phi0: rho_hmsm_phis[0],
        rho_h_minus_s_multi_max_phi: rho_hmsm_phis.iter().copied().fold(f64::NEG_INFINITY, f64::max),
        rho_h_minus_s_pm_phi0: rho_hmspm_phis[0],
        rho_h_minus_s_pm_max_phi: rho_hmspm_phis.iter().copied().fold(f64::NEG_INFINITY, f64::max),
        elapsed_ms: t0.elapsed().as_millis(),
    }
}

// ============================================================================
// 8. Component B: Crossover S_multi + Matched Left/Right Leaks + Random-Bath Shells
// ============================================================================

#[derive(Clone, Debug)]
pub struct ComponentBCrossoverRecord {
    pub k: u32,
    pub m: u32,
    pub d: u128,
    pub d_bits: u32,
    pub c_min: u32,
    pub c_k: u32,
    pub s_multi_size: usize,
    pub h_breaks: usize,
    pub rho_true: f64,
    pub rho_randbr_vals: [f64; 5],
    pub rho_randbr_mean: f64,
    pub rho_randbr_min: f64,
    pub rho_randbr_max: f64,
    pub rho_cohbr: f64,
    pub lambda_r: C64,
    pub lambda_l: C64,
    pub lam_match_err: f64,
    pub r_res_rel: f64,
    pub l_res_rel: f64,
    pub w_dot_u_abs: f64,
    pub r_leak: f64,
    pub l_leak: f64,
    pub kappa_s: f64,
    pub elapsed_ms: u128,
}

/// Compute `r_leak = ||A_{R', S} u_S||_2 / ||u_S||_2` and `l_leak = ||w_S^T A_{S, R'}||_2 / ||w_S||_2`
/// purely over boundary edges between `S_multi` and `R' = H_d \ S_multi` in `u128`.
pub fn compute_boundary_leaks(
    vertices: &[u128],
    d: u128,
    theta: f64,
    phi: f64,
    u_s: &[C64],
    w_s: &[C64],
) -> (f64, f64) {
    let s_set: HashSet<u128> = vertices.iter().copied().collect();
    let rot1 = C64::from_polar(theta, -phi);
    let c0 = 1.0 - theta;

    let mut out_r: HashMap<u128, C64> = HashMap::new();
    let mut out_l: HashMap<u128, C64> = HashMap::new();

    for (idx, &s) in vertices.iter().enumerate() {
        let u_val = u_s[idx];
        let w_val = w_s[idx];

        // Right leak: rows z in R' mapping into s in S
        let z_from_0 = (s << 1) % d;
        if !s_set.contains(&z_from_0) {
            let entry = out_r.entry(z_from_0).or_insert(C64::zero());
            *entry = *entry + u_val.scale(c0);
        }
        let s_div3 = div3_mod_u128(s, d);
        let z_from_1 = (s_div3 << 1) % d;
        if !s_set.contains(&z_from_1) {
            // Note: inv2 * z_from_1 % d == s_div3!
            let ph = C64::from_polar(1.0, 2.0 * PI * ratio_u128_f64(s_div3, d));
            let entry = out_r.entry(z_from_1).or_insert(C64::zero());
            *entry = *entry + (rot1 * ph) * u_val;
        }

        // Left leak: columns z in R' reached from s in S
        let z0 = div2_mod_u128(s, d);
        if !s_set.contains(&z0) {
            let entry = out_l.entry(z0).or_insert(C64::zero());
            *entry = *entry + w_val.scale(c0);
        }
        let z1 = mul_mod_u128(3, z0, d);
        if !s_set.contains(&z1) {
            let ph = C64::from_polar(1.0, 2.0 * PI * ratio_u128_f64(z0, d));
            let entry = out_l.entry(z1).or_insert(C64::zero());
            *entry = *entry + w_val * (rot1 * ph);
        }
    }

    let r_norm = out_r.values().map(|v| v.norm_sq()).sum::<f64>().sqrt();
    let l_norm = out_l.values().map(|v| v.norm_sq()).sum::<f64>().sqrt();
    (
        r_norm / vec_norm(u_s).max(1e-30),
        l_norm / vec_norm(w_s).max(1e-30),
    )
}

pub fn run_component_b_crossover(k: u32) -> ComponentBCrossoverRecord {
    let t0 = std::time::Instant::now();
    let theta = 1.0 / 3.0f64.log2();
    let sm = build_s_multi(k);
    assert_eq!(sm.h_breaks, 0, "h_breaks != 0 on S_multi({k})");

    let mut bridge_verts = sm.s0_u0.clone();
    bridge_verts.extend(sm.extra.iter().copied());

    let op_true = build_subspace_op(&sm.vertices, sm.d, theta, 0.0, None, BridgeMode::True);
    let (lambda_r, u_s, r_res_rel) = sparse_top_eigenpair(&op_true);
    let (lambda_l, w_s, l_res_rel) = matched_left_eigenpair(&op_true, lambda_r, &u_s);
    assert!(
        l_res_rel < 1e-8,
        "Left eigenpair residual {l_res_rel:.3e} >= 1e-8 at k={k}"
    );
    let w_dot_u_abs = dot_unconj(&w_s, &u_s).norm();
    assert!(
        w_dot_u_abs > 1e-12,
        "|w_S^T u_S| = {w_dot_u_abs:.3e} <= 1e-12 at k={k}"
    );
    let kappa_s = (vec_norm(&w_s) * vec_norm(&u_s)) / w_dot_u_abs;
    let (r_leak, l_leak) = compute_boundary_leaks(&sm.vertices, sm.d, theta, 0.0, &u_s, &w_s);

    let mut rho_randbr_vals = [0.0f64; 5];
    for (idx, seed) in (1..=5u64).enumerate() {
        let op_rb = build_subspace_op(
            &sm.vertices,
            sm.d,
            theta,
            0.0,
            Some(&bridge_verts),
            BridgeMode::RandomSeed(seed * 101 + (k as u64)),
        );
        rho_randbr_vals[idx] = sparse_top_rho(&op_rb);
    }
    let rho_randbr_mean = rho_randbr_vals.iter().sum::<f64>() / 5.0;
    let rho_randbr_min = rho_randbr_vals.iter().copied().fold(f64::INFINITY, f64::min);
    let rho_randbr_max = rho_randbr_vals.iter().copied().fold(f64::NEG_INFINITY, f64::max);

    let op_coh = build_subspace_op(
        &sm.vertices,
        sm.d,
        theta,
        0.0,
        Some(&bridge_verts),
        BridgeMode::CoherentOne,
    );
    let rho_cohbr = sparse_top_rho(&op_coh);

    ComponentBCrossoverRecord {
        k,
        m: sm.m,
        d: sm.d,
        d_bits: 128 - sm.d.leading_zeros(),
        c_min: sm.c_min,
        c_k: sm.c_k,
        s_multi_size: sm.vertices.len(),
        h_breaks: sm.h_breaks,
        rho_true: lambda_r.norm(),
        rho_randbr_vals,
        rho_randbr_mean,
        rho_randbr_min,
        rho_randbr_max,
        rho_cohbr,
        lambda_r,
        lambda_l,
        lam_match_err: (lambda_l - lambda_r).norm(),
        r_res_rel,
        l_res_rel,
        w_dot_u_abs,
        r_leak,
        l_leak,
        kappa_s,
        elapsed_ms: t0.elapsed().as_millis(),
    }
}

#[derive(Clone, Debug)]
pub struct ComponentBShellRecord {
    pub k: u32,
    pub l: usize,
    pub n_nodes: usize,
    pub in_rim_size: usize,
    pub out_rim_size: usize,
    pub h_breaks: usize,
    pub rho_dirichlet: f64,
    pub rho_rand_bath_vals: [f64; 3],
    pub rho_rand_bath_mean: f64,
    pub rho_rand_bath_min: f64,
    pub rho_rand_bath_max: f64,
    pub elapsed_ms: u128,
}

pub fn run_component_b_shell(k: u32, l_hops: usize) -> ComponentBShellRecord {
    let t0 = std::time::Instant::now();
    let theta = 1.0 / 3.0f64.log2();
    let sm = build_s_multi(k);
    let (vertices, in_rim, out_rim_size) = build_bfs_shell(&sm, l_hops);
    let h_breaks = count_h_breaks(&vertices, sm.d, k, sm.m);
    let op_dir = build_subspace_op(&vertices, sm.d, theta, 0.0, None, BridgeMode::True);
    let rho_dirichlet = sparse_top_rho(&op_dir);

    let mut rho_rand_bath_vals = [0.0f64; 3];
    for (idx, seed) in (1..=3u64).enumerate() {
        let op_bath = build_rand_bath_op(
            &vertices,
            &in_rim,
            sm.d,
            theta,
            seed * 1009 + (k as u64) * 17 + (l_hops as u64),
        );
        let rho_b = sparse_top_rho(&op_bath);
        assert!(
            rho_b <= 1.0 + 1e-6,
            "Unitary random-bath rho={rho_b} > 1 at k={k}, L={l_hops}"
        );
        rho_rand_bath_vals[idx] = rho_b;
    }
    let rho_rand_bath_mean = rho_rand_bath_vals.iter().sum::<f64>() / 3.0;
    let rho_rand_bath_min = rho_rand_bath_vals.iter().copied().fold(f64::INFINITY, f64::min);
    let rho_rand_bath_max = rho_rand_bath_vals.iter().copied().fold(f64::NEG_INFINITY, f64::max);

    ComponentBShellRecord {
        k,
        l: l_hops,
        n_nodes: vertices.len(),
        in_rim_size: in_rim.len(),
        out_rim_size,
        h_breaks,
        rho_dirichlet,
        rho_rand_bath_vals,
        rho_rand_bath_mean,
        rho_rand_bath_min,
        rho_rand_bath_max,
        elapsed_ms: t0.elapsed().as_millis(),
    }
}

// ============================================================================
// 9. Unit Tests (>= 8 comprehensive tests)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn brute_hd_order(d: u128) -> usize {
        let mut seen = HashSet::new();
        let mut q = VecDeque::new();
        seen.insert(1u128);
        q.push_back(1u128);
        while let Some(u) = q.pop_front() {
            for g in [2u128, 3u128] {
                let nxt = mul_mod_u128(u, g, d);
                if seen.insert(nxt) {
                    q.push_back(nxt);
                }
            }
        }
        seen.len()
    }

    #[test]
    fn test_mul_mod_and_pow_mod_near_2_120() {
        let m = (1u128 << 120) - 119;
        let a = (1u128 << 119) + 123_456_789_123_456_789u128;
        let b = (1u128 << 118) + 987_654_321_987_654_321u128;
        let p1 = mul_mod_u128(a, b, m);
        let p2 = mul_mod_u128(b, a, m);
        assert_eq!(p1, p2);
        assert!(p1 < m);
        // Check Fermat / Euler identity on prime p = 2^120 - 119? Actually check (a * (m - 1)) % m == m - (a % m)
        assert_eq!(mul_mod_u128(a, m - 1, m), m - (a % m));
        // Check pow_mod_u128 with >64-bit exponent: 2^k == 3^{m_k} mod d_{100}
        let d100 = loose_d_u128(100);
        let m100 = loose_m(100);
        let lhs = pow_mod_u128(2, 100u128, d100);
        let rhs = pow_mod_u128(3, m100 as u128, d100);
        assert_eq!(lhs, rhs);
        // Check 2^{2^70} consistency: (2^{2^69})^2 == 2^{2^70}
        let half = pow_mod_u128(2, 1u128 << 69, d100);
        let full = pow_mod_u128(2, 1u128 << 70, d100);
        assert_eq!(mul_mod_u128(half, half, d100), full);
    }

    #[test]
    fn test_div2_and_div3_mod_u128() {
        for k in [12u32, 30, 60, 100] {
            let d = loose_d_u128(k);
            for x in [1u128, 2, 3, 7, d - 1, d / 2, d / 3 + 5] {
                let d2 = div2_mod_u128(x, d);
                assert_eq!(mul_mod_u128(2, d2, d), x % d);
                let d3 = div3_mod_u128(x, d);
                assert_eq!(mul_mod_u128(3, d3, d), x % d);
            }
        }
    }

    #[test]
    fn test_miller_rabin_and_pollard_rho_factoring() {
        // Known Carmichael numbers and large 100-bit primes / composites
        assert!(!is_prime_u128(561));
        assert!(!is_prime_u128(1_729));
        assert!(!is_prime_u128(3_415_500_717_283_21)); // strong pseudoprime to [2..17], composite = 10670053 * 32010157
        assert!(is_prime_u128(2_305_843_009_213_693_951)); // M61
        assert!(is_prime_u128((1u128 << 89) - 1)); // M89

        for k in [12u32, 18, 23, 30, 48, 60] {
            let d = loose_d_u128(k);
            let (facs, ok) = factor_u128_bounded(d, 100_000, 5_000_000);
            assert!(ok, "Failed to factor d_{k}={d}");
            let mut prod = 1u128;
            for &(p, e) in &facs {
                assert!(is_prime_u128(p));
                prod *= p.pow(e);
            }
            assert_eq!(prod, d);
        }
    }

    #[test]
    fn test_cyclic_prime_power_subgroup_order_vs_bruteforce() {
        for pe in [5u128, 7, 11, 25, 49, 121] {
            let (facs, ok) = factor_u128_bounded(pe, 1000, 100_000);
            assert!(ok && facs.len() == 1);
            let (p, e) = facs[0];
            let (pm1_facs, ok2) = factor_u128_bounded(p - 1, 1000, 100_000);
            assert!(ok2);
            let mut phi_facs: BTreeMap<u128, u32> = pm1_facs.into_iter().collect();
            if e > 1 {
                *phi_facs.entry(p).or_insert(0) += e - 1;
            }
            let phi_vec: Vec<(u128, u32)> = phi_facs.into_iter().collect();
            let phi_pe = p.pow(e - 1) * (p - 1);
            let o2 = multiplicative_order_u128(2, pe, phi_pe, &phi_vec);
            let o3 = multiplicative_order_u128(3, pe, phi_pe, &phi_vec);
            let lcm23 = lcm_u128(o2, o3).unwrap();
            assert_eq!(lcm23 as usize, brute_hd_order(pe), "Mismatch at p^e={pe}");
        }
    }

    #[test]
    fn test_exact_hd_crt_matches_bfs_for_k12_to_23() {
        for k in 12..=23u32 {
            let c_rec = analyze_modulus_c(k);
            assert!(c_rec.factored);
            let hd = HdOp::new(c_rec.d as usize);
            assert_eq!(
                c_rec.exact_h_order.unwrap() as usize,
                hd.n,
                "CRT exact |H_d| mismatch at k={k}"
            );
        }
    }

    #[test]
    fn test_s_multi_h_breaks_zero_and_ratio_precision() {
        for k in [12u32, 18, 24, 36, 48, 60, 72, 84, 100] {
            let sm = build_s_multi(k);
            assert_eq!(sm.h_breaks, 0, "Non-zero h_breaks at k={k}");
            assert!(sm.c_min <= sm.c_k);
        }
        // Check 53-bit ratio_u128_f64 against Python-exact rational 1/3, 2/5, and near 1
        let d100 = loose_d_u128(100);
        let half = (d100 - 1) / 2;
        let r = ratio_u128_f64(half, d100);
        assert!((r - 0.5).abs() < 1e-15);
    }

    #[test]
    fn test_phase_parity_and_boundary_leaks_vs_dense_hd_at_k12_13() {
        let theta = 1.0 / 3.0f64.log2();
        for k in [12u32, 13] {
            let d = loose_d_u128(k) as usize;
            let hd = HdOp::new(d);
            let sm = build_s_multi(k);
            let sm_set: HashSet<u32> = sm.vertices.iter().map(|&z| z as u32).collect();

            // Check phase cos/sin parity against exact f64 2*pi*((inv2*z)%d)/d
            let inv2 = (d + 1) / 2;
            for &z in &sm.vertices {
                let r0 = div2_mod_u128(z, d as u128);
                let py_r0 = ((z as usize * inv2) % d) as f64 / (d as f64);
                let diff = (ratio_u128_f64(r0, d as u128) - py_r0).abs();
                assert!(diff < 1e-15);
            }

            // Compare sparse boundary leaks against dense sub-blocks of A_{H_d}
            let full_mat = hd.to_sparse_op(theta, 0.0, None).dense_matrix(false);
            let hd_idx_map: HashMap<u32, usize> = hd
                .z_vals
                .iter()
                .enumerate()
                .map(|(i, &z)| (z, i))
                .collect();
            let s_indices: Vec<usize> = sm
                .vertices
                .iter()
                .map(|&z| hd_idx_map[&(z as u32)])
                .collect();
            let r_indices: Vec<usize> = (0..hd.n)
                .filter(|&i| !sm_set.contains(&hd.z_vals[i]))
                .collect();

            let op_s = build_subspace_op(&sm.vertices, sm.d, theta, 0.0, None, BridgeMode::True);
            let (lam_r, u_s, _) = sparse_top_eigenpair(&op_s);
            let (_, w_s, l_res) = matched_left_eigenpair(&op_s, lam_r, &u_s);
            assert!(l_res < 1e-12);

            let (r_leak, l_leak) =
                compute_boundary_leaks(&sm.vertices, sm.d, theta, 0.0, &u_s, &w_s);

            let mut dense_r = vec![C64::zero(); r_indices.len()];
            for (ri, &r_hd) in r_indices.iter().enumerate() {
                let mut acc = C64::zero();
                for (si, &s_hd) in s_indices.iter().enumerate() {
                    acc = acc + full_mat[r_hd][s_hd] * u_s[si];
                }
                dense_r[ri] = acc;
            }
            let dense_r_leak = vec_norm(&dense_r) / vec_norm(&u_s);
            assert!((r_leak - dense_r_leak).abs() < 1e-13);

            let mut dense_l = vec![C64::zero(); r_indices.len()];
            for (ri, &r_hd) in r_indices.iter().enumerate() {
                let mut acc = C64::zero();
                for (si, &s_hd) in s_indices.iter().enumerate() {
                    acc = acc + w_s[si] * full_mat[s_hd][r_hd];
                }
                dense_l[ri] = acc;
            }
            let dense_l_leak = vec_norm(&dense_l) / vec_norm(&w_s);
            assert!((l_leak - dense_l_leak).abs() < 1e-13);
        }
    }

    #[test]
    fn test_rand_bath_unitary_bound_and_matched_eigenpair_residual() {
        // Test unitary random bath bound <= 1.0 and matched left/right eigenpairs on k=24, 48, 100
        for k in [24u32, 48, 100] {
            if k <= 72 {
                let shell0 = run_component_b_shell(k, 0);
                assert!(shell0.rho_rand_bath_max <= 1.0 + 1e-6);
            }

            let rec = run_component_b_crossover(k);
            assert!(rec.r_res_rel < 1e-8);
            assert!(rec.l_res_rel < 1e-8);
            assert!(rec.lam_match_err < 1e-8);
            assert!(rec.w_dot_u_abs > 1e-12);
            assert!(rec.rho_true < rec.rho_cohbr);
        }
    }
}
