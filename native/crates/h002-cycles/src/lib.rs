//! Scaled exact algorithms for H002: circular bitset-rotation DP (`N_0 = 0` to d <= 1,000,000),
//! exact `u128` DP counting (`d <= 50,000`), exact `log2(3)` CF catalog, and 64-bit deterministic Miller-Rabin.

use std::collections::BTreeSet;
use std::time::Instant;

use collatz_core::{mul_mod_u128, or_rotate_add_mod, pow3_u128, pow_mod_u128, BitSet};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct CatalogPair {
    pub k: u32,
    pub m: u32,
    pub pair_kind: String, // "convergent" | "semiconvergent" | "minimal_upper"
    pub denominator: u128,
}

#[derive(Clone, Debug)]
pub struct FactoredDenominator {
    pub k: u32,
    pub m: u32,
    pub pair_kind: String,
    pub denominator: u128,
    pub small_prime_factors: Vec<(u64, u32)>,
    pub cofactor: u128,
    pub cofactor_status: String, // "unit" | "certified_prime_64bit" | "unfactored_composite_64bit" | "unfactored_cofactor_gt_64bit"
}

#[derive(Clone, Debug)]
pub struct SinglePrimeRecord {
    pub k: u32,
    pub m: u32,
    pub pair_kind: String,
    pub p: u64,
    pub full_d: bool,
    pub obstructed: bool,
    pub density: f64,
    pub exact_n0: Option<u128>,
}

#[derive(Clone, Debug)]
pub struct CompositeCrtRecord {
    pub k: u32,
    pub m: u32,
    pub pair_kind: String,
    pub d: u64,
    pub factors: Vec<u64>,
    pub full_d: bool,
    pub obstructed: bool,
    pub density: f64,
    pub exact_n0_d: Option<u128>,
    pub factor_n0s: Option<Vec<u128>>,
    pub abs_r_minus_1: Option<f64>,
}

/// Exact integer binomial coefficient C(k, m) with step-wise gcd reduction and overflow guard.
pub fn binomial_u128(k: u32, m: u32) -> Option<u128> {
    if m > k {
        return Some(0);
    }
    let m = m.min(k - m);
    let mut num = 1u128;
    for i in 1..=m {
        let mut factor = (k - m + i) as u128;
        let mut div = i as u128;
        let g1 = collatz_core::gcd_u128(factor, div);
        factor /= g1;
        div /= g1;
        if div > 1 {
            num /= div;
        }
        num = num.checked_mul(factor)?;
    }
    Some(num)
}

/// Estimate `binom(k, m) / (k * d)` cleanly in `f64` without overflow.
pub fn density_estimate(k: u32, m: u32, d: u64) -> f64 {
    if let Some(total) = binomial_u128(k, m) {
        return (total as f64) / ((k as f64) * (d as f64));
    }
    let mut log_b = 0.0f64;
    let m_eff = m.min(k - m);
    for i in 1..=m_eff {
        log_b += (((k - m_eff + i) as f64) / (i as f64)).ln();
    }
    (log_b - ((k as f64) * (d as f64)).ln()).exp()
}

/// Deterministic 64-bit Miller-Rabin primality test (Sorenson & Webster 2015 base set <= 2^64).
pub fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    const SMALL_PRIMES: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for &p in &SMALL_PRIMES {
        if n == p {
            return true;
        }
        if n % p == 0 {
            return false;
        }
    }
    let d = n - 1;
    let s = d.trailing_zeros();
    let d_odd = d >> s;
    let n128 = n as u128;

    'witness: for &a in &SMALL_PRIMES {
        if a >= n {
            continue;
        }
        let mut x = pow_mod_u128(a as u128, d_odd, n128);
        if x == 1 || x == n128 - 1 {
            continue 'witness;
        }
        for _ in 1..s {
            x = mul_mod_u128(x, x, n128);
            if x == n128 - 1 {
                continue 'witness;
            }
        }
        return false;
    }
    true
}

/// Sieve of Eratosthenes returning all primes `<= limit`.
pub fn primes_up_to(limit: u64) -> Vec<u64> {
    if limit < 2 {
        return Vec::new();
    }
    let n = limit as usize;
    let mut is_comp = vec![false; n + 1];
    is_comp[0] = true;
    is_comp[1] = true;
    let mut p = 2usize;
    while p * p <= n {
        if !is_comp[p] {
            let mut mult = p * p;
            while mult <= n {
                is_comp[mult] = true;
                mult += p;
            }
        }
        p += 1;
    }
    (2..=n).filter(|&i| !is_comp[i]).map(|i| i as u64).collect()
}

/// Smallest `k` such that `2^k > 3^m` using exact `u128` bit width.
pub fn minimal_upper_k(m: u32) -> u32 {
    let p3 = pow3_u128(m);
    128 - p3.leading_zeros()
}

/// Generate exact upper convergents and semiconvergents of `log2(3)` with `k <= max_k` (`max_k <= 126`).
pub fn upper_cf_pairs(max_k: u32) -> Vec<(u32, u32, &'static str)> {
    assert!(max_k <= 126, "max_k > 126 risks u128 shift overflow for 2^k");
    let mut p_prev2: u128 = 0;
    let mut p_prev1: u128 = 1;
    let mut q_prev2: u128 = 1;
    let mut q_prev1: u128 = 0;
    let mut out: Vec<(u32, u32, &'static str)> = Vec::new();

    for idx in 0..40u32 {
        // Compute exact partial quotient `a` by binary inequality 2^k vs 3^m:
        // even idx -> 2^k < 3^m (lower convergent), odd idx -> 2^k > 3^m (upper convergent).
        let is_upper = (idx & 1) == 1;
        let mut a = 0u128;
        loop {
            let next_a = a + 1;
            let k_cand = next_a * p_prev1 + p_prev2;
            let m_cand = next_a * q_prev1 + q_prev2;
            if k_cand > 126 || m_cand > 80 {
                break;
            }
            let pow2 = 1u128 << k_cand;
            let pow3 = pow3_u128(m_cand as u32);
            let holds = if is_upper { pow2 > pow3 } else { pow2 < pow3 };
            if holds {
                a = next_a;
            } else {
                break;
            }
        }
        if a == 0 {
            break;
        }
        if is_upper {
            for t in 1..=a {
                let k_semi = (t * p_prev1 + p_prev2) as u32;
                let m_semi = (t * q_prev1 + q_prev2) as u32;
                if k_semi > max_k {
                    break;
                }
                let kind = if t == a { "convergent" } else { "semiconvergent" };
                out.push((k_semi, m_semi, kind));
            }
        }
        let k_conv = a * p_prev1 + p_prev2;
        let m_conv = a * q_prev1 + q_prev2;
        if k_conv > (max_k as u128) {
            break;
        }
        p_prev2 = p_prev1;
        p_prev1 = k_conv;
        q_prev2 = q_prev1;
        q_prev1 = m_conv;
    }
    out
}

/// Build deduplicated exact catalog covering minimal upper pairs (`2 <= m <= max_m`)
/// and upper CF convergents / semiconvergents (`k <= max_cf_k`, `m >= 2`).
pub fn build_catalog(max_m: u32, max_cf_k: u32) -> Vec<CatalogPair> {
    assert!(max_cf_k <= 126, "max_cf_k > 126 overflows 2^k in u128");
    let mut map: std::collections::BTreeMap<(u32, u32), &'static str> =
        std::collections::BTreeMap::new();

    for (k, m, kind) in upper_cf_pairs(max_cf_k) {
        if m >= 2 {
            map.insert((k, m), kind);
        }
    }
    for m in 2..=max_m {
        let k = minimal_upper_k(m);
        map.entry((k, m)).or_insert("minimal_upper");
    }

    map.into_iter()
        .map(|((k, m), kind)| {
            let p2 = 1u128 << k;
            let p3 = pow3_u128(m);
            assert!(p2 > p3, "Pair ({k}, {m}) is not upper");
            CatalogPair {
                k,
                m,
                pair_kind: kind.to_string(),
                denominator: p2 - p3,
            }
        })
        .collect()
}

pub fn factor_denominator(pair: &CatalogPair, small_primes: &[u64]) -> FactoredDenominator {
    let mut rem = pair.denominator;
    let mut factors = Vec::new();

    for &p in small_primes {
        let p128 = p as u128;
        if p128 * p128 > rem {
            if rem > 1 && rem <= (u64::MAX as u128) && (rem as u64) <= *small_primes.last().unwrap_or(&0) {
                factors.push((rem as u64, 1));
                rem = 1;
            }
            break;
        }
        if rem % p128 == 0 {
            let mut exp = 0u32;
            while rem % p128 == 0 {
                rem /= p128;
                exp += 1;
            }
            factors.push((p, exp));
        }
    }

    let status = if rem == 1 {
        "unit"
    } else if rem <= (u64::MAX as u128) {
        if is_prime_u64(rem as u64) {
            // Note: small_primes exhausted all primes <= max(small_primes), so rem is strictly > max_prime here.
            "certified_prime_64bit"
        } else {
            "unfactored_composite_64bit"
        }
    } else {
        "unfactored_cofactor_gt_64bit"
    };

    FactoredDenominator {
        k: pair.k,
        m: pair.m,
        pair_kind: pair.pair_kind.clone(),
        denominator: pair.denominator,
        small_prime_factors: factors,
        cofactor: rem,
        cofactor_status: status.to_string(),
    }
}

/// Right-to-left circular bitset-rotation DP checking whether `N_0(k, m; d) > 0`.
/// Recurrence: `C(v) = sum_{t=0}^{m-1} 3^t * 2^{i_t}`, iterating `i = k-1 .. 0`,
/// shifting `dp[s - 1]` by `(3^(s-1) * 2^i) % d` into `dp[s]`.
pub fn has_zero_residue_mod_d(k: u32, m: u32, d: usize) -> bool {
    assert!(d >= 1, "Modulus d must be positive");
    if d == 1 {
        return true;
    }
    assert!(d % 2 != 0 && d % 3 != 0, "Modulus d={d} must satisfy gcd(d, 6) == 1");
    if m == 0 || m > k {
        return m == 0;
    }

    let mut dp: Vec<BitSet> = (0..=(m as usize))
        .map(|_| BitSet::new_zeros(d))
        .collect();
    dp[0].set(0);

    let d128 = d as u128;
    let mut pow3_mod = vec![1usize; m as usize];
    for s in 1..(m as usize) {
        pow3_mod[s] = ((pow3_mod[s - 1] as u128 * 3) % d128) as usize;
    }
    let mut pow2_mod = vec![1usize; k as usize];
    for i in 1..(k as usize) {
        pow2_mod[i] = ((pow2_mod[i - 1] as u128 * 2) % d128) as usize;
    }

    for i in (0..k).rev() {
        let hi = m.min(k - i) as usize;
        let lo = m.saturating_sub(i).max(1) as usize;
        let p2 = pow2_mod[i as usize] as u128;

        for s in (lo..=hi).rev() {
            let shift = ((pow3_mod[s - 1] as u128 * p2) % d128) as usize;
            let (left, right) = dp.split_at_mut(s);
            or_rotate_add_mod(&left[s - 1], &mut right[0], shift, d);
        }
        // Any residue hitting 0 in dp[m] already corresponds to a valid weight-m word
        // padded with trailing zeros on positions < i, so N_0(k, m; d) > 0 is guaranteed.
        if dp[m as usize].get(0) {
            return true;
        }
    }

    dp[m as usize].get(0)
}

/// Exact right-to-left DP count `N_0(k, m; d)` in `u128` (returns `None` on `u128` overflow).
pub fn count_zero_mod_d_u128(k: u32, m: u32, d: usize) -> Option<u128> {
    assert!(d >= 1, "Modulus d must be positive");
    let _total = binomial_u128(k, m)?;
    if d == 1 {
        return Some(_total);
    }
    assert!(d % 2 != 0 && d % 3 != 0, "Modulus d={d} must satisfy gcd(d, 6) == 1");
    if m == 0 || m > k {
        return Some(if m == 0 { 1 } else { 0 });
    }

    let m_us = m as usize;
    let mut dp = vec![0u128; (m_us + 1) * d];
    dp[0] = 1;

    let d128 = d as u128;
    let mut pow3_mod = vec![1usize; m_us];
    for s in 1..m_us {
        pow3_mod[s] = ((pow3_mod[s - 1] as u128 * 3) % d128) as usize;
    }
    let mut pow2_mod = vec![1usize; k as usize];
    for i in 1..(k as usize) {
        pow2_mod[i] = ((pow2_mod[i - 1] as u128 * 2) % d128) as usize;
    }

    for i in (0..k).rev() {
        let hi = m.min(k - i) as usize;
        let lo = m.saturating_sub(i).max(1) as usize;
        let p2 = pow2_mod[i as usize] as u128;

        for s in (lo..=hi).rev() {
            let shift = ((pow3_mod[s - 1] as u128 * p2) % d128) as usize;
            let src_off = (s - 1) * d;
            let dst_off = s * d;
            if shift == 0 {
                for r in 0..d {
                    let add = dp[src_off + r];
                    if add != 0 {
                        dp[dst_off + r] = dp[dst_off + r].checked_add(add)?;
                    }
                }
            } else {
                let split = d - shift;
                for r in 0..split {
                    let add = dp[src_off + r];
                    if add != 0 {
                        dp[dst_off + r + shift] = dp[dst_off + r + shift].checked_add(add)?;
                    }
                }
                for r in split..d {
                    let add = dp[src_off + r];
                    if add != 0 {
                        dp[dst_off + (r - split)] = dp[dst_off + (r - split)].checked_add(add)?;
                    }
                }
            }
        }
    }

    Some(dp[m_us * d])
}

fn u128_mul_to_u256(a: u128, b: u128) -> [u64; 4] {
    let a0 = (a as u64) as u128;
    let a1 = a >> 64;
    let b0 = (b as u64) as u128;
    let b1 = b >> 64;

    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;

    let mut out = [0u64; 4];
    out[0] = p00 as u64;

    let mid = (p00 >> 64) + ((p01 as u64) as u128) + ((p10 as u64) as u128);
    out[1] = mid as u64;

    let hi = (mid >> 64) + (p01 >> 64) + (p10 >> 64) + ((p11 as u64) as u128);
    out[2] = hi as u64;

    let top = (hi >> 64) + (p11 >> 64);
    out[3] = top as u64;
    out
}

fn u256_abs_diff(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let ge = (0..4)
        .rev()
        .find_map(|i| match a[i].cmp(&b[i]) {
            std::cmp::Ordering::Greater => Some(true),
            std::cmp::Ordering::Less => Some(false),
            std::cmp::Ordering::Equal => None,
        })
        .unwrap_or(true);
    let (hi, lo) = if ge { (a, b) } else { (b, a) };
    let mut out = [0u64; 4];
    let mut borrow = 0u128;
    for i in 0..4 {
        let lhs = hi[i] as u128;
        let rhs = (lo[i] as u128) + borrow;
        if lhs >= rhs {
            out[i] = (lhs - rhs) as u64;
            borrow = 0;
        } else {
            out[i] = ((1u128 << 64) + lhs - rhs) as u64;
            borrow = 1;
        }
    }
    out
}

fn u256_top64_and_shift(w: [u64; 4]) -> (u64, i32) {
    let Some(idx) = (0..4).rev().find(|&i| w[i] != 0) else {
        return (0, 0);
    };
    let bit_len = idx * 64 + (64 - w[idx].leading_zeros() as usize);
    let shift = bit_len.saturating_sub(64);
    let q = shift / 64;
    let r = shift % 64;
    let lo = w[q];
    let top = if r == 0 {
        lo
    } else {
        let hi = w.get(q + 1).copied().unwrap_or(0);
        (lo >> r) | (hi << (64 - r))
    };
    (top, shift as i32)
}

/// Exact 256-bit unsigned integer difference `|N_comp * total - N_1 * N_2| / (N_1 * N_2)`
/// avoiding IEEE-754 catastrophic cancellation near `R = 1`.
pub fn exact_abs_r_minus_1(n_comp: u128, total: u128, n1: u128, n2: u128) -> Option<f64> {
    if n1 == 0 || n2 == 0 {
        return None;
    }
    if n_comp == 0 {
        return Some(1.0);
    }
    let lhs = u128_mul_to_u256(n_comp, total);
    let rhs = u128_mul_to_u256(n1, n2);
    let diff = u256_abs_diff(lhs, rhs);
    let (num_top, num_shift) = u256_top64_and_shift(diff);
    if num_top == 0 {
        return Some(0.0);
    }
    let (den_top, den_shift) = u256_top64_and_shift(rhs);
    Some(((num_top as f64) / (den_top as f64)) * (2.0f64).powi(num_shift - den_shift))
}

pub struct H002ScalingReport {
    pub catalog_count: usize,
    pub factored: Vec<FactoredDenominator>,
    pub single_primes: Vec<SinglePrimeRecord>,
    pub composites: Vec<CompositeCrtRecord>,
    pub elapsed_sec: f64,
}

pub fn run_h002_scaling(
    max_m: u32,
    max_cf_k: u32,
    max_d: u64,
    max_exact_d: u64,
    threads: usize,
) -> H002ScalingReport {
    let t0 = Instant::now();
    let threads = threads.clamp(1, 8);
    let catalog = build_catalog(max_m, max_cf_k);
    let primes = primes_up_to(max_d);

    let factored: Vec<FactoredDenominator> = catalog
        .iter()
        .map(|p| factor_denominator(p, &primes))
        .collect();

    // Scan 1: Single-prime factors <= max_d
    #[derive(Clone)]
    struct PrimeTask {
        k: u32,
        m: u32,
        pair_kind: String,
        p: u64,
        full_d: bool,
    }
    let mut prime_tasks: Vec<PrimeTask> = Vec::new();
    for f in &factored {
        for &(p, exp) in &f.small_prime_factors {
            if p <= max_d {
                let full_d =
                    f.cofactor == 1 && f.small_prime_factors.len() == 1 && exp == 1 && f.denominator == (p as u128);
                prime_tasks.push(PrimeTask {
                    k: f.k,
                    m: f.m,
                    pair_kind: f.pair_kind.clone(),
                    p,
                    full_d,
                });
            }
        }
    }

    let chunk1 = prime_tasks.len().div_ceil(threads).max(1);
    let single_primes: Vec<SinglePrimeRecord> = std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in prime_tasks.chunks(chunk1) {
            handles.push(scope.spawn(move || {
                chunk
                    .iter()
                    .map(|t| {
                        let has_z = has_zero_residue_mod_d(t.k, t.m, t.p as usize);
                        let exact_n0 = if !has_z {
                            Some(0)
                        } else if t.p <= max_exact_d {
                            count_zero_mod_d_u128(t.k, t.m, t.p as usize)
                        } else {
                            None
                        };
                        SinglePrimeRecord {
                            k: t.k,
                            m: t.m,
                            pair_kind: t.pair_kind.clone(),
                            p: t.p,
                            full_d: t.full_d,
                            obstructed: !has_z,
                            density: density_estimate(t.k, t.m, t.p),
                            exact_n0,
                        }
                    })
                    .collect::<Vec<_>>()
            }));
        }
        handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });

    // Map surviving primes per (k, m)
    let mut surviving_primes_by_pair: std::collections::BTreeMap<(u32, u32), Vec<u64>> =
        std::collections::BTreeMap::new();
    let mut prime_n0_cache: std::collections::BTreeMap<(u32, u32, u64), u128> =
        std::collections::BTreeMap::new();
    for rec in &single_primes {
        if !rec.obstructed {
            surviving_primes_by_pair
                .entry((rec.k, rec.m))
                .or_default()
                .push(rec.p);
            if let Some(n0) = rec.exact_n0 {
                prime_n0_cache.insert((rec.k, rec.m, rec.p), n0);
            }
        }
    }

    // Scan 2 + Scan 3: Square-free composite divisors <= max_d built strictly from surviving primes
    #[derive(Clone)]
    struct CompTask {
        k: u32,
        m: u32,
        pair_kind: String,
        d: u64,
        factors: Vec<u64>,
        full_d: bool,
    }
    let mut comp_tasks: Vec<CompTask> = Vec::new();
    for f in &factored {
        let Some(ps) = surviving_primes_by_pair.get(&(f.k, f.m)) else {
            continue;
        };
        let mut seen_d: BTreeSet<u64> = BTreeSet::new();
        let n_p = ps.len();
        // 2-prime combinations
        for i in 0..n_p {
            for j in (i + 1)..n_p {
                if let Some(d2) = ps[i].checked_mul(ps[j]) {
                    if d2 <= max_d && seen_d.insert(d2) {
                        comp_tasks.push(CompTask {
                            k: f.k,
                            m: f.m,
                            pair_kind: f.pair_kind.clone(),
                            d: d2,
                            factors: vec![ps[i], ps[j]],
                            full_d: (d2 as u128) == f.denominator,
                        });
                    }
                }
            }
        }
        // 3-prime combinations <= max_d
        for i in 0..n_p {
            for j in (i + 1)..n_p {
                let Some(d2) = ps[i].checked_mul(ps[j]) else { continue };
                if d2 > max_d {
                    continue;
                }
                for l in (j + 1)..n_p {
                    if let Some(d3) = d2.checked_mul(ps[l]) {
                        if d3 <= max_d && seen_d.insert(d3) {
                            comp_tasks.push(CompTask {
                                k: f.k,
                                m: f.m,
                                pair_kind: f.pair_kind.clone(),
                                d: d3,
                                factors: vec![ps[i], ps[j], ps[l]],
                                full_d: (d3 as u128) == f.denominator,
                            });
                        }
                    }
                }
            }
        }
        // Full square-free D <= max_d (if > 3 prime factors)
        if f.cofactor == 1
            && f.denominator <= (max_d as u128)
            && f.small_prime_factors.iter().all(|&(p, e)| e == 1 && ps.contains(&p))
            && ps.len() > 3
        {
            let d_all = f.denominator as u64;
            if seen_d.insert(d_all) {
                comp_tasks.push(CompTask {
                    k: f.k,
                    m: f.m,
                    pair_kind: f.pair_kind.clone(),
                    d: d_all,
                    factors: ps.clone(),
                    full_d: true,
                });
            }
        }
    }

    let chunk2 = comp_tasks.len().div_ceil(threads).max(1);
    let mut composites: Vec<CompositeCrtRecord> = std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in comp_tasks.chunks(chunk2) {
            handles.push(scope.spawn(move || {
                chunk
                    .iter()
                    .map(|t| {
                        let has_z = has_zero_residue_mod_d(t.k, t.m, t.d as usize);
                        let exact_n0_d = if !has_z {
                            Some(0)
                        } else if t.d <= max_exact_d {
                            count_zero_mod_d_u128(t.k, t.m, t.d as usize)
                        } else {
                            None
                        };
                        CompositeCrtRecord {
                            k: t.k,
                            m: t.m,
                            pair_kind: t.pair_kind.clone(),
                            d: t.d,
                            factors: t.factors.clone(),
                            full_d: t.full_d,
                            obstructed: !has_z,
                            density: density_estimate(t.k, t.m, t.d),
                            exact_n0_d,
                            factor_n0s: None,
                            abs_r_minus_1: None,
                        }
                    })
                    .collect::<Vec<_>>()
            }));
        }
        handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });

    // Attach exact factor N_0 and |R - 1| for composites with exact counts or obstructions.
    for rec in &mut composites {
        if rec.factors.len() == 2 {
            if let Some(n_comp) = rec.exact_n0_d {
                let p1 = rec.factors[0];
                let p2 = rec.factors[1];
                if !rec.obstructed || (p1 <= max_exact_d && p2 <= max_exact_d) {
                    let n1 = *prime_n0_cache
                        .entry((rec.k, rec.m, p1))
                        .or_insert_with(|| count_zero_mod_d_u128(rec.k, rec.m, p1 as usize).unwrap_or(0));
                    let n2 = *prime_n0_cache
                        .entry((rec.k, rec.m, p2))
                        .or_insert_with(|| count_zero_mod_d_u128(rec.k, rec.m, p2 as usize).unwrap_or(0));
                    rec.factor_n0s = Some(vec![n1, n2]);
                    if let Some(total) = binomial_u128(rec.k, rec.m) {
                        rec.abs_r_minus_1 = exact_abs_r_minus_1(n_comp, total, n1, n2);
                    }
                } else {
                    rec.abs_r_minus_1 = Some(1.0);
                }
            }
        } else if rec.obstructed {
            let mut f_counts = Vec::with_capacity(rec.factors.len());
            let mut all_cached = true;
            for &pf in &rec.factors {
                if pf <= max_exact_d {
                    let nf = *prime_n0_cache
                        .entry((rec.k, rec.m, pf))
                        .or_insert_with(|| count_zero_mod_d_u128(rec.k, rec.m, pf as usize).unwrap_or(0));
                    f_counts.push(nf);
                } else {
                    all_cached = false;
                    break;
                }
            }
            if all_cached {
                rec.factor_n0s = Some(f_counts);
            }
            rec.abs_r_minus_1 = Some(1.0);
        }
    }

    H002ScalingReport {
        catalog_count: catalog.len(),
        factored,
        single_primes,
        composites,
        elapsed_sec: t0.elapsed().as_secs_f64(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_miller_rabin_known_and_carmichael() {
        assert!(!is_prime_u64(0));
        assert!(!is_prime_u64(1));
        assert!(is_prime_u64(2));
        assert!(is_prime_u64(139));
        assert!(is_prime_u64(233));
        assert!(is_prime_u64(999_983));
        // Carmichael numbers & strong pseudoprimes
        assert!(!is_prime_u64(561));
        assert!(!is_prime_u64(1729));
        assert!(!is_prime_u64(341_550_071_728_321));
        // Mersenne prime 2^61 - 1
        assert!(is_prime_u64((1u64 << 61) - 1));
    }

    #[test]
    fn test_dp_matches_all_verified_python_h002_counts() {
        let cases: &[(u32, u32, usize, u128)] = &[
            (4, 2, 7, 2),
            (5, 3, 5, 0),
            (7, 4, 47, 0),
            (8, 5, 13, 0),
            (10, 6, 5, 60),
            (10, 6, 59, 10),
            (10, 6, 295, 0),
            (11, 7, 139, 11),
            (12, 7, 83, 0),
            (13, 8, 233, 0),
            (20, 12, 295, 500),
            (26, 16, 1631, 3536),
            (27, 17, 355, 22761),
            (65, 41, 19, 20_914_238_544_634_630),
            (65, 41, 29, 13_702_432_253_220_555),
        ];
        for &(k, m, d, expected) in cases {
            let count = count_zero_mod_d_u128(k, m, d).unwrap();
            assert_eq!(count, expected, "Count mismatch at ({k},{m}) mod {d}");
            let has_z = has_zero_residue_mod_d(k, m, d);
            assert_eq!(has_z, expected > 0, "Bool mismatch at ({k},{m}) mod {d}");
        }
    }

    #[test]
    fn test_bitset_dp_matches_count_dp_and_cyclic_divisibility() {
        for &(k, m, d) in &[
            (5, 3, 5),
            (7, 4, 47),
            (10, 6, 295),
            (11, 7, 139),
            (15, 9, 2617),
            (17, 10, 7),
            (19, 12, 311),
        ] {
            let cnt = count_zero_mod_d_u128(k, m, d).unwrap();
            assert_eq!(has_zero_residue_mod_d(k, m, d), cnt > 0);
            let p2 = (1u128 << k) % (d as u128);
            let p3 = pow3_u128(m) % (d as u128);
            assert_eq!(p2, p3, "Expected d={d} | (2^{k} - 3^{m})");
            if collatz_core::gcd_u128(k as u128, m as u128) == 1 {
                assert_eq!(cnt % (k as u128), 0);
            }
        }
    }

    #[test]
    fn test_cf_generator_contains_canonical_convergents() {
        let pairs = upper_cf_pairs(65);
        assert!(pairs.contains(&(2, 1, "convergent")));
        assert!(pairs.contains(&(5, 3, "semiconvergent")));
        assert!(pairs.contains(&(8, 5, "convergent")));
        assert!(pairs.contains(&(27, 17, "semiconvergent")));
        assert!(pairs.contains(&(46, 29, "semiconvergent")));
        assert!(pairs.contains(&(65, 41, "convergent")));
    }

    #[test]
    fn test_exact_abs_r_minus_1_precision() {
        // (10, 6) mod 295 -> N_0=0 -> |R-1| = 1.0
        assert_eq!(exact_abs_r_minus_1(0, 210, 60, 10), Some(1.0));
        // (65, 41) mod 551 -> 1.020e-7 (H002 verified)
        let n_comp = count_zero_mod_d_u128(65, 41, 551).unwrap();
        let n1 = count_zero_mod_d_u128(65, 41, 19).unwrap();
        let n2 = count_zero_mod_d_u128(65, 41, 29).unwrap();
        let total = binomial_u128(65, 41).unwrap();
        let dev = exact_abs_r_minus_1(n_comp, total, n1, n2).unwrap();
        assert!((dev - 1.020e-7).abs() < 1e-9, "dev={dev}");

        // (96, 60) mod 35 -> cancellation-free exact 256-bit diff (~1.0548e-15, not 1.1102e-15)
        let n35 = count_zero_mod_d_u128(96, 60, 35).unwrap();
        let n5 = count_zero_mod_d_u128(96, 60, 5).unwrap();
        let n7 = count_zero_mod_d_u128(96, 60, 7).unwrap();
        let tot96 = binomial_u128(96, 60).unwrap();
        let dev96 = exact_abs_r_minus_1(n35, tot96, n5, n7).unwrap();
        assert!((dev96 - 1.054815e-15).abs() < 1e-18, "dev96={dev96}");
    }

    #[test]
    fn test_newly_discovered_single_and_crt_obstructions() {
        // New single-prime obstructions (d > 3,000)
        assert_eq!(count_zero_mod_d_u128(18, 11, 7727), Some(0));
        assert_eq!(count_zero_mod_d_u128(21, 13, 502_829), Some(0));

        // New 2-prime CRT obstructions (all primes > 0, product == 0)
        assert_eq!(count_zero_mod_d_u128(15, 9, 5), Some(840));
        assert_eq!(count_zero_mod_d_u128(15, 9, 2617), Some(10));
        assert_eq!(count_zero_mod_d_u128(15, 9, 13_085), Some(0));

        assert_eq!(count_zero_mod_d_u128(16, 10, 13), Some(656));
        assert_eq!(count_zero_mod_d_u128(16, 10, 499), Some(56));
        assert_eq!(count_zero_mod_d_u128(16, 10, 6487), Some(0));

        // 3-way CRT obstruction at (20, 12): every 1-prime and 2-prime divisor has N_0 > 0,
        // yet the full product D = 5 * 59 * 1753 = 517,135 has exact N_0 = 0.
        assert_eq!(count_zero_mod_d_u128(20, 12, 5), Some(26_700));
        assert_eq!(count_zero_mod_d_u128(20, 12, 59), Some(2_190));
        assert_eq!(count_zero_mod_d_u128(20, 12, 1753), Some(250));
        assert_eq!(count_zero_mod_d_u128(20, 12, 295), Some(500));
        assert_eq!(count_zero_mod_d_u128(20, 12, 8765), Some(60));
        assert_eq!(count_zero_mod_d_u128(20, 12, 103_427), Some(10));
        assert_eq!(count_zero_mod_d_u128(20, 12, 517_135), Some(0));
        assert!(!has_zero_residue_mod_d(20, 12, 517_135));
    }
}
