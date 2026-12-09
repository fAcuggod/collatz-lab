//! Zero-dependency native Rust engine for H004:
//! Modulus-independent weight-partitioned Meet-in-the-Middle (`O(binom(k/2, m/2))` space)
//! and generalized affine maps `T_{a, c}` (`3n + c`, `5n + 1`, `7n + 1`).

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use collatz_core::{gcd_u128, mul_mod_u128, pow_mod_u128};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct UpperPair {
    pub k: u32,
    pub m: u32,
    pub pair_kind: String, // "convergent" | "semiconvergent" | "minimal_upper"
    pub denominator: u128,
}

#[derive(Clone, Debug)]
pub struct PrimitiveCountResult {
    pub k: u32,
    pub m: u32,
    pub a: u64,
    pub c: u64,
    pub denominator: u64,
    pub d_eff: u64,
    pub c_divides_d: bool,
    pub total_n0: u128,
    pub scale_primitive_n0: u128,
    pub period_primitive_n0: u128,
    pub double_primitive_n0: u128,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CycleWitness {
    pub k: u32,
    pub m: u32,
    pub a: u64,
    pub c: u64,
    pub n_min: u128,
    pub parity_bits: u64,
    pub minimal_period: u32,
    pub scale_primitive: bool,
}

/// Exact integer `base^exp` in `u128` with checked overflow.
#[inline]
pub fn pow_u128(base: u64, exp: u32) -> u128 {
    (base as u128)
        .checked_pow(exp)
        .expect("u128 overflow in pow_u128")
}

/// Exact GCD for `u64`.
#[inline]
pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Iterative extended Euclidean algorithm returning `a^(-1) mod m` when `gcd(a, m) == 1`.
pub fn mod_inv_u64(a: u64, m: u64) -> Option<u64> {
    if m == 0 {
        return None;
    }
    if m == 1 {
        return Some(0);
    }
    let mut t: i128 = 0;
    let mut new_t: i128 = 1;
    let mut r: i128 = m as i128;
    let mut new_r: i128 = (a % m) as i128;
    while new_r != 0 {
        let q = r / new_r;
        let next_t = t - q * new_t;
        t = new_t;
        new_t = next_t;
        let next_r = r - q * new_r;
        r = new_r;
        new_r = next_r;
    }
    if r != 1 {
        return None;
    }
    if t < 0 {
        t += m as i128;
    }
    let inv = t as u64;
    debug_assert_eq!(((a as u128) * (inv as u128)) % (m as u128), 1);
    Some(inv)
}

/// Exact binomial coefficient `C(k, m)` in `u128` with step-wise gcd reduction.
pub fn binomial_u128(k: u32, m: u32) -> u128 {
    if m > k {
        return 0;
    }
    let m = m.min(k - m);
    let mut num = 1u128;
    for i in 1..=m {
        let mut factor = (k - m + i) as u128;
        let mut div = i as u128;
        let g = gcd_u128(factor, div);
        factor /= g;
        div /= g;
        if div > 1 {
            num /= div;
        }
        num = num.checked_mul(factor).expect("u128 overflow in binomial_u128");
    }
    num
}

/// Density metric `binom(k, m) / (k * d)`.
#[inline]
pub fn density_metric(k: u32, m: u32, d: u64) -> f64 {
    let bin = binomial_u128(k, m) as f64;
    bin / ((k as f64) * (d as f64))
}

/// Deterministic 64-bit Miller-Rabin primality test (Sorenson-Webster 12-base witness set).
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
    let n128 = n as u128;
    let d_base = n - 1;
    let s = d_base.trailing_zeros();
    let d = d_base >> s;

    'witness: for &a in &SMALL_PRIMES {
        if a >= n {
            continue;
        }
        let mut x = pow_mod_u128(a as u128, d, n128);
        if x == 1 || x == n128 - 1 {
            continue;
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

fn pollard_rho_split(n: u64) -> u64 {
    if n % 2 == 0 {
        return 2;
    }
    let n128 = n as u128;
    for c in 1u64..1000 {
        let mut x: u128 = 2;
        let mut y: u128 = 2;
        let mut d: u128 = 1;
        let step = |v: u128| -> u128 {
            let sq = mul_mod_u128(v, v, n128);
            let s = sq + (c as u128);
            if s >= n128 { s - n128 } else { s }
        };
        while d == 1 {
            x = step(x);
            y = step(step(y));
            let diff = x.abs_diff(y);
            d = gcd_u128(diff, n128);
        }
        if d < n128 {
            return d as u64;
        }
    }
    panic!("Pollard-rho failed to split composite u64 {n}");
}

fn collect_prime_factors_u64(n: u64, out: &mut Vec<u64>) {
    if n <= 1 {
        return;
    }
    if is_prime_u64(n) {
        out.push(n);
        return;
    }
    let d = pollard_rho_split(n);
    collect_prime_factors_u64(d, out);
    collect_prime_factors_u64(n / d, out);
}

/// Complete exact prime factorization of any positive `u64` (trial division + Pollard-rho + 64-bit MR).
pub fn factor_u64(mut n: u64) -> Vec<(u64, u32)> {
    assert!(n >= 1, "Cannot factor 0");
    let orig = n;
    let mut map: BTreeMap<u64, u32> = BTreeMap::new();
    let mut d = 2u64;
    while d <= 1000 && d * d <= n {
        while n % d == 0 {
            *map.entry(d).or_insert(0) += 1;
            n /= d;
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if n > 1 {
        let mut rem = Vec::new();
        collect_prime_factors_u64(n, &mut rem);
        for p in rem {
            assert!(is_prime_u64(p), "Non-prime factor returned: {p}");
            *map.entry(p).or_insert(0) += 1;
        }
    }
    let factors: Vec<(u64, u32)> = map.into_iter().collect();
    let prod = factors
        .iter()
        .fold(1u64, |acc, &(p, e)| acc * p.pow(e));
    assert_eq!(prod, orig, "Factorization product mismatch");
    factors
}

/// Enumerate all positive divisors of `n` in ascending order.
pub fn divisors_u64(n: u64) -> Vec<u64> {
    let pf = factor_u64(n);
    let mut divs = vec![1u64];
    for (p, exp) in pf {
        let cur_len = divs.len();
        let mut p_pow = 1u64;
        for _ in 0..exp {
            p_pow *= p;
            for i in 0..cur_len {
                divs.push(divs[i] * p_pow);
            }
        }
    }
    divs.sort_unstable();
    divs
}

/// Möbius function `mu(n)` for `n >= 1`.
pub fn mobius_u64(n: u64) -> i64 {
    if n == 1 {
        return 1;
    }
    let pf = factor_u64(n);
    for &(_, exp) in &pf {
        if exp > 1 {
            return 0;
        }
    }
    if pf.len() % 2 == 0 { 1 } else { -1 }
}

/// Smallest `k` with `2^k > a^m` (exact integer bit width).
#[inline]
pub fn minimal_upper_k(m: u32, a: u64) -> u32 {
    let pa = pow_u128(a, m);
    128 - pa.leading_zeros()
}

/// Generate exact upper CF convergents and semiconvergents of `log2(a)` (`k <= max_k`) via integer comparison.
pub fn upper_cf_pairs_for_a(a: u64, max_k: u32) -> Vec<(u32, u32, &'static str)> {
    assert!(a >= 3 && a % 2 == 1, "a must be odd >= 3");
    assert!(max_k <= 120, "max_k too large for u128");
    let mut p_prev2: u128 = 0;
    let mut p_prev1: u128 = 1;
    let mut q_prev2: u128 = 1;
    let mut q_prev1: u128 = 0;
    let mut out = Vec::new();

    for idx in 0..48u32 {
        let is_upper = (idx & 1) == 1;
        let mut q_term = 0u128;
        loop {
            let next_q = q_term + 1;
            let k_cand = next_q * p_prev1 + p_prev2;
            let m_cand = next_q * q_prev1 + q_prev2;
            if k_cand > (max_k as u128) && !is_upper {
                // Only check up to max_k if within bounds
                break;
            }
            if k_cand > 120 {
                break;
            }
            let pow_a_opt = (a as u128).checked_pow(m_cand as u32);
            let Some(pow_a) = pow_a_opt else { break };
            let pow2 = 1u128 << k_cand;
            let holds = if is_upper { pow2 > pow_a } else { pow2 < pow_a };
            if holds {
                q_term = next_q;
            } else {
                break;
            }
        }
        if q_term == 0 {
            break;
        }
        if is_upper {
            for t in 1..=q_term {
                let k_semi = (t * p_prev1 + p_prev2) as u32;
                let m_semi = (t * q_prev1 + q_prev2) as u32;
                if k_semi > max_k {
                    break;
                }
                let kind = if t == q_term { "convergent" } else { "semiconvergent" };
                out.push((k_semi, m_semi, kind));
            }
        }
        let k_conv = q_term * p_prev1 + p_prev2;
        let m_conv = q_term * q_prev1 + q_prev2;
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

/// Build deduplicated exact upper pair catalog (`m >= 1, k <= max_k`) for odd multiplier `a >= 3`.
pub fn exact_upper_pairs(a: u64, max_k: u32) -> Vec<UpperPair> {
    assert!(a >= 3 && a % 2 == 1, "a must be odd >= 3");
    assert!(max_k <= 63, "max_k <= 63 required for 64-bit denominators and parity bitmasks");
    let mut map: BTreeMap<(u32, u32), &'static str> = BTreeMap::new();
    for (k, m, kind) in upper_cf_pairs_for_a(a, max_k) {
        if m >= 1 && k <= max_k {
            map.insert((k, m), kind);
        }
    }
    let mut m = 1u32;
    loop {
        if (a as u128).checked_pow(m).is_none() {
            break;
        }
        let k = minimal_upper_k(m, a);
        if k > max_k {
            break;
        }
        map.entry((k, m)).or_insert("minimal_upper");
        m += 1;
    }
    map.into_iter()
        .map(|((k, m), kind)| {
            let p2 = 1u128 << k;
            let pa = pow_u128(a, m);
            assert!(p2 > pa, "Pair ({k}, {m}) is not upper for a={a}");
            UpperPair {
                k,
                m,
                pair_kind: kind.to_string(),
                denominator: p2 - pa,
            }
        })
        .collect()
}

/// Fast division-free `(acc + term) mod d` assuming `acc < d` and `term < d`.
#[inline(always)]
fn add_mod_u64(acc: u64, term: u64, d: u64) -> u64 {
    let (mut s, carry) = acc.overflowing_add(term);
    if carry || s >= d {
        s = s.wrapping_sub(d);
    }
    s
}

/// Generate all weight-`rem` right-to-left subset residues on `pos in 0..n_bits` using zero `%` or `*`.
fn gen_residues_collect(
    rem: usize,
    max_pos_exclusive: usize,
    picked_from_right: usize,
    acc: u64,
    d: u64,
    terms: &[Vec<u64>],
    out: &mut Vec<u64>,
) {
    if rem == 0 {
        out.push(acc);
        return;
    }
    let row = &terms[picked_from_right];
    let next_p = picked_from_right + 1;
    for pos in (rem - 1)..max_pos_exclusive {
        let next_acc = add_mod_u64(acc, row[pos], d);
        gen_residues_collect(rem - 1, pos, next_p, next_acc, d, terms, out);
    }
}

const MITM_BUCKETS: usize = 1024;
const MITM_BUCKET_MASK: u64 = (MITM_BUCKETS as u64) - 1;

/// Recursive lookup-streaming DFS across 1024 L2-cache radix buckets (zero `%`, zero `*`, zero heap allocations).
fn gen_residues_query(
    rem: usize,
    max_pos_exclusive: usize,
    picked_from_right: usize,
    acc: u64,
    d: u64,
    terms: &[Vec<u64>],
    buckets: &[Vec<(u64, u32)>],
) -> u128 {
    if rem == 0 {
        let bucket = &buckets[(acc & MITM_BUCKET_MASK) as usize];
        return match bucket.binary_search_by_key(&acc, |&(val, _)| val) {
            Ok(idx) => bucket[idx].1 as u128,
            Err(_) => 0,
        };
    }
    let mut hits = 0u128;
    let row = &terms[picked_from_right];
    let next_p = picked_from_right + 1;
    for pos in (rem - 1)..max_pos_exclusive {
        let next_acc = add_mod_u64(acc, row[pos], d);
        hits += gen_residues_query(rem - 1, pos, next_p, next_acc, d, terms, buckets);
    }
    hits
}

/// Exact modulus-independent weight-partitioned Meet-in-the-Middle count `N_0^{(a)}(k, m; d)`.
pub fn mitm_count_zero_u64(
    k: u32,
    m: u32,
    a: u64,
    d: u64,
    pin_v0: bool,
    threads: usize,
) -> u128 {
    assert!(a >= 3 && a % 2 == 1, "a={a} must be odd >= 3");
    assert!(k >= 1 && k <= 63, "k={k} must satisfy 1 <= k <= 63");
    assert!(d >= 1, "d must be positive");
    if d == 1 {
        return binomial_u128(k, m);
    }
    assert!(
        d % 2 != 0 && gcd_u64(d, a) == 1,
        "d={d} must be coprime to 2*a={}",
        2 * a
    );
    if m == 0 || m > k {
        return if m == 0 { 1 } else { 0 };
    }
    let d128 = d as u128;
    if pin_v0 {
        let da = pow_u128(a, m);
        let p2 = 1u128 << k;
        let rem_d = if p2 >= da {
            (p2 - da) % d128
        } else {
            (da - p2) % d128
        };
        assert_eq!(
            rem_d, 0,
            "pin_v0=true requires d={d} | |2^{k} - {a}^{m}|"
        );
    }

    let (k_rem, m_rem, shift_base, const_a_offset) = if pin_v0 {
        (k - 1, m - 1, 1u32, pow_mod_u128(a as u128, (m - 1) as u64, d128) as u64)
    } else {
        (k, m, 0u32, 0u64)
    };

    let k1 = (k_rem / 2) as usize;
    let k2 = (k_rem as usize) - k1;
    let m_rem_us = m_rem as usize;

    let min_m1 = m_rem_us.saturating_sub(k2);
    let max_m1 = m_rem_us.min(k1);
    let threads = threads.clamp(1, 8);

    // Precompute powers of 2 and a mod d up to needed exponents.
    let max_p2 = (k as usize) + 2;
    let mut pow2_mod = vec![1u64; max_p2];
    for i in 1..max_p2 {
        pow2_mod[i] = ((pow2_mod[i - 1] as u128 * 2) % d128) as u64;
    }
    let max_pa = (m as usize) + 2;
    let mut powa_mod = vec![1u64; max_pa];
    for i in 1..max_pa {
        powa_mod[i] = ((powa_mod[i - 1] as u128 * (a as u128)) % d128) as u64;
    }

    let mut total_hits = 0u128;

    for m1 in min_m1..=max_m1 {
        let m2 = m_rem_us - m1;
        let c1 = binomial_u128(k1 as u32, m1 as u32);
        let c2 = binomial_u128(k2 as u32, m2 as u32);

        // Build left and right term tables matching:
        // Left term (picked_from_right = p, pos): (2^{shift_base} * a^{m2 + p} * 2^{pos}) mod d, root = const_a_offset
        // Right negated term (picked_from_right = p, pos): (d - (2^{shift_base + k1} * a^{p} * 2^{pos}) mod d) % d, root = 0
        let mut terms_l = Vec::with_capacity(m1);
        for p in 0..m1 {
            let ap = powa_mod[m2 + p] as u128;
            terms_l.push(
                (0..k1)
                    .map(|pos| ((ap * (pow2_mod[(shift_base as usize) + pos] as u128)) % d128) as u64)
                    .collect::<Vec<_>>(),
            );
        }
        let mut terms_r = Vec::with_capacity(m2);
        let right_base_shift = (shift_base as usize) + k1;
        for p in 0..m2 {
            let ap = powa_mod[p] as u128;
            let row = (0..k2)
                .map(|pos| {
                    let val = ((ap * (pow2_mod[right_base_shift + pos] as u128)) % d128) as u64;
                    if val == 0 { 0 } else { d - val }
                })
                .collect::<Vec<_>>();
            terms_r.push(row);
        }

        // Always store the strictly smaller side in memory and stream the larger side in parallel!
        let store_left = c1 <= c2;
        let (store_rem, store_k, store_root, store_terms, query_rem, query_k, query_root, query_terms, store_len) =
            if store_left {
                (m1, k1, const_a_offset, &terms_l, m2, k2, 0u64, &terms_r, c1 as usize)
            } else {
                (m2, k2, 0u64, &terms_r, m1, k1, const_a_offset, &terms_l, c2 as usize)
            };

        let mut buf = Vec::with_capacity(store_len);
        gen_residues_collect(store_rem, store_k, 0, store_root, d, store_terms, &mut buf);
        debug_assert_eq!(buf.len(), store_len);

        // Partition into 1024 radix buckets for L1/L2 cache locality, sort & RLE-compress per bucket.
        let mut raw_buckets: Vec<Vec<u64>> = vec![Vec::new(); MITM_BUCKETS];
        for v in buf {
            raw_buckets[(v & MITM_BUCKET_MASK) as usize].push(v);
        }
        let buckets: Vec<Vec<(u64, u32)>> = raw_buckets
            .into_iter()
            .map(|mut b| {
                if b.is_empty() {
                    return Vec::new();
                }
                b.sort_unstable();
                let mut compressed: Vec<(u64, u32)> = Vec::new();
                for v in b {
                    if let Some(last) = compressed.last_mut() {
                        if last.0 == v {
                            last.1 += 1;
                            continue;
                        }
                    }
                    compressed.push((v, 1));
                }
                compressed
            })
            .collect();
        let buckets_ref = &buckets;

        if query_rem == 0 {
            total_hits += gen_residues_query(0, query_k, 0, query_root, d, query_terms, buckets_ref);
        } else if threads == 1 || c1.max(c2) < 8_192 {
            total_hits += gen_residues_query(
                query_rem,
                query_k,
                0,
                query_root,
                d,
                query_terms,
                buckets_ref,
            );
        } else {
            // Parallelize over the top-bit position in the query DFS.
            let roots: Vec<(usize, u64)> = ((query_rem - 1)..query_k)
                .rev()
                .map(|pos| (pos, add_mod_u64(query_root, query_terms[0][pos], d)))
                .collect();
            let hits_pair: u128 = std::thread::scope(|scope| {
                let mut handles = Vec::new();
                // Round-robin distribution keeps workload balanced (top positions have vastly more subtrees).
                let n_workers = threads.min(roots.len());
                for tid in 0..n_workers {
                    let worker_roots: Vec<(usize, u64)> = roots
                        .iter()
                        .enumerate()
                        .filter(|&(idx, _)| idx % n_workers == tid)
                        .map(|(_, &pair)| pair)
                        .collect();
                    handles.push(scope.spawn(move || {
                        let mut acc_hits = 0u128;
                        for (pos, sub_acc) in worker_roots {
                            acc_hits += gen_residues_query(
                                query_rem - 1,
                                pos,
                                1,
                                sub_acc,
                                d,
                                query_terms,
                                buckets_ref,
                            );
                        }
                        acc_hits
                    }));
                }
                handles.into_iter().map(|h| h.join().unwrap()).sum()
            });
            total_hits += hits_pair;
        }
    }

    if pin_v0 {
        let num = (k as u128).checked_mul(total_hits).expect("u128 overflow");
        assert_eq!(num % (m as u128), 0, "m={m} must divide k * count_v0");
        num / (m as u128)
    } else {
        total_hits
    }
}

/// Exact commuting Double-Primitivity count for generalized map `T_{a, c}` on upper pair `(k, m)`.
pub fn double_primitive_count_u64(
    k: u32,
    m: u32,
    a: u64,
    c: u64,
    threads: usize,
) -> PrimitiveCountResult {
    assert!(a >= 3 && a % 2 == 1, "a must be odd >= 3");
    assert!(c >= 1 && c % 2 == 1 && gcd_u64(a, c) == 1, "c={c} must be odd and coprime to a={a}");
    let p2_k = pow_u128(2, k);
    let pa_m = pow_u128(a, m);
    assert!(p2_k > pa_m, "Pair ({k}, {m}) is not upper for a={a}");
    let d128 = p2_k - pa_m;
    assert!(d128 <= u64::MAX as u128, "D_a({k},{m}) exceeds u64");
    let denominator = d128 as u64;
    let g = gcd_u64(denominator, c);
    let d_eff = denominator / g;
    let c_divides_d = g == c;

    let total_n0 = mitm_count_zero_u64(k, m, a, d_eff, true, threads);

    let g_km = gcd_u64(k as u64, m as u64);
    let r_divs = divisors_u64(g_km);
    let mut period_signed: i128 = 0;
    for &r in &r_divs {
        let mu_r = mobius_u64(r) as i128;
        if mu_r == 0 {
            continue;
        }
        let kr = k / (r as u32);
        let mr = m / (r as u32);
        let dr = (pow_u128(2, kr) - pow_u128(a, mr)) as u64;
        let dr_eff = dr / gcd_u64(dr, c);
        let cnt = mitm_count_zero_u64(kr, mr, a, dr_eff, true, threads) as i128;
        period_signed += mu_r * cnt;
    }
    assert!(period_signed >= 0);
    let period_primitive_n0 = period_signed as u128;

    let mut scale_signed: i128 = 0;
    let mut double_signed: i128 = 0;
    if c_divides_d {
        let c_divs = divisors_u64(c);
        for &q in &c_divs {
            let mu_q = mobius_u64(q) as i128;
            if mu_q == 0 {
                continue;
            }
            let dq = q * d_eff;
            debug_assert_eq!(denominator % dq, 0);
            let cnt_full = mitm_count_zero_u64(k, m, a, dq, true, threads) as i128;
            scale_signed += mu_q * cnt_full;

            for &r in &r_divs {
                let mu_r = mobius_u64(r) as i128;
                if mu_r == 0 {
                    continue;
                }
                let kr = k / (r as u32);
                let mr = m / (r as u32);
                let dr = (pow_u128(2, kr) - pow_u128(a, mr)) as u64;
                if dr % c != 0 {
                    // Any integer cycle with pattern u^r has c / gcd(dr, c) > 1 dividing every element!
                    continue;
                }
                let mod_qr = q * (dr / c);
                debug_assert_eq!(dr % mod_qr, 0);
                let cnt = mitm_count_zero_u64(kr, mr, a, mod_qr, true, threads) as i128;
                double_signed += mu_q * mu_r * cnt;
            }
        }
    }
    assert!(scale_signed >= 0 && double_signed >= 0);
    let scale_primitive_n0 = scale_signed as u128;
    let double_primitive_n0 = double_signed as u128;
    assert!(scale_primitive_n0 <= total_n0);
    assert!(period_primitive_n0 <= total_n0);
    assert!(double_primitive_n0 <= period_primitive_n0);
    assert!(double_primitive_n0 <= scale_primitive_n0);

    PrimitiveCountResult {
        k,
        m,
        a,
        c,
        denominator,
        d_eff,
        c_divides_d,
        total_n0,
        scale_primitive_n0,
        period_primitive_n0,
        double_primitive_n0,
    }
}

fn gen_masks_collect(
    rem: usize,
    max_pos_exclusive: usize,
    picked_from_right: usize,
    acc: u64,
    mask: u64,
    d: u64,
    terms: &[Vec<u64>],
    out: &mut Vec<(u64, u64)>,
) {
    if rem == 0 {
        out.push((acc, mask));
        return;
    }
    let row = &terms[picked_from_right];
    let next_p = picked_from_right + 1;
    for pos in (rem - 1)..max_pos_exclusive {
        gen_masks_collect(
            rem - 1,
            pos,
            next_p,
            add_mod_u64(acc, row[pos], d),
            mask | (1u64 << pos),
            d,
            terms,
            out,
        );
    }
}

fn compute_ca_u128(v_mask: u64, k: u32, m: u32, a: u64) -> u128 {
    let mut sum = 0u128;
    let mut pow_a = pow_u128(a, m - 1);
    let a128 = a as u128;
    for i in 0..k {
        if ((v_mask >> i) & 1) == 1 {
            sum += pow_a * (1u128 << i);
            pow_a /= a128;
        }
    }
    sum
}

fn minimal_period_bits(v_mask: u64, k: u32) -> u32 {
    for r in 1..=k {
        if k % r == 0 {
            let chunk_mask = (1u64 << r) - 1;
            let base = v_mask & chunk_mask;
            let mut ok = true;
            let reps = k / r;
            for j in 1..reps {
                if ((v_mask >> (j * r)) & chunk_mask) != base {
                    ok = false;
                    break;
                }
            }
            if ok {
                return r;
            }
        }
    }
    k
}

fn replay_and_canonize_cycle(
    v_mask: u64,
    k: u32,
    m: u32,
    a: u64,
    c: u64,
    denominator: u128,
) -> CycleWitness {
    let c_val = compute_ca_u128(v_mask, k, m, a);
    let prod = (c as u128)
        .checked_mul(c_val)
        .expect("u128 overflow computing c * C_a(v)");
    assert_eq!(prod % denominator, 0, "Parity vector does not yield integer cycle");
    let n0 = prod / denominator;
    assert!(n0 >= 1, "Cycle element must be positive");

    let mut cur = n0;
    let mut n_min = n0;
    let mut min_rot_idx = 0u32;
    let a128 = a as u128;
    let c128 = c as u128;
    for i in 0..k {
        let bit = (v_mask >> i) & 1;
        assert_eq!((cur & 1) as u64, bit, "Parity mismatch at step {i} for n0={n0}");
        if cur < n_min {
            n_min = cur;
            min_rot_idx = i;
        }
        cur = if bit == 0 {
            cur >> 1
        } else {
            (a128 * cur + c128) >> 1
        };
    }
    assert_eq!(cur, n0, "Cycle failed exact replay closure at n0={n0}");

    // Canonicalize parity bits starting at `min_rot_idx`.
    let low_mask = if min_rot_idx == 0 { 0 } else { (1u64 << min_rot_idx) - 1 };
    let canon_bits = if min_rot_idx == 0 {
        v_mask
    } else {
        (v_mask >> min_rot_idx) | ((v_mask & low_mask) << (k - min_rot_idx))
    };

    CycleWitness {
        k,
        m,
        a,
        c,
        n_min,
        parity_bits: canon_bits,
        minimal_period: minimal_period_bits(canon_bits, k),
        scale_primitive: gcd_u128(n_min, c128) == 1,
    }
}

/// Reconstruct exact canonical positive integer cycles of `T_{a, c}` with shape `(k, m)` via MitM + replay.
pub fn mitm_reconstruct_cycles_u64(
    k: u32,
    m: u32,
    a: u64,
    c: u64,
    max_orbits: usize,
    only_primitive: bool,
) -> Vec<CycleWitness> {
    assert!(a >= 3 && a % 2 == 1);
    assert!(c >= 1 && c % 2 == 1 && gcd_u64(a, c) == 1);
    assert!(k >= 1 && k <= 63 && m >= 1 && m <= k);

    let p2_k = pow_u128(2, k);
    let pa_m = pow_u128(a, m);
    assert!(p2_k > pa_m, "Pair ({k}, {m}) is not upper for a={a}");
    let d128 = p2_k - pa_m;
    assert!(d128 <= u64::MAX as u128);
    let denom = d128 as u64;
    let d_eff = denom / gcd_u64(denom, c);
    if d_eff == 1 && binomial_u128(k, m) > 5_000_000 {
        return Vec::new();
    }

    let k_rem = k - 1;
    let m_rem = (m - 1) as usize;
    let k1 = (k_rem / 2) as usize;
    let k2 = (k_rem as usize) - k1;
    let min_m1 = m_rem.saturating_sub(k2);
    let max_m1 = m_rem.min(k1);

    let d_eff128 = d_eff as u128;
    let const_a_offset = if d_eff == 1 {
        0u64
    } else {
        pow_mod_u128(a as u128, (m - 1) as u64, d_eff128) as u64
    };
    let mut pow2_mod = vec![(1 % d_eff128) as u64; (k as usize) + 2];
    for i in 1..pow2_mod.len() {
        pow2_mod[i] = ((pow2_mod[i - 1] as u128 * 2) % d_eff128) as u64;
    }
    let mut powa_mod = vec![(1 % d_eff128) as u64; (m as usize) + 2];
    for i in 1..powa_mod.len() {
        powa_mod[i] = ((powa_mod[i - 1] as u128 * (a as u128)) % d_eff128) as u64;
    }

    let mut seen_n_min: BTreeSet<u128> = BTreeSet::new();
    let mut witnesses: Vec<CycleWitness> = Vec::new();

    for m1 in min_m1..=max_m1 {
        if witnesses.len() >= max_orbits {
            break;
        }
        let m2 = m_rem - m1;
        let mut terms_l = Vec::with_capacity(m1);
        for p in 0..m1 {
            let ap = powa_mod[m2 + p] as u128;
            terms_l.push(
                (0..k1)
                    .map(|pos| ((ap * (pow2_mod[1 + pos] as u128)) % d_eff128) as u64)
                    .collect::<Vec<_>>(),
            );
        }
        let mut terms_r = Vec::with_capacity(m2);
        for p in 0..m2 {
            let ap = powa_mod[p] as u128;
            terms_r.push(
                (0..k2)
                    .map(|pos| {
                        let v = ((ap * (pow2_mod[1 + k1 + pos] as u128)) % d_eff128) as u64;
                        if v == 0 { 0 } else { d_eff - v }
                    })
                    .collect::<Vec<_>>(),
            );
        }

        let mut left_vec = Vec::with_capacity(binomial_u128(k1 as u32, m1 as u32) as usize);
        gen_masks_collect(m1, k1, 0, const_a_offset, 0, d_eff, &terms_l, &mut left_vec);
        let mut right_vec = Vec::with_capacity(binomial_u128(k2 as u32, m2 as u32) as usize);
        gen_masks_collect(m2, k2, 0, 0, 0, d_eff, &terms_r, &mut right_vec);

        left_vec.sort_unstable_by_key(|&(val, _)| val);
        for (r_val, w_mask) in right_vec {
            if witnesses.len() >= max_orbits {
                break;
            }
            let pos = left_vec.partition_point(|&(val, _)| val < r_val);
            for idx in pos..left_vec.len() {
                if left_vec[idx].0 != r_val {
                    break;
                }
                let u_mask = left_vec[idx].1;
                let v_mask = 1u64 | (u_mask << 1) | (w_mask << (1 + k1));
                let w = replay_and_canonize_cycle(v_mask, k, m, a, c, d128);
                if only_primitive && (w.minimal_period != k || !w.scale_primitive) {
                    continue;
                }
                if seen_n_min.insert(w.n_min) {
                    witnesses.push(w);
                    if witnesses.len() >= max_orbits {
                        break;
                    }
                }
            }
        }
    }

    witnesses.sort_by_key(|w| w.n_min);
    witnesses
}

// ---------- Full Experiment Orchestration (Scans 1, 2, 3) ----------

#[derive(Clone, Debug)]
pub struct PairFactorRecord {
    pub a: u64,
    pub k: u32,
    pub m: u32,
    pub pair_kind: String,
    pub denominator: u64,
    pub prime_factors: Vec<(u64, u32)>,
}

#[derive(Clone, Debug)]
pub struct MitmDivisorRecord {
    pub a: u64,
    pub k: u32,
    pub m: u32,
    pub pair_kind: String,
    pub d: u64,
    pub full_d: bool,
    pub is_prime_d: bool,
    pub d_bits: u32,
    pub n0: u128,
    pub obstructed: bool,
    pub density: f64,
    pub elapsed_ms: f64,
}

#[derive(Clone, Debug)]
pub struct ValveRecord {
    pub k: u32,
    pub m: u32,
    pub denominator: u64,
    pub c: u64,
    pub d_eff: u64,
    pub total_n0: u128,
    pub scale_primitive_n0: u128,
    pub period_primitive_n0: u128,
    pub double_primitive_n0: u128,
    pub classification: String, // "Obstructed" | "RepetitionMirage" | "PrimitiveUnlocked"
    pub sample_witnesses: Vec<CycleWitness>,
}

#[derive(Clone, Debug)]
pub struct GeneralizedFullRecord {
    pub a: u64,
    pub k: u32,
    pub m: u32,
    pub pair_kind: String,
    pub denominator: u64,
    pub total_n0: u128,
    pub period_primitive_n0: u128,
    pub obstructed: bool,
    pub density: f64,
    pub elapsed_ms: f64,
    pub sample_witnesses: Vec<CycleWitness>,
}

pub struct H004ScalingReport {
    pub pairs_by_a: Vec<PairFactorRecord>,
    pub mitm_a3_scans: Vec<MitmDivisorRecord>,
    pub valves_3n_plus_c: Vec<ValveRecord>,
    pub generalized_full: Vec<GeneralizedFullRecord>,
    pub generalized_dense_divisors: Vec<MitmDivisorRecord>,
    pub elapsed_sec: f64,
}

pub fn run_h004_scaling(max_k: u32, valve_max_k: u32, threads: usize) -> H004ScalingReport {
    let t_start = Instant::now();
    let threads = threads.clamp(1, 8);

    let mut pairs_by_a: Vec<PairFactorRecord> = Vec::new();
    for a in [3u64, 5, 7] {
        for p in exact_upper_pairs(a, max_k) {
            assert!(p.denominator <= u64::MAX as u128);
            let denom = p.denominator as u64;
            let pf = if denom == 1 { Vec::new() } else { factor_u64(denom) };
            pairs_by_a.push(PairFactorRecord {
                a,
                k: p.k,
                m: p.m,
                pair_kind: p.pair_kind,
                denominator: denom,
                prime_factors: pf,
            });
        }
    }

    // Scan 1: H004-a (a = 3, full denominators up to max_k, all primes p > 10^6 up to max_k,
    // plus all proper divisors <= D3 for k <= 35 when interesting/composite).
    let mut a3_tasks: Vec<(u32, u32, String, u64, bool, bool)> = Vec::new();
    for rec in pairs_by_a.iter().filter(|r| r.a == 3) {
        let denom = rec.denominator;
        if denom == 1 {
            a3_tasks.push((rec.k, rec.m, rec.pair_kind.clone(), 1, true, false));
            continue;
        }
        let is_prime_full = rec.prime_factors.len() == 1 && rec.prime_factors[0].1 == 1;
        a3_tasks.push((rec.k, rec.m, rec.pair_kind.clone(), denom, true, is_prime_full));
        for &(p, _) in &rec.prime_factors {
            if p != denom && (p > 1_000_000 || rec.k <= 35) {
                a3_tasks.push((rec.k, rec.m, rec.pair_kind.clone(), p, false, true));
            }
        }
        // Evaluate 2-prime composite proper divisors d > 10^6:
        // all for k <= 35, plus all dense (density >= 20) up to k <= 48.
        if rec.k <= 48 && rec.prime_factors.len() >= 2 {
            let ps: Vec<u64> = rec.prime_factors.iter().map(|&(p, _)| p).collect();
            for i in 0..ps.len() {
                for j in (i + 1)..ps.len() {
                    if let Some(d2) = ps[i].checked_mul(ps[j]) {
                        if d2 > 1_000_000
                            && d2 < denom
                            && (rec.k <= 35 || density_metric(rec.k, rec.m, d2) >= 20.0)
                        {
                            a3_tasks.push((rec.k, rec.m, rec.pair_kind.clone(), d2, false, false));
                        }
                    }
                }
            }
        }
    }

    let mut mitm_a3_scans = Vec::with_capacity(a3_tasks.len());
    for (k, m, pair_kind, d, full_d, is_prime_d) in a3_tasks {
        let t0 = Instant::now();
        let n0 = mitm_count_zero_u64(k, m, 3, d, true, threads);
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let d_bits = if d == 0 { 0 } else { 64 - d.leading_zeros() };
        mitm_a3_scans.push(MitmDivisorRecord {
            a: 3,
            k,
            m,
            pair_kind,
            d,
            full_d,
            is_prime_d,
            d_bits,
            n0,
            obstructed: n0 == 0,
            density: density_metric(k, m, d),
            elapsed_ms,
        });
    }

    // Scan 2: 3n + c Valves for obstructed a = 3 full pairs with k <= valve_max_k,
    // plus non-squarefree c = 5^2 = 25 probe at (42, 26).
    let mut valves_3n_plus_c = Vec::new();
    for rec in mitm_a3_scans
        .iter()
        .filter(|r| r.full_d && r.obstructed && (r.k <= valve_max_k || (r.k == 42 && r.m == 26)))
    {
        let denom = rec.d;
        if denom <= 1 {
            continue;
        }
        let divs: Vec<u64> = if rec.k == 42 && rec.m == 26 {
            vec![5, 25]
        } else {
            divisors_u64(denom)
                .into_iter()
                .filter(|&c| c > 1 && c < denom)
                .collect()
        };
        for c in divs {
            let pr = double_primitive_count_u64(rec.k, rec.m, 3, c, threads);
            let classification = if pr.total_n0 == 0 {
                "Obstructed"
            } else if pr.double_primitive_n0 == 0 {
                "RepetitionMirage"
            } else {
                "PrimitiveUnlocked"
            }
            .to_string();
            let only_prim = pr.double_primitive_n0 > 0;
            let sample_witnesses = if pr.total_n0 > 0 && (only_prim || rec.k <= 16) {
                mitm_reconstruct_cycles_u64(rec.k, rec.m, 3, c, 4, only_prim)
            } else {
                Vec::new()
            };
            valves_3n_plus_c.push(ValveRecord {
                k: rec.k,
                m: rec.m,
                denominator: denom,
                c,
                d_eff: pr.d_eff,
                total_n0: pr.total_n0,
                scale_primitive_n0: pr.scale_primitive_n0,
                period_primitive_n0: pr.period_primitive_n0,
                double_primitive_n0: pr.double_primitive_n0,
                classification,
                sample_witnesses,
            });
        }
    }

    // Cache Scan 1 full-D_3 results to avoid recomputing a = 3 in Scan 3.
    let mut a3_full_map: BTreeMap<(u32, u32), (u128, f64)> = BTreeMap::new();
    for r in &mitm_a3_scans {
        if r.full_d {
            a3_full_map.insert((r.k, r.m), (r.n0, r.elapsed_ms));
        }
    }

    // Scan 3: Full denominators for a in {3, 5, 7} (reusing Scan 1 for a = 3).
    let mut generalized_full = Vec::new();
    for rec in pairs_by_a.iter().filter(|r| r.a == 5 || r.a == 7 || r.a == 3) {
        let t0 = Instant::now();
        let (total_n0, period_primitive_n0, elapsed_ms) = if rec.a == 3 {
            let &(cached_n0, cached_ms) = a3_full_map
                .get(&(rec.k, rec.m))
                .expect("Missing Scan 1 a=3 full_d entry");
            let g_km = gcd_u64(rec.k as u64, rec.m as u64);
            let prim_n0 = if g_km == 1 {
                cached_n0
            } else {
                let r_divs = divisors_u64(g_km);
                let mut signed: i128 = cached_n0 as i128;
                for &r in &r_divs {
                    if r == 1 {
                        continue;
                    }
                    let mu_r = mobius_u64(r) as i128;
                    if mu_r == 0 {
                        continue;
                    }
                    let kr = rec.k / (r as u32);
                    let mr = rec.m / (r as u32);
                    let dr = (pow_u128(2, kr) - pow_u128(3, mr)) as u64;
                    signed += mu_r * (mitm_count_zero_u64(kr, mr, 3, dr, true, threads) as i128);
                }
                assert!(signed >= 0);
                signed as u128
            };
            let mobius_ms = if g_km == 1 { 0.0 } else { t0.elapsed().as_secs_f64() * 1000.0 };
            (cached_n0, prim_n0, cached_ms + mobius_ms)
        } else {
            let pr = double_primitive_count_u64(rec.k, rec.m, rec.a, 1, threads);
            (
                pr.total_n0,
                pr.period_primitive_n0,
                t0.elapsed().as_secs_f64() * 1000.0,
            )
        };
        let only_prim = period_primitive_n0 > 0;
        let sample_witnesses = if total_n0 > 0 && (only_prim || rec.k <= 16) {
            mitm_reconstruct_cycles_u64(rec.k, rec.m, rec.a, 1, 16, only_prim)
        } else {
            Vec::new()
        };
        generalized_full.push(GeneralizedFullRecord {
            a: rec.a,
            k: rec.k,
            m: rec.m,
            pair_kind: rec.pair_kind.clone(),
            denominator: rec.denominator,
            total_n0,
            period_primitive_n0,
            obstructed: total_n0 == 0,
            density: density_metric(rec.k, rec.m, rec.denominator),
            elapsed_ms,
            sample_witnesses,
        });
    }

    // Scan 3B: Dense (density >= 20) proper prime divisors for a in {5, 7} up to k <= 48.
    let mut generalized_dense_divisors = Vec::new();
    for rec in pairs_by_a
        .iter()
        .filter(|r| (r.a == 5 || r.a == 7) && r.k <= 48)
    {
        for &(p, _) in &rec.prime_factors {
            let dens = density_metric(rec.k, rec.m, p);
            if dens >= 20.0 {
                let t0 = Instant::now();
                let n0 = mitm_count_zero_u64(rec.k, rec.m, rec.a, p, true, threads);
                let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
                generalized_dense_divisors.push(MitmDivisorRecord {
                    a: rec.a,
                    k: rec.k,
                    m: rec.m,
                    pair_kind: rec.pair_kind.clone(),
                    d: p,
                    full_d: p == rec.denominator,
                    is_prime_d: true,
                    d_bits: 64 - p.leading_zeros(),
                    n0,
                    obstructed: n0 == 0,
                    density: dens,
                    elapsed_ms,
                });
            }
        }
    }

    H004ScalingReport {
        pairs_by_a,
        mitm_a3_scans,
        valves_3n_plus_c,
        generalized_full,
        generalized_dense_divisors,
        elapsed_sec: t_start.elapsed().as_secs_f64(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn brute_force_count(k: u32, m: u32, a: u64, d: u64) -> u128 {
        assert!(k <= 22);
        let mut cnt = 0u128;
        let d128 = d as u128;
        for mask in 0u64..(1u64 << k) {
            if mask.count_ones() == m {
                if compute_ca_u128(mask, k, m, a) % d128 == 0 {
                    cnt += 1;
                }
            }
        }
        cnt
    }

    #[test]
    fn test_mitm_matches_h002_canonical_counts() {
        let cases: &[(u32, u32, u64, u128)] = &[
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
            (15, 9, 13_085, 0),
            (16, 10, 6_487, 0),
            (20, 12, 5, 26_700),
            (20, 12, 59, 2_190),
            (20, 12, 1_753, 250),
            (20, 12, 295, 500),
            (20, 12, 8_765, 60),
            (20, 12, 103_427, 10),
            (20, 12, 517_135, 0),
        ];
        for &(k, m, d, expected) in cases {
            assert_eq!(mitm_count_zero_u64(k, m, 3, d, true, 4), expected);
            assert_eq!(mitm_count_zero_u64(k, m, 3, d, false, 4), expected);
        }
    }

    #[test]
    fn test_pin_v0_vs_unpinned_and_bruteforce_generalized_a() {
        for &(a, k, m) in &[
            (3u64, 10u32, 6u32),
            (3, 12, 7),
            (5, 5, 2),
            (5, 7, 3),
            (5, 10, 4),
            (5, 12, 5),
            (7, 6, 2),
            (7, 9, 3),
        ] {
            let denom = (pow_u128(2, k) - pow_u128(a, m)) as u64;
            for &d in &divisors_u64(denom) {
                let bf = brute_force_count(k, m, a, d);
                let p_true = mitm_count_zero_u64(k, m, a, d, true, 4);
                let p_false = mitm_count_zero_u64(k, m, a, d, false, 4);
                assert_eq!(p_true, bf, "pin_v0=true mismatch a={a} ({k},{m}) d={d}");
                assert_eq!(p_false, bf, "pin_v0=false mismatch a={a} ({k},{m}) d={d}");
            }
        }
    }

    #[test]
    fn test_double_primitivity_and_cycle_replay() {
        // 3n + 5 at (5, 3), D = 5: two primitive period-5 cycles (19 and 23), 5 rotations each -> N_0 = 10.
        let p5 = double_primitive_count_u64(5, 3, 3, 5, 2);
        assert_eq!(p5.total_n0, 10);
        assert_eq!(p5.double_primitive_n0, 10);
        let ws5 = mitm_reconstruct_cycles_u64(5, 3, 3, 5, 10, true);
        let mins5: Vec<u128> = ws5.iter().map(|w| w.n_min).collect();
        assert_eq!(mins5, vec![19, 23]);

        // 3n + 5 at (10, 6), D = 295 = 5 * 59: 10 repetitions of 5-cycles, ZERO period-10 primitive cycles!
        let p10 = double_primitive_count_u64(10, 6, 3, 5, 2);
        assert_eq!(p10.total_n0, 10);
        assert_eq!(p10.scale_primitive_n0, 10);
        assert_eq!(p10.period_primitive_n0, 0);
        assert_eq!(p10.double_primitive_n0, 0);

        // 5n + 1 known small positive cycles: (5, 2) -> cycle n_min = 1; (7, 3) -> cycles 13 and 17.
        let ws51 = mitm_reconstruct_cycles_u64(5, 2, 5, 1, 10, true);
        assert_eq!(ws51.iter().map(|w| w.n_min).collect::<Vec<_>>(), vec![1]);
        let ws52 = mitm_reconstruct_cycles_u64(7, 3, 5, 1, 10, true);
        assert_eq!(ws52.iter().map(|w| w.n_min).collect::<Vec<_>>(), vec![13, 17]);

        // 5n + 1 at (10, 4) D = 399: only 2x repetition of cycle 1!
        let p5_10 = double_primitive_count_u64(10, 4, 5, 1, 2);
        assert_eq!(p5_10.total_n0, 5);
        assert_eq!(p5_10.double_primitive_n0, 0);

        // Non-squarefree c | D_a and 1 < d_eff < D_a, plus c nmid D_a, checked directly vs brute force:
        for &(a_t, k_t, m_t, c_t, d_t) in &[
            (7u64, 6u32, 2u32, 15u64, 15u64),
            (3, 8, 4, 25, 175),
            (5, 10, 4, 21, 399),
            (5, 10, 4, 11, 399),
        ] {
            let dp_res = double_primitive_count_u64(k_t, m_t, a_t, c_t, 2);
            let mut bf_tot = 0u128;
            let mut bf_prim = 0u128;
            for mask in 0u64..(1u64 << k_t) {
                if mask.count_ones() == m_t {
                    let prod = (c_t as u128) * compute_ca_u128(mask, k_t, m_t, a_t);
                    if prod % (d_t as u128) == 0 {
                        bf_tot += 1;
                        let n0 = prod / (d_t as u128);
                        if gcd_u128(n0, c_t as u128) == 1 && minimal_period_bits(mask, k_t) == k_t {
                            bf_prim += 1;
                        }
                    }
                }
            }
            assert_eq!(dp_res.total_n0, bf_tot, "tot mismatch a={a_t} ({k_t},{m_t}) c={c_t}");
            assert_eq!(dp_res.double_primitive_n0, bf_prim, "dbl_prim mismatch a={a_t} ({k_t},{m_t}) c={c_t}");
        }
    }

    #[test]
    #[should_panic(expected = "pin_v0=true requires d=")]
    fn test_pin_v0_rejects_non_divisor() {
        mitm_count_zero_u64(10, 6, 3, 7, true, 1);
    }

    #[test]
    fn test_mod_inv_and_factor_64() {
        assert_eq!(mod_inv_u64(6, 59), Some(10));
        assert_eq!(mod_inv_u64(6, 15), None);
        let f = factor_u64(118_901_334_075_361);
        assert_eq!(f, vec![(118_901_334_075_361, 1)]);
        // 517135 = 5 * 59 * 1753
        assert_eq!(factor_u64(517_135), vec![(5, 1), (59, 1), (1753, 1)]);
    }
}
