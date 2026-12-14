//! H010: 3-Adic Spine-Folded Syracuse Transfer Law, L^2/KL Drift, and Nilpotent Inverse Subtrees.
//!
//! Zero external dependencies (`std` + `collatz-core` only).

use std::collections::BTreeMap;
use std::time::Instant;

use collatz_core::{inv2_pow_mod_pow3_u128, pow3_u64, pow_mod_u128};

const MOD_3_4: usize = 81;
const MOD_3_10: usize = 59_049;

/// Neumaier-Kahan compensated summation accumulator.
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

/// Block-729 two-level Neumaier-Kahan compensated summation for up to 3^17 terms.
#[derive(Clone, Copy, Debug, Default)]
pub struct Block729NeumaierSum {
    outer: NeumaierSum,
    inner: NeumaierSum,
    count: usize,
}

impl Block729NeumaierSum {
    #[inline]
    pub fn add(&mut self, x: f64) {
        self.inner.add(x);
        self.count += 1;
        if self.count == 729 {
            self.outer.add(self.inner.total());
            self.inner = NeumaierSum::default();
            self.count = 0;
        }
    }

    #[inline]
    pub fn total(mut self) -> f64 {
        if self.count > 0 {
            self.outer.add(self.inner.total());
        }
        self.outer.total()
    }
}

/// Return `y * 2^(-1) mod m` for odd modulus `m`.
#[inline]
pub fn half_mod(y: u64, m: u64) -> u64 {
    debug_assert!(m % 2 == 1 && y < m);
    if (y & 1) == 0 {
        y >> 1
    } else {
        (((y as u128) + (m as u128)) >> 1) as u64
    }
}

/// Return `4^(-1) mod m` for odd modulus `m = 3^r` (`r >= 1`).
#[inline]
pub fn inv4_mod(m: u64) -> u64 {
    debug_assert!(m >= 3 && m % 2 == 1);
    inv2_pow_mod_pow3_u128(2, m as u128) as u64
}

/// First inverse Syracuse branch `c_0(y)` for `3 \nmid y`.
#[inline]
pub fn c0_branch(y: u64) -> u64 {
    match y % 3 {
        1 => ((4u128 * (y as u128) - 1) / 3) as u64,
        2 => ((2u128 * (y as u128) - 1) / 3) as u64,
        _ => panic!("Dead leaf y={y} divisible by 3 has no odd inverse branch"),
    }
}

/// Lookup `pi_r(y)` from compact `h_r` storage (`h_r[q] = pi_r(3q + 1)`), for `n_mod = 3^r >= 3`.
#[inline]
pub fn pi_from_h(h: &[f64], n_mod: u64, y: u64) -> f64 {
    debug_assert!(n_mod >= 3 && n_mod.is_multiple_of(3));
    debug_assert!(y < n_mod);
    match y % 3 {
        0 => 0.0,
        1 => h[(y / 3) as usize],
        _ => 2.0 * h[(half_mod(y, n_mod) / 3) as usize],
    }
}

#[inline]
fn lookup_prev(h_prev: &[f64], n_prev: u64, y: u64) -> f64 {
    if n_prev == 1 {
        debug_assert_eq!(y, 0);
        1.0
    } else {
        pi_from_h(h_prev, n_prev, y)
    }
}

/// Exact single Syracuse step `S(x) = (3x + 1) / 2^{v_2(3x + 1)}` using `u128` to prevent overflow.
#[inline]
pub fn step_syracuse(x: u64) -> u64 {
    let z = 3u128 * (x as u128) + 1;
    (z >> z.trailing_zeros()) as u64
}

/// Component 1 record for transfer level `r`.
#[derive(Clone, Debug)]
pub struct TransferLevelRecord {
    pub r: u32,
    pub m_size: u64,
    pub n_size: u64,
    pub min_density: f64,
    pub min_y: u64,
    pub alpha_eff: f64,
    pub max_density: f64,
    pub max_y: u64,
    pub max_over_pow32: f64,
    pub pi_minus_one: f64,
    pub l_r: f64,
    pub delta_l_direct: f64,
    pub delta_l_diff: f64,
    pub delta2_l: f64,
    pub l3_root: f64,
    pub h3: f64,
    pub d_kl: f64,
    pub d_kl_units: f64,
    pub r_delta_d_kl: f64,
    pub sum_err: f64,
    pub marginal_max_err: f64,
    pub l2_identity_err: f64,
    pub wall_ms: f64,
}

/// Output of Component 1 (`r = 1..=r_max`).
#[derive(Clone, Debug)]
pub struct TransferSweepOutput {
    pub levels: Vec<TransferLevelRecord>,
    pub saved_h: BTreeMap<u32, Vec<f64>>,
    pub peak_ram_est_bytes: u64,
}

fn compute_marginal_max_err(
    h_r: &[f64],
    h_prev: &[f64],
    m_size: u64,
    n_size: u64,
    threads: usize,
) -> f64 {
    let w = threads.clamp(1, 8);
    if w == 1 || n_size < 10_000 {
        let mut max_err = 0.0_f64;
        for y in 0..n_size {
            let s = pi_from_h(h_r, m_size, y)
                + pi_from_h(h_r, m_size, y + n_size)
                + pi_from_h(h_r, m_size, y + 2 * n_size);
            let p = pi_from_h(h_prev, n_size, y);
            let err = (s - p).abs();
            if err > max_err {
                max_err = err;
            }
        }
        return max_err;
    }

    let chunk = n_size.div_ceil(w as u64);
    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(w);
        for tid in 0..w {
            let start = (tid as u64) * chunk;
            if start >= n_size {
                break;
            }
            let end = (start + chunk).min(n_size);
            handles.push(scope.spawn(move || {
                let mut local_max = 0.0_f64;
                for y in start..end {
                    let s = pi_from_h(h_r, m_size, y)
                        + pi_from_h(h_r, m_size, y + n_size)
                        + pi_from_h(h_r, m_size, y + 2 * n_size);
                    let p = pi_from_h(h_prev, n_size, y);
                    let err = (s - p).abs();
                    if err > local_max {
                        local_max = err;
                    }
                }
                local_max
            }));
        }
        let mut max_err = 0.0_f64;
        for h in handles {
            let local_max = h.join().expect("marginal_max_err worker panicked");
            if local_max > max_err {
                max_err = local_max;
            }
        }
        max_err
    })
}

/// Run Component 1 (`r = 1..=r_max`) using compact `h_r` storage and backward contracting sweep.
pub fn run_transfer_sweep(r_max: u32, save_rs: &[u32], threads: usize) -> TransferSweepOutput {
    assert!((1..=18).contains(&r_max), "r_max must be in 1..=18");
    let ln3 = 3.0_f64.ln();
    let ln2 = std::f64::consts::LN_2;
    let inv_ln3 = 1.0 / ln3;
    let log3_three_halves = 1.5_f64.ln() * inv_ln3;

    let mut h_prev: Vec<f64> = vec![1.0];
    let mut prev_l = 1.0_f64;
    let mut prev_delta_l_direct = 0.0_f64;
    let mut prev_d_kl = 0.0_f64;
    let mut peak_ram_est_bytes = 0u64;

    let mut levels = Vec::with_capacity(r_max as usize);
    let mut saved_h = BTreeMap::new();

    for r in 1..=r_max {
        let t0 = Instant::now();
        let m_size = pow3_u64(r);
        let n_size = pow3_u64(r - 1);
        let inv4 = inv4_mod(m_size);

        // Pass 1: Backward Horner for g_0 over min(N, 64) terms (4^-64 < 3e-39).
        let lim = (n_size as usize).min(64);
        let mut cur = pow_mod_u128(4, (lim - 1) as u64, m_size as u128) as u64;
        let mut acc = 0.0_f64;
        for _ in 0..lim {
            let c0 = c0_branch(cur);
            let a_t = 0.25 * lookup_prev(&h_prev, n_size, c0 % n_size);
            acc = a_t + 0.25 * acc;
            cur = ((cur as u128 * inv4 as u128) % (m_size as u128)) as u64;
        }
        let denom = if n_size < 64 {
            1.0 - 4.0_f64.powi(-(n_size as i32))
        } else {
            1.0
        };
        let g_0 = acc / denom;

        // Pass 2: Backward cyclic sweep k = N-1 down to 1, then k = 0.
        let mut h_r = vec![0.0_f64; n_size as usize];
        h_r[0] = g_0;

        let working_bytes = ((h_prev.len() + h_r.len()) * std::mem::size_of::<f64>()) as u64;
        if working_bytes > peak_ram_est_bytes {
            peak_ram_est_bytes = working_bytes;
        }

        let mut sum_g = Block729NeumaierSum::default();
        let mut sum_g2 = Block729NeumaierSum::default();
        let mut sum_g3 = Block729NeumaierSum::default();
        let mut sum_g_lng = Block729NeumaierSum::default();
        let mut sum_a_gnext = Block729NeumaierSum::default();

        let mut min_g = f64::INFINITY;
        let mut min_g_y = 0u64;
        let mut max_g = -1.0_f64;
        let mut max_g_y = 0u64;

        let mut g_next = g_0;
        let mut cur_k = inv4;
        for _ in 1..n_size {
            let c0 = c0_branch(cur_k);
            let a_k = 0.25 * lookup_prev(&h_prev, n_size, c0 % n_size);
            let g_k = a_k + 0.25 * g_next;
            h_r[((cur_k - 1) / 3) as usize] = g_k;

            sum_g.add(g_k);
            let g2 = g_k * g_k;
            sum_g2.add(g2);
            sum_g3.add(g2 * g_k);
            sum_g_lng.add(g_k * g_k.ln());
            sum_a_gnext.add(a_k * g_next);

            if g_k < min_g {
                min_g = g_k;
                min_g_y = cur_k;
            }
            if g_k > max_g {
                max_g = g_k;
                max_g_y = cur_k;
            }

            g_next = g_k;
            cur_k = ((cur_k as u128 * inv4 as u128) % (m_size as u128)) as u64;
        }

        // Handle k = 0 (cur_k == 1, g_{(0+1) % N} == g_next).
        let a_0 = 0.25 * lookup_prev(&h_prev, n_size, 1 % n_size);
        sum_g.add(g_0);
        let g0_sq = g_0 * g_0;
        sum_g2.add(g0_sq);
        sum_g3.add(g0_sq * g_0);
        sum_g_lng.add(g_0 * g_0.ln());
        sum_a_gnext.add(a_0 * g_next);
        if g_0 < min_g {
            min_g = g_0;
            min_g_y = 1;
        }
        if g_0 > max_g {
            max_g = g_0;
            max_g_y = 1;
        }

        let sg = sum_g.total();
        let sg2 = sum_g2.total();
        let sg3 = sum_g3.total();
        let sg_lng = sum_g_lng.total();
        let sag = sum_a_gnext.total();

        let sum_err = (3.0 * sg - 1.0).abs();
        let marginal_max_err = if r == 1 {
            0.0
        } else {
            compute_marginal_max_err(&h_r, &h_prev, m_size, n_size, threads)
        };

        let m_f = m_size as f64;
        let n_f = n_size as f64;
        let min_density = m_f * min_g;
        let min_y = min_g_y;
        let max_density = m_f * 2.0 * max_g;
        let max_y = (2 * max_g_y) % m_size;
        let alpha_eff = -(min_density.ln() * inv_ln3) / (r as f64);
        let max_over_pow32 = max_density / 1.5_f64.powi(r as i32);
        let pi_minus_one = pi_from_h(&h_r, m_size, m_size - 1);

        let l_r = 5.0 * m_f * sg2;
        let delta_l_direct = 8.0 * n_f * sag;
        let delta_l_diff = l_r - prev_l;
        let l2_identity_err = (delta_l_diff - delta_l_direct).abs();
        let delta2_l = if r == 1 {
            0.0
        } else {
            delta_l_direct - prev_delta_l_direct
        };

        let l3_root = (9.0 * m_f * m_f * sg3).powf(1.0 / (r as f64));
        let h3 = -(3.0 * sg_lng + 2.0 * ln2 * sg) * inv_ln3;
        let d_kl = (r as f64) - h3;
        let d_kl_units = d_kl - log3_three_halves;
        let r_delta_d_kl = (r as f64) * (d_kl - prev_d_kl);

        let wall_ms = t0.elapsed().as_secs_f64() * 1_000.0;
        levels.push(TransferLevelRecord {
            r,
            m_size,
            n_size,
            min_density,
            min_y,
            alpha_eff,
            max_density,
            max_y,
            max_over_pow32,
            pi_minus_one,
            l_r,
            delta_l_direct,
            delta_l_diff,
            delta2_l,
            l3_root,
            h3,
            d_kl,
            d_kl_units,
            r_delta_d_kl,
            sum_err,
            marginal_max_err,
            l2_identity_err,
            wall_ms,
        });

        if save_rs.contains(&r) {
            saved_h.insert(r, h_r.clone());
        }

        prev_l = l_r;
        prev_delta_l_direct = delta_l_direct;
        prev_d_kl = d_kl;
        h_prev = h_r;
    }

    TransferSweepOutput {
        levels,
        saved_h,
        peak_ram_est_bytes,
    }
}

/// Component 2 record for deterministic window `[X, 3X)` at modulus `3^r` and step horizon `k`.
#[derive(Clone, Debug)]
pub struct DeterministicWindowRecord {
    pub exp: u32,
    pub x: u64,
    pub three_x: u64,
    pub total_odd: u64,
    pub r: u32,
    pub k: u32,
    pub unabsorbed_total: u64,
    pub absorbed_total: u64,
    pub abs_frac: f64,
    pub count_minus_one: u64,
    pub count_min_y: u64,
    pub min_y: u64,
    pub l1_err: f64,
    pub rat_minus_one: f64,
    pub l2_rat: f64,
    pub min_rat: f64,
    pub wall_ms: f64,
}

/// Raw multi-horizon residue counts (`k in {4, 6, 8, 10, 12}`) from a single `[X, 3X)` sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawSweepBuckets {
    pub c4: Vec<u64>,
    pub c6: Vec<u64>,
    pub c8: Vec<u64>,
    pub c10: Vec<u64>,
    pub c12: Vec<u64>,
}

impl RawSweepBuckets {
    fn new() -> Self {
        Self {
            c4: vec![0u64; MOD_3_4],
            c6: vec![0u64; MOD_3_10],
            c8: vec![0u64; MOD_3_10],
            c10: vec![0u64; MOD_3_10],
            c12: vec![0u64; MOD_3_10],
        }
    }

    fn merge_from(&mut self, other: &Self) {
        for (a, &b) in self.c4.iter_mut().zip(other.c4.iter()) {
            *a += b;
        }
        for (a, &b) in self.c6.iter_mut().zip(other.c6.iter()) {
            *a += b;
        }
        for (a, &b) in self.c8.iter_mut().zip(other.c8.iter()) {
            *a += b;
        }
        for (a, &b) in self.c10.iter_mut().zip(other.c10.iter()) {
            *a += b;
        }
        for (a, &b) in self.c12.iter_mut().zip(other.c12.iter()) {
            *a += b;
        }
    }
}

fn sweep_range_into(x_base: u64, idx_start: u64, idx_end: u64, b: &mut RawSweepBuckets) {
    let mut m = x_base + 2 * idx_start + 1;
    for _ in idx_start..idx_end {
        if m > 1 {
            let mut x = m;
            for step in 1..=12u32 {
                x = step_syracuse(x);
                if x <= 1 {
                    break;
                }
                match step {
                    4 => b.c4[(x % (MOD_3_4 as u64)) as usize] += 1,
                    6 => b.c6[(x % (MOD_3_10 as u64)) as usize] += 1,
                    8 => b.c8[(x % (MOD_3_10 as u64)) as usize] += 1,
                    10 => b.c10[(x % (MOD_3_10 as u64)) as usize] += 1,
                    12 => b.c12[(x % (MOD_3_10 as u64)) as usize] += 1,
                    _ => {}
                }
            }
        }
        m += 2;
    }
}

/// Sweep odd integers in `[X, 3X)` once for horizons `k in {4, 6, 8, 10, 12}` in parallel.
pub fn sweep_window_raw(x_start: u64, threads: usize) -> RawSweepBuckets {
    assert!(
        x_start >= 2 && x_start.is_multiple_of(2),
        "X must be even and >= 2"
    );
    let total_odd = x_start;
    let w = threads.clamp(1, 8);

    if w == 1 || total_odd < 4_096 {
        let mut buckets = RawSweepBuckets::new();
        sweep_range_into(x_start, 0, total_odd, &mut buckets);
        return buckets;
    }

    let chunk = total_odd.div_ceil(w as u64);
    let partials: Vec<RawSweepBuckets> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(w);
        for tid in 0..w {
            let start = (tid as u64) * chunk;
            if start >= total_odd {
                break;
            }
            let end = (start + chunk).min(total_odd);
            handles.push(scope.spawn(move || {
                let mut local = RawSweepBuckets::new();
                sweep_range_into(x_start, start, end, &mut local);
                local
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().expect("deterministic sweep worker panicked"))
            .collect()
    });

    let mut total = RawSweepBuckets::new();
    for p in &partials {
        total.merge_from(p);
    }
    total
}

/// Fold a count vector mod `3^k_mod` down to `3^r` and evaluate error metrics against `h_r`.
#[allow(clippy::too_many_arguments)]
pub fn evaluate_folded_window(
    exp: u32,
    x_start: u64,
    r: u32,
    k: u32,
    raw_counts: &[u64],
    h_r: &[f64],
    level: &TransferLevelRecord,
    wall_ms: f64,
) -> DeterministicWindowRecord {
    let m_u64 = pow3_u64(r);
    let m = m_u64 as usize;
    let three_x = 3 * x_start;
    let total_odd = x_start;

    let mut counts = vec![0u64; m];
    if raw_counts.len() == m {
        counts.copy_from_slice(raw_counts);
    } else {
        debug_assert_eq!(raw_counts.len() % m, 0);
        for (idx, &cnt) in raw_counts.iter().enumerate() {
            counts[idx % m] += cnt;
        }
    }

    let unabsorbed_total: u64 = counts.iter().sum();
    let absorbed_total = total_odd - unabsorbed_total;
    let abs_frac = (absorbed_total as f64) / (total_odd as f64);

    let count_minus_one = counts[m - 1];
    let min_y = level.min_y;
    let count_min_y = counts[min_y as usize];

    if unabsorbed_total == 0 {
        return DeterministicWindowRecord {
            exp,
            x: x_start,
            three_x,
            total_odd,
            r,
            k,
            unabsorbed_total,
            absorbed_total,
            abs_frac,
            count_minus_one,
            count_min_y,
            min_y,
            l1_err: 0.0,
            rat_minus_one: 0.0,
            l2_rat: 0.0,
            min_rat: 0.0,
            wall_ms,
        };
    }

    let inv_tot = 1.0 / (unabsorbed_total as f64);
    let mut l1_sum = NeumaierSum::default();
    let mut sum_sq: u128 = 0;
    for (b, &cnt) in counts.iter().enumerate() {
        let emp = (cnt as f64) * inv_tot;
        let theor = pi_from_h(h_r, m_u64, b as u64);
        l1_sum.add((emp - theor).abs());
        sum_sq += (cnt as u128) * (cnt as u128);
    }

    let pi_minus_one = pi_from_h(h_r, m_u64, m_u64 - 1);
    let pi_min_y = pi_from_h(h_r, m_u64, min_y);
    let rat_minus_one = ((count_minus_one as f64) * inv_tot) / pi_minus_one;
    let min_rat = ((count_min_y as f64) * inv_tot) / pi_min_y;
    let l_hat = (m as f64) * (sum_sq as f64) * inv_tot * inv_tot;
    let l2_rat = l_hat / level.l_r;

    DeterministicWindowRecord {
        exp,
        x: x_start,
        three_x,
        total_odd,
        r,
        k,
        unabsorbed_total,
        absorbed_total,
        abs_frac,
        count_minus_one,
        count_min_y,
        min_y,
        l1_err: l1_sum.total(),
        rat_minus_one,
        l2_rat,
        min_rat,
        wall_ms,
    }
}

/// Run Component 2 across `exps` for `(r, k) in {(4,4),(4,6),(6,6),(6,8),(8,8),(8,10),(10,10),(10,12)}`.
pub fn run_deterministic_windows(
    exps: &[u32],
    transfer: &TransferSweepOutput,
    threads: usize,
) -> Vec<DeterministicWindowRecord> {
    let mut records = Vec::with_capacity(exps.len() * 8);
    let by_r: BTreeMap<u32, &TransferLevelRecord> =
        transfer.levels.iter().map(|lvl| (lvl.r, lvl)).collect();

    for &exp in exps {
        let t0 = Instant::now();
        let x_start = 1u64 << exp;
        let raw = sweep_window_raw(x_start, threads);
        let sweep_ms = t0.elapsed().as_secs_f64() * 1_000.0;

        let pairs: &[(u32, u32, &[u64])] = &[
            (4, 4, &raw.c4),
            (4, 6, &raw.c6),
            (6, 6, &raw.c6),
            (6, 8, &raw.c8),
            (8, 8, &raw.c8),
            (8, 10, &raw.c10),
            (10, 10, &raw.c10),
            (10, 12, &raw.c12),
        ];

        for &(r, k, raw) in pairs {
            let h_r = transfer
                .saved_h
                .get(&r)
                .unwrap_or_else(|| panic!("Missing saved h_{r}"));
            let lvl = by_r[&r];
            records.push(evaluate_folded_window(
                exp, x_start, r, k, raw, h_r, lvl, sweep_ms,
            ));
        }
    }

    records.sort_by_key(|w| (w.exp, w.r, w.k));
    records
}

#[cfg(test)]
mod tests {
    use super::*;

    fn brute_force_window(x_start: u64, r: u32, k: u32) -> (u64, u64, Vec<u64>) {
        let m = pow3_u64(r) as usize;
        let mut counts = vec![0u64; m];
        let mut unabsorbed = 0u64;
        let mut absorbed = 0u64;
        let mut v = x_start | 1;
        while v < 3 * x_start {
            let mut x = v;
            let mut ok = true;
            for _ in 0..k {
                if x <= 1 {
                    ok = false;
                    break;
                }
                x = step_syracuse(x);
                if x <= 1 {
                    ok = false;
                    break;
                }
            }
            if ok {
                counts[(x as usize) % m] += 1;
                unabsorbed += 1;
            } else {
                absorbed += 1;
            }
            v += 2;
        }
        (unabsorbed, absorbed, counts)
    }

    #[test]
    fn test_half_mod_and_inv4_mod() {
        for r in 1..=8 {
            let m = pow3_u64(r);
            let inv4 = inv4_mod(m);
            assert_eq!((4u128 * (inv4 as u128)) % (m as u128), 1);
            for y in 0..m.min(300) {
                let h = half_mod(y, m);
                assert!(h < m);
                assert_eq!((2u128 * (h as u128)) % (m as u128), y as u128);
            }
        }
    }

    #[test]
    fn test_exact_witnesses_r1_and_r2() {
        let out = run_transfer_sweep(4, &[1, 2, 3, 4], 2);
        let l1 = &out.levels[0];
        let l2 = &out.levels[1];

        assert_eq!(l1.m_size, 3);
        assert_eq!(l1.n_size, 1);
        assert!((l1.l_r - 5.0 / 3.0).abs() < 1e-15);
        assert!((l1.delta_l_direct - 2.0 / 3.0).abs() < 1e-15);
        assert!((l1.min_density - 1.0).abs() < 1e-15);
        assert_eq!(l1.min_y, 1);
        assert!((l1.max_density - 2.0).abs() < 1e-15);
        assert_eq!(l1.max_y, 2);
        assert!(l1.sum_err < 1e-15);
        assert!(l1.marginal_max_err == 0.0);
        assert!(l1.l2_identity_err < 1e-15);

        assert_eq!(l2.m_size, 9);
        assert_eq!(l2.n_size, 3);
        assert!((l2.l_r - 15.0 / 7.0).abs() < 1e-15);
        assert!((l2.delta_l_direct - 10.0 / 21.0).abs() < 1e-15);
        assert_eq!(l2.min_y, 7);
        assert!((l2.min_density - 2.0 / 7.0).abs() < 1e-15);
        assert_eq!(l2.max_y, 8);
        assert!((l2.max_density - 22.0 / 7.0).abs() < 1e-15);

        // Verify 63 * pi_2 == [0, 8, 16, 0, 11, 4, 0, 2, 22].
        let expected_63 = [0u64, 8, 16, 0, 11, 4, 0, 2, 22];
        let h2 = &out.saved_h[&2];
        for (y, &exp_num) in expected_63.iter().enumerate() {
            let val = pi_from_h(h2, 9, y as u64);
            assert!(
                (63.0 * val - (exp_num as f64)).abs() < 1e-13,
                "y={y}: {val}"
            );
        }

        // Verify min/max across all y in 0..M for r = 1..=4 (sanity check on 1 mod 3 vs 2 mod 3).
        for lvl in &out.levels {
            assert!(lvl.sum_err < 1e-14);
            assert!(lvl.marginal_max_err < 1e-14);
            assert!(lvl.l2_identity_err < 1e-14);
            let h = &out.saved_h[&lvl.r];
            let mut brute_min = f64::INFINITY;
            let mut brute_max = -1.0_f64;
            for y in 0..lvl.m_size {
                if y % 3 == 0 {
                    continue;
                }
                let d = (lvl.m_size as f64) * pi_from_h(h, lvl.m_size, y);
                if d < brute_min {
                    brute_min = d;
                }
                if d > brute_max {
                    brute_max = d;
                }
            }
            assert!((brute_min - lvl.min_density).abs() < 1e-14);
            assert!((brute_max - lvl.max_density).abs() < 1e-14);
        }
    }

    #[test]
    fn test_small_window_16_48_brute_force_parity() {
        let out = run_transfer_sweep(10, &[4, 6, 8, 10], 2);
        let by_r: BTreeMap<u32, &TransferLevelRecord> =
            out.levels.iter().map(|l| (l.r, l)).collect();

        let raw = sweep_window_raw(16, 1);
        let cases: &[(u32, u32, &[u64])] = &[
            (4, 4, &raw.c4),
            (4, 6, &raw.c6),
            (6, 6, &raw.c6),
            (6, 8, &raw.c8),
            (8, 8, &raw.c8),
            (8, 10, &raw.c10),
            (10, 10, &raw.c10),
            (10, 12, &raw.c12),
        ];

        for &(r, k, raw) in cases {
            let (bf_unabs, bf_abs, bf_counts) = brute_force_window(16, r, k);
            let rec = evaluate_folded_window(4, 16, r, k, raw, &out.saved_h[&r], by_r[&r], 0.0);
            assert_eq!(rec.unabsorbed_total, bf_unabs, "r={r}, k={k}");
            assert_eq!(rec.absorbed_total, bf_abs, "r={r}, k={k}");
            assert_eq!(rec.count_minus_one, bf_counts[pow3_u64(r) as usize - 1]);
            assert_eq!(rec.count_min_y, bf_counts[rec.min_y as usize]);
        }
    }

    #[test]
    fn test_thread_parity_window_4096() {
        let r1 = sweep_window_raw(4096, 1);
        let r4 = sweep_window_raw(4096, 4);
        assert_eq!(r1, r4);

        // Also check brute-force parity on X=4096 for (r=6, k=8).
        let (bf_unabs, bf_abs, bf_counts) = brute_force_window(4096, 6, 8);
        let m6 = pow3_u64(6) as usize;
        let mut folded = vec![0u64; m6];
        for (i, &cnt) in r4.c8.iter().enumerate() {
            folded[i % m6] += cnt;
        }
        assert_eq!(folded, bf_counts);
        assert_eq!(folded.iter().sum::<u64>(), bf_unabs);
        assert_eq!(4096 - bf_unabs, bf_abs);
    }
}
