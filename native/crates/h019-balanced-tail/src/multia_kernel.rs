//! Sub-engine `H019-a` (`multia_kernel_sweeps`): Exact `[0]`-Anchored Multi-`A` Surrogate
//! for `SparseWordKernelQ`.
//!
//! Evaluates the `[0]`-anchored family `W_d = {[0]} · B_{d-1}` (`b = d - 1 >= 2`, word `w = 0 :: v`,
//! gaps `g_r >= 1`, `A = S(v) in [max(b, ceil(b/rho - b^0.6)), floor(b/rho + b^0.6)]`) across
//! `multiA_block_only` and `multiA_left_ballot` modes, computing exact `max_{y, z}` over ALL
//! `(y, z) in Z/q^(d+m)Z x Z/q^mZ` via exact `2^{-A} mod q^m` residue bucketing, `u128`/`f64`
//! Backward Horner Compact DP, `< 2^53` integer exactness assertions, and 0-ULP thread determinism.

use std::collections::BTreeMap;
use std::mem::size_of;
use std::thread;

use crate::math::{
    assert_exact_f64_count, binom_u128, h_geom, half_mod_odd_u64, inv_pow2_mod_odd,
    is_non_wieferich, pow_u64, rho_crit_q, sigma_rho, NeumaierSum,
};

/// Word constraint family for `H019-a`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MultiAMode {
    BlockOnly,
    LeftBallot,
}

impl MultiAMode {
    pub const ALL: [Self; 2] = [Self::BlockOnly, Self::LeftBallot];

    pub fn as_str(self) -> &'static str {
        match self {
            Self::BlockOnly => "multiA_block_only",
            Self::LeftBallot => "multiA_left_ballot",
        }
    }
}

/// Arithmetic precision mode for `H019-a` slice DP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Precision {
    U128,
    F64,
}

impl Precision {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::U128 => "u128",
            Self::F64 => "f64",
        }
    }
}

/// Single `(q, precision, d, m, sub75_only)` sweep specification.
#[derive(Clone, Copy, Debug)]
pub struct MultiASpec {
    pub q: u64,
    pub precision: Precision,
    pub d: u32,
    pub m: u32,
    pub sub75_only: bool,
}

/// Full production `H019-a` sweep grid (158 records across `q in {5, 7, 11}`, `m in {0, 1, 2}`).
pub fn full_multia_specs() -> Vec<MultiASpec> {
    let mut specs = Vec::new();

    // q = 5: m = 0 (d = 3..=10: u128 <= 9, f64 = 10),
    //        m = 1 (d = 3..=10: u128 <= 8, f64 = 9, 10),
    //        m = 2 (sub75 only, d = 6..=9: u128 = 6, 7, f64 = 8, 9).
    for d in 3..=10 {
        specs.push(MultiASpec {
            q: 5,
            precision: if d <= 9 {
                Precision::U128
            } else {
                Precision::F64
            },
            d,
            m: 0,
            sub75_only: false,
        });
    }
    for d in 3..=10 {
        specs.push(MultiASpec {
            q: 5,
            precision: if d <= 8 {
                Precision::U128
            } else {
                Precision::F64
            },
            d,
            m: 1,
            sub75_only: false,
        });
    }
    for d in 6..=9 {
        specs.push(MultiASpec {
            q: 5,
            precision: if d <= 7 {
                Precision::U128
            } else {
                Precision::F64
            },
            d,
            m: 2,
            sub75_only: true,
        });
    }

    // q = 7: m = 0 (d = 3..=8: u128 <= 7, f64 = 8),
    //        m = 1 (d = 3..=8: u128 <= 6, f64 = 7, 8),
    //        m = 2 (sub75 only, d = 6..=7: u128 = 6, f64 = 7).
    for d in 3..=8 {
        specs.push(MultiASpec {
            q: 7,
            precision: if d <= 7 {
                Precision::U128
            } else {
                Precision::F64
            },
            d,
            m: 0,
            sub75_only: false,
        });
    }
    for d in 3..=8 {
        specs.push(MultiASpec {
            q: 7,
            precision: if d <= 6 {
                Precision::U128
            } else {
                Precision::F64
            },
            d,
            m: 1,
            sub75_only: false,
        });
    }
    for d in 6..=7 {
        specs.push(MultiASpec {
            q: 7,
            precision: if d == 6 {
                Precision::U128
            } else {
                Precision::F64
            },
            d,
            m: 2,
            sub75_only: true,
        });
    }

    // q = 11: m = 0 (d = 3..=6: u128),
    //         m = 1 (d = 3..=6: u128 <= 5, f64 = 6),
    //         m = 2 (sub75 only, d = 6: f64).
    for d in 3..=6 {
        specs.push(MultiASpec {
            q: 11,
            precision: Precision::U128,
            d,
            m: 0,
            sub75_only: false,
        });
    }
    for d in 3..=6 {
        specs.push(MultiASpec {
            q: 11,
            precision: if d <= 5 {
                Precision::U128
            } else {
                Precision::F64
            },
            d,
            m: 1,
            sub75_only: false,
        });
    }
    specs.push(MultiASpec {
        q: 11,
        precision: Precision::F64,
        d: 6,
        m: 2,
        sub75_only: true,
    });

    specs
}

/// Quick verification `H019-a` sweep grid (covers all 3 primes, `m in {0, 1, 2}`, `u128` + `f64`).
pub fn quick_multia_specs() -> Vec<MultiASpec> {
    vec![
        MultiASpec {
            q: 5,
            precision: Precision::U128,
            d: 4,
            m: 0,
            sub75_only: false,
        },
        MultiASpec {
            q: 5,
            precision: Precision::U128,
            d: 4,
            m: 1,
            sub75_only: false,
        },
        MultiASpec {
            q: 5,
            precision: Precision::F64,
            d: 5,
            m: 1,
            sub75_only: false,
        },
        MultiASpec {
            q: 5,
            precision: Precision::U128,
            d: 6,
            m: 2,
            sub75_only: true,
        },
        MultiASpec {
            q: 7,
            precision: Precision::U128,
            d: 4,
            m: 0,
            sub75_only: false,
        },
        MultiASpec {
            q: 7,
            precision: Precision::F64,
            d: 4,
            m: 1,
            sub75_only: false,
        },
        MultiASpec {
            q: 11,
            precision: Precision::U128,
            d: 3,
            m: 0,
            sub75_only: false,
        },
        MultiASpec {
            q: 11,
            precision: Precision::F64,
            d: 4,
            m: 1,
            sub75_only: false,
        },
    ]
}

/// Complete output record for one `H019-a` sweep point.
#[derive(Clone, Debug)]
pub struct MultiAKernelRecord {
    pub q: u64,
    pub regime: &'static str,
    pub mode: &'static str,
    pub precision: &'static str,
    pub d: u32,
    pub b: u32,
    pub m: u32,
    pub rho: f64,
    pub h_geom: f64,
    pub entropy_excess_ratio: f64,
    pub in_entropy_window: bool,
    pub anchor_factor_q_rho: f64,
    pub active_coset_frac: f64,
    pub a_lo: usize,
    pub a_hi: usize,
    pub n_a_slices: usize,
    pub n_c_buckets: usize,
    pub total_words_exact: Option<u128>,
    pub total_words: f64,
    pub max_slice_cnt_exact: Option<u128>,
    pub max_slice_cnt: f64,
    pub kept_mass_w: f64,
    pub k_multi_max: f64,
    pub k_multi_z0: f64,
    pub r_z: f64,
    pub k_single_max: f64,
    pub r_stack: f64,
    pub k_concrete_multi: f64,
    pub ratio_multi_over_concrete: f64,
    pub e2_multi_z0: f64,
}

/// Balanced block sum window `A_block = [max(b, ceil(b/rho - b^0.6)), floor(b/rho + b^0.6)]`.
#[inline]
pub fn block_sum_range(b: u32, rho: f64) -> (usize, usize) {
    assert!(b >= 2, "H019-a requires b = d - 1 >= 2, got {b}");
    let bf = b as f64;
    let center = bf / rho;
    let rad = bf.powf(0.6);
    let a_lo = (b as usize).max((center - rad).max(0.0).ceil() as usize);
    let a_hi = (center + rad).floor() as usize;
    (a_lo, a_hi)
}

/// Scale-invariant left-prefix ballot half-width `0.75 * sigma_rho * sqrt(t) * ln(max(b, 2))`.
#[inline]
pub fn multia_left_ballot_delta(b: u32, t: usize, rho: f64) -> f64 {
    let sig = sigma_rho(rho);
    let log_b = (b.max(2) as f64).ln();
    0.75 * sig * (t as f64).sqrt() * log_b
}

/// Compute allowed left-prefix partial sums `S_t` for `t = 1..=b` for a fixed slice sum `a_total`.
pub fn build_allowed_partial_sums(
    b: u32,
    a_total: usize,
    rho: f64,
    mode: MultiAMode,
) -> Vec<Vec<usize>> {
    let b_usize = b as usize;
    assert!(b_usize >= 2 && a_total >= b_usize);
    let mut allowed = vec![Vec::new(); b_usize + 1];

    match mode {
        MultiAMode::BlockOnly => {
            allowed[b_usize] = vec![a_total];
            for (t, slot) in allowed.iter_mut().enumerate().take(b_usize).skip(1) {
                let lo = t;
                let hi = a_total - (b_usize - t);
                *slot = (lo..=hi).collect();
            }
        }
        MultiAMode::LeftBallot => {
            let delta_b = multia_left_ballot_delta(b, b_usize, rho);
            if ((a_total as f64) - (b_usize as f64) / rho).abs() <= delta_b {
                allowed[b_usize] = vec![a_total];
            } else {
                return allowed;
            }
            for (t, slot) in allowed.iter_mut().enumerate().take(b_usize).skip(1) {
                let lo = t;
                let hi = a_total - (b_usize - t);
                let center = (t as f64) / rho;
                let tol = multia_left_ballot_delta(b, t, rho);
                *slot = (lo..=hi)
                    .filter(|&s| ((s as f64) - center).abs() <= tol)
                    .collect();
            }
        }
    }
    allowed
}

/// Precompute `inv2[s] = 2^{-s} mod m0` for `s in 0..=a_max`.
fn build_inv2_table(a_max: usize, m0: u64) -> Vec<u64> {
    let mut inv2 = vec![0u64; a_max + 1];
    inv2[0] = 1 % m0;
    for s in 1..=a_max {
        inv2[s] = half_mod_odd_u64(inv2[s - 1], m0);
    }
    inv2
}

/// Precompute for each `(i_new, r)` the smallest `idx_old` with `s_old[idx_old] > s_new[i_new]`
/// and `r_of_s[s_old[idx_old]] == r`.
fn build_first_ge_table(
    s_new_list: &[usize],
    s_old_list: &[usize],
    r_of_s: &[usize],
    q_usize: usize,
) -> Vec<Vec<Option<usize>>> {
    let mut table = vec![vec![None; q_usize]; s_new_list.len()];
    for (i_new, &s_new) in s_new_list.iter().enumerate() {
        for (idx_old, &s_old) in s_old_list.iter().enumerate() {
            if s_old > s_new {
                let r = r_of_s[s_old];
                if table[i_new][r].is_none() {
                    table[i_new][r] = Some(idx_old);
                }
            }
        }
    }
    table
}

/// Exact `u128` Backward Horner Compact DP for one slice `A = a_total` of length `b >= 2`
/// on modulus `m0 = q^(b + m)`, writing into active-only `(d0 in 1..q, d1 in 0..q)` buckets
/// (`slice_buckets` of length `(q - 1) * q * m2`) and accumulating `word_prob_v * cnt` into `w_dst`.
/// Returns `(slice_total_words, slice_max_cnt, dp_peak_bytes)`.
#[allow(clippy::too_many_arguments)]
fn run_slice_u128_into_w(
    q: u64,
    b: u32,
    m: u32,
    a_total: usize,
    rho: f64,
    mode: MultiAMode,
    word_prob_v: f64,
    inv2_m0: &[u64],
    r_of_s: &[usize],
    slice_buckets: &mut [u128],
    w_dst: &mut [f64],
    threads: usize,
) -> (u128, u128, usize) {
    let q_usize = q as usize;
    let b_usize = b as usize;
    let t_count = threads.clamp(1, 8);
    let m0 = pow_u64(q, b + m);
    let m2 = pow_u64(q, b + m - 2) as usize;
    let n_active = (q_usize - 1) * q_usize;
    debug_assert_eq!(slice_buckets.len(), n_active * m2);
    debug_assert_eq!(w_dst.len(), n_active * m2);

    let allowed = build_allowed_partial_sums(b, a_total, rho, mode);
    if allowed.iter().skip(1).any(Vec::is_empty) {
        return (0, 0, 0);
    }

    // Step k = b - 1 initialization: M_b = q^m, single state S_b = A.
    let m_b = pow_u64(q, m) as usize;
    let m_bm1 = pow_u64(q, m + 1);
    let inv_a = (inv2_m0[a_total] % m_bm1) as usize;
    let v_b = inv_a / q_usize;
    let mut curr: Vec<Vec<u128>> = vec![vec![0u128; m_b]];
    curr[0][v_b] = 1;
    let mut dp_peak_bytes = m_b * size_of::<u128>();

    // Backward transitions k = b - 1 down to 2.
    for k in (2..b_usize).rev() {
        let m_next_len = pow_u64(q, (b_usize - k) as u32 + m) as usize;
        let m_prev_len = m_next_len / q_usize;
        let m_km1 = pow_u64(q, (b_usize - k + 1) as u32 + m);

        let s_old_list = &allowed[k + 1];
        let s_new_list = &allowed[k];

        for r in 1..q_usize {
            let rows_r: Vec<usize> = s_old_list
                .iter()
                .enumerate()
                .filter_map(|(idx, &s)| (r_of_s[s] == r).then_some(idx))
                .collect();
            if rows_r.len() >= 2 {
                for pos in (0..rows_r.len() - 1).rev() {
                    let lo_idx = rows_r[pos];
                    let hi_idx = rows_r[pos + 1];
                    let (left, right) = curr.split_at_mut(hi_idx);
                    let dst = &mut left[lo_idx];
                    let src = &right[0];
                    for (d_val, &s_val) in dst.iter_mut().zip(src.iter()) {
                        *d_val = d_val
                            .checked_add(s_val)
                            .expect("u128 overflow in H019-a suffix sum");
                    }
                }
            }
        }

        let first_ge = build_first_ge_table(s_new_list, s_old_list, r_of_s, q_usize);
        let shift_q_new: Vec<usize> = s_new_list
            .iter()
            .map(|&s| ((inv2_m0[s] % m_km1) as usize) / q_usize)
            .collect();

        let mut next: Vec<Vec<u128>> = (0..s_new_list.len())
            .map(|_| vec![0u128; m_next_len])
            .collect();
        let live_bytes = (curr.len() * m_prev_len + next.len() * m_next_len) * size_of::<u128>();
        dp_peak_bytes = dp_peak_bytes.max(live_bytes);

        let workers = t_count.min(s_new_list.len().max(1));
        let chunk_rows = s_new_list.len().div_ceil(workers);
        let curr_ref = &curr;
        let first_ge_ref = &first_ge;
        let shift_q_ref = &shift_q_new;

        thread::scope(|scope| {
            for (tid, next_chunk) in next.chunks_mut(chunk_rows).enumerate() {
                let row_start = tid * chunk_rows;
                scope.spawn(move || {
                    for (off, dst_row) in next_chunk.iter_mut().enumerate() {
                        let i_new = row_start + off;
                        let sq = shift_q_ref[i_new];
                        for (r, src_opt) in first_ge_ref[i_new].iter().enumerate().skip(1) {
                            let Some(src_idx) = *src_opt else {
                                continue;
                            };
                            let src_row = &curr_ref[src_idx];
                            let base = (sq + r) % m_next_len;
                            let base_r = base % q_usize;
                            let base_v = base / q_usize;
                            let split = m_prev_len - base_v;
                            let mut dst_pos = base;
                            for &val in &src_row[..split] {
                                dst_row[dst_pos] = val;
                                dst_pos += q_usize;
                            }
                            let mut dst_pos = base_r;
                            for &val in &src_row[split..] {
                                dst_row[dst_pos] = val;
                                dst_pos += q_usize;
                            }
                        }
                    }
                });
            }
        });

        curr = next;
    }

    // Final transition k = 1 -> 0 into active (d0 in 1..q, d1 in 0..q) buckets.
    let s_old_list = &allowed[2];
    let s1_list = &allowed[1];

    for r in 1..q_usize {
        let rows_r: Vec<usize> = s_old_list
            .iter()
            .enumerate()
            .filter_map(|(idx, &s)| (r_of_s[s] == r).then_some(idx))
            .collect();
        if rows_r.len() >= 2 {
            for pos in (0..rows_r.len() - 1).rev() {
                let lo_idx = rows_r[pos];
                let hi_idx = rows_r[pos + 1];
                let (left, right) = curr.split_at_mut(hi_idx);
                let dst = &mut left[lo_idx];
                let src = &right[0];
                for (d_val, &s_val) in dst.iter_mut().zip(src.iter()) {
                    *d_val = d_val
                        .checked_add(s_val)
                        .expect("u128 overflow in H019-a final suffix sum");
                }
            }
        }
    }

    let first_ge_s1 = build_first_ge_table(s1_list, s_old_list, r_of_s, q_usize);
    let mut s1_by_d0: Vec<Vec<(usize, usize)>> = vec![Vec::new(); q_usize];
    for (i_s1, &s1) in s1_list.iter().enumerate() {
        let inv = (inv2_m0[s1] % m0) as usize;
        let d0 = inv % q_usize;
        let shift_q = inv / q_usize;
        s1_by_d0[d0].push((i_s1, shift_q));
    }

    dp_peak_bytes = dp_peak_bytes.max(curr.len() * m2 * size_of::<u128>());
    slice_buckets.fill(0);

    let mut partials = vec![(0u128, 0u128); n_active];
    let workers = t_count.min(n_active);
    let buckets_per_worker = n_active.div_ceil(workers);
    let curr_ref = &curr;
    let first_ge_ref = &first_ge_s1;
    let s1_by_d0_ref = &s1_by_d0;

    thread::scope(|scope| {
        for (tid, ((b_slice, w_slice), p_slice)) in slice_buckets
            .chunks_mut(buckets_per_worker * m2)
            .zip(w_dst.chunks_mut(buckets_per_worker * m2))
            .zip(partials.chunks_mut(buckets_per_worker))
            .enumerate()
        {
            let ab_start = tid * buckets_per_worker;
            scope.spawn(move || {
                for (off, ((bucket, w_bkt), partial_slot)) in b_slice
                    .chunks_mut(m2)
                    .zip(w_slice.chunks_mut(m2))
                    .zip(p_slice.iter_mut())
                    .enumerate()
                {
                    let ab = ab_start + off;
                    let d0 = ab / q_usize + 1;
                    let d1 = ab % q_usize;
                    for &(i_s1, shift_q) in &s1_by_d0_ref[d0] {
                        let r2 = (d1 + q_usize - (shift_q % q_usize)) % q_usize;
                        if r2 == 0 {
                            continue;
                        }
                        let Some(src_idx) = first_ge_ref[i_s1][r2] else {
                            continue;
                        };
                        let shift_q2 = ((shift_q + r2) / q_usize) % m2;
                        let split = m2 - shift_q2;
                        let src_row = &curr_ref[src_idx];
                        for i in 0..split {
                            bucket[shift_q2 + i] = bucket[shift_q2 + i]
                                .checked_add(src_row[i])
                                .expect("u128 overflow accumulating H019-a bucket");
                        }
                        for i in 0..shift_q2 {
                            bucket[i] = bucket[i]
                                .checked_add(src_row[split + i])
                                .expect("u128 overflow accumulating H019-a bucket");
                        }
                    }

                    let mut b_sum = 0u128;
                    let mut b_max = 0u128;
                    for (&c, w_val) in bucket.iter().zip(w_bkt.iter_mut()) {
                        if c > 0 {
                            b_sum = b_sum.checked_add(c).expect("u128 overflow in slice total");
                            if c > b_max {
                                b_max = c;
                            }
                            *w_val += (c as f64) * word_prob_v;
                        }
                    }
                    *partial_slot = (b_sum, b_max);
                }
            });
        }
    });

    let mut slice_total = 0u128;
    let mut slice_max = 0u128;
    for (b_sum, b_max) in partials {
        slice_total = slice_total
            .checked_add(b_sum)
            .expect("u128 overflow merging slice total");
        slice_max = slice_max.max(b_max);
    }

    if mode == MultiAMode::BlockOnly {
        let expected = binom_u128(a_total - 1, b_usize - 1);
        assert_eq!(
            slice_total, expected,
            "H019-a block_only slice total mismatch for q={q}, b={b}, m={m}, A={a_total}"
        );
    }

    (slice_total, slice_max, dp_peak_bytes)
}

/// Extended `f64` Backward Horner Compact DP for one slice `A = a_total` of length `b >= 2`
/// on modulus `m0 = q^(b + m)`, asserting `< 2^53` integer exactness on every count.
/// Returns `(slice_total_words, slice_max_cnt, dp_peak_bytes)`.
#[allow(clippy::too_many_arguments)]
fn run_slice_f64_into_w(
    q: u64,
    b: u32,
    m: u32,
    a_total: usize,
    rho: f64,
    mode: MultiAMode,
    word_prob_v: f64,
    inv2_m0: &[u64],
    r_of_s: &[usize],
    slice_buckets: &mut [f64],
    w_dst: &mut [f64],
    threads: usize,
) -> (f64, f64, usize) {
    let q_usize = q as usize;
    let b_usize = b as usize;
    let t_count = threads.clamp(1, 8);
    let m0 = pow_u64(q, b + m);
    let m2 = pow_u64(q, b + m - 2) as usize;
    let n_active = (q_usize - 1) * q_usize;
    debug_assert_eq!(slice_buckets.len(), n_active * m2);
    debug_assert_eq!(w_dst.len(), n_active * m2);

    let allowed = build_allowed_partial_sums(b, a_total, rho, mode);
    if allowed.iter().skip(1).any(Vec::is_empty) {
        return (0.0, 0.0, 0);
    }

    let m_b = pow_u64(q, m) as usize;
    let m_bm1 = pow_u64(q, m + 1);
    let inv_a = (inv2_m0[a_total] % m_bm1) as usize;
    let v_b = inv_a / q_usize;
    let mut curr: Vec<Vec<f64>> = vec![vec![0.0_f64; m_b]];
    curr[0][v_b] = 1.0;
    let mut dp_peak_bytes = m_b * size_of::<f64>();

    for k in (2..b_usize).rev() {
        let m_next_len = pow_u64(q, (b_usize - k) as u32 + m) as usize;
        let m_prev_len = m_next_len / q_usize;
        let m_km1 = pow_u64(q, (b_usize - k + 1) as u32 + m);

        let s_old_list = &allowed[k + 1];
        let s_new_list = &allowed[k];

        for r in 1..q_usize {
            let rows_r: Vec<usize> = s_old_list
                .iter()
                .enumerate()
                .filter_map(|(idx, &s)| (r_of_s[s] == r).then_some(idx))
                .collect();
            if rows_r.len() >= 2 {
                for pos in (0..rows_r.len() - 1).rev() {
                    let lo_idx = rows_r[pos];
                    let hi_idx = rows_r[pos + 1];
                    let (left, right) = curr.split_at_mut(hi_idx);
                    let dst = &mut left[lo_idx];
                    let src = &right[0];
                    let mut row_max = 0.0_f64;
                    for (d_val, &s_val) in dst.iter_mut().zip(src.iter()) {
                        let v = *d_val + s_val;
                        *d_val = v;
                        if v > row_max {
                            row_max = v;
                        }
                    }
                    assert_exact_f64_count(row_max, "H019-a f64 suffix sum");
                }
            }
        }

        let first_ge = build_first_ge_table(s_new_list, s_old_list, r_of_s, q_usize);
        let shift_q_new: Vec<usize> = s_new_list
            .iter()
            .map(|&s| ((inv2_m0[s] % m_km1) as usize) / q_usize)
            .collect();

        let mut next: Vec<Vec<f64>> = (0..s_new_list.len())
            .map(|_| vec![0.0_f64; m_next_len])
            .collect();
        let live_bytes = (curr.len() * m_prev_len + next.len() * m_next_len) * size_of::<f64>();
        dp_peak_bytes = dp_peak_bytes.max(live_bytes);

        let workers = t_count.min(s_new_list.len().max(1));
        let chunk_rows = s_new_list.len().div_ceil(workers);
        let curr_ref = &curr;
        let first_ge_ref = &first_ge;
        let shift_q_ref = &shift_q_new;

        thread::scope(|scope| {
            for (tid, next_chunk) in next.chunks_mut(chunk_rows).enumerate() {
                let row_start = tid * chunk_rows;
                scope.spawn(move || {
                    for (off, dst_row) in next_chunk.iter_mut().enumerate() {
                        let i_new = row_start + off;
                        let sq = shift_q_ref[i_new];
                        for (r, src_opt) in first_ge_ref[i_new].iter().enumerate().skip(1) {
                            let Some(src_idx) = *src_opt else {
                                continue;
                            };
                            let src_row = &curr_ref[src_idx];
                            let base = (sq + r) % m_next_len;
                            let base_r = base % q_usize;
                            let base_v = base / q_usize;
                            let split = m_prev_len - base_v;
                            let mut dst_pos = base;
                            for &val in &src_row[..split] {
                                dst_row[dst_pos] = val;
                                dst_pos += q_usize;
                            }
                            let mut dst_pos = base_r;
                            for &val in &src_row[split..] {
                                dst_row[dst_pos] = val;
                                dst_pos += q_usize;
                            }
                        }
                    }
                });
            }
        });

        curr = next;
    }

    let s_old_list = &allowed[2];
    let s1_list = &allowed[1];

    for r in 1..q_usize {
        let rows_r: Vec<usize> = s_old_list
            .iter()
            .enumerate()
            .filter_map(|(idx, &s)| (r_of_s[s] == r).then_some(idx))
            .collect();
        if rows_r.len() >= 2 {
            for pos in (0..rows_r.len() - 1).rev() {
                let lo_idx = rows_r[pos];
                let hi_idx = rows_r[pos + 1];
                let (left, right) = curr.split_at_mut(hi_idx);
                let dst = &mut left[lo_idx];
                let src = &right[0];
                let mut row_max = 0.0_f64;
                for (d_val, &s_val) in dst.iter_mut().zip(src.iter()) {
                    let v = *d_val + s_val;
                    *d_val = v;
                    if v > row_max {
                        row_max = v;
                    }
                }
                assert_exact_f64_count(row_max, "H019-a f64 final suffix sum");
            }
        }
    }

    let first_ge_s1 = build_first_ge_table(s1_list, s_old_list, r_of_s, q_usize);
    let mut s1_by_d0: Vec<Vec<(usize, usize)>> = vec![Vec::new(); q_usize];
    for (i_s1, &s1) in s1_list.iter().enumerate() {
        let inv = (inv2_m0[s1] % m0) as usize;
        let d0 = inv % q_usize;
        let shift_q = inv / q_usize;
        s1_by_d0[d0].push((i_s1, shift_q));
    }

    dp_peak_bytes = dp_peak_bytes.max(curr.len() * m2 * size_of::<f64>());
    slice_buckets.fill(0.0);

    let mut partials = vec![(NeumaierSum::new(), 0.0_f64); n_active];
    let workers = t_count.min(n_active);
    let buckets_per_worker = n_active.div_ceil(workers);
    let curr_ref = &curr;
    let first_ge_ref = &first_ge_s1;
    let s1_by_d0_ref = &s1_by_d0;

    thread::scope(|scope| {
        for (tid, ((b_slice, w_slice), p_slice)) in slice_buckets
            .chunks_mut(buckets_per_worker * m2)
            .zip(w_dst.chunks_mut(buckets_per_worker * m2))
            .zip(partials.chunks_mut(buckets_per_worker))
            .enumerate()
        {
            let ab_start = tid * buckets_per_worker;
            scope.spawn(move || {
                for (off, ((bucket, w_bkt), partial_slot)) in b_slice
                    .chunks_mut(m2)
                    .zip(w_slice.chunks_mut(m2))
                    .zip(p_slice.iter_mut())
                    .enumerate()
                {
                    let ab = ab_start + off;
                    let d0 = ab / q_usize + 1;
                    let d1 = ab % q_usize;
                    for &(i_s1, shift_q) in &s1_by_d0_ref[d0] {
                        let r2 = (d1 + q_usize - (shift_q % q_usize)) % q_usize;
                        if r2 == 0 {
                            continue;
                        }
                        let Some(src_idx) = first_ge_ref[i_s1][r2] else {
                            continue;
                        };
                        let shift_q2 = ((shift_q + r2) / q_usize) % m2;
                        let split = m2 - shift_q2;
                        let src_row = &curr_ref[src_idx];
                        for i in 0..split {
                            bucket[shift_q2 + i] += src_row[i];
                        }
                        for i in 0..shift_q2 {
                            bucket[i] += src_row[split + i];
                        }
                    }

                    let mut b_sum = NeumaierSum::new();
                    let mut b_max = 0.0_f64;
                    for (&c, w_val) in bucket.iter().zip(w_bkt.iter_mut()) {
                        if c > 0.0 {
                            b_sum.add(c);
                            if c > b_max {
                                b_max = c;
                            }
                            *w_val += c * word_prob_v;
                        }
                    }
                    assert_exact_f64_count(b_max, "H019-a f64 bucket cell");
                    *partial_slot = (b_sum, b_max);
                }
            });
        }
    });

    let mut total_sum = NeumaierSum::new();
    let mut slice_max = 0.0_f64;
    for (b_sum, b_max) in partials {
        total_sum.merge(b_sum);
        slice_max = slice_max.max(b_max);
    }
    let slice_total = total_sum.total();
    assert_exact_f64_count(slice_total, "H019-a f64 slice_total");
    assert_exact_f64_count(slice_max, "H019-a f64 slice_max");

    if mode == MultiAMode::BlockOnly {
        let expected = binom_u128(a_total - 1, b_usize - 1);
        assert_eq!(
            slice_total as u128, expected,
            "H019-a f64 block_only slice total mismatch for q={q}, b={b}, m={m}, A={a_total}"
        );
    }

    (slice_total, slice_max, dp_peak_bytes)
}

/// Core `H019-a` evaluator with configurable exact IEEE-754 branch-and-bound pruning
/// (pruning can be toggled in unit tests to confirm bit-for-bit identity).
#[allow(clippy::too_many_arguments)]
fn evaluate_multia_kernel_point_impl(
    q: u64,
    regime: &'static str,
    rho: f64,
    mode: MultiAMode,
    precision: Precision,
    d: u32,
    m: u32,
    threads: usize,
    enable_prune: bool,
) -> (MultiAKernelRecord, usize) {
    assert!(
        is_non_wieferich(q),
        "q={q} must be a non-Wieferich odd prime >= 5"
    );
    assert!(d >= 3, "H019-a requires d >= 3 (b = d - 1 >= 2), got {d}");
    let b = d - 1;
    let q_usize = q as usize;
    let t_count = threads.clamp(1, 8);

    let (a_lo, a_hi) = block_sum_range(b, rho);
    assert!(
        a_lo <= a_hi,
        "Empty A_block for q={q}, b={b}, rho={rho}: [{a_lo}, {a_hi}]"
    );
    let n_a_slices = a_hi - a_lo + 1;

    let log_q = (q as f64).ln();
    let h_val = h_geom(rho);
    let entropy_excess_ratio = (h_val - log_q) / log_q;
    let in_entropy_window = (m as f64) <= entropy_excess_ratio * (d as f64);

    let q_m = pow_u64(q, m) as usize;
    let m0 = pow_u64(q, b + m);
    let m2 = pow_u64(q, b + m - 2) as usize;
    let w0_len = pow_u64(q, b - 2) as usize;
    debug_assert_eq!(m2, w0_len * q_m);
    let n_active = (q_usize - 1) * q_usize;

    // Canonical bucket assignment by c = 2^{-A} mod q^m (sorted ascending by c).
    let mut c_map: BTreeMap<u64, usize> = BTreeMap::new();
    let mut slice_c_vals = Vec::with_capacity(n_a_slices);
    for a_val in a_lo..=a_hi {
        let c = if m == 0 {
            0u64
        } else {
            inv_pow2_mod_odd(a_val as u64, q_m as u128) as u64
        };
        slice_c_vals.push(c);
        c_map.entry(c).or_insert(0);
    }
    let mut c_values: Vec<u64> = Vec::with_capacity(c_map.len());
    for (idx, (&c, slot)) in c_map.iter_mut().enumerate() {
        *slot = idx;
        c_values.push(c);
    }
    let n_c = c_values.len();

    let inv2_m0 = build_inv2_table(a_hi, m0);
    let r_of_s: Vec<usize> = inv2_m0.iter().map(|&v| (v % q) as usize).collect();

    let mut w_buckets: Vec<Vec<f64>> = (0..n_c).map(|_| vec![0.0_f64; n_active * m2]).collect();
    let w_bytes = n_c * n_active * m2 * size_of::<f64>();
    let mut peak_vec_bytes = w_bytes;

    let q_pow_bm = pow_u64(q, b + m) as f64;
    let q_pow_dm = pow_u64(q, d + m) as f64;
    let anchor_factor_q_rho = (q as f64) * rho;
    let active_coset_frac = 1.0 / (q as f64);

    let mut total_words_u128 = 0u128;
    let mut max_slice_cnt_u128 = 0u128;
    let mut total_words_f64_sum = NeumaierSum::new();
    let mut max_slice_cnt_f64 = 0.0_f64;
    let mut mass_b_sum = NeumaierSum::new();
    let mut k_single_max = 0.0_f64;
    let mut k_concrete_sum = NeumaierSum::new();

    match precision {
        Precision::U128 => {
            let mut slice_buf = vec![0u128; n_active * m2];
            let buf_bytes = slice_buf.len() * size_of::<u128>();
            peak_vec_bytes = peak_vec_bytes.max(w_bytes + buf_bytes);

            for (s_idx, a_val) in (a_lo..=a_hi).enumerate() {
                let c_idx = c_map[&slice_c_vals[s_idx]];
                let a_minus_b = (a_val - b as usize) as i32;
                let word_prob_v = rho.powi(b as i32) * (1.0 - rho).powi(a_minus_b);

                let (sl_tot, sl_max, dp_bytes) = run_slice_u128_into_w(
                    q,
                    b,
                    m,
                    a_val,
                    rho,
                    mode,
                    word_prob_v,
                    &inv2_m0,
                    &r_of_s,
                    &mut slice_buf,
                    &mut w_buckets[c_idx],
                    t_count,
                );
                peak_vec_bytes = peak_vec_bytes.max(w_bytes + buf_bytes + dp_bytes);

                total_words_u128 = total_words_u128
                    .checked_add(sl_tot)
                    .expect("u128 overflow in total_words");
                max_slice_cnt_u128 = max_slice_cnt_u128.max(sl_max);
                mass_b_sum.add((sl_tot as f64) * word_prob_v);
                let k_single = anchor_factor_q_rho * q_pow_bm * word_prob_v * (sl_max as f64);
                if k_single > k_single_max {
                    k_single_max = k_single;
                }
                let k_conc = (2.0 * rho).powi(d as i32) * (2.0 * (1.0 - rho)).powi(a_minus_b)
                    + q_pow_dm * rho.powi(d as i32) * (1.0 - rho).powi(a_minus_b);
                k_concrete_sum.add(k_conc);
            }
        }
        Precision::F64 => {
            let mut slice_buf = vec![0.0_f64; n_active * m2];
            let buf_bytes = slice_buf.len() * size_of::<f64>();
            peak_vec_bytes = peak_vec_bytes.max(w_bytes + buf_bytes);

            for (s_idx, a_val) in (a_lo..=a_hi).enumerate() {
                let c_idx = c_map[&slice_c_vals[s_idx]];
                let a_minus_b = (a_val - b as usize) as i32;
                let word_prob_v = rho.powi(b as i32) * (1.0 - rho).powi(a_minus_b);

                let (sl_tot, sl_max, dp_bytes) = run_slice_f64_into_w(
                    q,
                    b,
                    m,
                    a_val,
                    rho,
                    mode,
                    word_prob_v,
                    &inv2_m0,
                    &r_of_s,
                    &mut slice_buf,
                    &mut w_buckets[c_idx],
                    t_count,
                );
                peak_vec_bytes = peak_vec_bytes.max(w_bytes + buf_bytes + dp_bytes);

                total_words_f64_sum.add(sl_tot);
                max_slice_cnt_f64 = max_slice_cnt_f64.max(sl_max);
                mass_b_sum.add(sl_tot * word_prob_v);
                let k_single = anchor_factor_q_rho * q_pow_bm * word_prob_v * sl_max;
                if k_single > k_single_max {
                    k_single_max = k_single;
                }
                let k_conc = (2.0 * rho).powi(d as i32) * (2.0 * (1.0 - rho)).powi(a_minus_b)
                    + q_pow_dm * rho.powi(d as i32) * (1.0 - rho).powi(a_minus_b);
                k_concrete_sum.add(k_conc);
            }
        }
    }

    // Pass 1 (z = 0): exact max_prob_b_z0 and sum_sq_prob_b_z0 (0-ULP deterministic across threads).
    let mut z0_partials = vec![(0.0_f64, NeumaierSum::new()); n_active];
    let workers = t_count.min(n_active);
    let buckets_per_worker = n_active.div_ceil(workers);
    let w_ref = &w_buckets;

    thread::scope(|scope| {
        for (tid, p_slice) in z0_partials.chunks_mut(buckets_per_worker).enumerate() {
            let ab_start = tid * buckets_per_worker;
            scope.spawn(move || {
                for (off, slot) in p_slice.iter_mut().enumerate() {
                    let ab = ab_start + off;
                    let base = ab * m2;
                    let mut b_max = 0.0_f64;
                    let mut b_sq = NeumaierSum::new();
                    for w in 0..m2 {
                        let idx = base + w;
                        let mut p = 0.0_f64;
                        for w_c in w_ref.iter() {
                            p += w_c[idx];
                        }
                        if p > 0.0 {
                            if p > b_max {
                                b_max = p;
                            }
                            b_sq.add(p * p);
                        }
                    }
                    *slot = (b_max, b_sq);
                }
            });
        }
    });

    let mut max_prob_b_z0 = 0.0_f64;
    let mut sum_sq_prob_b_z0 = NeumaierSum::new();
    for (b_max, b_sq) in z0_partials {
        if b_max > max_prob_b_z0 {
            max_prob_b_z0 = b_max;
        }
        sum_sq_prob_b_z0.merge(b_sq);
    }

    // Pass 2 (m >= 1, z in 1..q^m): exact max_{y0, y1, z} with IEEE-754 monotone upper-bound pruning.
    let mut max_prob_b_max = max_prob_b_z0;
    if q_m > 1 && n_c > 1 {
        let mut shifts: Vec<Vec<usize>> = Vec::with_capacity(q_m - 1);
        for z in 1..q_m {
            let row: Vec<usize> = c_values.iter().map(|&c| ((c as usize) * z) % q_m).collect();
            shifts.push(row);
        }

        let mut z_max_partials = vec![0.0_f64; n_active];
        let shifts_ref = &shifts;

        thread::scope(|scope| {
            for (tid, p_slice) in z_max_partials.chunks_mut(buckets_per_worker).enumerate() {
                let ab_start = tid * buckets_per_worker;
                scope.spawn(move || {
                    let mut local = vec![0.0_f64; n_c * q_m];
                    let mut row_nonzero = vec![false; n_c];
                    let mut acc = vec![0.0_f64; q_m];

                    for (off, slot) in p_slice.iter_mut().enumerate() {
                        let ab = ab_start + off;
                        let base = ab * m2;
                        let mut b_best = max_prob_b_z0;

                        for w0 in 0..w0_len {
                            let mut u_bound = 0.0_f64;
                            for c_idx in 0..n_c {
                                let src = &w_ref[c_idx];
                                let dst_row = &mut local[c_idx * q_m..(c_idx + 1) * q_m];
                                let mut rm = 0.0_f64;
                                for r1 in 0..q_m {
                                    let val = src[base + w0 + r1 * w0_len];
                                    dst_row[r1] = val;
                                    if val > rm {
                                        rm = val;
                                    }
                                }
                                row_nonzero[c_idx] = rm > 0.0;
                                u_bound += rm;
                            }

                            if enable_prune && u_bound <= max_prob_b_z0 {
                                continue;
                            }

                            for sh_row in shifts_ref.iter() {
                                acc.fill(0.0);
                                for c_idx in 0..n_c {
                                    if !row_nonzero[c_idx] {
                                        continue;
                                    }
                                    let shift = sh_row[c_idx];
                                    let split = q_m - shift;
                                    let row = &local[c_idx * q_m..(c_idx + 1) * q_m];
                                    for i in 0..split {
                                        acc[shift + i] += row[i];
                                    }
                                    for i in 0..shift {
                                        acc[i] += row[split + i];
                                    }
                                }
                                for &v in &acc {
                                    if v > b_best {
                                        b_best = v;
                                    }
                                }
                            }
                        }

                        *slot = b_best;
                    }
                });
            }
        });

        for v in z_max_partials {
            if v > max_prob_b_max {
                max_prob_b_max = v;
            }
        }
    }

    let (total_words_exact, total_words, max_slice_cnt_exact, max_slice_cnt) = match precision {
        Precision::U128 => (
            Some(total_words_u128),
            total_words_u128 as f64,
            Some(max_slice_cnt_u128),
            max_slice_cnt_u128 as f64,
        ),
        Precision::F64 => {
            let tot = total_words_f64_sum.total();
            assert_exact_f64_count(tot, "H019-a f64 total_words");
            assert_exact_f64_count(max_slice_cnt_f64, "H019-a f64 max_slice_cnt");
            (None, tot, None, max_slice_cnt_f64)
        }
    };

    let kept_mass_w = rho * mass_b_sum.total();
    let k_multi_max = anchor_factor_q_rho * q_pow_bm * max_prob_b_max;
    let k_multi_z0 = anchor_factor_q_rho * q_pow_bm * max_prob_b_z0;
    let r_z = if k_multi_z0 > 0.0 {
        k_multi_max / k_multi_z0
    } else {
        0.0
    };
    let r_stack = if k_single_max > 0.0 {
        k_multi_max / k_single_max
    } else {
        0.0
    };
    let k_concrete_multi = k_concrete_sum.total();
    let ratio_multi_over_concrete = if k_concrete_multi > 0.0 {
        k_multi_max / k_concrete_multi
    } else {
        0.0
    };
    let e2_multi_z0 = q_pow_dm * rho * rho * sum_sq_prob_b_z0.total();

    (
        MultiAKernelRecord {
            q,
            regime,
            mode: mode.as_str(),
            precision: precision.as_str(),
            d,
            b,
            m,
            rho,
            h_geom: h_val,
            entropy_excess_ratio,
            in_entropy_window,
            anchor_factor_q_rho,
            active_coset_frac,
            a_lo,
            a_hi,
            n_a_slices,
            n_c_buckets: n_c,
            total_words_exact,
            total_words,
            max_slice_cnt_exact,
            max_slice_cnt,
            kept_mass_w,
            k_multi_max,
            k_multi_z0,
            r_z,
            k_single_max,
            r_stack,
            k_concrete_multi,
            ratio_multi_over_concrete,
            e2_multi_z0,
        },
        peak_vec_bytes,
    )
}

/// Evaluate a single `H019-a` sweep point and return `(MultiAKernelRecord, peak_vec_bytes)`.
#[allow(clippy::too_many_arguments)]
pub fn evaluate_multia_kernel_point(
    q: u64,
    regime: &'static str,
    rho: f64,
    mode: MultiAMode,
    precision: Precision,
    d: u32,
    m: u32,
    threads: usize,
) -> (MultiAKernelRecord, usize) {
    evaluate_multia_kernel_point_impl(q, regime, rho, mode, precision, d, m, threads, true)
}

/// Run the full or quick `H019-a` sweep list across regimes and both modes.
pub fn run_multia_kernel_sweeps(
    specs: &[MultiASpec],
    threads: usize,
) -> (Vec<MultiAKernelRecord>, usize) {
    let threads = threads.clamp(1, 8);
    let mut records = Vec::with_capacity(specs.len() * 4);
    let mut peak_vec_bytes = 0usize;

    for &spec in specs {
        let rho_c = rho_crit_q(spec.q as f64);
        let regimes: &[(&'static str, f64)] = if spec.sub75_only {
            &[("sub75", 0.75 * rho_c)]
        } else {
            &[("sub75", 0.75 * rho_c), ("crit", rho_c)]
        };
        for &(regime, rho) in regimes {
            for mode in MultiAMode::ALL {
                let (rec, bytes) = evaluate_multia_kernel_point(
                    spec.q,
                    regime,
                    rho,
                    mode,
                    spec.precision,
                    spec.d,
                    spec.m,
                    threads,
                );
                peak_vec_bytes = peak_vec_bytes.max(bytes);
                records.push(rec);
            }
        }
    }

    (records, peak_vec_bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use collatz_core::mul_mod_u128;

    /// Independent brute-force evaluator directly implementing Lean's `wordStepZMod` and
    /// `familyKernelMassZMod` over ALL `(y, z) in Z/q^(d+m)Z x Z/q^mZ` for `W_d = {[0]} · B_{d-1}`.
    struct BruteForceMultiA {
        total_words: u128,
        max_slice_cnt: u128,
        kept_mass_w: f64,
        k_multi_max: f64,
        k_multi_z0: f64,
        k_single_max: f64,
        e2_multi_z0: f64,
    }

    fn brute_force_multia_anchored(
        q: u64,
        d: u32,
        m: u32,
        rho: f64,
        mode: MultiAMode,
    ) -> BruteForceMultiA {
        let b = d - 1;
        let (a_lo, a_hi) = block_sum_range(b, rho);
        let mod_dm = pow_u64(q, d + m);
        let mod_m = pow_u64(q, m);
        let mod_dm_128 = mod_dm as u128;

        // Precompute q^r mod q^(d+m) for r = 0..d and 2^{-s} mod q^(d+m) for s = 0..=(a_hi + 1).
        let mut q_pows = vec![1u128; d as usize];
        for r in 1..(d as usize) {
            q_pows[r] = (q_pows[r - 1] * (q as u128)) % mod_dm_128;
        }
        let q_pow_d = (q_pows[d as usize - 1] * (q as u128)) % mod_dm_128;
        let mut inv2 = vec![0u128; a_hi + 2];
        for (s, slot) in inv2.iter_mut().enumerate() {
            *slot = inv_pow2_mod_odd(s as u64, mod_dm_128);
        }

        // Accumulate exact kernel probability table `prob_w[y * mod_m + z]` over ALL (y, z),
        // where `wordStepZMod q (0 :: v) m y = some z` iff
        // `y = Phi_{d+m}(0 :: v) + q^d * 2^{-(1 + S(v))} * z (mod q^(d+m))`.
        let mut prob_w = vec![0.0_f64; (mod_dm * mod_m) as usize];
        let mut total_words = 0u128;
        let mut max_slice_cnt = 0u128;
        let mut kept_mass_w = 0.0_f64;
        let mut k_single_max = 0.0_f64;

        for a_val in a_lo..=a_hi {
            if mode == MultiAMode::LeftBallot {
                let tol = multia_left_ballot_delta(b, b as usize, rho);
                if ((a_val as f64) - (b as f64) / rho).abs() > tol {
                    continue;
                }
            }
            let mut slice_cnt_z0 = vec![0u128; mod_dm as usize];
            let word_prob_w = rho.powi(d as i32) * (1.0 - rho).powi((a_val - b as usize) as i32);

            #[allow(clippy::too_many_arguments)]
            fn dfs_v(
                t: usize,
                b: usize,
                a_val: usize,
                prev_s: usize,
                acc_phi_w: u128,
                mod_dm_128: u128,
                rho: f64,
                mode: MultiAMode,
                q_pows: &[u128],
                inv2: &[u128],
                slice_cnt_z0: &mut [u128],
            ) {
                if t == b {
                    let s_w = 1 + a_val;
                    let term = mul_mod_u128(q_pows[b], inv2[s_w], mod_dm_128);
                    let y_z0 = ((acc_phi_w + term) % mod_dm_128) as usize;
                    slice_cnt_z0[y_z0] += 1;
                    return;
                }
                let lo = prev_s + 1;
                let hi = a_val - (b - t);
                let center = (t as f64) / rho;
                let tol = multia_left_ballot_delta(b as u32, t, rho);
                for s in lo..=hi {
                    if mode == MultiAMode::LeftBallot && ((s as f64) - center).abs() > tol {
                        continue;
                    }
                    let s_w = 1 + s;
                    let term = mul_mod_u128(q_pows[t], inv2[s_w], mod_dm_128);
                    let next_phi = (acc_phi_w + term) % mod_dm_128;
                    dfs_v(
                        t + 1,
                        b,
                        a_val,
                        s,
                        next_phi,
                        mod_dm_128,
                        rho,
                        mode,
                        q_pows,
                        inv2,
                        slice_cnt_z0,
                    );
                }
            }

            // Anchored step r = 0 has g_0 = 1 -> S_1(w) = 1 -> term q^0 * 2^{-1}.
            let init_phi_w = inv2[1];
            dfs_v(
                1,
                b as usize,
                a_val,
                0,
                init_phi_w,
                mod_dm_128,
                rho,
                mode,
                &q_pows,
                &inv2,
                &mut slice_cnt_z0,
            );

            let mut sl_tot = 0u128;
            let mut sl_max = 0u128;
            let z_mul = mul_mod_u128(q_pow_d, inv2[1 + a_val], mod_dm_128);
            for (y_z0, &cnt) in slice_cnt_z0.iter().enumerate() {
                if cnt == 0 {
                    continue;
                }
                sl_tot += cnt;
                sl_max = sl_max.max(cnt);
                let w_add = (cnt as f64) * word_prob_w;
                for z in 0..mod_m {
                    let y = (((y_z0 as u128) + mul_mod_u128(z_mul, z as u128, mod_dm_128))
                        % mod_dm_128) as usize;
                    prob_w[y * (mod_m as usize) + (z as usize)] += w_add;
                }
            }
            total_words += sl_tot;
            max_slice_cnt = max_slice_cnt.max(sl_max);
            kept_mass_w += (sl_tot as f64) * word_prob_w;
            let k_sl = (mod_dm as f64) * word_prob_w * (sl_max as f64);
            if k_sl > k_single_max {
                k_single_max = k_sl;
            }
        }

        let mut max_p_all = 0.0_f64;
        let mut max_p_z0 = 0.0_f64;
        let mut sq_z0 = 0.0_f64;
        for y in 0..(mod_dm as usize) {
            let p0 = prob_w[y * (mod_m as usize)];
            if p0 > max_p_z0 {
                max_p_z0 = p0;
            }
            sq_z0 += p0 * p0;
            for z in 0..(mod_m as usize) {
                let p = prob_w[y * (mod_m as usize) + z];
                if p > max_p_all {
                    max_p_all = p;
                }
            }
        }

        BruteForceMultiA {
            total_words,
            max_slice_cnt,
            kept_mass_w,
            k_multi_max: (mod_dm as f64) * max_p_all,
            k_multi_z0: (mod_dm as f64) * max_p_z0,
            k_single_max,
            e2_multi_z0: (mod_dm as f64) * sq_z0,
        }
    }

    #[test]
    fn test_h019a_brute_force_exact_parity_m0_m1_m2() {
        let cases = [
            (5u64, 3u32, 0u32),
            (5u64, 3u32, 1u32),
            (5u64, 4u32, 0u32),
            (5u64, 4u32, 1u32),
            (5u64, 3u32, 2u32),
            (7u64, 3u32, 0u32),
            (7u64, 3u32, 1u32),
            (11u64, 3u32, 0u32),
        ];

        let mut saw_nontrivial_z_alignment = false;
        for (q, d, m) in cases {
            let rho_c = rho_crit_q(q as f64);
            for (regime, rho) in [("sub75", 0.75 * rho_c), ("crit", rho_c)] {
                for mode in MultiAMode::ALL {
                    let bf = brute_force_multia_anchored(q, d, m, rho, mode);
                    let (rec_u, _) = evaluate_multia_kernel_point(
                        q,
                        regime,
                        rho,
                        mode,
                        Precision::U128,
                        d,
                        m,
                        4,
                    );
                    let (rec_f, _) =
                        evaluate_multia_kernel_point(q, regime, rho, mode, Precision::F64, d, m, 4);

                    assert_eq!(rec_u.total_words_exact, Some(bf.total_words));
                    assert_eq!(rec_u.max_slice_cnt_exact, Some(bf.max_slice_cnt));
                    assert_eq!(rec_f.total_words_exact, None);
                    assert_eq!(rec_f.max_slice_cnt_exact, None);
                    assert_eq!(rec_f.total_words as u128, bf.total_words);
                    assert_eq!(rec_f.max_slice_cnt as u128, bf.max_slice_cnt);

                    for (label, got, exp) in [
                        ("kept_mass_w", rec_u.kept_mass_w, bf.kept_mass_w),
                        ("k_multi_max", rec_u.k_multi_max, bf.k_multi_max),
                        ("k_multi_z0", rec_u.k_multi_z0, bf.k_multi_z0),
                        ("k_single_max", rec_u.k_single_max, bf.k_single_max),
                        ("e2_multi_z0", rec_u.e2_multi_z0, bf.e2_multi_z0),
                        ("f64 k_multi_max", rec_f.k_multi_max, bf.k_multi_max),
                        ("f64 k_multi_z0", rec_f.k_multi_z0, bf.k_multi_z0),
                        ("f64 e2_multi_z0", rec_f.e2_multi_z0, bf.e2_multi_z0),
                    ] {
                        let scale = got.abs().max(exp.abs()).max(1e-15);
                        let rel = (got - exp).abs() / scale;
                        assert!(
                            rel <= 1e-12,
                            "H019-a parity mismatch on {label} for q={q} d={d} m={m} {regime} {mode:?}: got={got:.15e}, exp={exp:.15e}, rel={rel:.3e}"
                        );
                    }
                    // Verify anchor factor and R_z >= 1.0.
                    assert!((rec_u.anchor_factor_q_rho - (q as f64) * rho).abs() <= 1e-15);
                    assert!(rec_u.r_z >= 1.0 - 1e-15);
                    if m == 0 {
                        assert!((rec_u.r_z - 1.0).abs() <= 1e-15);
                    } else if rec_u.r_z > 1.0 + 1e-9 {
                        saw_nontrivial_z_alignment = true;
                    }
                }
            }
        }
        assert!(
            saw_nontrivial_z_alignment,
            "Expected at least one m >= 1 brute-force test case with R_z > 1 (non-trivial z != 0 alignment)"
        );
    }

    #[test]
    fn test_h019a_u128_vs_f64_overlap_parity() {
        let cases = [
            (5u64, 6u32, 0u32),
            (5u64, 6u32, 1u32),
            (5u64, 6u32, 2u32),
            (7u64, 5u32, 1u32),
            (11u64, 4u32, 1u32),
        ];
        for (q, d, m) in cases {
            let rho = 0.75 * rho_crit_q(q as f64);
            for mode in MultiAMode::ALL {
                let (ru, _) =
                    evaluate_multia_kernel_point(q, "sub75", rho, mode, Precision::U128, d, m, 4);
                let (rf, _) =
                    evaluate_multia_kernel_point(q, "sub75", rho, mode, Precision::F64, d, m, 4);
                assert_eq!(ru.total_words_exact, Some(rf.total_words as u128));
                assert_eq!(ru.max_slice_cnt_exact, Some(rf.max_slice_cnt as u128));
                assert_eq!(rf.total_words_exact, None);
                assert_eq!(rf.max_slice_cnt_exact, None);
                assert_eq!(ru.k_multi_max.to_bits(), rf.k_multi_max.to_bits());
                assert_eq!(ru.k_multi_z0.to_bits(), rf.k_multi_z0.to_bits());
                assert_eq!(ru.r_z.to_bits(), rf.r_z.to_bits());
                assert_eq!(ru.k_single_max.to_bits(), rf.k_single_max.to_bits());
                assert_eq!(ru.e2_multi_z0.to_bits(), rf.e2_multi_z0.to_bits());
            }
        }
    }

    #[test]
    fn test_h019a_prune_vs_noprune_bit_exact() {
        let rho = 0.75 * rho_crit_q(5.0);
        for mode in MultiAMode::ALL {
            for m in [1u32, 2u32] {
                let (p_on, _) = evaluate_multia_kernel_point_impl(
                    5,
                    "sub75",
                    rho,
                    mode,
                    Precision::U128,
                    5,
                    m,
                    4,
                    true,
                );
                let (p_off, _) = evaluate_multia_kernel_point_impl(
                    5,
                    "sub75",
                    rho,
                    mode,
                    Precision::U128,
                    5,
                    m,
                    4,
                    false,
                );
                assert_eq!(p_on.k_multi_max.to_bits(), p_off.k_multi_max.to_bits());
                assert_eq!(p_on.k_multi_z0.to_bits(), p_off.k_multi_z0.to_bits());
                assert_eq!(p_on.r_z.to_bits(), p_off.r_z.to_bits());
                assert_eq!(p_on.e2_multi_z0.to_bits(), p_off.e2_multi_z0.to_bits());
            }
        }
    }

    #[test]
    fn test_h019a_full_grid_spec_counts() {
        let specs = full_multia_specs();
        let total_records: usize = specs.iter().map(|s| if s.sub75_only { 2 } else { 4 }).sum();
        assert_eq!(specs.len(), 43);
        assert_eq!(total_records, 158);
        for s in specs {
            assert!(is_non_wieferich(s.q));
            assert!(s.d >= 3);
        }
    }

    #[test]
    fn test_h019a_thread_determinism_0ulp() {
        let cases = [
            (5u64, 5u32, 1u32, Precision::U128),
            (5u64, 5u32, 1u32, Precision::F64),
            (7u64, 4u32, 1u32, Precision::U128),
            (7u64, 4u32, 1u32, Precision::F64),
        ];
        for (q, d, m, prec) in cases {
            let rho = 0.75 * rho_crit_q(q as f64);
            for mode in MultiAMode::ALL {
                let (r1, _) = evaluate_multia_kernel_point(q, "sub75", rho, mode, prec, d, m, 1);
                let (r4, _) = evaluate_multia_kernel_point(q, "sub75", rho, mode, prec, d, m, 4);
                let (r8, _) = evaluate_multia_kernel_point(q, "sub75", rho, mode, prec, d, m, 8);
                for (t, rt) in [(4, &r4), (8, &r8)] {
                    assert_eq!(r1.total_words_exact, rt.total_words_exact, "t={t}");
                    assert_eq!(r1.max_slice_cnt_exact, rt.max_slice_cnt_exact, "t={t}");
                    assert_eq!(r1.total_words.to_bits(), rt.total_words.to_bits(), "t={t}");
                    assert_eq!(r1.k_multi_max.to_bits(), rt.k_multi_max.to_bits(), "t={t}");
                    assert_eq!(r1.k_multi_z0.to_bits(), rt.k_multi_z0.to_bits(), "t={t}");
                    assert_eq!(r1.r_z.to_bits(), rt.r_z.to_bits(), "t={t}");
                    assert_eq!(
                        r1.k_single_max.to_bits(),
                        rt.k_single_max.to_bits(),
                        "t={t}"
                    );
                    assert_eq!(r1.r_stack.to_bits(), rt.r_stack.to_bits(), "t={t}");
                    assert_eq!(r1.e2_multi_z0.to_bits(), rt.e2_multi_z0.to_bits(), "t={t}");
                }
            }
        }
    }
}
