//! Sub-engine `H018-a` (`sparse_kernel_sweeps`): Exact Balanced-Word Kernel DP.
//!
//! Computes exact multiplicity tables `cnt[z]` over `z in 0..q^(d+m)` of length-`d` words
//! `w = (a_1, ..., a_d)` (`a_j >= 1`, partial sums `S_j = a_1 + ... + a_j`, `S_d = A`) mapped to
//! `wordRes_{d+m}(w) = sum_{j=0}^{d-1} q^j * 2^{-S_{j+1}} mod q^(d+m)`.
//!
//! Uses Backward Horner Compact DP exploiting the residue invariance `u_k = 2^{-S_{k+1}} (mod q)`
//! and in-place residue-grouped suffix sums so every transition is `O(n_s * q^{d+m-k})` with
//! double-buffered `s_new` parallelization via `std::thread::scope` (`<= 8` threads), peak memory
//! `< 40 MiB`, and 0-ULP determinism across thread counts.

use std::mem::size_of;
use std::thread;

use crate::math::{
    binom_u128, h_geom, half_mod_odd_u64, is_non_wieferich, pow_u64, rho_crit_q, NeumaierSum,
};

/// Word constraint family for `H018-a`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WordMode {
    FixedSum,
    PrefixBalanced,
}

impl WordMode {
    pub const ALL: [Self; 2] = [Self::FixedSum, Self::PrefixBalanced];

    pub fn as_str(self) -> &'static str {
        match self {
            Self::FixedSum => "fixed_sum",
            Self::PrefixBalanced => "prefix_balanced",
        }
    }
}

/// Arithmetic precision mode for `H018-a` DP.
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

/// Single `(q, regime, mode, precision, d, m)` sweep specification.
#[derive(Clone, Copy, Debug)]
pub struct SparseKernelSpec {
    pub q: u64,
    pub precision: Precision,
    pub d: u32,
    pub m: u32,
}

/// Exact full `H018-a` sweep specification list (each run across `sub75`/`crit` and both modes).
pub fn full_sparse_kernel_specs() -> Vec<SparseKernelSpec> {
    let mut specs = Vec::new();
    // q = 5: u128 for (d, 0) d=2..=8 and (d, 1) d=2..=7; f64 for (9, 0) and (8, 1)
    for d in 2..=8 {
        specs.push(SparseKernelSpec {
            q: 5,
            precision: Precision::U128,
            d,
            m: 0,
        });
    }
    for d in 2..=7 {
        specs.push(SparseKernelSpec {
            q: 5,
            precision: Precision::U128,
            d,
            m: 1,
        });
    }
    specs.push(SparseKernelSpec {
        q: 5,
        precision: Precision::F64,
        d: 9,
        m: 0,
    });
    specs.push(SparseKernelSpec {
        q: 5,
        precision: Precision::F64,
        d: 8,
        m: 1,
    });

    // q = 7: u128 for (d, 0) d=2..=6 and (d, 1) d=2..=5; f64 for (7, 0) and (6, 1)
    for d in 2..=6 {
        specs.push(SparseKernelSpec {
            q: 7,
            precision: Precision::U128,
            d,
            m: 0,
        });
    }
    for d in 2..=5 {
        specs.push(SparseKernelSpec {
            q: 7,
            precision: Precision::U128,
            d,
            m: 1,
        });
    }
    specs.push(SparseKernelSpec {
        q: 7,
        precision: Precision::F64,
        d: 7,
        m: 0,
    });
    specs.push(SparseKernelSpec {
        q: 7,
        precision: Precision::F64,
        d: 6,
        m: 1,
    });

    // q = 11: u128 for (d, 0) d=2..=5 and (d, 1) d=2..=4
    for d in 2..=5 {
        specs.push(SparseKernelSpec {
            q: 11,
            precision: Precision::U128,
            d,
            m: 0,
        });
    }
    for d in 2..=4 {
        specs.push(SparseKernelSpec {
            q: 11,
            precision: Precision::U128,
            d,
            m: 1,
        });
    }

    specs
}

/// Quick verification `H018-a` sweep specification list (exercises `u128` + `f64`, all primes).
pub fn quick_sparse_kernel_specs() -> Vec<SparseKernelSpec> {
    vec![
        SparseKernelSpec {
            q: 5,
            precision: Precision::U128,
            d: 4,
            m: 0,
        },
        SparseKernelSpec {
            q: 5,
            precision: Precision::U128,
            d: 4,
            m: 1,
        },
        SparseKernelSpec {
            q: 5,
            precision: Precision::F64,
            d: 5,
            m: 0,
        },
        SparseKernelSpec {
            q: 7,
            precision: Precision::U128,
            d: 3,
            m: 0,
        },
        SparseKernelSpec {
            q: 7,
            precision: Precision::F64,
            d: 4,
            m: 0,
        },
        SparseKernelSpec {
            q: 11,
            precision: Precision::U128,
            d: 3,
            m: 0,
        },
    ]
}

/// Complete output record for one `H018-a` sweep point.
#[derive(Clone, Debug)]
pub struct SparseKernelRecord {
    pub q: u64,
    pub regime: &'static str,
    pub mode: &'static str,
    pub precision: &'static str,
    pub d: u32,
    pub m: u32,
    pub a_total: usize,
    pub rho: f64,
    pub h_geom: f64,
    pub entropy_excess_ratio: f64,
    pub in_entropy_window: bool,
    pub total_words_exact: String,
    pub total_words: f64,
    pub max_cnt_exact: String,
    pub max_cnt: f64,
    pub sum_sq_cnt_exact: String,
    pub sum_sq_cnt: f64,
    pub p_a: f64,
    pub k_true: f64,
    pub m_ratio: f64,
    pub e2_collision: f64,
    pub k_concrete_b1: f64,
    pub ratio_true_over_concrete: f64,
}

/// Compute target total sum `A = round(d / rho)` clamped to `>= d`.
#[inline]
pub fn target_sum_a(d: u32, rho: f64) -> usize {
    (((d as f64) / rho).round() as usize).max(d as usize)
}

/// Compute allowed partial sums `S_j` for each step `j = 1..=d` (1-indexed in `allowed[j]`).
pub fn build_allowed_partial_sums(
    d: u32,
    a_total: usize,
    rho: f64,
    mode: WordMode,
) -> Vec<Vec<usize>> {
    let d_usize = d as usize;
    assert!(d_usize >= 1 && a_total >= d_usize);
    let mut allowed = vec![Vec::new(); d_usize + 1];
    allowed[d_usize] = vec![a_total];

    for (j, slot) in allowed.iter_mut().enumerate().take(d_usize).skip(1) {
        let lo = j;
        let hi = a_total - (d_usize - j);
        match mode {
            WordMode::FixedSum => {
                *slot = (lo..=hi).collect();
            }
            WordMode::PrefixBalanced => {
                let center = (j as f64) / rho;
                let tol = (j as f64).powf(0.6).ceil() + 1.0;
                *slot = (lo..=hi)
                    .filter(|&s| ((s as f64) - center).abs() <= tol)
                    .collect();
            }
        }
    }
    allowed
}

/// Precompute `inv2[s] = 2^{-s} mod m0` for `s in 0..=a_total`.
fn build_inv2_table(a_total: usize, m0: u64) -> Vec<u64> {
    let mut inv2 = vec![0u64; a_total + 1];
    inv2[0] = 1 % m0;
    for s in 1..=a_total {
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

/// Unpack `(r_1, r_k)` bucket layout (`buckets[(r_1 * q + r_k) * m2 + w]`) into standard
/// residue order `cnt[r_1 + q * (r_k + q * w)]` for `0 <= z < q^(d+m)`.
fn unpack_buckets<T: Copy + Default>(buckets: &[T], q_usize: usize, m2: usize) -> Vec<T> {
    let m0 = q_usize * q_usize * m2;
    debug_assert_eq!(buckets.len(), m0);
    let mut cnt = vec![T::default(); m0];
    for r1 in 0..q_usize {
        for rk in 0..q_usize {
            let src = &buckets[(r1 * q_usize + rk) * m2..(r1 * q_usize + rk + 1) * m2];
            for (w, &val) in src.iter().enumerate() {
                cnt[r1 + q_usize * (rk + q_usize * w)] = val;
            }
        }
    }
    cnt
}

/// Exact `u128` DP kernel statistics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct U128KernelSummary {
    pub total_words: u128,
    pub max_cnt: u128,
    pub sum_sq_cnt: u128,
    pub peak_vec_bytes: usize,
}

/// Extended `f64` DP kernel statistics.
#[derive(Clone, Copy, Debug)]
pub struct F64KernelSummary {
    pub total_words: f64,
    pub max_cnt: f64,
    pub sum_sq_cnt: f64,
    pub peak_vec_bytes: usize,
}

/// Run exact `u128` Backward Horner Compact DP, returning bucketed counts (`q*q` chunks of `M_2`)
/// and `(U128KernelSummary, buckets)`.
fn run_dp_u128_buckets(
    q: u64,
    d: u32,
    m: u32,
    a_total: usize,
    rho: f64,
    mode: WordMode,
    threads: usize,
) -> (U128KernelSummary, Vec<u128>) {
    assert!(q >= 3 && (q & 1) == 1, "q must be odd >= 3, got {q}");
    assert!(d >= 1 && a_total >= d as usize);
    let q_usize = q as usize;
    let d_usize = d as usize;
    let t_count = threads.clamp(1, 8);
    let m0 = pow_u64(q, d + m);
    let m0_usize = m0 as usize;

    let allowed = build_allowed_partial_sums(d, a_total, rho, mode);
    if allowed.iter().skip(1).any(Vec::is_empty) {
        return (
            U128KernelSummary {
                total_words: 0,
                max_cnt: 0,
                sum_sq_cnt: 0,
                peak_vec_bytes: 0,
            },
            vec![0u128; m0_usize],
        );
    }

    let inv2_m0 = build_inv2_table(a_total, m0);

    if d == 1 {
        let mut cnt = vec![0u128; m0_usize];
        let z = (inv2_m0[a_total] % m0) as usize;
        cnt[z] = 1;
        let bytes = cnt.len() * size_of::<u128>();
        return (
            U128KernelSummary {
                total_words: 1,
                max_cnt: 1,
                sum_sq_cnt: 1,
                peak_vec_bytes: bytes,
            },
            cnt,
        );
    }

    let r_of_s: Vec<usize> = inv2_m0.iter().map(|&v| (v % q) as usize).collect();

    // Step k = d - 1 initialization: M_d = q^m, single state S_d = A.
    let m_d = pow_u64(q, m) as usize;
    let m_dm1 = pow_u64(q, m + 1);
    let inv_a = (inv2_m0[a_total] % m_dm1) as usize;
    let v_d = inv_a / q_usize;
    let mut curr: Vec<Vec<u128>> = vec![vec![0u128; m_d]];
    curr[0][v_d] = 1;
    let mut peak_vec_bytes = m_d * size_of::<u128>();

    // Backward transitions k = d - 1 down to 2 (double-buffered across s_new).
    for k in (2..d_usize).rev() {
        let m_next_len = pow_u64(q, (d_usize - k) as u32 + m) as usize; // M_k
        let m_prev_len = m_next_len / q_usize; // M_{k+1}
        let m_km1 = pow_u64(q, (d_usize - k + 1) as u32 + m); // M_{k-1} = q * M_k

        let s_old_list = &allowed[k + 1];
        let s_new_list = &allowed[k];

        // In-place residue-grouped suffix sum on `curr` (0-ULP deterministic, exact checked_add).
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
                            .expect("u128 overflow in H018-a suffix sum");
                    }
                }
            }
        }

        let first_ge = build_first_ge_table(s_new_list, s_old_list, &r_of_s, q_usize);
        let shift_q_new: Vec<usize> = s_new_list
            .iter()
            .map(|&s| ((inv2_m0[s] % m_km1) as usize) / q_usize)
            .collect();

        let mut next: Vec<Vec<u128>> = (0..s_new_list.len())
            .map(|_| vec![0u128; m_next_len])
            .collect();
        let live_bytes = (curr.len() * m_prev_len + next.len() * m_next_len) * size_of::<u128>();
        peak_vec_bytes = peak_vec_bytes.max(live_bytes);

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

    // Final transition k = 1 -> 0 into (r_1, r_k) contiguous buckets of length M_2 = q^{d+m-2}.
    let m2 = pow_u64(q, d + m - 2) as usize;
    let s_old_list = &allowed[2];
    let s1_list = &allowed[1];

    // In-place residue-grouped suffix sum on `curr` (length M_2).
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
                        .expect("u128 overflow in H018-a final suffix sum");
                }
            }
        }
    }

    let first_ge_s1 = build_first_ge_table(s1_list, s_old_list, &r_of_s, q_usize);
    let mut s1_by_r1: Vec<Vec<(usize, usize)>> = vec![Vec::new(); q_usize];
    for (i_s1, &s1) in s1_list.iter().enumerate() {
        let inv = (inv2_m0[s1] % m0) as usize;
        let r1 = inv % q_usize;
        let shift_q = inv / q_usize;
        s1_by_r1[r1].push((i_s1, shift_q));
    }

    let n_buckets = q_usize * q_usize;
    let mut buckets = vec![0u128; m0_usize];
    let live_bytes = (curr.len() * m2 + buckets.len()) * size_of::<u128>();
    peak_vec_bytes = peak_vec_bytes.max(live_bytes);

    let mut bucket_partials = vec![(0u128, 0u128, 0u128); n_buckets];
    let workers = t_count.min(n_buckets);
    let buckets_per_worker = n_buckets.div_ceil(workers);
    let curr_ref = &curr;
    let first_ge_ref = &first_ge_s1;
    let s1_by_r1_ref = &s1_by_r1;

    thread::scope(|scope| {
        for (tid, (b_slice, p_slice)) in buckets
            .chunks_mut(buckets_per_worker * m2)
            .zip(bucket_partials.chunks_mut(buckets_per_worker))
            .enumerate()
        {
            let b_start = tid * buckets_per_worker;
            scope.spawn(move || {
                for (off, (bucket, partial_slot)) in
                    b_slice.chunks_mut(m2).zip(p_slice.iter_mut()).enumerate()
                {
                    let b = b_start + off;
                    let r1 = b / q_usize;
                    let rk = b % q_usize;
                    if r1 == 0 {
                        continue;
                    }
                    for &(i_s1, shift_q) in &s1_by_r1_ref[r1] {
                        let r2 = (rk + q_usize - (shift_q % q_usize)) % q_usize;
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
                                .expect("u128 overflow accumulating bucket");
                        }
                        for i in 0..shift_q2 {
                            bucket[i] = bucket[i]
                                .checked_add(src_row[split + i])
                                .expect("u128 overflow accumulating bucket");
                        }
                    }

                    let mut b_sum = 0u128;
                    let mut b_max = 0u128;
                    let mut b_sum_sq = 0u128;
                    for &c in bucket.iter() {
                        if c > 0 {
                            b_sum = b_sum.checked_add(c).expect("u128 overflow in total_words");
                            if c > b_max {
                                b_max = c;
                            }
                            let c2 = c.checked_mul(c).expect("u128 overflow in c^2");
                            b_sum_sq = b_sum_sq
                                .checked_add(c2)
                                .expect("u128 overflow in sum_sq_cnt");
                        }
                    }
                    *partial_slot = (b_sum, b_max, b_sum_sq);
                }
            });
        }
    });

    let mut total_words = 0u128;
    let mut max_cnt = 0u128;
    let mut sum_sq_cnt = 0u128;
    for (b_sum, b_max, b_sum_sq) in bucket_partials {
        total_words = total_words
            .checked_add(b_sum)
            .expect("u128 overflow merging total_words");
        max_cnt = max_cnt.max(b_max);
        sum_sq_cnt = sum_sq_cnt
            .checked_add(b_sum_sq)
            .expect("u128 overflow merging sum_sq_cnt");
    }

    if mode == WordMode::FixedSum {
        let expected = binom_u128(a_total - 1, d_usize - 1);
        assert_eq!(
            total_words, expected,
            "fixed_sum total_words mismatch for q={q}, d={d}, m={m}, A={a_total}"
        );
    }

    (
        U128KernelSummary {
            total_words,
            max_cnt,
            sum_sq_cnt,
            peak_vec_bytes,
        },
        buckets,
    )
}

/// Run exact `u128` DP and unpack full multiplicity table `cnt[0..q^(d+m)]` (for unit tests).
pub fn dp_counts_u128(
    q: u64,
    d: u32,
    m: u32,
    a_total: usize,
    rho: f64,
    mode: WordMode,
    threads: usize,
) -> (U128KernelSummary, Vec<u128>) {
    let (summary, raw) = run_dp_u128_buckets(q, d, m, a_total, rho, mode, threads);
    if d == 1 {
        return (summary, raw);
    }
    let m2 = pow_u64(q, d + m - 2) as usize;
    (summary, unpack_buckets(&raw, q as usize, m2))
}

/// Run extended `f64` Backward Horner Compact DP (parallelized across `s_new` and `(r_1, r_k)`,
/// double-buffered, 0-ULP deterministic across 1..=8 threads).
fn run_dp_f64_buckets(
    q: u64,
    d: u32,
    m: u32,
    a_total: usize,
    rho: f64,
    mode: WordMode,
    threads: usize,
) -> (F64KernelSummary, Vec<f64>) {
    assert!(q >= 3 && (q & 1) == 1, "q must be odd >= 3, got {q}");
    assert!(d >= 1 && a_total >= d as usize);
    let q_usize = q as usize;
    let d_usize = d as usize;
    let t_count = threads.clamp(1, 8);
    let m0 = pow_u64(q, d + m);
    let m0_usize = m0 as usize;

    let allowed = build_allowed_partial_sums(d, a_total, rho, mode);
    if allowed.iter().skip(1).any(Vec::is_empty) {
        return (
            F64KernelSummary {
                total_words: 0.0,
                max_cnt: 0.0,
                sum_sq_cnt: 0.0,
                peak_vec_bytes: 0,
            },
            vec![0.0; m0_usize],
        );
    }

    let inv2_m0 = build_inv2_table(a_total, m0);

    if d == 1 {
        let mut cnt = vec![0.0_f64; m0_usize];
        let z = (inv2_m0[a_total] % m0) as usize;
        cnt[z] = 1.0;
        let bytes = cnt.len() * size_of::<f64>();
        return (
            F64KernelSummary {
                total_words: 1.0,
                max_cnt: 1.0,
                sum_sq_cnt: 1.0,
                peak_vec_bytes: bytes,
            },
            cnt,
        );
    }

    let r_of_s: Vec<usize> = inv2_m0.iter().map(|&v| (v % q) as usize).collect();

    let m_d = pow_u64(q, m) as usize;
    let m_dm1 = pow_u64(q, m + 1);
    let inv_a = (inv2_m0[a_total] % m_dm1) as usize;
    let v_d = inv_a / q_usize;
    let mut curr: Vec<Vec<f64>> = vec![vec![0.0_f64; m_d]];
    curr[0][v_d] = 1.0;
    let mut peak_vec_bytes = m_d * size_of::<f64>();

    for k in (2..d_usize).rev() {
        let m_next_len = pow_u64(q, (d_usize - k) as u32 + m) as usize;
        let m_prev_len = m_next_len / q_usize;
        let m_km1 = pow_u64(q, (d_usize - k + 1) as u32 + m);

        let s_old_list = &allowed[k + 1];
        let s_new_list = &allowed[k];

        // In-place residue-grouped suffix sum (fixed descending order -> 0-ULP deterministic).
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
                        *d_val += s_val;
                    }
                }
            }
        }

        let first_ge = build_first_ge_table(s_new_list, s_old_list, &r_of_s, q_usize);
        let shift_q_new: Vec<usize> = s_new_list
            .iter()
            .map(|&s| ((inv2_m0[s] % m_km1) as usize) / q_usize)
            .collect();

        let mut next: Vec<Vec<f64>> = (0..s_new_list.len())
            .map(|_| vec![0.0_f64; m_next_len])
            .collect();
        let live_bytes = (curr.len() * m_prev_len + next.len() * m_next_len) * size_of::<f64>();
        peak_vec_bytes = peak_vec_bytes.max(live_bytes);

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

    let m2 = pow_u64(q, d + m - 2) as usize;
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
                    *d_val += s_val;
                }
            }
        }
    }

    let first_ge_s1 = build_first_ge_table(s1_list, s_old_list, &r_of_s, q_usize);
    let mut s1_by_r1: Vec<Vec<(usize, usize)>> = vec![Vec::new(); q_usize];
    for (i_s1, &s1) in s1_list.iter().enumerate() {
        let inv = (inv2_m0[s1] % m0) as usize;
        let r1 = inv % q_usize;
        let shift_q = inv / q_usize;
        s1_by_r1[r1].push((i_s1, shift_q));
    }

    let n_buckets = q_usize * q_usize;
    let mut buckets = vec![0.0_f64; m0_usize];
    let live_bytes = (curr.len() * m2 + buckets.len()) * size_of::<f64>();
    peak_vec_bytes = peak_vec_bytes.max(live_bytes);

    let mut bucket_partials = vec![(NeumaierSum::new(), 0.0_f64, NeumaierSum::new()); n_buckets];
    let workers = t_count.min(n_buckets);
    let buckets_per_worker = n_buckets.div_ceil(workers);
    let curr_ref = &curr;
    let first_ge_ref = &first_ge_s1;
    let s1_by_r1_ref = &s1_by_r1;

    thread::scope(|scope| {
        for (tid, (b_slice, p_slice)) in buckets
            .chunks_mut(buckets_per_worker * m2)
            .zip(bucket_partials.chunks_mut(buckets_per_worker))
            .enumerate()
        {
            let b_start = tid * buckets_per_worker;
            scope.spawn(move || {
                for (off, (bucket, partial_slot)) in
                    b_slice.chunks_mut(m2).zip(p_slice.iter_mut()).enumerate()
                {
                    let b = b_start + off;
                    let r1 = b / q_usize;
                    let rk = b % q_usize;
                    if r1 == 0 {
                        continue;
                    }
                    for &(i_s1, shift_q) in &s1_by_r1_ref[r1] {
                        let r2 = (rk + q_usize - (shift_q % q_usize)) % q_usize;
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
                    let mut b_sum_sq = NeumaierSum::new();
                    for &c in bucket.iter() {
                        if c > 0.0 {
                            b_sum.add(c);
                            if c > b_max {
                                b_max = c;
                            }
                            b_sum_sq.add(c * c);
                        }
                    }
                    *partial_slot = (b_sum, b_max, b_sum_sq);
                }
            });
        }
    });

    // Strict deterministic merge order over 0..n_buckets (0-ULP independent of threads).
    let mut sum_words = NeumaierSum::new();
    let mut max_cnt = 0.0_f64;
    let mut sum_sq = NeumaierSum::new();
    for (b_sum, b_max, b_sum_sq) in bucket_partials {
        sum_words.merge(b_sum);
        max_cnt = max_cnt.max(b_max);
        sum_sq.merge(b_sum_sq);
    }

    (
        F64KernelSummary {
            total_words: sum_words.total(),
            max_cnt,
            sum_sq_cnt: sum_sq.total(),
            peak_vec_bytes,
        },
        buckets,
    )
}

/// Run extended `f64` DP and unpack full multiplicity table `cnt[0..q^(d+m)]` (for unit tests).
pub fn dp_counts_f64(
    q: u64,
    d: u32,
    m: u32,
    a_total: usize,
    rho: f64,
    mode: WordMode,
    threads: usize,
) -> (F64KernelSummary, Vec<f64>) {
    let (summary, raw) = run_dp_f64_buckets(q, d, m, a_total, rho, mode, threads);
    if d == 1 {
        return (summary, raw);
    }
    let m2 = pow_u64(q, d + m - 2) as usize;
    (summary, unpack_buckets(&raw, q as usize, m2))
}

/// Evaluate a single `H018-a` sweep point and build its full record plus peak allocation bytes.
#[allow(clippy::too_many_arguments)]
pub fn evaluate_sparse_kernel_point(
    q: u64,
    regime: &'static str,
    rho: f64,
    mode: WordMode,
    precision: Precision,
    d: u32,
    m: u32,
    threads: usize,
) -> (SparseKernelRecord, usize) {
    assert!(
        is_non_wieferich(q),
        "q={q} must be a non-Wieferich odd prime >= 5"
    );
    let a_total = target_sum_a(d, rho);
    let log_q = (q as f64).ln();
    let h_val = h_geom(rho);
    let entropy_excess_ratio = (h_val - log_q) / log_q;
    let in_entropy_window = (m as f64) <= entropy_excess_ratio * (d as f64);

    let (
        total_words_exact,
        total_words,
        max_cnt_exact,
        max_cnt,
        sum_sq_cnt_exact,
        sum_sq_cnt,
        peak_bytes,
    ) = match precision {
        Precision::U128 => {
            let (s, _buckets) = run_dp_u128_buckets(q, d, m, a_total, rho, mode, threads);
            (
                s.total_words.to_string(),
                s.total_words as f64,
                s.max_cnt.to_string(),
                s.max_cnt as f64,
                s.sum_sq_cnt.to_string(),
                s.sum_sq_cnt as f64,
                s.peak_vec_bytes,
            )
        }
        Precision::F64 => {
            const MAX_EXACT_F64_INT: f64 = (1u64 << 53) as f64;
            let (s, _buckets) = run_dp_f64_buckets(q, d, m, a_total, rho, mode, threads);
            assert!(
                s.total_words < MAX_EXACT_F64_INT
                    && s.max_cnt < MAX_EXACT_F64_INT
                    && s.sum_sq_cnt < MAX_EXACT_F64_INT,
                "f64 DP integer exactness cap 2^53 exceeded: total_words={}, max_cnt={}, sum_sq_cnt={}",
                s.total_words,
                s.max_cnt,
                s.sum_sq_cnt
            );
            (
                format!("{:.0}", s.total_words.round()),
                s.total_words,
                format!("{:.0}", s.max_cnt.round()),
                s.max_cnt,
                format!("{:.0}", s.sum_sq_cnt.round()),
                s.sum_sq_cnt,
                s.peak_vec_bytes,
            )
        }
    };

    let q_pow_dm = pow_u64(q, d + m) as f64;
    let a_minus_d = (a_total - d as usize) as i32;
    let d_i32 = d as i32;
    let word_prob = rho.powi(d_i32) * (1.0 - rho).powi(a_minus_d);

    let p_a = total_words * word_prob;
    let k_true = q_pow_dm * word_prob * max_cnt;
    let m_ratio = max_cnt / (total_words / q_pow_dm + 1.0);
    let e2_collision = q_pow_dm * word_prob * word_prob * sum_sq_cnt;
    let k_concrete_b1 =
        (2.0 * rho).powi(d_i32) * (2.0 * (1.0 - rho)).powi(a_minus_d) + q_pow_dm * word_prob;
    let ratio_true_over_concrete = k_true / k_concrete_b1;

    (
        SparseKernelRecord {
            q,
            regime,
            mode: mode.as_str(),
            precision: precision.as_str(),
            d,
            m,
            a_total,
            rho,
            h_geom: h_val,
            entropy_excess_ratio,
            in_entropy_window,
            total_words_exact,
            total_words,
            max_cnt_exact,
            max_cnt,
            sum_sq_cnt_exact,
            sum_sq_cnt,
            p_a,
            k_true,
            m_ratio,
            e2_collision,
            k_concrete_b1,
            ratio_true_over_concrete,
        },
        peak_bytes,
    )
}

/// Run the full (or quick) `H018-a` sweep grid across `sub75` and `crit` and both word modes.
pub fn run_sparse_kernel_sweeps(
    specs: &[SparseKernelSpec],
    threads: usize,
) -> (Vec<SparseKernelRecord>, usize) {
    let threads = threads.clamp(1, 8);
    let mut records = Vec::with_capacity(specs.len() * 4);
    let mut peak_vec_bytes = 0usize;

    for &spec in specs {
        let rho_c = rho_crit_q(spec.q as f64);
        let regimes = [("sub75", 0.75 * rho_c), ("crit", rho_c)];
        for (regime, rho) in regimes {
            for mode in WordMode::ALL {
                let (rec, bytes) = evaluate_sparse_kernel_point(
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
    use crate::math::inv_pow2_mod_odd;
    use collatz_core::mul_mod_u128;

    /// Independent brute-force recursive word enumerator directly evaluating
    /// `wordRes_{d+m}(w) = sum_{j=0}^{d-1} q^j * 2^{-S_{j+1}} mod q^(d+m)`.
    fn brute_force_counts(
        q: u64,
        d: u32,
        m: u32,
        a_total: usize,
        rho: f64,
        mode: WordMode,
    ) -> Vec<u128> {
        let m0 = pow_u64(q, d + m);
        let m0_128 = m0 as u128;
        let mut q_pows = vec![1u128; d as usize];
        for j in 1..(d as usize) {
            q_pows[j] = (q_pows[j - 1] * (q as u128)) % m0_128;
        }
        let mut inv2 = vec![0u128; a_total + 1];
        for (s, slot) in inv2.iter_mut().enumerate() {
            *slot = inv_pow2_mod_odd(s as u64, m0_128);
        }

        let mut cnt = vec![0u128; m0 as usize];

        #[allow(clippy::too_many_arguments)]
        fn dfs(
            step: usize,
            d: usize,
            a_total: usize,
            prev_s: usize,
            acc_z: u128,
            m0_128: u128,
            rho: f64,
            mode: WordMode,
            q_pows: &[u128],
            inv2: &[u128],
            cnt: &mut [u128],
        ) {
            if step == d {
                let term = mul_mod_u128(q_pows[d - 1], inv2[a_total], m0_128);
                let z = (acc_z + term) % m0_128;
                cnt[z as usize] += 1;
                return;
            }
            let lo = prev_s + 1;
            let hi = a_total - (d - step);
            let center = (step as f64) / rho;
            let tol = (step as f64).powf(0.6).ceil() + 1.0;
            for s in lo..=hi {
                if mode == WordMode::PrefixBalanced && ((s as f64) - center).abs() > tol {
                    continue;
                }
                let term = mul_mod_u128(q_pows[step - 1], inv2[s], m0_128);
                let next_z = (acc_z + term) % m0_128;
                dfs(
                    step + 1,
                    d,
                    a_total,
                    s,
                    next_z,
                    m0_128,
                    rho,
                    mode,
                    q_pows,
                    inv2,
                    cnt,
                );
            }
        }

        dfs(
            1, d as usize, a_total, 0, 0, m0_128, rho, mode, &q_pows, &inv2, &mut cnt,
        );
        cnt
    }

    #[test]
    fn test_brute_force_vs_u128_dp_exact_parity() {
        let cases = [
            (5u64, 4u32, 0u32),
            (5u64, 4u32, 1u32),
            (7u64, 3u32, 0u32),
            (7u64, 3u32, 1u32),
            (5u64, 2u32, 0u32),
            (5u64, 2u32, 1u32),
        ];

        for (q, d, m) in cases {
            let rho_c = rho_crit_q(q as f64);
            for rho in [0.75 * rho_c, rho_c] {
                let a_total = target_sum_a(d, rho);
                for mode in WordMode::ALL {
                    let expected = brute_force_counts(q, d, m, a_total, rho, mode);
                    let (summary, actual) = dp_counts_u128(q, d, m, a_total, rho, mode, 4);
                    assert_eq!(
                        actual, expected,
                        "Full cnt[] mismatch for q={q}, d={d}, m={m}, rho={rho}, mode={mode:?}"
                    );
                    let exp_total: u128 = expected.iter().sum();
                    let exp_max: u128 = expected.iter().copied().max().unwrap_or(0);
                    let exp_sq: u128 = expected.iter().map(|&c| c * c).sum();
                    assert_eq!(summary.total_words, exp_total);
                    assert_eq!(summary.max_cnt, exp_max);
                    assert_eq!(summary.sum_sq_cnt, exp_sq);
                }
            }
        }
    }

    #[test]
    fn test_u128_vs_f64_dp_overlap_parity() {
        let cases = [
            (5u64, 6u32, 0u32),
            (5u64, 5u32, 1u32),
            (7u64, 4u32, 0u32),
            (7u64, 4u32, 1u32),
            (11u64, 3u32, 0u32),
        ];
        for (q, d, m) in cases {
            let rho_c = rho_crit_q(q as f64);
            for (regime, rho) in [("sub75", 0.75 * rho_c), ("crit", rho_c)] {
                for mode in WordMode::ALL {
                    let (r_u128, _) = evaluate_sparse_kernel_point(
                        q,
                        regime,
                        rho,
                        mode,
                        Precision::U128,
                        d,
                        m,
                        4,
                    );
                    let (r_f64, _) =
                        evaluate_sparse_kernel_point(q, regime, rho, mode, Precision::F64, d, m, 4);

                    assert_eq!(r_u128.total_words_exact, r_f64.total_words_exact);
                    assert_eq!(r_u128.max_cnt_exact, r_f64.max_cnt_exact);
                    assert_eq!(r_u128.sum_sq_cnt_exact, r_f64.sum_sq_cnt_exact);

                    for (label, a, b) in [
                        ("p_A", r_u128.p_a, r_f64.p_a),
                        ("K_true", r_u128.k_true, r_f64.k_true),
                        ("M_ratio", r_u128.m_ratio, r_f64.m_ratio),
                        ("E2_collision", r_u128.e2_collision, r_f64.e2_collision),
                        ("K_concrete_B1", r_u128.k_concrete_b1, r_f64.k_concrete_b1),
                        (
                            "ratio_true_over_concrete",
                            r_u128.ratio_true_over_concrete,
                            r_f64.ratio_true_over_concrete,
                        ),
                    ] {
                        let scale = a.abs().max(b.abs()).max(1.0);
                        let rel = (a - b).abs() / scale;
                        assert!(
                            rel <= 1e-12,
                            "u128 vs f64 mismatch on {label} for q={q} d={d} m={m} {regime} {mode:?}: {a} vs {b} (rel={rel:.3e})"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn test_d1_edge_case_and_elementwise_f64_parity() {
        let rho = rho_crit_q(5.0);
        let (s_u, c_u) = dp_counts_u128(5, 1, 0, 3, rho, WordMode::FixedSum, 4);
        let (s_f, c_f) = dp_counts_f64(5, 1, 0, 3, rho, WordMode::FixedSum, 4);
        assert_eq!(s_u.total_words, 1);
        assert_eq!(s_f.total_words, 1.0);
        assert_eq!(c_u.len(), 5);
        for (&u, &f) in c_u.iter().zip(c_f.iter()) {
            assert_eq!(u as f64, f);
        }

        let a = target_sum_a(4, rho);
        let (su4, cu4) = dp_counts_u128(5, 4, 1, a, rho, WordMode::PrefixBalanced, 4);
        let (sf4, cf4) = dp_counts_f64(5, 4, 1, a, rho, WordMode::PrefixBalanced, 4);
        assert_eq!(su4.total_words as f64, sf4.total_words);
        assert_eq!(cu4.len(), cf4.len());
        for (&u, &f) in cu4.iter().zip(cf4.iter()) {
            assert!((u as f64 - f).abs() <= 1e-12);
        }
    }

    #[test]
    fn test_h018a_thread_determinism_0ulp() {
        let cases = [
            (5u64, 6u32, 0u32, Precision::U128),
            (5u64, 6u32, 0u32, Precision::F64),
            (7u64, 4u32, 1u32, Precision::U128),
            (7u64, 4u32, 1u32, Precision::F64),
        ];
        for (q, d, m, prec) in cases {
            let rho = 0.75 * rho_crit_q(q as f64);
            for mode in WordMode::ALL {
                let (r1, _) = evaluate_sparse_kernel_point(q, "sub75", rho, mode, prec, d, m, 1);
                let (r4, _) = evaluate_sparse_kernel_point(q, "sub75", rho, mode, prec, d, m, 4);
                let (r8, _) = evaluate_sparse_kernel_point(q, "sub75", rho, mode, prec, d, m, 8);
                for (t, rt) in [(4, &r4), (8, &r8)] {
                    assert_eq!(r1.total_words_exact, rt.total_words_exact, "t={t}");
                    assert_eq!(r1.max_cnt_exact, rt.max_cnt_exact, "t={t}");
                    assert_eq!(r1.sum_sq_cnt_exact, rt.sum_sq_cnt_exact, "t={t}");
                    assert_eq!(r1.total_words.to_bits(), rt.total_words.to_bits(), "t={t}");
                    assert_eq!(r1.max_cnt.to_bits(), rt.max_cnt.to_bits(), "t={t}");
                    assert_eq!(r1.sum_sq_cnt.to_bits(), rt.sum_sq_cnt.to_bits(), "t={t}");
                    assert_eq!(r1.k_true.to_bits(), rt.k_true.to_bits(), "t={t}");
                    assert_eq!(r1.m_ratio.to_bits(), rt.m_ratio.to_bits(), "t={t}");
                    assert_eq!(
                        r1.e2_collision.to_bits(),
                        rt.e2_collision.to_bits(),
                        "t={t}"
                    );
                    assert_eq!(
                        r1.ratio_true_over_concrete.to_bits(),
                        rt.ratio_true_over_concrete.to_bits(),
                        "t={t}"
                    );
                }
            }
        }
    }
}
