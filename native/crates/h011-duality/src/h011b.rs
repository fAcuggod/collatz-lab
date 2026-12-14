//! H011-b: Exact 2D joint `(a_u mod 3^r, m_u mod 2^K)` distribution at `V = 2s`,
//! disjoint binomial-convolution DP (`s >= r + K - 1` up to `30`), direct parallel overlap DFS
//! (`s = r + K - 3 ..= r + K - 1`), and cancellation-free `u128` -> `f64` `TV_indep` / `C_L2`.

use std::time::Instant;

use collatz_core::{inv2_pow_mod_pow3_u128, pow3_u128};

use crate::math::{
    compute_m_u_mod2k, inv_pow3_mod_pow2, ols_log_log_slope, BinomTable, NeumaierSum,
};

#[derive(Clone, Debug)]
pub struct H011bPoint {
    pub r: u32,
    pub k_bits: u32,
    pub s: u32,
    pub v: u32,
    pub total_words: u128,
    pub is_overlap: bool,
    pub tv_indep: f64,
    pub c_l2: f64,
    pub s_tv: f64,
    pub s2_c_l2: f64,
}

#[derive(Clone, Debug)]
pub struct H011bPairSummary {
    pub r: u32,
    pub k_bits: u32,
    pub tail_start_s: u32,
    pub slope_tv: f64,
    pub slope_c_l2: f64,
    pub s_tv_tail_var_pct: f64,
    pub overlap_s: u32,
    pub overlap_s2_c_l2: f64,
    pub disjoint_s30_s2_c_l2: f64,
    pub overlap_jump_ratio: f64,
    pub points: Vec<H011bPoint>,
}

#[derive(Clone, Debug)]
pub struct H011bResult {
    pub pairs: Vec<H011bPairSummary>,
    pub peak_ram_est_bytes: u64,
    pub total_wall_ms: f64,
}

/// Build `left_all[U_L * 3^r + a]` = exact number of `(u_1, ..., u_r)` with sum `U_L <= max_sum`
/// yielding `a_u mod 3^r == a`, using `O(1)` backward Horner DP in `u128`.
pub fn build_left_prefix_dp_u128(r: u32, max_sum: usize) -> Vec<u128> {
    assert!((1..=10).contains(&r));
    let mod_r = pow3_u128(r) as usize;
    let stride_u = max_sum + 1;

    if r == 1 {
        let mut dp = vec![0u128; stride_u * 3];
        for u in 1..=max_sum {
            let a = if (u & 1) == 1 { 2 } else { 1 };
            dp[u * 3 + a] = 1;
        }
        return dp;
    }

    // m = 1 (k = r)
    let mut mod_prev = 3usize;
    let mut dp_prev = vec![0u128; stride_u * mod_prev];
    for u in 1..=max_sum {
        let a = if (u & 1) == 1 { 2 } else { 1 };
        dp_prev[u * 3 + a] = 1;
    }

    // m = 2..=r
    for m in 2..=r {
        let mod_cur = mod_prev * 3;
        let mut dp_cur = vec![0u128; stride_u * mod_cur];
        let half_lim = mod_cur.div_ceil(2);

        // rem = m: u = 1 only from rem - 1 = m - 1.
        {
            let prev_row = &dp_prev[(m as usize - 1) * mod_prev..(m as usize) * mod_prev];
            let cur_row = &mut dp_cur[(m as usize) * mod_cur..(m as usize + 1) * mod_cur];
            for (a_prev, &c) in prev_row.iter().enumerate() {
                if c != 0 {
                    let x = 1 + 3 * a_prev;
                    let a_new = if (x & 1) == 0 {
                        x >> 1
                    } else {
                        (x + mod_cur) >> 1
                    };
                    cur_row[a_new] += c;
                }
            }
        }

        // rem = m + 1 ..= max_sum
        for rem in (m as usize + 1)..=max_sum {
            let (left, right) = dp_cur.split_at_mut(rem * mod_cur);
            let prev_stage_row = &left[(rem - 1) * mod_cur..rem * mod_cur];
            let cur_row = &mut right[0..mod_cur];

            for j in 0..half_lim {
                cur_row[j] = prev_stage_row[2 * j];
            }
            for j in half_lim..mod_cur {
                cur_row[j] = prev_stage_row[2 * j - mod_cur];
            }

            let prev_row = &dp_prev[(rem - 1) * mod_prev..rem * mod_prev];
            for (a_prev, &c) in prev_row.iter().enumerate() {
                if c != 0 {
                    let x = 1 + 3 * a_prev;
                    let a_new = if (x & 1) == 0 {
                        x >> 1
                    } else {
                        (x + mod_cur) >> 1
                    };
                    cur_row[a_new] += c;
                }
            }
        }

        dp_prev = dp_cur;
        mod_prev = mod_cur;
    }

    debug_assert_eq!(mod_prev, mod_r);
    dp_prev
}

/// Enumerate minimal suffixes `(u_{s-t+1}, ..., u_s)` (`1 <= t <= K - 1`, `W_{t-1} <= K - 2`,
/// `K - 1 <= W_t <= max_w`), accumulating into `right_counts[t * (max_w + 1) * half_2k + w_t * half_2k + m_idx]`.
pub fn build_right_suffix_table(
    s: usize,
    v: usize,
    k_bits: u32,
    max_w: usize,
) -> Vec<u128> {
    assert!((2..=6).contains(&k_bits));
    assert!(s >= k_bits as usize);
    let max_t = (k_bits - 1) as usize;
    let half_2k = 1usize << (k_bits - 1);
    let mask = (1u64 << k_bits) - 1;
    let two_v = if v as u32 >= k_bits {
        0u64
    } else {
        (1u64 << v) & mask
    };
    let inv3s = inv_pow3_mod_pow2(s, k_bits);

    let stride_w = max_w + 1;
    let mut table = vec![0u128; (max_t + 1) * stride_w * half_2k];

    // Precompute 3^{s - 1 - j} mod 2^K for j = 0..=max_t.
    let mut pow3_coeff = vec![0u64; max_t + 1];
    for (j, slot) in pow3_coeff.iter_mut().enumerate() {
        let exp = s - 1 - j;
        let mut base = 1u64;
        let mut cur = 3u64 & mask;
        let mut e = exp;
        while e > 0 {
            if (e & 1) == 1 {
                base = base.wrapping_mul(cur) & mask;
            }
            e >>= 1;
            if e > 0 {
                cur = cur.wrapping_mul(cur) & mask;
            }
        }
        *slot = base;
    }

    #[allow(clippy::too_many_arguments)]
    fn dfs_suffix(
        t: usize,
        w_sum: usize,
        d_mod: u64,
        max_t: usize,
        k_bits: u32,
        max_w: usize,
        mask: u64,
        two_v: u64,
        inv3s: u64,
        half_2k: usize,
        stride_w: usize,
        pow3_coeff: &[u64],
        table: &mut [u128],
    ) {
        // j = t term has W_t = w_sum + u_{s-t}. For W_t >= K - 1, recursion stops.
        let thresh = (k_bits - 1) as usize;
        // Branch 1: u_next >= thresh - w_sum (terminates minimal suffix at length t + 1)
        let min_term_u = thresh.saturating_sub(w_sum).max(1);
        for u_last in min_term_u..=(max_w.saturating_sub(w_sum)) {
            let w_new = w_sum + u_last;
            let term = if (w_new as u32) < k_bits {
                (pow3_coeff[t + 1] << w_new) & mask
            } else {
                0
            };
            let d_final = (d_mod + term) & mask;
            let m_val = two_v.wrapping_sub(d_final).wrapping_mul(inv3s) & mask;
            debug_assert_eq!(m_val & 1, 1);
            let m_idx = (m_val >> 1) as usize;
            let idx = ((t + 1) * stride_w + w_new) * half_2k + m_idx;
            table[idx] += 1;
        }

        // Branch 2: continue suffix if t + 1 < max_t and w_sum + u_next <= K - 2
        if t + 1 < max_t {
            let max_cont = (k_bits as usize - 2).saturating_sub(w_sum);
            for u_cont in 1..=max_cont {
                let w_new = w_sum + u_cont;
                let term = (pow3_coeff[t + 1] << w_new) & mask;
                let d_new = (d_mod + term) & mask;
                dfs_suffix(
                    t + 1,
                    w_new,
                    d_new,
                    max_t,
                    k_bits,
                    max_w,
                    mask,
                    two_v,
                    inv3s,
                    half_2k,
                    stride_w,
                    pow3_coeff,
                    table,
                );
            }
        }
    }

    // j = 0 term is 3^{s - 1} * 2^0 mod 2^K.
    let d0 = pow3_coeff[0] & mask;
    dfs_suffix(
        0,
        0,
        d0,
        max_t,
        k_bits,
        max_w,
        mask,
        two_v,
        inv3s,
        half_2k,
        stride_w,
        &pow3_coeff,
        &mut table,
    );

    table
}

/// Exact disjoint binomial-convolution 2D joint histogram (`s >= r + K - 1`).
pub fn solve_2d_disjoint(
    r: u32,
    k_bits: u32,
    s: usize,
    v: usize,
    left_all: &[u128],
    binom: &BinomTable,
) -> Vec<u128> {
    assert!(s >= (r + k_bits - 1) as usize);
    let mod_r = pow3_u128(r) as usize;
    let half_2k = 1usize << (k_bits - 1);
    let max_t = (k_bits - 1) as usize;

    let min_ul = r as usize;
    let max_ul = v - (s - min_ul);
    let max_wt = v - min_ul;
    let right_table = build_right_suffix_table(s, v, k_bits, max_wt);
    let stride_w = max_wt + 1;

    // Precompute G[U_L][m_idx] = sum_{t, W_t} right_table[t][W_t][m_idx] * compositions(s - r - t, V - U_L - W_t).
    let ul_span = max_ul - min_ul + 1;
    let mut g_mat = vec![0u128; ul_span * half_2k];
    for (ul_off, ul) in (min_ul..=max_ul).enumerate() {
        for t in 1..=max_t {
            let s_mid = s - min_ul - t;
            let min_wt = (k_bits - 1) as usize;
            let limit_wt = (v - ul).saturating_sub(s_mid);
            for wt in min_wt..=limit_wt {
                let ways = binom.compositions(s_mid, v - ul - wt);
                if ways == 0 {
                    continue;
                }
                let r_off = (t * stride_w + wt) * half_2k;
                let g_off = ul_off * half_2k;
                for m_idx in 0..half_2k {
                    let rc = right_table[r_off + m_idx];
                    if rc != 0 {
                        g_mat[g_off + m_idx] += rc * ways;
                    }
                }
            }
        }
    }

    let mut joint = vec![0u128; mod_r * half_2k];
    for a in 0..mod_r {
        let j_off = a * half_2k;
        for (ul_off, ul) in (min_ul..=max_ul).enumerate() {
            let lc = left_all[ul * mod_r + a];
            if lc == 0 {
                continue;
            }
            let g_off = ul_off * half_2k;
            for m_idx in 0..half_2k {
                let gv = g_mat[g_off + m_idx];
                if gv != 0 {
                    joint[j_off + m_idx] += lc * gv;
                }
            }
        }
    }

    joint
}

/// Exact parallel direct-enumeration DFS over all compositions in `C(s, V)` for overlap `s <= 13`.
pub fn solve_2d_direct_dfs(
    r: u32,
    k_bits: u32,
    s: usize,
    v: usize,
    threads: usize,
) -> Vec<u128> {
    assert!(s > r as usize && s <= 15);
    let mod_r = pow3_u128(r) as usize;
    let half_2k = 1usize << (k_bits - 1);
    let mask = (1u64 << k_bits) - 1;
    let two_v = if v as u32 >= k_bits {
        0u64
    } else {
        (1u64 << v) & mask
    };
    let inv3s = inv_pow3_mod_pow2(s, k_bits);
    let inv3 = inv_pow3_mod_pow2(1, k_bits);
    let mut pow3_top = 1u64;
    for _ in 1..s {
        pow3_top = pow3_top.wrapping_mul(3) & mask;
    }

    // Precompute prefix weights: coeff[k] = (3^k * inv2(U)) % 3^r for k = 0..r.
    let mut inv2_tab = vec![0usize; v + 1];
    for (u_sum, slot) in inv2_tab.iter_mut().enumerate() {
        *slot = inv2_pow_mod_pow3_u128(u_sum as u32, mod_r as u128) as usize;
    }
    let mut pow3_r = vec![0usize; r as usize];
    for (k, slot) in pow3_r.iter_mut().enumerate() {
        *slot = pow3_u128(k as u32) as usize;
    }

    let max_u1 = v - (s - 1);
    let w = threads.clamp(1, 8).min(max_u1);

    #[allow(clippy::too_many_arguments)]
    fn dfs_comp(
        k: usize,
        u_sum: usize,
        a_cur: usize,
        u_buf: &mut [u32],
        r: usize,
        s: usize,
        v: usize,
        mod_r: usize,
        half_2k: usize,
        k_bits: u32,
        mask: u64,
        two_v: u64,
        inv3s: u64,
        inv3: u64,
        pow3_top: u64,
        inv2_tab: &[usize],
        pow3_r: &[usize],
        hist: &mut [u128],
    ) {
        if k == s - 1 {
            let u_last = (v - u_sum) as u32;
            u_buf[k] = u_last;
            // Compute m_u(K) from suffix of u_buf[..s].
            let mut d_mod = 0u64;
            let mut w_acc = 0u32;
            let mut p3 = pow3_top;
            for &uk in u_buf[..s].iter().rev() {
                if w_acc >= k_bits {
                    break;
                }
                d_mod = (d_mod + ((p3 << w_acc) & mask)) & mask;
                w_acc += uk;
                p3 = p3.wrapping_mul(inv3) & mask;
            }
            let m_val = two_v.wrapping_sub(d_mod).wrapping_mul(inv3s) & mask;
            let m_idx = (m_val >> 1) as usize;
            hist[a_cur * half_2k + m_idx] += 1;
            return;
        }

        let rem_parts = s - 1 - k;
        let max_uk = v - u_sum - rem_parts;
        for uk in 1..=max_uk {
            let next_sum = u_sum + uk;
            u_buf[k] = uk as u32;
            let next_a = if k < r {
                (a_cur + pow3_r[k] * inv2_tab[next_sum]) % mod_r
            } else {
                a_cur
            };
            dfs_comp(
                k + 1,
                next_sum,
                next_a,
                u_buf,
                r,
                s,
                v,
                mod_r,
                half_2k,
                k_bits,
                mask,
                two_v,
                inv3s,
                inv3,
                pow3_top,
                inv2_tab,
                pow3_r,
                hist,
            );
        }
    }

    if w == 1 {
        let mut hist = vec![0u128; mod_r * half_2k];
        let mut u_buf = vec![0u32; s];
        for u1 in 1..=max_u1 {
            u_buf[0] = u1 as u32;
            let a0 = inv2_tab[u1] % mod_r;
            dfs_comp(
                1,
                u1,
                a0,
                &mut u_buf,
                r as usize,
                s,
                v,
                mod_r,
                half_2k,
                k_bits,
                mask,
                two_v,
                inv3s,
                inv3,
                pow3_top,
                &inv2_tab,
                &pow3_r,
                &mut hist,
            );
        }
        return hist;
    }

    let u1_vals: Vec<usize> = (1..=max_u1).collect();
    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(w);
        for tid in 0..w {
            let u1_ref = &u1_vals;
            let inv2_ref = &inv2_tab;
            let pow3_ref = &pow3_r;
            handles.push(scope.spawn(move || {
                let mut local_hist = vec![0u128; mod_r * half_2k];
                let mut u_buf = vec![0u32; s];
                for &u1 in u1_ref.iter().skip(tid).step_by(w) {
                    u_buf[0] = u1 as u32;
                    let a0 = inv2_ref[u1] % mod_r;
                    dfs_comp(
                        1,
                        u1,
                        a0,
                        &mut u_buf,
                        r as usize,
                        s,
                        v,
                        mod_r,
                        half_2k,
                        k_bits,
                        mask,
                        two_v,
                        inv3s,
                        inv3,
                        pow3_top,
                        inv2_ref,
                        pow3_ref,
                        &mut local_hist,
                    );
                }
                local_hist
            }));
        }

        let mut merged = vec![0u128; mod_r * half_2k];
        for h in handles {
            let local = h.join().expect("h011b direct DFS worker panicked");
            for (dst, src) in merged.iter_mut().zip(local.iter()) {
                *dst += *src;
            }
        }
        merged
    })
}

/// Compute exact `TV_indep` and `C_L2` from integer joint histogram `joint[a * half_2k + m]`.
/// Uses exact `u128` cross-products `|C(a, m) * total - marg_a[a] * marg_m[m]|` to avoid `f64` cancellation.
pub fn compute_joint_metrics(
    joint: &[u128],
    mod_r: usize,
    half_2k: usize,
) -> (u128, f64, f64) {
    let mut marg_a = vec![0u128; mod_r];
    let mut marg_m = vec![0u128; half_2k];
    let mut total: u128 = 0;

    for a in 0..mod_r {
        let row = &joint[a * half_2k..(a + 1) * half_2k];
        let mut row_sum = 0u128;
        for (m, &c) in row.iter().enumerate() {
            row_sum += c;
            marg_m[m] += c;
        }
        marg_a[a] = row_sum;
        total += row_sum;
    }

    let total_f = total as f64;
    let total_sq = total_f * total_f;
    let total_quad = total_sq * total_sq;

    let mut l1_sum = NeumaierSum::default();
    let mut l2_sum = NeumaierSum::default();
    for a in 0..mod_r {
        let ma = marg_a[a];
        let row = &joint[a * half_2k..(a + 1) * half_2k];
        for (m, &c) in row.iter().enumerate() {
            let lhs = c.checked_mul(total).expect("u128 overflow in c * total");
            let rhs = ma.checked_mul(marg_m[m]).expect("u128 overflow in ma * mm");
            let diff_u = lhs.abs_diff(rhs) as f64;
            l1_sum.add(diff_u);
            l2_sum.add(diff_u * diff_u);
        }
    }

    let tv_indep = 0.5 * l1_sum.total() / total_sq;
    let c_l2 = (mod_r as f64) * (half_2k as f64) * l2_sum.total() / total_quad;
    (total, tv_indep, c_l2)
}

/// Run the full `H011-b` experiment for `(r, K) in [(3,4), (4,5), (6,5), (7,5), (8,5)]`, `s in [r+K-3, 30]`.
pub fn run_h011b(threads: usize) -> H011bResult {
    let t_all = Instant::now();
    let binom = BinomTable::new(64);
    let pairs_spec: [(u32, u32); 5] = [(3, 4), (4, 5), (6, 5), (7, 5), (8, 5)];
    let mut peak_ram_est_bytes: u64 = 0;
    let mut pairs = Vec::with_capacity(pairs_spec.len());

    for &(r, k_bits) in &pairs_spec {
        let mod_r = pow3_u128(r) as usize;
        let half_2k = 1usize << (k_bits - 1);
        let left_all = build_left_prefix_dp_u128(r, 60);
        peak_ram_est_bytes =
            peak_ram_est_bytes.max((left_all.len() * std::mem::size_of::<u128>()) as u64);

        let s_min = r + k_bits - 3;
        let s_disjoint_start = r + k_bits - 1;
        let tail_start_s = r + k_bits + 6;
        let mut points = Vec::with_capacity((30 - s_min + 1) as usize);

        for s in s_min..=30u32 {
            let v = 2 * s;
            let expected_total = binom.compositions(s as usize, v as usize);
            let joint = if s < s_disjoint_start {
                solve_2d_direct_dfs(r, k_bits, s as usize, v as usize, threads)
            } else {
                let disjoint =
                    solve_2d_disjoint(r, k_bits, s as usize, v as usize, &left_all, &binom);
                if s == s_disjoint_start {
                    let direct = solve_2d_direct_dfs(r, k_bits, s as usize, v as usize, threads);
                    assert_eq!(
                        disjoint, direct,
                        "2D disjoint vs direct mismatch at r={r}, K={k_bits}, s={s}"
                    );
                }
                disjoint
            };

            let (total_words, tv_indep, c_l2) = compute_joint_metrics(&joint, mod_r, half_2k);
            assert_eq!(total_words, expected_total);

            let sf = s as f64;
            points.push(H011bPoint {
                r,
                k_bits,
                s,
                v,
                total_words,
                is_overlap: s < s_disjoint_start,
                tv_indep,
                c_l2,
                s_tv: sf * tv_indep,
                s2_c_l2: sf * sf * c_l2,
            });
        }

        let mut tail_x = Vec::new();
        let mut tail_tv = Vec::new();
        let mut tail_cl2 = Vec::new();
        let mut tail_stv = Vec::new();
        for p in &points {
            if p.s >= tail_start_s {
                tail_x.push(p.s as f64);
                tail_tv.push(p.tv_indep);
                tail_cl2.push(p.c_l2);
                tail_stv.push(p.s_tv);
            }
        }
        let slope_tv = ols_log_log_slope(&tail_x, &tail_tv);
        let slope_c_l2 = ols_log_log_slope(&tail_x, &tail_cl2);
        let stv_min = tail_stv.iter().copied().fold(f64::INFINITY, f64::min);
        let stv_max = tail_stv.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        let stv_mean = tail_stv.iter().sum::<f64>() / (tail_stv.len() as f64);
        let s_tv_tail_var_pct = (stv_max - stv_min) / stv_mean * 100.0;

        let overlap_pt = points.first().unwrap();
        let s30_pt = points.last().unwrap();
        debug_assert_eq!(overlap_pt.s, s_min);
        debug_assert_eq!(s30_pt.s, 30);

        pairs.push(H011bPairSummary {
            r,
            k_bits,
            tail_start_s,
            slope_tv,
            slope_c_l2,
            s_tv_tail_var_pct,
            overlap_s: overlap_pt.s,
            overlap_s2_c_l2: overlap_pt.s2_c_l2,
            disjoint_s30_s2_c_l2: s30_pt.s2_c_l2,
            overlap_jump_ratio: overlap_pt.s2_c_l2 / s30_pt.s2_c_l2,
            points,
        });
    }

    // Also include a quick sanity check that `compute_m_u_mod2k` is exercised without dead-code warnings.
    debug_assert_eq!(compute_m_u_mod2k(&[2, 2], 4, 4) & 1, 1);

    H011bResult {
        pairs,
        peak_ram_est_bytes,
        total_wall_ms: t_all.elapsed().as_secs_f64() * 1_000.0,
    }
}
