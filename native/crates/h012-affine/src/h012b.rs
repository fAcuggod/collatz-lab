//! Module B (H012-b): Matched-slope Horner 1D shell DP and exact 2D decoupling DP.

use std::time::Instant;

use collatz_core::{mul_mod_u128, pow_mod_u128};

use crate::math::{
    c_mod_u128, comb_u128, inv_mod_u128, matched_alpha, ols_log_log_slope, ord_mod, pow_u128,
    pow_u64,
};

/// Exact shell energy metrics for `(q, c, s, V)`.
#[derive(Clone, Debug)]
pub struct ShellRow {
    pub q: u64,
    pub c: i64,
    pub s: u32,
    pub v_total: u32,
    pub total: u128,
    pub energies: Vec<f64>,
    pub shot_sm1: f64,
    pub shot_s: f64,
    pub rebound_top: f64,
    pub cutoff_sm1: f64,
    pub shot_ratio_sm1: f64,
}

/// Exact 2D joint distribution metrics for `(q, c, r, K, s, V)`.
#[derive(Clone, Debug)]
pub struct Dp2dRow {
    pub q: u64,
    pub c: i64,
    pub r: u32,
    pub k_bits: u32,
    pub s: u32,
    pub v_total: u32,
    pub mode: &'static str,
    pub tv_indep: f64,
    pub c_l2: f64,
    pub s_tv: f64,
    pub s2_c_l2: f64,
}

/// Aggregated 2D decoupling block over `s in [r+K+6, 30]` plus overlap `s = r+K-3`.
#[derive(Clone, Debug)]
pub struct DecouplingBlock {
    pub q: u64,
    pub alpha: u32,
    pub r: u32,
    pub k_bits: u32,
    pub slope_tv: f64,
    pub slope_c_l2: f64,
    pub s_tv_variation: f64,
    pub overlap_s: u32,
    pub overlap_jump: f64,
    pub overlap_row: Dp2dRow,
    pub tail_rows: Vec<Dp2dRow>,
}

/// Full H012-b output bundle.
#[derive(Clone, Debug)]
pub struct H012bOutput {
    pub shells_q3: Vec<ShellRow>,
    pub shells_q5: Vec<ShellRow>,
    pub shells_q7: Vec<ShellRow>,
    pub decoupling_2d: Vec<DecouplingBlock>,
    pub stat_dl_q3: Vec<f64>,
    pub stat_dl_q5: Vec<f64>,
    pub stat_dl_q7: Vec<f64>,
    pub peak_vec_bytes: usize,
    pub timing_ms: f64,
}

/// Exact `u128` flat Horner 1D DP counting compositions `u in C(s, V)` grouped by `D_u^{(q)} mod q^s`.
///
/// Uses slack indexing `slack = w - k` in `0..=(V - s)` and addition-only transitions `nd += 2^u mod q^s`.
pub fn horner_1d_counts_gen(q: u64, s: u32, v_total: u32) -> Vec<u128> {
    assert!(s >= 1 && v_total >= s, "Expected s >= 1 and V >= s, got s={s}, V={v_total}");
    let modulus = pow_u64(q, s) as usize;
    let slack_len = (v_total - s + 1) as usize;
    let stride = modulus;

    let mut prev = vec![0u128; slack_len * stride];
    let mut curr = vec![0u128; slack_len * stride];

    // k = 1: w = u in 1..=(V - s + 1), d = 0 -> nd = (2^u * 0 + 1) % modulus = 1 (or 0 if mod == 1).
    let d1 = 1 % modulus;
    for slack in 0..slack_len {
        prev[slack * stride + d1] = 1;
    }

    let pow2_steps: Vec<usize> = (1..=slack_len)
        .map(|u| pow_mod_u128(2, u as u64, modulus as u128) as usize)
        .collect();

    for k in 2..=s {
        curr.fill(0);
        let qk1 = (pow_u64(q, k - 1) as usize) % modulus;
        let ns_start = if k == s { slack_len - 1 } else { 0 };
        for slack in 0..slack_len {
            let prev_row = &prev[slack * stride..(slack + 1) * stride];
            // Only transitions with nslack = slack + (u - 1) >= ns_start.
            let min_ns = slack.max(ns_start);
            for nslack in min_ns..slack_len {
                let u_idx = nslack - slack; // corresponds to u = u_idx + 1
                let step = pow2_steps[u_idx];
                let curr_row = &mut curr[nslack * stride..(nslack + 1) * stride];
                let mut nd = qk1;
                for &cnt in prev_row {
                    if cnt != 0 {
                        curr_row[nd] = curr_row[nd]
                            .checked_add(cnt)
                            .expect("u128 overflow in horner_1d_counts_gen");
                    }
                    nd += step;
                    if nd >= modulus {
                        nd -= modulus;
                    }
                }
            }
        }
        std::mem::swap(&mut prev, &mut curr);
    }

    let last_offset = (slack_len - 1) * stride;
    prev[last_offset..last_offset + stride].to_vec()
}

/// Compute exact shell energies `E_1..E_s`, shot noise, rebound, and cutoff ratio.
///
/// Since `gcd(c, q) = 1` and `gcd(2^V, q) = 1`, `d |-> c * d * 2^{-V} mod q^r` is a bijection on
/// `Z / q^r Z`, so summing squared probabilities after folding `d_counts` yields exact `L_r`.
pub fn shell_metrics_gen(
    q: u64,
    c: i64,
    s: u32,
    v_total: u32,
    d_counts_mod_qs: &[u128],
    stat_delta_l: &[f64],
) -> ShellRow {
    let total = comb_u128(v_total - 1, s - 1);
    let sum_counts: u128 = d_counts_mod_qs.iter().fold(0u128, |a, &b| {
        a.checked_add(b).expect("u128 overflow summing d_counts")
    });
    assert_eq!(
        sum_counts, total,
        "Count vector does not sum to binom({}-1, {}-1) = {total}",
        v_total, s
    );
    let modulus = pow_u64(q, s) as usize;
    assert_eq!(d_counts_mod_qs.len(), modulus);

    let inv_total = 1.0 / (total as f64);
    let mut cum_l = vec![1.0f64; (s + 1) as usize];
    let mut cur_hist = d_counts_mod_qs.to_vec();
    let mut cur_len = modulus;

    for r in (1..=s).rev() {
        let mut sq_sum = 0.0f64;
        for &cnt in &cur_hist[..cur_len] {
            if cnt != 0 {
                let p = (cnt as f64) * inv_total;
                sq_sum += p * p;
            }
        }
        cum_l[r as usize] = (cur_len as f64) * sq_sum;
        if r > 1 {
            let next_len = cur_len / (q as usize);
            let mut next_hist = vec![0u128; next_len];
            let mut base = 0usize;
            for _ in 0..q {
                for i in 0..next_len {
                    next_hist[i] += cur_hist[base + i];
                }
                base += next_len;
            }
            cur_hist = next_hist;
            cur_len = next_len;
        }
    }

    let energies: Vec<f64> = (1..=s as usize)
        .map(|r| cum_l[r] - cum_l[r - 1])
        .collect();

    let d_q = ord_mod(2, q) as f64;
    let total_f = total as f64;
    let shot_sm1 = if s >= 2 {
        ((q - 1) as f64) * (pow_u128(q as u128, s - 2) as f64) / total_f
    } else {
        ((q as f64) / d_q) / total_f
    };
    let shot_s = if s >= 2 {
        ((q - 1) as f64) * (pow_u128(q as u128, s - 1) as f64) / total_f
    } else {
        shot_sm1
    };
    let rebound_top = if s >= 2 && energies[(s - 2) as usize] > 0.0 {
        energies[(s - 1) as usize] / energies[(s - 2) as usize]
    } else {
        f64::NAN
    };
    let cutoff_sm1 = if s >= 2 && energies[(s - 2) as usize] > 0.0 && stat_delta_l[(s - 2) as usize] > 0.0 {
        energies[(s - 2) as usize] / stat_delta_l[(s - 2) as usize]
    } else {
        f64::NAN
    };
    let shot_ratio_sm1 = if s >= 2 && energies[(s - 2) as usize] > 0.0 {
        shot_sm1 / energies[(s - 2) as usize]
    } else {
        f64::NAN
    };

    ShellRow {
        q,
        c,
        s,
        v_total,
        total,
        energies,
        shot_sm1,
        shot_s,
        rebound_top,
        cutoff_sm1,
        shot_ratio_sm1,
    }
}

fn joint_metrics_from_flat(
    joint: &[u128],
    pa: &[u128],
    pm: &[u128],
    total: u128,
    mod_q: usize,
    mod_2: usize,
) -> (f64, f64) {
    let inv_t = 1.0 / (total as f64);
    let mut tv = 0.0f64;
    let mut l2 = 0.0f64;
    for a in 0..mod_q {
        let ca = pa[a];
        if ca == 0 {
            continue;
        }
        let pa_f = (ca as f64) * inv_t;
        let row = &joint[a * mod_2..(a + 1) * mod_2];
        for m in 0..mod_2 {
            let cm = pm[m];
            if cm == 0 {
                continue;
            }
            let diff = (row[m] as f64) * inv_t - pa_f * ((cm as f64) * inv_t);
            tv += 0.5 * diff.abs();
            l2 += diff * diff;
        }
    }
    (tv, l2 * (mod_q as f64) * ((mod_2 / 2) as f64))
}

/// Exact `u128` 2D joint distribution via prefix/suffix convolution for disjoint `r + K - 1 <= s`.
pub fn exact_2d_disjoint_dp_gen(
    q: u64,
    c: i64,
    r: u32,
    k_bits: u32,
    s: u32,
    v_total: u32,
) -> Dp2dRow {
    let t_len = k_bits - 1;
    assert!(
        q >= 3 && (q & 1) == 1 && r >= 1 && k_bits >= 1 && r + t_len <= s && k_bits <= v_total,
        "Disjoint precondition failed for q={q}, r={r}, K={k_bits}, s={s}, V={v_total}"
    );
    let mod_q = pow_u64(q, r) as usize;
    let mod_2 = 1usize << k_bits;
    let mask_2 = mod_2 - 1;
    let q_u128 = q as u128;
    let mod_q_u128 = mod_q as u128;
    let mod_2_u128 = mod_2 as u128;
    let c_mod_q = c_mod_u128(c, mod_q_u128) as usize;
    let c_mod_2 = c_mod_u128(c, mod_2_u128) as usize;
    let neg_c_mod_2 = (mod_2 - c_mod_2) & mask_2;
    let inv2_q = (mod_q_u128 + 1) >> 1;
    let q_s_mod2 = pow_mod_u128(q_u128, s as u64, mod_2_u128);
    let inv_qs_2 = inv_mod_u128(q_s_mod2, mod_2_u128) as usize;

    let max_slack = (v_total - s) as usize;
    let slack_len = max_slack + 1;

    // Prefix DP over `k = 1..=r`: indexed by `slack = w - k` in `0..=max_slack`.
    let mut pref = vec![0u128; slack_len * mod_q];
    let mut npref = vec![0u128; slack_len * mod_q];
    for u in 1..=slack_len {
        let term = pow_mod_u128(inv2_q, u as u64, mod_q_u128) as usize;
        pref[(u - 1) * mod_q + term] += 1;
    }
    for k in 2..=r {
        npref.fill(0);
        let qk1 = pow_mod_u128(q_u128, (k - 1) as u64, mod_q_u128);
        for slack in 0..slack_len {
            let row = &pref[slack * mod_q..(slack + 1) * mod_q];
            for nslack in slack..slack_len {
                let nw = k as usize + nslack;
                let term = mul_mod_u128(
                    qk1,
                    pow_mod_u128(inv2_q, nw as u64, mod_q_u128),
                    mod_q_u128,
                ) as usize;
                let dst = &mut npref[nslack * mod_q..(nslack + 1) * mod_q];
                let mut nv = term;
                for &cnt in row {
                    if cnt != 0 {
                        dst[nv] = dst[nv]
                            .checked_add(cnt)
                            .expect("u128 overflow in disjoint prefix DP");
                    }
                    nv += 1;
                    if nv == mod_q {
                        nv = 0;
                    }
                }
            }
        }
        std::mem::swap(&mut pref, &mut npref);
    }

    // Suffix DP over `step = 1..=t_len`: indexed by `slack = w - step` in `0..=max_slack`.
    let mut suff = vec![0u128; slack_len * mod_2];
    let mut nsuff = vec![0u128; slack_len * mod_2];
    let init_d = pow_mod_u128(q_u128, (s - 1) as u64, mod_2_u128) as usize;
    if t_len == 0 {
        suff[init_d] = 1;
    } else {
        let qm1 = pow_mod_u128(q_u128, (s - 2) as u64, mod_2_u128) as usize;
        for u in 1..=slack_len {
            let add = if u < k_bits as usize {
                (qm1 << u) & mask_2
            } else {
                0
            };
            let nv = (init_d + add) & mask_2;
            suff[(u - 1) * mod_2 + nv] += 1;
        }
        for step in 2..=t_len {
            nsuff.fill(0);
            let qm = pow_mod_u128(q_u128, (s - 1 - step) as u64, mod_2_u128) as usize;
            for slack in 0..slack_len {
                let row = &suff[slack * mod_2..(slack + 1) * mod_2];
                for nslack in slack..slack_len {
                    let nw = step as usize + nslack;
                    let add = if nw < k_bits as usize {
                        (qm << nw) & mask_2
                    } else {
                        0
                    };
                    let dst = &mut nsuff[nslack * mod_2..(nslack + 1) * mod_2];
                    for (val, &cnt) in row.iter().enumerate() {
                        if cnt != 0 {
                            let nv = (val + add) & mask_2;
                            dst[nv] = dst[nv]
                                .checked_add(cnt)
                                .expect("u128 overflow in disjoint suffix DP");
                        }
                    }
                }
            }
            std::mem::swap(&mut suff, &mut nsuff);
        }
    }

    let mid_s = s - r - t_len;
    let total = comb_u128(v_total - 1, s - 1);
    let mut joint = vec![0u128; mod_q * mod_2];
    let mut pa = vec![0u128; mod_q];
    let mut pm = vec![0u128; mod_2];

    let a_map: Vec<usize> = (0..mod_q)
        .map(|p| mul_mod_u128(c_mod_q as u128, p as u128, mod_q_u128) as usize)
        .collect();
    let m_map: Vec<usize> = (0..mod_2)
        .map(|d| (((neg_c_mod_2 * d) & mask_2) * inv_qs_2) & mask_2)
        .collect();

    let max_sr = if t_len == 0 { 0 } else { max_slack };
    for sl in 0..=max_slack {
        let wl = r + sl as u32;
        let dl = &pref[sl * mod_q..(sl + 1) * mod_q];
        for sr in 0..=max_sr {
            let wr = t_len + sr as u32;
            if wl + wr > v_total {
                continue;
            }
            let rem_v = v_total - wl - wr;
            let ways = if mid_s == 0 {
                if rem_v == 0 { 1 } else { 0 }
            } else if rem_v >= mid_s {
                comb_u128(rem_v - 1, mid_s - 1)
            } else {
                0
            };
            if ways == 0 {
                continue;
            }
            let dr = &suff[sr * mod_2..(sr + 1) * mod_2];
            for (p_val, &ca) in dl.iter().enumerate() {
                if ca == 0 {
                    continue;
                }
                let a_res = a_map[p_val];
                let ca_ways = ca
                    .checked_mul(ways)
                    .expect("u128 overflow in disjoint ca*ways");
                let jrow = &mut joint[a_res * mod_2..(a_res + 1) * mod_2];
                for (d_val, &cm) in dr.iter().enumerate() {
                    if cm == 0 {
                        continue;
                    }
                    let m_res = m_map[d_val];
                    let wgt = ca_ways
                        .checked_mul(cm)
                        .expect("u128 overflow in disjoint wgt");
                    jrow[m_res] = jrow[m_res]
                        .checked_add(wgt)
                        .expect("u128 overflow in disjoint joint");
                    pa[a_res] = pa[a_res]
                        .checked_add(wgt)
                        .expect("u128 overflow in disjoint pa");
                    pm[m_res] = pm[m_res]
                        .checked_add(wgt)
                        .expect("u128 overflow in disjoint pm");
                }
            }
        }
    }

    let mass: u128 = pa.iter().sum();
    assert_eq!(mass, total, "2D disjoint DP mass mismatch");
    let (tv_indep, c_l2) = joint_metrics_from_flat(&joint, &pa, &pm, total, mod_q, mod_2);
    let sf = s as f64;
    Dp2dRow {
        q,
        c,
        r,
        k_bits,
        s,
        v_total,
        mode: "disjoint",
        tv_indep,
        c_l2,
        s_tv: sf * tv_indep,
        s2_c_l2: sf * sf * c_l2,
    }
}

/// Exact `u128` joint DP over `(w, p_r mod q^r, d_2k mod 2^K)` for arbitrary (including overlap) `s`.
pub fn exact_2d_overlap_dp_gen(
    q: u64,
    c: i64,
    r: u32,
    k_bits: u32,
    s: u32,
    v_total: u32,
) -> Dp2dRow {
    assert!(
        q >= 3 && (q & 1) == 1 && s >= 1 && v_total >= s && k_bits <= v_total + 1,
        "Invalid overlap parameters q={q}, r={r}, K={k_bits}, s={s}, V={v_total}"
    );
    let mod_q = pow_u64(q, r) as usize;
    let mod_2 = 1usize << k_bits;
    let mask_2 = mod_2 - 1;
    let stride = mod_q * mod_2;
    let q_u128 = q as u128;
    let mod_q_u128 = mod_q as u128;
    let mod_2_u128 = mod_2 as u128;
    let inv2_q = (mod_q_u128 + 1) >> 1;
    let c_mod_q = c_mod_u128(c, mod_q_u128) as usize;
    let c_mod_2 = c_mod_u128(c, mod_2_u128) as usize;
    let q_s_mod2 = pow_mod_u128(q_u128, s as u64, mod_2_u128);
    let inv_qs_2 = inv_mod_u128(q_s_mod2, mod_2_u128) as usize;
    let two_v_2 = if v_total < k_bits {
        (1usize << v_total) & mask_2
    } else {
        0
    };

    let slack_len = (v_total - s + 1) as usize;
    let mut prev = vec![0u128; slack_len * stride];
    let mut curr = vec![0u128; slack_len * stride];

    // k = 1: start from (p=0, d=0)
    for u in 1..=slack_len {
        let add_q = if 1 <= r {
            pow_mod_u128(inv2_q, u as u64, mod_q_u128) as usize
        } else {
            0
        };
        let nd = 1usize & mask_2;
        prev[(u - 1) * stride + add_q * mod_2 + nd] += 1;
    }

    for k in 2..=s {
        curr.fill(0);
        let qk1_q = if k <= r {
            pow_mod_u128(q_u128, (k - 1) as u64, mod_q_u128)
        } else {
            0
        };
        let qk1_2 = pow_mod_u128(q_u128, (k - 1) as u64, mod_2_u128) as usize;
        for slack in 0..slack_len {
            let src = &prev[slack * stride..(slack + 1) * stride];
            for nslack in slack..slack_len {
                let u = nslack - slack + 1;
                let nw = k as usize + nslack;
                let add_q = if k <= r {
                    mul_mod_u128(
                        qk1_q,
                        pow_mod_u128(inv2_q, nw as u64, mod_q_u128),
                        mod_q_u128,
                    ) as usize
                } else {
                    0
                };
                let dst = &mut curr[nslack * stride..(nslack + 1) * stride];
                for p_val in 0..mod_q {
                    let np_val = if k <= r {
                        let t = p_val + add_q;
                        if t >= mod_q { t - mod_q } else { t }
                    } else {
                        p_val
                    };
                    let srow = &src[p_val * mod_2..(p_val + 1) * mod_2];
                    let drow = &mut dst[np_val * mod_2..(np_val + 1) * mod_2];
                    for (d_val, &cnt) in srow.iter().enumerate() {
                        if cnt == 0 {
                            continue;
                        }
                        let shifted = if u < k_bits as usize {
                            (d_val << u) & mask_2
                        } else {
                            0
                        };
                        let nd = (shifted + qk1_2) & mask_2;
                        drow[nd] = drow[nd]
                            .checked_add(cnt)
                            .expect("u128 overflow in overlap DP");
                    }
                }
            }
        }
        std::mem::swap(&mut prev, &mut curr);
    }

    let final_row = &prev[(slack_len - 1) * stride..slack_len * stride];
    let total = comb_u128(v_total - 1, s - 1);
    let mut joint = vec![0u128; mod_q * mod_2];
    let mut pa = vec![0u128; mod_q];
    let mut pm = vec![0u128; mod_2];

    for p_val in 0..mod_q {
        let a_res = mul_mod_u128(c_mod_q as u128, p_val as u128, mod_q_u128) as usize;
        let srow = &final_row[p_val * mod_2..(p_val + 1) * mod_2];
        let jrow = &mut joint[a_res * mod_2..(a_res + 1) * mod_2];
        for (d_val, &cnt) in srow.iter().enumerate() {
            if cnt == 0 {
                continue;
            }
            let cd = (c_mod_2 * d_val) & mask_2;
            let rhs = (two_v_2 + mod_2 - cd) & mask_2;
            let m_res = (rhs * inv_qs_2) & mask_2;
            jrow[m_res] = jrow[m_res]
                .checked_add(cnt)
                .expect("u128 overflow in overlap joint");
            pa[a_res] = pa[a_res]
                .checked_add(cnt)
                .expect("u128 overflow in overlap pa");
            pm[m_res] = pm[m_res]
                .checked_add(cnt)
                .expect("u128 overflow in overlap pm");
        }
    }

    let mass: u128 = pa.iter().sum();
    assert_eq!(mass, total, "2D overlap DP mass mismatch");
    let (tv_indep, c_l2) = joint_metrics_from_flat(&joint, &pa, &pm, total, mod_q, mod_2);
    let sf = s as f64;
    Dp2dRow {
        q,
        c,
        r,
        k_bits,
        s,
        v_total,
        mode: "overlap",
        tv_indep,
        c_l2,
        s_tv: sf * tv_indep,
        s2_c_l2: sf * sf * c_l2,
    }
}

/// Run full H012-b matched-slope shells and 2D decoupling sweeps.
pub fn run_h012b(stat_dl_q3: &[f64], stat_dl_q5: &[f64], stat_dl_q7: &[f64]) -> H012bOutput {
    let t0 = Instant::now();
    let mut peak_vec_bytes = 0usize;

    let run_shell_range = |q: u64, s_range: std::ops::RangeInclusive<u32>, stat_dl: &[f64], peak: &mut usize| -> Vec<ShellRow> {
        let alpha = matched_alpha(q);
        let mut out = Vec::new();
        for s in s_range {
            let v_total = alpha * s;
            let slack_len = (v_total - s + 1) as usize;
            let modulus = pow_u64(q, s) as usize;
            let est = 2 * slack_len * modulus * std::mem::size_of::<u128>();
            if est > *peak {
                *peak = est;
            }
            let counts = horner_1d_counts_gen(q, s, v_total);
            out.push(shell_metrics_gen(q, 1, s, v_total, &counts, stat_dl));
        }
        out
    };

    let shells_q3 = run_shell_range(3, 4..=10, stat_dl_q3, &mut peak_vec_bytes);
    let shells_q5 = run_shell_range(5, 3..=8, stat_dl_q5, &mut peak_vec_bytes);
    let shells_q7 = run_shell_range(7, 3..=6, stat_dl_q7, &mut peak_vec_bytes);

    let mut decoupling_2d = Vec::new();
    for &q in &[3u64, 5, 7] {
        let alphas: &[u32] = if q == 3 {
            &[2]
        } else if q == 5 {
            &[2, 3]
        } else {
            &[2, 4]
        };
        for &alpha in alphas {
            for &(r, k_bits) in &[(2u32, 4u32), (3u32, 4u32)] {
                let tail_start = r + k_bits + 6;
                let mut tail_rows = Vec::new();
                for s in tail_start..=30 {
                    tail_rows.push(exact_2d_disjoint_dp_gen(q, 1, r, k_bits, s, alpha * s));
                }
                let s_ov = r + k_bits - 3;
                let ov_row = exact_2d_overlap_dp_gen(q, 1, r, k_bits, s_ov, alpha * s_ov);

                let ss: Vec<f64> = tail_rows.iter().map(|row| row.s as f64).collect();
                let tvs: Vec<f64> = tail_rows.iter().map(|row| row.tv_indep).collect();
                let cl2s: Vec<f64> = tail_rows.iter().map(|row| row.c_l2).collect();
                let stvs: Vec<f64> = tail_rows.iter().map(|row| row.s_tv).collect();
                let stv_min = stvs.iter().copied().fold(f64::INFINITY, f64::min);
                let stv_max = stvs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                let stv_mean = stvs.iter().sum::<f64>() / (stvs.len() as f64);
                let s_tv_variation = (stv_max - stv_min) / stv_mean;
                let overlap_jump = ov_row.s2_c_l2 / tail_rows.last().unwrap().s2_c_l2;

                decoupling_2d.push(DecouplingBlock {
                    q,
                    alpha,
                    r,
                    k_bits,
                    slope_tv: ols_log_log_slope(&ss, &tvs),
                    slope_c_l2: ols_log_log_slope(&ss, &cl2s),
                    s_tv_variation,
                    overlap_s: s_ov,
                    overlap_jump,
                    overlap_row: ov_row,
                    tail_rows,
                });
            }
        }
    }

    let timing_ms = t0.elapsed().as_secs_f64() * 1000.0;
    H012bOutput {
        shells_q3,
        shells_q5,
        shells_q7,
        decoupling_2d,
        stat_dl_q3: stat_dl_q3.to_vec(),
        stat_dl_q5: stat_dl_q5.to_vec(),
        stat_dl_q7: stat_dl_q7.to_vec(),
        peak_vec_bytes,
        timing_ms,
    }
}
