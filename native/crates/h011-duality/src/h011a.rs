//! H011-a: Exact 1D Backward Horner DP for fixed `(s, V=2s)`, Parseval shell spectrum `E_r`,
//! shot-noise baselines, and H010 stationary `Delta_L_r(pi_r)` comparison (`s = 6..=14`).

use std::time::Instant;

use collatz_core::{inv2_pow_mod_pow3_u128, pow3_u128, pow3_u64, pow_mod_u128};

use crate::math::NeumaierSum;

#[derive(Clone, Debug)]
pub struct H011aRecord {
    pub s: u32,
    pub v: u32,
    pub total_words: u128,
    pub n_mod_1: u128,
    pub n_mod_minus1: u128,
    /// `L_s(r)` for `r = 0..=s` (length `s + 1`).
    pub l_s: Vec<f64>,
    /// `E_r = L_s(r) - L_s(r - 1)` for `r = 1..=s` (length `s`).
    pub e_r: Vec<f64>,
    /// Multinomial shot baseline `shot_r` for `r = 1..=s` (length `s`).
    pub shot_r: Vec<f64>,
    /// Exact H010 `Delta_L_r(pi_r)` for `r = 1..=s` (length `s`).
    pub delta_l_pi: Vec<f64>,
    pub shot_s1_over_es1: f64,
    pub shot_s_over_es: f64,
    pub es_over_es1: f64,
    pub es1_over_delta_ls1: f64,
    pub wall_ms: f64,
}

#[derive(Clone, Debug)]
pub struct H011aResult {
    pub records: Vec<H011aRecord>,
    pub peak_ram_est_bytes: u64,
    pub total_wall_ms: f64,
}

/// Exact `H010` spine-folded backward cyclic solver returning `Delta_L_r(pi_r)` for `r = 1..=r_max`.
pub fn compute_h010_delta_l(r_max: u32) -> Vec<f64> {
    assert!((1..=16).contains(&r_max));
    let mut h_prev: Vec<f64> = vec![1.0];
    let mut out = Vec::with_capacity(r_max as usize);

    for r in 1..=r_max {
        let m_size = pow3_u64(r);
        let n_size = pow3_u64(r - 1);
        let inv4 = inv2_pow_mod_pow3_u128(2, m_size as u128) as u64;

        let half_mod = |y: u64, m: u64| -> u64 {
            if (y & 1) == 0 {
                y >> 1
            } else {
                (((y as u128) + (m as u128)) >> 1) as u64
            }
        };
        let lookup = |h: &[f64], mod_prev: u64, y: u64| -> f64 {
            if mod_prev == 1 {
                1.0
            } else {
                match y % 3 {
                    0 => 0.0,
                    1 => h[(y / 3) as usize],
                    _ => 2.0 * h[(half_mod(y, mod_prev) / 3) as usize],
                }
            }
        };
        let c0_branch = |y: u64| -> u64 {
            match y % 3 {
                1 => ((4u128 * (y as u128) - 1) / 3) as u64,
                2 => ((2u128 * (y as u128) - 1) / 3) as u64,
                _ => unreachable!(),
            }
        };

        let lim = (n_size as usize).min(64);
        let mut cur = pow_mod_u128(4, (lim - 1) as u64, m_size as u128) as u64;
        let mut acc = 0.0_f64;
        for _ in 0..lim {
            let c0 = c0_branch(cur);
            let a_t = 0.25 * lookup(&h_prev, n_size, c0 % n_size);
            acc = a_t + 0.25 * acc;
            cur = ((cur as u128 * inv4 as u128) % (m_size as u128)) as u64;
        }
        let denom = if n_size < 64 {
            1.0 - 4.0_f64.powi(-(n_size as i32))
        } else {
            1.0
        };
        let g_0 = acc / denom;

        let mut h_r = vec![0.0_f64; n_size as usize];
        h_r[0] = g_0;

        let mut sum_a_gnext = NeumaierSum::default();
        let mut g_next = g_0;
        let mut cur_k = inv4;
        for _ in 1..n_size {
            let c0 = c0_branch(cur_k);
            let a_k = 0.25 * lookup(&h_prev, n_size, c0 % n_size);
            let g_k = a_k + 0.25 * g_next;
            h_r[((cur_k - 1) / 3) as usize] = g_k;
            sum_a_gnext.add(a_k * g_next);
            g_next = g_k;
            cur_k = ((cur_k as u128 * inv4 as u128) % (m_size as u128)) as u64;
        }
        let a_0 = 0.25 * lookup(&h_prev, n_size, 1 % n_size);
        sum_a_gnext.add(a_0 * g_next);

        let delta_l = 8.0 * (n_size as f64) * sum_a_gnext.total();
        out.push(delta_l);
        h_prev = h_r;
    }

    out
}

/// Exact backward Horner 1D DP computing residue counts `counts[a]` (`a in 0..3^s`) at `(s, V)`.
/// Supports any `1 <= s <= 14` and `V >= s` as long as `binom(V-1, s-1) <= u32::MAX`.
pub fn backward_horner_counts_u32(s: u32, v: u32, threads: usize) -> (Vec<u32>, u64) {
    assert!((1..=14).contains(&s));
    assert!(v >= s);
    let total_est = crate::math::BinomTable::new((v as usize).max(1)).compositions(s as usize, v as usize);
    assert!(
        total_est <= u128::from(u32::MAX),
        "binom(V-1, s-1)={total_est} exceeds u32::MAX for s={s}, V={v}"
    );
    let rem_span = (v - s + 1) as usize;
    let mut peak_bytes: u64 = 0;

    if s == 1 {
        let mut counts = vec![0u32; 3];
        let a = if (v & 1) == 1 { 2 } else { 1 };
        counts[a] = 1;
        return (counts, 12);
    }

    // Stage m = 1 (k = s): modulus = 3^1 = 3.
    let mut mod_prev = 3usize;
    let mut dp_prev = vec![0u32; rem_span * mod_prev];
    for idx in 0..rem_span {
        let rem = idx + 1;
        let a = if (rem & 1) == 1 { 2 } else { 1 };
        dp_prev[idx * 3 + a] = 1;
    }
    peak_bytes = peak_bytes.max((dp_prev.len() * std::mem::size_of::<u32>()) as u64);

    let w = threads.clamp(1, 8);

    // Stages m = 2 ..= s - 1
    for _m in 2..s {
        let mod_cur = mod_prev * 3;
        let mut dp_cur = vec![0u32; rem_span * mod_cur];
        let cur_bytes = ((dp_prev.len() + dp_cur.len()) * std::mem::size_of::<u32>()) as u64;
        peak_bytes = peak_bytes.max(cur_bytes);

        let half_lim = mod_cur.div_ceil(2);

        // rem_idx = 0 (rem = m, u_k = 1 only)
        {
            let prev_row = &dp_prev[0..mod_prev];
            let cur_row = &mut dp_cur[0..mod_cur];
            for (a_prev, &c) in prev_row.iter().enumerate() {
                if c != 0 {
                    let x = 1 + 3 * a_prev; // < mod_cur
                    let a_new = if (x & 1) == 0 {
                        x >> 1
                    } else {
                        (x + mod_cur) >> 1
                    };
                    cur_row[a_new] += c;
                }
            }
        }

        // rem_idx = 1..rem_span: u_k >= 2 from dp_cur[rem_idx - 1] + u_k = 1 from dp_prev[rem_idx].
        for rem_idx in 1..rem_span {
            let (left, right) = dp_cur.split_at_mut(rem_idx * mod_cur);
            let prev_stage_row = &left[(rem_idx - 1) * mod_cur..rem_idx * mod_cur];
            let cur_row = &mut right[0..mod_cur];

            if w > 1 && mod_cur >= 200_000 {
                let chunk = mod_cur.div_ceil(w);
                std::thread::scope(|scope| {
                    for (tid, dst_chunk) in cur_row.chunks_mut(chunk).enumerate() {
                        let start = tid * chunk;
                        scope.spawn(move || {
                            for (offset, dst) in dst_chunk.iter_mut().enumerate() {
                                let j = start + offset;
                                let src_idx = if j < half_lim {
                                    2 * j
                                } else {
                                    2 * j - mod_cur
                                };
                                *dst = prev_stage_row[src_idx];
                            }
                        });
                    }
                });
            } else {
                for j in 0..half_lim {
                    cur_row[j] = prev_stage_row[2 * j];
                }
                for j in half_lim..mod_cur {
                    cur_row[j] = prev_stage_row[2 * j - mod_cur];
                }
            }

            let prev_row = &dp_prev[rem_idx * mod_prev..(rem_idx + 1) * mod_prev];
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

    // Final stage m = s (k = 1): only rem = V is needed.
    let mod_s = mod_prev * 3;
    let mut counts = vec![0u32; mod_s];
    let final_bytes = ((dp_prev.len() + counts.len()) * std::mem::size_of::<u32>()) as u64;
    peak_bytes = peak_bytes.max(final_bytes);

    for prev_rem_idx in 0..rem_span {
        let prev_rem = (s as usize - 1) + prev_rem_idx;
        let u1 = (v as usize) - prev_rem;
        let inv2_u1 = inv2_pow_mod_pow3_u128(u1 as u32, mod_s as u128) as usize;
        let prev_row = &dp_prev[prev_rem_idx * mod_prev..(prev_rem_idx + 1) * mod_prev];
        for (a_prev, &c) in prev_row.iter().enumerate() {
            if c != 0 {
                let x = 1 + 3 * a_prev;
                let a0 = (inv2_u1 * x) % mod_s;
                counts[a0] += c;
            }
        }
    }

    (counts, peak_bytes)
}

/// Run the full `H011-a` sweep for `s = 6..=14` at `V = 2s`.
pub fn run_h011a(threads: usize) -> H011aResult {
    let t_all = Instant::now();
    let delta_l_all = compute_h010_delta_l(14);
    let mut records = Vec::with_capacity(9);
    let mut peak_ram_est_bytes = 0u64;

    for s in 6..=14u32 {
        let t0 = Instant::now();
        let v = 2 * s;
        let (counts, bytes) = backward_horner_counts_u32(s, v, threads);
        peak_ram_est_bytes = peak_ram_est_bytes.max(bytes);

        let mod_s = counts.len();
        let total_words: u128 = counts.iter().map(|&c| u128::from(c)).sum();
        let total_f = total_words as f64;
        let denom_sq = total_f * total_f;

        let n_mod_1 = u128::from(counts[1]);
        let n_mod_minus1 = u128::from(counts[mod_s - 1]);

        // Fold counts down from r = s to r = 1 to get exact Parseval L_s(r).
        let mut l_s_rev = Vec::with_capacity(s as usize + 1);
        let mut cur_counts: Vec<u32> = counts;
        for r in (1..=s).rev() {
            let mut sum_sq: u128 = 0;
            for &c in &cur_counts {
                let cu = u128::from(c);
                sum_sq += cu * cu;
            }
            let p3 = pow3_u128(r) as f64;
            let l_val = p3 * (sum_sq as f64) / denom_sq;
            l_s_rev.push(l_val);

            if r > 1 {
                let next_len = cur_counts.len() / 3;
                let mut next_counts = vec![0u32; next_len];
                for i in 0..next_len {
                    next_counts[i] =
                        cur_counts[i] + cur_counts[i + next_len] + cur_counts[i + 2 * next_len];
                }
                cur_counts = next_counts;
            }
        }
        l_s_rev.push(1.0);
        l_s_rev.reverse();
        let l_s = l_s_rev;

        let mut e_r = Vec::with_capacity(s as usize);
        let mut shot_r = Vec::with_capacity(s as usize);
        let mut delta_l_pi = Vec::with_capacity(s as usize);
        for r in 1..=s {
            let idx = r as usize;
            e_r.push(l_s[idx] - l_s[idx - 1]);
            let shot = if r == 1 {
                1.5 / total_f
            } else {
                2.0 * (pow3_u128(r - 1) as f64) / total_f
            };
            shot_r.push(shot);
            delta_l_pi.push(delta_l_all[idx - 1]);
        }

        let s_idx = s as usize;
        let shot_s1_over_es1 = shot_r[s_idx - 2] / e_r[s_idx - 2];
        let shot_s_over_es = shot_r[s_idx - 1] / e_r[s_idx - 1];
        let es_over_es1 = e_r[s_idx - 1] / e_r[s_idx - 2];
        let es1_over_delta_ls1 = e_r[s_idx - 2] / delta_l_pi[s_idx - 2];

        records.push(H011aRecord {
            s,
            v,
            total_words,
            n_mod_1,
            n_mod_minus1,
            l_s,
            e_r,
            shot_r,
            delta_l_pi,
            shot_s1_over_es1,
            shot_s_over_es,
            es_over_es1,
            es1_over_delta_ls1,
            wall_ms: t0.elapsed().as_secs_f64() * 1_000.0,
        });
    }

    H011aResult {
        records,
        peak_ram_est_bytes,
        total_wall_ms: t_all.elapsed().as_secs_f64() * 1_000.0,
    }
}
