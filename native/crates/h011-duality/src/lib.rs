//! `h011-duality`: Track B exact Rust scaling crate for `H011`
//! (zero external dependencies: `std` + `collatz-core` only).

pub mod h011a;
pub mod h011b;
pub mod h011c;
pub mod math;

use std::fmt::Write as _;

use h011a::H011aResult;
use h011b::H011bResult;
use h011c::H011cResult;

#[inline]
fn fmt_f64(v: f64) -> String {
    assert!(v.is_finite(), "Non-finite float encountered in JSON output");
    format!("{v:.16e}")
}

fn fmt_f64_slice(vals: &[f64]) -> String {
    let mut s = String::from("[");
    for (i, &v) in vals.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&fmt_f64(v));
    }
    s.push(']');
    s
}

fn fmt_u128_slice(vals: &[u128]) -> String {
    let mut s = String::from("[");
    for (i, &v) in vals.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        write!(s, "{v}").unwrap();
    }
    s.push(']');
    s
}

/// Serialize `H011aResult` to indented JSON.
pub fn serialize_h011a_json(res: &H011aResult) -> String {
    let mut out = String::new();
    writeln!(out, "  \"h011a\": {{").unwrap();
    writeln!(out, "    \"peak_ram_est_bytes\": {},", res.peak_ram_est_bytes).unwrap();
    writeln!(out, "    \"total_wall_ms\": {},", fmt_f64(res.total_wall_ms)).unwrap();
    writeln!(out, "    \"records\": [").unwrap();
    for (idx, r) in res.records.iter().enumerate() {
        let comma = if idx + 1 < res.records.len() { "," } else { "" };
        writeln!(
            out,
            "      {{\"s\": {}, \"V\": {}, \"total_words\": {}, \"N_mod_1\": {}, \"N_mod_minus1\": {}, \"L_s\": {}, \"E_r\": {}, \"shot_r\": {}, \"Delta_L_pi\": {}, \"shot_s1_over_Es1\": {}, \"shot_s_over_Es\": {}, \"Es_over_Es1\": {}, \"Es1_over_DeltaLs1\": {}, \"wall_ms\": {}}}{comma}",
            r.s,
            r.v,
            r.total_words,
            r.n_mod_1,
            r.n_mod_minus1,
            fmt_f64_slice(&r.l_s),
            fmt_f64_slice(&r.e_r),
            fmt_f64_slice(&r.shot_r),
            fmt_f64_slice(&r.delta_l_pi),
            fmt_f64(r.shot_s1_over_es1),
            fmt_f64(r.shot_s_over_es),
            fmt_f64(r.es_over_es1),
            fmt_f64(r.es1_over_delta_ls1),
            fmt_f64(r.wall_ms),
        )
        .unwrap();
    }
    writeln!(out, "    ]").unwrap();
    write!(out, "  }}").unwrap();
    out
}

/// Serialize `H011bResult` to indented JSON.
pub fn serialize_h011b_json(res: &H011bResult) -> String {
    let mut out = String::new();
    writeln!(out, "  \"h011b\": {{").unwrap();
    writeln!(out, "    \"peak_ram_est_bytes\": {},", res.peak_ram_est_bytes).unwrap();
    writeln!(out, "    \"total_wall_ms\": {},", fmt_f64(res.total_wall_ms)).unwrap();
    writeln!(out, "    \"pairs\": [").unwrap();
    for (p_idx, p) in res.pairs.iter().enumerate() {
        let p_comma = if p_idx + 1 < res.pairs.len() { "," } else { "" };
        writeln!(out, "      {{").unwrap();
        writeln!(out, "        \"r\": {},", p.r).unwrap();
        writeln!(out, "        \"K\": {},", p.k_bits).unwrap();
        writeln!(out, "        \"tail_start_s\": {},", p.tail_start_s).unwrap();
        writeln!(out, "        \"slope_TV\": {},", fmt_f64(p.slope_tv)).unwrap();
        writeln!(out, "        \"slope_C_L2\": {},", fmt_f64(p.slope_c_l2)).unwrap();
        writeln!(
            out,
            "        \"s_TV_tail_var_pct\": {},",
            fmt_f64(p.s_tv_tail_var_pct)
        )
        .unwrap();
        writeln!(out, "        \"overlap_s\": {},", p.overlap_s).unwrap();
        writeln!(
            out,
            "        \"overlap_s2_C_L2\": {},",
            fmt_f64(p.overlap_s2_c_l2)
        )
        .unwrap();
        writeln!(
            out,
            "        \"disjoint_s30_s2_C_L2\": {},",
            fmt_f64(p.disjoint_s30_s2_c_l2)
        )
        .unwrap();
        writeln!(
            out,
            "        \"overlap_jump_ratio\": {},",
            fmt_f64(p.overlap_jump_ratio)
        )
        .unwrap();
        writeln!(out, "        \"points\": [").unwrap();
        for (idx, pt) in p.points.iter().enumerate() {
            let comma = if idx + 1 < p.points.len() { "," } else { "" };
            writeln!(
                out,
                "          {{\"s\": {}, \"V\": {}, \"total_words\": {}, \"is_overlap\": {}, \"TV_indep\": {}, \"C_L2\": {}, \"s_TV\": {}, \"s2_C_L2\": {}}}{comma}",
                pt.s,
                pt.v,
                pt.total_words,
                pt.is_overlap,
                fmt_f64(pt.tv_indep),
                fmt_f64(pt.c_l2),
                fmt_f64(pt.s_tv),
                fmt_f64(pt.s2_c_l2),
            )
            .unwrap();
        }
        writeln!(out, "        ]").unwrap();
        writeln!(out, "      }}{p_comma}").unwrap();
    }
    writeln!(out, "    ]").unwrap();
    write!(out, "  }}").unwrap();
    out
}

/// Serialize `H011cResult` to indented JSON.
pub fn serialize_h011c_json(res: &H011cResult) -> String {
    let mut out = String::new();
    writeln!(out, "  \"h011c\": {{").unwrap();
    writeln!(out, "    \"peak_ram_est_bytes\": {},", res.peak_ram_est_bytes).unwrap();
    writeln!(out, "    \"total_wall_ms\": {},", fmt_f64(res.total_wall_ms)).unwrap();

    writeln!(out, "    \"forward_sweep\": [").unwrap();
    for (idx, r) in res.forward_sweep.iter().enumerate() {
        let comma = if idx + 1 < res.forward_sweep.len() {
            ","
        } else {
            ""
        };
        let barrier_json = match &r.barrier {
            None => String::from("null"),
            Some(b) => format!(
                "{{\"pass_count\": {}, \"total_samples\": {}, \"pass_frac\": {}, \"hist_barrier\": {}, \"chi2_barrier_vs_unif\": {}, \"TV_barrier_vs_unif\": {}, \"chi2_prim_vs_barrier\": {}, \"TV_prim_vs_barrier\": {}, \"chi2_mod_vs_barrier\": {}, \"TV_mod_vs_barrier\": {}}}",
                b.pass_count,
                b.total_samples,
                fmt_f64(b.pass_frac),
                fmt_u128_slice(&b.hist_barrier),
                fmt_f64(b.chi2_barrier_vs_unif),
                fmt_f64(b.tv_barrier_vs_unif),
                fmt_f64(b.chi2_prim_vs_barrier),
                fmt_f64(b.tv_prim_vs_barrier),
                fmt_f64(b.chi2_mod_vs_barrier),
                fmt_f64(b.tv_mod_vs_barrier),
            ),
        };
        writeln!(
            out,
            "      {{\"s\": {}, \"V\": {}, \"N_mod\": {}, \"N_prim\": {}, \"unit_exp\": {}, \"mod_over_unit_exp\": {}, \"prim_over_mod\": {}, \"hist_mod\": {}, \"hist_prim\": {}, \"chi2_prim_vs_unif\": {}, \"TV_prim_vs_unif\": {}, \"chi2_mod_vs_unif\": {}, \"TV_mod_vs_unif\": {}, \"chi2_prim_vs_uncond\": {}, \"TV_prim_vs_uncond\": {}, \"chi2_mod_vs_uncond\": {}, \"TV_mod_vs_uncond\": {}, \"barrier_null\": {}}}{comma}",
            r.s,
            r.v,
            r.n_mod,
            r.n_prim,
            fmt_f64(r.unit_exp),
            fmt_f64(r.mod_over_unit_exp),
            fmt_f64(r.prim_over_mod),
            fmt_u128_slice(&r.hist_mod),
            fmt_u128_slice(&r.hist_prim),
            fmt_f64(r.chi2_prim_vs_unif),
            fmt_f64(r.tv_prim_vs_unif),
            fmt_f64(r.chi2_mod_vs_unif),
            fmt_f64(r.tv_mod_vs_unif),
            fmt_f64(r.chi2_prim_vs_uncond),
            fmt_f64(r.tv_prim_vs_uncond),
            fmt_f64(r.chi2_mod_vs_uncond),
            fmt_f64(r.tv_mod_vs_uncond),
            barrier_json,
        )
        .unwrap();
    }
    writeln!(out, "    ],").unwrap();

    writeln!(out, "    \"offcenter_sweep\": [").unwrap();
    for (idx, r) in res.offcenter_sweep.iter().enumerate() {
        let comma = if idx + 1 < res.offcenter_sweep.len() {
            ","
        } else {
            ""
        };
        writeln!(
            out,
            "      {{\"s\": {}, \"V\": {}, \"V_over_s\": {}, \"N_mod\": {}, \"N_prim\": {}, \"hist_prim\": {}, \"chi2_prim_vs_unif\": {}, \"TV_prim_vs_unif\": {}, \"chi2_prim_vs_uncond\": {}, \"TV_prim_vs_uncond\": {}, \"chi2_prim_vs_d1\": {}, \"TV_prim_vs_d1\": {}, \"chi2_prim_vs_d2\": {}, \"TV_prim_vs_d2\": {}, \"d2_chi2_reduction_pct\": {}}}{comma}",
            r.s,
            r.v,
            fmt_f64(r.v_over_s),
            r.n_mod,
            r.n_prim,
            fmt_u128_slice(&r.hist_prim),
            fmt_f64(r.chi2_prim_vs_unif),
            fmt_f64(r.tv_prim_vs_unif),
            fmt_f64(r.chi2_prim_vs_uncond),
            fmt_f64(r.tv_prim_vs_uncond),
            fmt_f64(r.chi2_prim_vs_d1),
            fmt_f64(r.tv_prim_vs_d1),
            fmt_f64(r.chi2_prim_vs_d2),
            fmt_f64(r.tv_prim_vs_d2),
            fmt_f64(r.d2_chi2_reduction_pct),
        )
        .unwrap();
    }
    writeln!(out, "    ],").unwrap();

    writeln!(out, "    \"unit_contrast\": [").unwrap();
    for (idx, r) in res.unit_contrast.iter().enumerate() {
        let comma = if idx + 1 < res.unit_contrast.len() {
            ","
        } else {
            ""
        };
        writeln!(
            out,
            "      {{\"s\": {}, \"V\": {}, \"unit_exp\": {}, \"N_mod_1\": {}, \"ratio_1\": {}, \"N_mod_minus1\": {}, \"ratio_minus1\": {}, \"ensemble_M\": {}, \"ensemble_mean_count\": {}, \"ensemble_mean_ratio\": {}, \"ensemble_se_ratio\": {}, \"ensemble_median_ratio\": {}, \"ensemble_min_ratio\": {}, \"ensemble_max_ratio\": {}, \"ensemble_frac_below_0_5\": {}, \"wall_ms\": {}}}{comma}",
            r.s,
            r.v,
            fmt_f64(r.unit_exp),
            r.n_mod_1,
            fmt_f64(r.ratio_1),
            r.n_mod_minus1,
            fmt_f64(r.ratio_minus1),
            r.ensemble_m,
            fmt_f64(r.ensemble_mean_count),
            fmt_f64(r.ensemble_mean_ratio),
            fmt_f64(r.ensemble_se_ratio),
            fmt_f64(r.ensemble_median_ratio),
            fmt_f64(r.ensemble_min_ratio),
            fmt_f64(r.ensemble_max_ratio),
            fmt_f64(r.ensemble_frac_below_0_5),
            fmt_f64(r.wall_ms),
        )
        .unwrap();
    }
    writeln!(out, "    ]").unwrap();
    write!(out, "  }}").unwrap();
    out
}

#[cfg(test)]
mod tests {
    use collatz_core::pow3_u128;

    use crate::h011a::{backward_horner_counts_u32, compute_h010_delta_l, run_h011a};
    use crate::h011b::{
        build_left_prefix_dp_u128, compute_joint_metrics, solve_2d_direct_dfs, solve_2d_disjoint,
    };
    use crate::h011c::{
        analytic_root_conditioned_priors, dfs_count_mod3s, forward_syracuse_a1_single,
        forward_syracuse_a1_sweep, mitm_count_mod3s, unconditioned_mod32_marginal,
        UNIT_ENSEMBLE_SEED,
    };
    use crate::math::{
        compute_a_u_mod, compute_d_u_u256, compute_m_u_mod2k, BinomTable, SplitMix64, U256,
    };

    fn enumerate_compositions<F: FnMut(&[u32])>(s: usize, v: usize, mut f: F) {
        fn rec<F: FnMut(&[u32])>(k: usize, s: usize, rem_v: usize, buf: &mut [u32], f: &mut F) {
            if k == s - 1 {
                buf[k] = rem_v as u32;
                f(buf);
                return;
            }
            let max_u = rem_v - (s - 1 - k);
            for u in 1..=max_u {
                buf[k] = u as u32;
                rec(k + 1, s, rem_v - u, buf, f);
            }
        }
        let mut buf = vec![0u32; s];
        rec(0, s, v, &mut buf, &mut f);
    }

    #[test]
    fn test_u256_arithmetic_and_pow2_bounds() {
        let a = U256::from_u128(1).checked_shl(120).unwrap();
        assert!(!a.lt_pow2(120));
        assert!(a.lt_pow2(121));

        let b = U256::from_u128(u128::MAX).checked_shl(1).unwrap();
        assert_eq!(b.hi, 1);
        assert_eq!(b.lo, u128::MAX - 1);

        let c = U256::from_u128(1).checked_shl(127).unwrap();
        let sum = c.checked_add(c).unwrap();
        assert_eq!(sum, U256 { lo: 0, hi: 1 });
        assert!(sum.lt_pow2(129));
        assert!(!sum.lt_pow2(128));

        let ov = U256::from_u128(1).checked_shl(255).unwrap();
        assert!(ov.checked_add(ov).is_none());
        assert!(U256::from_u128(1).checked_shl(256).is_none());
    }

    #[test]
    fn test_d_u_u256_and_theorem1_automatic_positivity() {
        for s in 2..=6usize {
            let v = 2 * s;
            let mod_s = pow3_u128(s as u32);
            let two_v = 1u128 << v;
            enumerate_compositions(s, v, |u| {
                let d_u = compute_d_u_u256(u).unwrap();
                assert_eq!(d_u.hi, 0);
                let a_u = compute_a_u_mod(u, s as u32);
                assert_eq!((two_v * a_u) % mod_s, d_u.lo % mod_s);
                if a_u == 1 {
                    assert!(d_u.lo < two_v);
                    let m = (two_v - d_u.lo) / mod_s;
                    assert_eq!((two_v - d_u.lo) % mod_s, 0);
                    assert_eq!(m % 2, 1);
                    let m_k = compute_m_u_mod2k(u, v as u32, 5);
                    assert_eq!(m as u64 & 31, m_k);
                }
            });
        }
    }

    #[test]
    fn test_h011a_horner_matches_bruteforce_dfs_and_mitm() {
        for s in 2..=7u32 {
            let v = 2 * s;
            let mod_s = pow3_u128(s) as usize;
            let mut brute = vec![0u32; mod_s];
            enumerate_compositions(s as usize, v as usize, |u| {
                let a = compute_a_u_mod(u, s) as usize;
                brute[a] += 1;
            });

            let (horner_1t, _) = backward_horner_counts_u32(s, v, 1);
            let (horner_4t, _) = backward_horner_counts_u32(s, v, 4);
            assert_eq!(horner_1t, brute, "Horner 1t mismatch at s={s}");
            assert_eq!(horner_4t, brute, "Horner 4t mismatch at s={s}");

            for a in [1u64, (mod_s - 1) as u64, 5, 7, 11] {
                let a_mod = a % (mod_s as u64);
                let expected = u128::from(brute[a_mod as usize]);
                assert_eq!(dfs_count_mod3s(s, v, a_mod), expected);
                assert_eq!(mitm_count_mod3s(s, v, u128::from(a_mod)), expected);
            }
        }
    }

    #[test]
    fn test_h011a_sweep_and_h010_delta_l() {
        let dl = compute_h010_delta_l(14);
        assert!((dl[0] - (2.0 / 3.0)).abs() < 1e-14);
        assert!(dl[1] < dl[0] && dl[13] > 0.0);

        let res = run_h011a(4);
        assert_eq!(res.records.len(), 9);
        assert!(res.peak_ram_est_bytes < 200 * 1024 * 1024);
        let binom = BinomTable::new(30);
        for rec in &res.records {
            assert_eq!(
                rec.total_words,
                binom.compositions(rec.s as usize, rec.v as usize)
            );
            assert!((rec.l_s[0] - 1.0).abs() < 1e-14);
            let sum_e: f64 = rec.e_r.iter().sum();
            assert!((sum_e - (rec.l_s[rec.s as usize] - 1.0)).abs() < 1e-11);
        }
    }

    #[test]
    fn test_h011b_bruteforce_and_disjoint_vs_direct_parity() {
        // Brute-force check at (r=3, K=4, s=4..=6)
        for s in 4..=6usize {
            let v = 2 * s;
            let r = 3u32;
            let k_bits = 4u32;
            let mod_r = pow3_u128(r) as usize;
            let half_2k = 1usize << (k_bits - 1);
            let mut brute = vec![0u128; mod_r * half_2k];
            enumerate_compositions(s, v, |u| {
                let a = compute_a_u_mod(u, r) as usize;
                let m = compute_m_u_mod2k(u, v as u32, k_bits);
                assert_eq!(m & 1, 1);
                brute[a * half_2k + (m as usize >> 1)] += 1;
            });
            let direct = solve_2d_direct_dfs(r, k_bits, s, v, 4);
            assert_eq!(direct, brute, "Direct DFS vs brute mismatch at s={s}");
        }

        // Disjoint vs Direct DFS exact parity at s = r + K - 1 for all 5 (r, K) pairs
        let binom = BinomTable::new(30);
        for &(r, k_bits) in &[(3u32, 4u32), (4, 5), (6, 5), (7, 5), (8, 5)] {
            let s = (r + k_bits - 1) as usize;
            let v = 2 * s;
            let left_all = build_left_prefix_dp_u128(r, v);
            let disjoint = solve_2d_disjoint(r, k_bits, s, v, &left_all, &binom);
            let direct = solve_2d_direct_dfs(r, k_bits, s, v, 4);
            assert_eq!(
                disjoint, direct,
                "Disjoint vs Direct DFS mismatch at r={r}, K={k_bits}, s={s}"
            );
            let mod_r = pow3_u128(r) as usize;
            let half_2k = 1usize << (k_bits - 1);
            let (tot, tv, cl2) = compute_joint_metrics(&disjoint, mod_r, half_2k);
            assert_eq!(tot, binom.compositions(s, v));
            assert!(tv >= 0.0 && cl2 >= 0.0);
        }
    }

    #[test]
    fn test_h011c_mitm_dfs_horner_forward_parity_up_to_s18() {
        // s = 8..=14: Horner == DFS == MitM
        for s in [8u32, 10, 12, 14] {
            let v = 2 * s;
            let mod_s = pow3_u128(s);
            let (horner, _) = backward_horner_counts_u32(s, v, 4);
            let mut rng = SplitMix64::new(UNIT_ENSEMBLE_SEED ^ u64::from(s));
            let mut test_units = vec![1u64, (mod_s - 1) as u64];
            for _ in 0..8 {
                test_units.push(rng.sample_unit_mod_pow3(s));
            }
            for a in test_units {
                let h_cnt = u128::from(horner[a as usize]);
                let d_cnt = dfs_count_mod3s(s, v, a);
                let m_cnt = mitm_count_mod3s(s, v, u128::from(a));
                assert_eq!(d_cnt, h_cnt, "DFS vs Horner mismatch at s={s}, a={a}");
                assert_eq!(m_cnt, h_cnt, "MitM vs Horner mismatch at s={s}, a={a}");
            }
        }

        // s = 16, 18: DFS == MitM on a=1, a=-1, and random units; plus Forward Syracuse == DFS on a=1 at s=18..=22
        for s in [16u32, 18] {
            let v = 2 * s;
            let mod_s = pow3_u128(s);
            let mut rng = SplitMix64::new(UNIT_ENSEMBLE_SEED ^ u64::from(s));
            let mut test_units = vec![1u64, (mod_s - 1) as u64];
            for _ in 0..8 {
                test_units.push(rng.sample_unit_mod_pow3(s));
            }
            for a in test_units {
                let d_cnt = dfs_count_mod3s(s, v, a);
                let m_cnt = mitm_count_mod3s(s, v, u128::from(a));
                assert_eq!(m_cnt, d_cnt, "MitM vs DFS mismatch at s={s}, a={a}");
            }
        }

        let (fwd_mod, fwd_prim) = forward_syracuse_a1_sweep(18, 22, 4);
        for (idx, s) in (18..=22u32).enumerate() {
            let n_mod: u128 = fwd_mod[idx].iter().sum();
            let n_prim: u128 = fwd_prim[idx].iter().sum();
            let d_cnt = dfs_count_mod3s(s, 2 * s, 1);
            assert_eq!(n_mod, d_cnt, "Forward Syracuse vs DFS mismatch at s={s}");
            assert!(n_prim <= n_mod);
        }
    }

    #[test]
    fn test_h011c_priors_and_offcenter_consistency() {
        let binom = BinomTable::new(64);
        let q_uncond = unconditioned_mod32_marginal(20, 48, &binom);
        let (q_d1, q_d2) = analytic_root_conditioned_priors(20, 48, &binom);
        assert!((q_uncond.iter().sum::<f64>() - 1.0).abs() < 1e-12);
        assert!((q_d1.iter().sum::<f64>() - 1.0).abs() < 1e-12);
        assert!((q_d2.iter().sum::<f64>() - 1.0).abs() < 1e-12);

        // Validate unconditioned and analytic d=1,2 priors against exact brute-force enumeration at (10, 16)
        let s = 10usize;
        let v = 16usize;
        let mut brute_unc = [0u64; 16];
        let mut brute_d1 = [0u64; 16];
        let mut brute_d2 = [0u64; 16];
        let mut words = Vec::new();
        fn gen_comp(rem_s: usize, rem_v: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
            if rem_s == 1 {
                cur.push(rem_v);
                out.push(cur.clone());
                cur.pop();
                return;
            }
            for x in 1..=(rem_v - rem_s + 1) {
                cur.push(x);
                gen_comp(rem_s - 1, rem_v - x, cur, out);
                cur.pop();
            }
        }
        gen_comp(s, v, &mut Vec::new(), &mut words);
        let inv3s = crate::math::inv_pow3_mod_pow2(s, 32);
        for w in &words {
            let mut d_val = 0i128;
            let mut p3 = 1i128;
            for &uk in w {
                d_val = (d_val << uk) + p3;
                p3 *= 3;
            }
            let two_v = 1i128 << v;
            let m_mod = ((((two_v - d_val).rem_euclid(32)) as u128 * (inv3s as u128)) % 32) as usize;
            let bin = m_mod >> 1;
            brute_unc[bin] += 1;
            let u1 = w[0];
            if u1 >= 4 && u1 % 2 == 0 {
                let y1 = ((1i128 << u1) - 1) / 3;
                if y1 % 3 != 0 {
                    brute_d1[bin] += 1;
                    let u2 = w[1];
                    let v0_2 = if y1 % 3 == 1 { 2 } else { 1 };
                    if u2 >= v0_2 && (u2 - v0_2) % 2 == 0 {
                        let y2 = ((y1 << u2) - 1) / 3;
                        if y2 % 3 != 0 {
                            brute_d2[bin] += 1;
                        }
                    }
                }
            }
        }
        let q_u6 = unconditioned_mod32_marginal(s, v, &binom);
        let (qd1_6, qd2_6) = analytic_root_conditioned_priors(s, v, &binom);
        let tot_u: f64 = brute_unc.iter().sum::<u64>() as f64;
        let tot_d1: f64 = brute_d1.iter().sum::<u64>() as f64;
        let tot_d2: f64 = brute_d2.iter().sum::<u64>() as f64;
        for j in 0..16 {
            assert!(((brute_unc[j] as f64) / tot_u - q_u6[j]).abs() < 1e-12);
            assert!(((brute_d1[j] as f64) / tot_d1 - qd1_6[j]).abs() < 1e-12);
            assert!(((brute_d2[j] as f64) / tot_d2 - qd2_6[j]).abs() < 1e-12);
        }
        assert!(U256::from_u128(0).lt_pow2(0));
        assert!(!U256::from_u128(1).lt_pow2(0));

        let (hm, hp) = forward_syracuse_a1_single(20, 48, 4);
        let nm: u128 = hm.iter().sum();
        let np: u128 = hp.iter().sum();
        assert_eq!(nm, dfs_count_mod3s(20, 48, 1));
        assert!(np > 0 && np < nm);
    }
}
