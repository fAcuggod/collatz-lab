//! Zero-dependency Track B Rust scaler for H013 (`KL-H010` spine duality & generalized `qn+c`).

#![forbid(unsafe_code)]

pub mod general_q;
pub mod json;
pub mod math;
pub mod q3;

#[cfg(test)]
mod tests {
    use super::general_q::{apply_general_q_operator_impl, run_general_q_family, GeneralQSpineLevel};
    use super::math::{critical_lambda_q, phi_balance, v3_u64, NeumaierSum, ALPHA_3};
    use super::q3::{apply_q3_operator_impl, run_q3_bridge, solve_h010_rho_step, Q3SpineLevel};

    #[test]
    fn test_q3_exact_parity_k2_to_k5() {
        // Exact Python oracle reference values from research/H013_kl_spine_duality/results_summary.json
        let expected: [(u32, f64, f64, f64, u64, u64, u32); 4] = [
            (2, 1.3534000935583737, 0.4365883933913111, 1.8316918132438145, 2, 5, 1),
            (3, 1.5275951023077168, 0.611_262_199_590_153, 3.4881911661401475, 17, 23, 2),
            (4, 1.6122873937955564, 0.6891089303719762, 5.495_198_292_801_34, 26, 23, 3),
            (5, 1.6627598982091762, 0.7335798591415549, 9.075_622_947_102_14, 107, 158, 3),
        ];

        let rows = run_q3_bridge(5, 2);
        assert_eq!(rows.len(), 4);
        for (row, &(k, lam_ref, gam_ref, cmax_ref, amax_ref, amin_ref, v3_ref)) in
            rows.iter().zip(expected.iter())
        {
            assert_eq!(row.k, k);
            assert!(
                (row.lam_k - lam_ref).abs() < 1e-11,
                "k={k} lam mismatch: {} vs {lam_ref}",
                row.lam_k
            );
            assert!(
                (row.gamma_k - gam_ref).abs() < 1e-11,
                "k={k} gamma mismatch: {} vs {gam_ref}",
                row.gamma_k
            );
            assert!(
                (row.c_max - cmax_ref).abs() < 1e-9,
                "k={k} c_max mismatch: {} vs {cmax_ref}",
                row.c_max
            );
            assert_eq!(row.argmax_m, amax_ref, "k={k} argmax_m mismatch");
            assert_eq!(row.argmin_m, amin_ref, "k={k} argmin_m mismatch");
            assert_eq!(row.argmax_v3_m_plus_1, v3_ref, "k={k} v3 mismatch");
            assert!(
                row.t5b_residual < 1e-12,
                "k={k} T5b residual too large: {}",
                row.t5b_residual
            );
            assert!(
                row.eig_gap < 1e-12,
                "k={k} eig_gap too large: {}",
                row.eig_gap
            );
        }
    }

    #[test]
    fn test_h010_rho_exact_mean_and_marginals_k2_to_k5() {
        let mut prev_rho = vec![1.0_f64];
        for k in 2..=5 {
            let level = Q3SpineLevel::build(k);
            let rho = solve_h010_rho_step(&level, &prev_rho);
            let mut s = NeumaierSum::new();
            for &v in &rho {
                s.add(v);
            }
            let mean = s.total() / (level.n as f64);
            assert!((mean - 1.0).abs() < 1e-14, "k={k} rho mean = {mean}");

            // Check fiber marginal consistency in spine order: mean over j=0..3 equals prev_rho[s].
            for s_idx in 0..level.n_prev {
                let avg = (rho[s_idx]
                    + rho[s_idx + level.n_prev]
                    + rho[s_idx + 2 * level.n_prev])
                    / 3.0;
                assert!(
                    (avg - prev_rho[s_idx]).abs() < 1e-14,
                    "k={k} marginal mismatch at s={s_idx}: {avg} vs {}",
                    prev_rho[s_idx]
                );
            }
            prev_rho = rho;
        }
    }

    #[test]
    fn test_3n_minus_1_conjugacy_k2_to_k6() {
        let plus = run_general_q_family(3, 1, 6, 2);
        let minus = run_general_q_family(3, -1, 6, 2);
        assert_eq!(plus.len(), minus.len());
        for (p, m) in plus.iter().zip(minus.iter()) {
            assert_eq!(p.k, m.k);
            assert!(
                (p.lam_k - m.lam_k).abs() < 1e-12,
                "k={} lam conjugacy diff: {}",
                p.k,
                (p.lam_k - m.lam_k).abs()
            );
            assert!(
                (p.c_max - m.c_max).abs() < 1e-10,
                "k={} c_max conjugacy diff: {}",
                p.k,
                (p.c_max - m.c_max).abs()
            );
            assert!(p.t5b_residual < 1e-12);
            assert!(m.t5b_residual < 1e-12);
        }
    }

    #[test]
    fn test_q5_and_q7_ceilings_and_oracle_parity() {
        let lam_crit_5 = critical_lambda_q(5);
        let lam_crit_7 = critical_lambda_q(7);
        assert!((phi_balance(5, lam_crit_5) - 1.0).abs() < 1e-14);
        assert!((phi_balance(7, lam_crit_7) - 1.0).abs() < 1e-14);
        assert!((lam_crit_5.log2() - 0.6509186398979747).abs() < 1e-12);
        assert!((lam_crit_7.log2() - 0.3735010344307702).abs() < 1e-12);

        let q5 = run_general_q_family(5, 1, 4, 2);
        let q5_lam_ref = [1.195650147534709, 1.2290543567946468, 1.259836670654781];
        for (row, &ref_lam) in q5.iter().zip(q5_lam_ref.iter()) {
            assert!((row.lam_k - ref_lam).abs() < 1e-10);
            assert!(row.gamma_k < row.gamma_crit);
            assert!(row.t5b_residual < 1e-12);
        }

        let q7 = run_general_q_family(7, 1, 4, 2);
        let q7_lam_ref = [1.1091410976060492, 1.1395129561804431, 1.1623692040091846];
        for (row, &ref_lam) in q7.iter().zip(q7_lam_ref.iter()) {
            assert!((row.lam_k - ref_lam).abs() < 1e-10);
            assert!(row.gamma_k < row.gamma_crit);
            assert!(row.t5b_residual < 1e-12);
        }
    }

    #[test]
    fn test_parallel_operator_entrywise_exactness() {
        // Force the multi-threaded chunked backward recurrence on q=3 (k=8, N=2187)
        // and q=5 (k=5, N=625) and verify entrywise parity < 1e-14 vs single-threaded.
        let lvl3 = Q3SpineLevel::build(8);
        let c3: Vec<f64> = (0..lvl3.n).map(|i| 1.0 + ((i * 37) % 101) as f64 * 0.05).collect();
        let cbar3: Vec<f64> = (0..lvl3.n_prev)
            .map(|s| c3[s].min(c3[s + lvl3.n_prev]).min(c3[s + 2 * lvl3.n_prev]))
            .collect();
        let lam3 = 1.745_f64;
        let lm2 = lam3.powf(-2.0);
        let la2 = lam3.powf(ALPHA_3 - 2.0);
        let la1 = lam3.powf(ALPHA_3 - 1.0);
        let mut y_seq = vec![0.0_f64; lvl3.n];
        let mut y_par = vec![0.0_f64; lvl3.n];
        let s_res = apply_q3_operator_impl(&lvl3, &c3, &cbar3, &mut y_seq, lm2, la2, la1, 1, usize::MAX);
        let p_res = apply_q3_operator_impl(&lvl3, &c3, &cbar3, &mut y_par, lm2, la2, la1, 4, 0);
        for i in 0..lvl3.n {
            assert!((y_seq[i] - y_par[i]).abs() < 1e-14, "q3 idx={i}: {} vs {}", y_seq[i], y_par[i]);
        }
        assert!((s_res.0 - p_res.0).abs() < 1e-14);
        assert!((s_res.1 - p_res.1).abs() < 1e-14);
        assert!((s_res.2 - p_res.2).abs() < 1e-14);

        let lvl5 = GeneralQSpineLevel::build(5, 1, 5);
        let c5: Vec<f64> = (0..lvl5.n).map(|i| 1.0 + ((i * 29) % 83) as f64 * 0.07).collect();
        let cbar5: Vec<f64> = (0..lvl5.n_prev)
            .map(|s| {
                (0..5)
                    .map(|j| c5[s + j * lvl5.n_prev])
                    .fold(f64::INFINITY, f64::min)
            })
            .collect();
        let lam5 = 1.30_f64;
        let lmd5 = lam5.powf(-4.0);
        let alpha5 = 5.0_f64.log2();
        let w5: Vec<f64> = (0..=4)
            .map(|s| if s == 0 { 0.0 } else { lam5.powf(alpha5 - s as f64) })
            .collect();
        let mut y5_seq = vec![0.0_f64; lvl5.n];
        let mut y5_par = vec![0.0_f64; lvl5.n];
        let s5 = apply_general_q_operator_impl(&lvl5, &c5, &cbar5, &mut y5_seq, lmd5, &w5, 1, usize::MAX);
        let p5 = apply_general_q_operator_impl(&lvl5, &c5, &cbar5, &mut y5_par, lmd5, &w5, 4, 0);
        for i in 0..lvl5.n {
            assert!((y5_seq[i] - y5_par[i]).abs() < 1e-14, "q5 idx={i}: {} vs {}", y5_seq[i], y5_par[i]);
        }
        assert!((s5.0 - p5.0).abs() < 1e-14);
        assert!((s5.1 - p5.1).abs() < 1e-14);
        assert!((s5.2 - p5.2).abs() < 1e-14);

        assert_eq!(v3_u64(3644 + 1), 6);
    }
}
