//! Zero-dependency native Rust scaler for H015:
//! - `H015-a`: Generalized non-Wieferich prime (`q >= 5, c = +1`) KL active-coset hierarchy.
//! - `H015-b`: Single-coset `O(q^{r-1})` tilted stationary measure `pi_r^{(q, rho_crit)}` and
//!   exact linearized `A_{q, r, lam_crit}` fixed-point duality verification.

#![forbid(unsafe_code)]

pub mod json;
pub mod kl_prime;
pub mod math;
pub mod tilted_measure;

/// Full-scale `H015-a` ranges `(q, k_max)`.
pub const H015A_FULL_RANGES: [(u64, u32); 4] = [(5, 11), (7, 9), (11, 7), (13, 6)];

/// Small verification `H015-a` ranges `(q, k_max)`.
pub const H015A_SMALL_RANGES: [(u64, u32); 4] = [(5, 6), (7, 5), (11, 4), (13, 4)];

/// Full-scale `H015-b` ranges `(q, r_max)`.
pub const H015B_FULL_RANGES: [(u64, u32); 4] = [(5, 12), (7, 10), (11, 8), (13, 7)];

/// Small verification `H015-b` ranges `(q, r_max)`.
pub const H015B_SMALL_RANGES: [(u64, u32); 4] = [(5, 5), (7, 4), (11, 3), (13, 3)];

#[cfg(test)]
mod tests {
    use crate::json::{serialize_report, TimingMs};
    use crate::kl_prime::run_kl_prime_family;
    use crate::tilted_measure::run_tilted_measure_for_q;

    #[test]
    fn test_kl_family_single_vs_4_thread_full_bit_parity() {
        let f1 = run_kl_prime_family(5, 5, 1);
        let f4 = run_kl_prime_family(5, 5, 4);
        assert_eq!(f1.rows.len(), f4.rows.len());
        for (a, b) in f1.rows.iter().zip(f4.rows.iter()) {
            assert_eq!(a.k, b.k);
            assert_eq!(a.lambda_k.to_bits(), b.lambda_k.to_bits());
            assert_eq!(a.gamma_k.to_bits(), b.gamma_k.to_bits());
            assert_eq!(a.one_minus_phi.to_bits(), b.one_minus_phi.to_bits());
            assert_eq!(a.c_max.to_bits(), b.c_max.to_bits());
            assert_eq!(a.t5b_err.to_bits(), b.t5b_err.to_bits());
        }
    }

    #[test]
    fn test_json_report_schema_smoke() {
        let a = vec![
            run_kl_prime_family(5, 3, 2),
            run_kl_prime_family(7, 3, 2),
            run_kl_prime_family(11, 2, 2),
            run_kl_prime_family(13, 2, 2),
        ];
        let b = vec![
            run_tilted_measure_for_q(5, 2, 2),
            run_tilted_measure_for_q(7, 2, 2),
            run_tilted_measure_for_q(11, 2, 2),
            run_tilted_measure_for_q(13, 2, 2),
        ];
        let s = serialize_report(
            "small",
            2,
            12.5,
            1.25,
            TimingMs {
                h015a: 1.0,
                h015b: 2.0,
                total: 3.0,
            },
            &a,
            &b,
        );
        for needle in [
            "\"metadata\":",
            "\"h015a\":",
            "\"h015b\":",
            "\"wieferich_rem\":",
            "\"tri_eps_bound\":",
            "\"tri_upper_factor\":",
            "\"a_dual_fixed_err\":",
            "\"t5b_err\":",
            "\"lp_1_5\":",
            "\"lp_3_0\":",
            "\"min_pos_density\":",
        ] {
            assert!(s.contains(needle), "JSON missing key {needle}");
        }
    }
}
