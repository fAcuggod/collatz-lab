//! Zero-dependency native Rust scaler for H016:
//! - `H016-a`: Single-coset `O(q^{r-1})` tilted atom floors across supercritical regimes
//!   (`mid`, `sub90`, `crit`), memory-smart exact Cesaro floor (`< 550 MiB` peak RSS), and
//!   certified Golden Bridge lower bounds (`lam_1line`, `lam_geom`, `lam_F`, `true_lam`).
//! - `H016-b`: Exact tilted Fourier shell engine on `Z/q^r Z` and 2-step Fermat-quotient
//!   orthogonality decomposition with corrected resonance congruence
//!   `-2 * w_k + 2^{-n_1} - 2^{-n_2} == 0 (mod q)`.

#![forbid(unsafe_code)]

pub mod atom_floors;
pub mod json;
pub mod math;
pub mod two_step_shells;

/// Full-scale `H016-a` atom-floor ranges `(q, r_max, cert_k_max)`.
pub const H016A_FULL_RANGES: [(u64, u32, u32); 4] =
    [(5, 12, 6), (7, 10, 5), (11, 8, 4), (13, 7, 4)];

/// Small verification `H016-a` atom-floor ranges `(q, r_max, cert_k_max)`.
pub const H016A_SMALL_RANGES: [(u64, u32, u32); 4] = [(5, 6, 6), (7, 5, 5), (11, 4, 4), (13, 4, 4)];

/// Full-scale `H016-b` 2-step Fourier shell ranges `(q, r_max)`.
pub const H016B_FULL_RANGES: [(u64, u32); 4] = [(5, 6), (7, 5), (11, 4), (13, 4)];

/// Small verification `H016-b` 2-step Fourier shell ranges `(q, r_max)`.
pub const H016B_SMALL_RANGES: [(u64, u32); 4] = [(5, 4), (7, 4), (11, 3), (13, 3)];

#[cfg(test)]
mod tests {
    use crate::atom_floors::run_atom_floors_for_q;
    use crate::json::{serialize_report, TimingMs};
    use crate::two_step_shells::run_two_step_shells_for_q;

    #[test]
    fn test_json_report_schema_smoke() {
        let a = vec![
            run_atom_floors_for_q(5, 4, 3, 2),
            run_atom_floors_for_q(7, 3, 3, 2),
        ];
        let b = vec![
            run_two_step_shells_for_q(5, 3, 2),
            run_two_step_shells_for_q(7, 3, 2),
        ];
        let s = serialize_report(
            "small",
            2,
            10.0,
            1.0,
            TimingMs {
                h016a: 1.0,
                h016b: 2.0,
                total: 3.0,
            },
            &a,
            &b,
        );
        for needle in [
            "\"metadata\":",
            "\"h016a\":",
            "\"h016b\":",
            "\"w_dq_mod_q\":",
            "\"regimes\":",
            "\"mid\":",
            "\"sub90\":",
            "\"crit\":",
            "\"cesaro_floor\":",
            "\"bridge_1line_margin\":",
            "\"bridge_geom_margin\":",
            "\"bridge_certified\":",
            "\"lam_1line\":",
            "\"lam_geom\":",
            "\"lam_F\":",
            "\"true_lam\":",
            "\"tri1_bound\":",
            "\"b2_bound\":",
            "\"xmax_2step\":",
            "\"two_step_identity_err\":",
            "\"two_step_2dq_err\":",
            "\"diag_leakage_err\":",
            "\"abs_pair_sum\":",
            "\"eta_sign\":",
            "\"surviving_pair_count\":",
            "\"total_pair_count\":",
        ] {
            assert!(s.contains(needle), "JSON missing key {needle}");
        }
    }
}
