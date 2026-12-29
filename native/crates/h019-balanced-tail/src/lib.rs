//! Zero-dependency native Rust scaler for H019 (`h019-balanced-tail`):
//! - Sub-engine `H019-a` (`multia_kernel_sweeps`): exact `[0]`-anchored multi-`A` surrogate for
//!   `SparseWordKernelQ` (`multiA_block_only` and `multiA_left_ballot`) maximizing over ALL
//!   `(y, z) in Z/q^(d+m)Z x Z/q^mZ`.
//! - Sub-engine `H019-b` (`tail_l2_sweeps`): finite-window Wall #6 Archimedean-cut separation and
//!   left-vs.-right supercritical ballot tail `L^2` diagnostic across `q in {5, 7, 11}`.

#![forbid(unsafe_code)]

use std::time::Instant;

pub mod json;
pub mod math;
pub mod multia_kernel;
pub mod tail_l2;

use crate::math::read_vm_hwm_bytes;
use crate::multia_kernel::{
    full_multia_specs, quick_multia_specs, run_multia_kernel_sweeps, MultiAKernelRecord,
};
use crate::tail_l2::{full_tail_l2_specs, quick_tail_l2_specs, run_tail_l2_sweeps, TailL2Record};

/// Top-level execution metadata.
#[derive(Clone, Debug)]
pub struct ReportMeta {
    pub crate_name: &'static str,
    pub quick: bool,
    pub threads: usize,
    pub wall_ms: f64,
    pub peak_vec_bytes: usize,
    pub vm_hwm_bytes: u64,
}

/// Complete H019 native report combining `H019-a` and `H019-b`.
#[derive(Clone, Debug)]
pub struct FullReport {
    pub meta: ReportMeta,
    pub multia_kernel_sweeps: Vec<MultiAKernelRecord>,
    pub tail_l2_sweeps: Vec<TailL2Record>,
}

/// Run both `H019-a` and `H019-b` sweeps (`quick = false` for the full production grid).
pub fn run_full_report(threads: usize, quick: bool) -> FullReport {
    let threads = threads.clamp(1, 8);
    let t0 = Instant::now();

    let multia_specs = if quick {
        quick_multia_specs()
    } else {
        full_multia_specs()
    };
    let (multia_kernel_sweeps, peak_a) = run_multia_kernel_sweeps(&multia_specs, threads);

    let tail_specs = if quick {
        quick_tail_l2_specs()
    } else {
        full_tail_l2_specs()
    };
    let (tail_l2_sweeps, peak_b) = run_tail_l2_sweeps(&tail_specs, threads);

    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let peak_vec_bytes = peak_a.max(peak_b);
    let vm_hwm_bytes = read_vm_hwm_bytes();

    FullReport {
        meta: ReportMeta {
            crate_name: "h019-balanced-tail",
            quick,
            threads,
            wall_ms,
            peak_vec_bytes,
            vm_hwm_bytes,
        },
        multia_kernel_sweeps,
        tail_l2_sweeps,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::json::serialize_report;

    #[test]
    fn test_json_report_schema_exact_keys() {
        let rep = run_full_report(4, true);
        let s = serialize_report(&rep);
        for needle in [
            "\"meta\":",
            "\"crate\":\"h019-balanced-tail\"",
            "\"quick\":true",
            "\"threads\":4",
            "\"wall_ms\":",
            "\"peak_vec_bytes\":",
            "\"vm_hwm_bytes\":",
            "\"multia_kernel_sweeps\":",
            "\"q\":",
            "\"regime\":",
            "\"mode\":\"multiA_block_only\"",
            "\"mode\":\"multiA_left_ballot\"",
            "\"precision\":\"u128\"",
            "\"precision\":\"f64\"",
            "\"d\":",
            "\"b\":",
            "\"m\":",
            "\"rho\":",
            "\"H_geom\":",
            "\"entropy_excess_ratio\":",
            "\"in_entropy_window\":",
            "\"anchor_factor_q_rho\":",
            "\"active_coset_frac\":",
            "\"A_lo\":",
            "\"A_hi\":",
            "\"n_A_slices\":",
            "\"n_c_buckets\":",
            "\"total_words_exact\":null",
            "\"total_words\":",
            "\"max_slice_cnt_exact\":null",
            "\"max_slice_cnt\":",
            "\"kept_mass_W\":",
            "\"K_multi_max\":",
            "\"K_multi_z0\":",
            "\"R_z\":",
            "\"K_single_max\":",
            "\"R_stack\":",
            "\"K_concrete_multi\":",
            "\"ratio_multi_over_concrete\":",
            "\"E2_multi_z0\":",
            "\"tail_l2_sweeps\":",
            "\"mode\":\"archimedean_cut\"",
            "\"mode\":\"super_total_only\"",
            "\"mode\":\"super_right_ballot\"",
            "\"mode\":\"super_left_ballot\"",
            "\"n\":",
            "\"p_used\":",
            "\"l_n\":",
            "\"sigma_rho\":",
            "\"active_residues\":",
            "\"kept_mass\":",
            "\"max_prob\":",
            "\"E2_tail\":",
            "\"E2_diag\":",
            "\"E2_offdiag\":",
            "\"wall6_stopping_diag_lb\":",
        ] {
            assert!(
                s.contains(needle),
                "JSON missing expected key/token {needle}"
            );
        }
    }
}
