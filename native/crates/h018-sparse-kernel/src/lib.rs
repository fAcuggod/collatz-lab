//! Zero-dependency native Rust scaler for H018 (`h018-sparse-kernel`):
//! - Sub-engine `H018-a` (`sparse_kernel_sweeps`): exact `u128` and extended `f64` balanced-word
//!   kernel DP (`fixed_sum` and `prefix_balanced`) testing `K_true`, `M_ratio`, `E2_collision`
//!   against the `ConcreteKernel` `D_KL`-vise bound `K_concrete_B1`.
//! - Sub-engine `H018-b` (`dark_band_sweeps`): exact `O(q^(r-1))` backward base-coset tilted
//!   measure solver across `sub75`, `crit`, `dark`, and `super_drift` regimes for `q in {5, 7, 11, 13}`.

#![forbid(unsafe_code)]

use std::time::Instant;

pub mod dark_band;
pub mod json;
pub mod math;
pub mod sparse_kernel;

use crate::dark_band::{
    run_dark_band_sweeps, DarkBandSweepRecord, H018B_FULL_RANGES, H018B_QUICK_RANGES,
};
use crate::math::read_vm_hwm_bytes;
use crate::sparse_kernel::{
    full_sparse_kernel_specs, quick_sparse_kernel_specs, run_sparse_kernel_sweeps,
    SparseKernelRecord,
};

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

/// Complete H018 native report combining `H018-a` and `H018-b`.
#[derive(Clone, Debug)]
pub struct FullReport {
    pub meta: ReportMeta,
    pub sparse_kernel_sweeps: Vec<SparseKernelRecord>,
    pub dark_band_sweeps: Vec<DarkBandSweepRecord>,
}

/// Run both `H018-a` and `H018-b` sweeps (`quick = false` for the full production grid).
pub fn run_full_report(threads: usize, quick: bool) -> FullReport {
    let threads = threads.clamp(1, 8);
    let t0 = Instant::now();

    let specs = if quick {
        quick_sparse_kernel_specs()
    } else {
        full_sparse_kernel_specs()
    };
    let (sparse_kernel_sweeps, peak_a) = run_sparse_kernel_sweeps(&specs, threads);

    let ranges = if quick {
        &H018B_QUICK_RANGES
    } else {
        &H018B_FULL_RANGES
    };
    let (dark_band_sweeps, peak_b) = run_dark_band_sweeps(ranges, threads);

    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let peak_vec_bytes = peak_a.max(peak_b);
    let vm_hwm_bytes = read_vm_hwm_bytes();

    FullReport {
        meta: ReportMeta {
            crate_name: "h018-sparse-kernel",
            quick,
            threads,
            wall_ms,
            peak_vec_bytes,
            vm_hwm_bytes,
        },
        sparse_kernel_sweeps,
        dark_band_sweeps,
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
            "\"threads\":4",
            "\"wall_ms\":",
            "\"peak_vec_bytes\":",
            "\"vm_hwm_bytes\":",
            "\"sparse_kernel_sweeps\":",
            "\"q\":",
            "\"regime\":",
            "\"mode\":",
            "\"precision\":",
            "\"d\":",
            "\"m\":",
            "\"A\":",
            "\"rho\":",
            "\"H_geom\":",
            "\"entropy_excess_ratio\":",
            "\"in_entropy_window\":",
            "\"total_words_exact\":",
            "\"total_words\":",
            "\"max_cnt_exact\":",
            "\"max_cnt\":",
            "\"sum_sq_cnt_exact\":",
            "\"sum_sq_cnt\":",
            "\"p_A\":",
            "\"K_true\":",
            "\"M_ratio\":",
            "\"E2_collision\":",
            "\"K_concrete_B1\":",
            "\"ratio_true_over_concrete\":",
            "\"dark_band_sweeps\":",
            "\"lam\":",
            "\"log_q\":",
            "\"rho_crit\":",
            "\"rho_H\":",
            "\"rho_drift\":",
            "\"C1_q\":",
            "\"r_max\":",
            "\"levels\":",
            "\"r\":",
            "\"mass_err\":",
            "\"marginal_err\":null",
            "\"tv1\":null",
            "\"tv2\":null",
            "\"tv_inf\":null",
            "\"min_f\":",
            "\"max_f\":",
            "\"l2_energy\":",
            "\"active_frac_10pct\":",
        ] {
            assert!(
                s.contains(needle),
                "JSON missing expected key/token {needle}"
            );
        }
    }
}
