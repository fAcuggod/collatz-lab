//! Zero-dependency native Rust scaler for H017 (`h017-spine-mixing`):
//! Single-coset `O(q^{r-1})` base-coset tilted density engine computing fiber oscillations
//! (`L^1`, `L^2`, `L^inf`, coarse-anchor `L^1` drift), optimal and fixed cylinder persistence
//! floors (`m = 1..=4`), antitone minimum checks, and Theorem S1 spine-spreading verification.

#![forbid(unsafe_code)]

pub mod json;
pub mod math;
pub mod spine_mixing;

/// Full-scale H017 base-coset ranges `(q, r_max)`.
pub const H017_FULL_RANGES: [(u64, u32); 4] = [(5, 12), (7, 10), (11, 8), (13, 8)];

/// Small verification H017 base-coset ranges `(q, r_max)`.
pub const H017_SMALL_RANGES: [(u64, u32); 4] = [(5, 6), (7, 5), (11, 4), (13, 4)];

#[cfg(test)]
mod tests {
    use crate::json::serialize_report;
    use crate::spine_mixing::run_all_sweeps;

    #[test]
    fn test_json_report_schema_exact_keys() {
        let rep = run_all_sweeps(&[(5, 5), (7, 4)], 2);
        let s = serialize_report(&rep);
        for needle in [
            "\"metadata\":",
            "\"crate\":\"h017-spine-mixing\"",
            "\"threads\":",
            "\"wall_ms\":",
            "\"peak_vec_bytes\":",
            "\"peak_rss_kib\":",
            "\"max_mass_err\":",
            "\"max_marginal_err\":",
            "\"antitone_violations\":0",
            "\"spreading_violations\":0",
            "\"sweeps\":",
            "\"q\":",
            "\"d_q\":",
            "\"w_dq_mod_q\":",
            "\"regime\":",
            "\"lambda\":",
            "\"rho\":",
            "\"c1\":",
            "\"r_max\":",
            "\"levels\":",
            "\"r\":",
            "\"n_base\":",
            "\"min_f\":",
            "\"max_f\":",
            "\"mass_err\":",
            "\"marginal_err\":",
            "\"tv1\":",
            "\"tv2\":",
            "\"tv_inf\":",
            "\"tv1_anchor_m2\":",
            "\"tv1_anchor_m3\":",
            "\"cylinders\":",
            "\"m\":",
            "\"kappa_opt\":",
            "\"u_opt\":",
            "\"u_fix\":",
            "\"kappa_fix\":",
            "\"log10_beta_spread\":",
            "\"log10_beta_spread_exact\":",
            "\"log10_min_f\":",
            "\"spreading_ok\":true",
        ] {
            assert!(
                s.contains(needle),
                "JSON missing expected key/token {needle}"
            );
        }
    }
}
