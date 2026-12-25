//! Deterministic zero-dependency JSON serialization for `h013-kl-duality`.

use std::fmt::Write as _;

use crate::general_q::GeneralQRecord;
use crate::math::{DecayComparison, DecayModelFit};
use crate::q3::Q3LevelRecord;

#[inline]
pub fn fmt_f64(v: f64) -> String {
    assert!(v.is_finite(), "Non-finite float encountered in JSON output");
    format!("{v:.16e}")
}

#[inline]
pub fn fmt_opt_f64(v: Option<f64>) -> String {
    match v {
        Some(x) => fmt_f64(x),
        None => "null".to_string(),
    }
}

fn write_decay_model(out: &mut String, name: &str, m: &DecayModelFit, param_key: &str) {
    let _ = write!(
        out,
        "\"{}\": {{\"{}\": {}, \"A\": {}, \"rmse\": {}, \"r2_log\": {}}}",
        name,
        param_key,
        fmt_f64(m.param),
        fmt_f64(m.amplitude),
        fmt_f64(m.rmse),
        fmt_f64(m.r2_log),
    );
}

fn write_decay_comparison(out: &mut String, cmp: &DecayComparison) {
    let _ = write!(out, "{{\"k_range\": [{}, {}], ", cmp.k_start, cmp.k_end);
    write_decay_model(out, "power_law", &cmp.power_law, "beta");
    out.push_str(", ");
    write_decay_model(out, "exponential", &cmp.exponential, "rate");
    let _ = write!(
        out,
        ", \"rmse_ratio_exp_over_pow\": {}}}",
        fmt_f64(cmp.rmse_ratio_exp_over_pow)
    );
}

fn write_q3_levels(out: &mut String, rows: &[Q3LevelRecord]) {
    out.push_str("[\n");
    for (i, r) in rows.iter().enumerate() {
        let comma = if i + 1 < rows.len() { "," } else { "" };
        let _ = writeln!(
            out,
            "    {{\"k\": {}, \"n_classes\": {}, \"lam_k\": {}, \"gamma_k\": {}, \"c_max\": {}, \"cmax_ratio_prev\": {}, \"mean_c\": {}, \"mean_cbar\": {}, \"osc_ratio_lhs\": {}, \"one_minus_phi_rhs\": {}, \"t5b_residual\": {}, \"eig_gap\": {}, \"argmax_m\": {}, \"argmin_m\": {}, \"argmax_mod9\": {}, \"argmin_mod9\": {}, \"argmax_is_minus_one\": {}, \"argmax_spine_dist_from_minus_one\": {}, \"argmax_v3_m_plus_1\": {}, \"lam_alpha_minus_1\": {}, \"pearson_log_c_rho\": {}, \"spearman_c_rho\": {}, \"osc_share_mod9_2\": {}, \"osc_share_mod9_5\": {}, \"osc_share_mod9_8\": {}, \"elapsed_ms\": {}}}{comma}",
            r.k,
            r.n_classes,
            fmt_f64(r.lam_k),
            fmt_f64(r.gamma_k),
            fmt_f64(r.c_max),
            fmt_opt_f64(r.cmax_ratio_prev),
            fmt_f64(r.mean_c),
            fmt_f64(r.mean_cbar),
            fmt_f64(r.osc_ratio_lhs),
            fmt_f64(r.one_minus_phi_rhs),
            fmt_f64(r.t5b_residual),
            fmt_f64(r.eig_gap),
            r.argmax_m,
            r.argmin_m,
            r.argmax_mod9,
            r.argmin_mod9,
            r.argmax_is_minus_one,
            r.argmax_spine_dist_from_minus_one,
            r.argmax_v3_m_plus_1,
            fmt_f64(r.lam_alpha_minus_1),
            fmt_f64(r.pearson_log_c_rho),
            fmt_opt_f64(r.spearman_c_rho),
            fmt_f64(r.osc_share_mod9_2),
            fmt_f64(r.osc_share_mod9_5),
            fmt_f64(r.osc_share_mod9_8),
            fmt_f64(r.elapsed_ms),
        );
    }
    out.push_str("  ]");
}

fn write_general_rows(out: &mut String, rows: &[GeneralQRecord]) {
    out.push_str("[\n");
    for (i, r) in rows.iter().enumerate() {
        let comma = if i + 1 < rows.len() { "," } else { "" };
        let _ = writeln!(
            out,
            "      {{\"q\": {}, \"c_offset\": {}, \"k\": {}, \"n_active_classes\": {}, \"d_q\": {}, \"lam_crit\": {}, \"gamma_crit\": {}, \"lam_k\": {}, \"gamma_k\": {}, \"c_max\": {}, \"cmax_ratio_prev\": {}, \"osc_lhs\": {}, \"one_minus_phi\": {}, \"t5b_residual\": {}, \"eig_gap\": {}, \"elapsed_ms\": {}}}{comma}",
            r.q,
            r.c_offset,
            r.k,
            r.n_active_classes,
            r.d_q,
            fmt_f64(r.lam_crit),
            fmt_f64(r.gamma_crit),
            fmt_f64(r.lam_k),
            fmt_f64(r.gamma_k),
            fmt_f64(r.c_max),
            fmt_opt_f64(r.cmax_ratio_prev),
            fmt_f64(r.osc_lhs),
            fmt_f64(r.one_minus_phi),
            fmt_f64(r.t5b_residual),
            fmt_f64(r.eig_gap),
            fmt_f64(r.elapsed_ms),
        );
    }
    out.push_str("    ]");
}

/// Complete serialized H013 native report.
#[allow(clippy::too_many_arguments)]
pub fn serialize_full_report(
    threads: usize,
    total_wall_ms: f64,
    peak_rss_kib: Option<u64>,
    q3_levels: &[Q3LevelRecord],
    decay_k4_10: Option<(&DecayComparison, &DecayComparison)>,
    decay_k4_max: Option<(&DecayComparison, &DecayComparison)>,
    gen_3p: &[GeneralQRecord],
    gen_3m: &[GeneralQRecord],
    gen_5p: &[GeneralQRecord],
    gen_7p: &[GeneralQRecord],
    conjugacy_max_diff: f64,
) -> String {
    let mut out = String::with_capacity(64 * 1024);
    let peak_mib = peak_rss_kib.map(|kib| (kib as f64) / 1024.0);
    let _ = writeln!(out, "{{");
    let _ = writeln!(out, "  \"meta\": {{");
    let _ = writeln!(out, "    \"threads\": {threads},");
    let _ = writeln!(out, "    \"total_wall_ms\": {},", fmt_f64(total_wall_ms));
    let _ = writeln!(
        out,
        "    \"peak_rss_kib\": {},",
        peak_rss_kib
            .map(|v| v.to_string())
            .unwrap_or_else(|| "null".to_string())
    );
    let _ = writeln!(out, "    \"peak_rss_mib\": {}", fmt_opt_f64(peak_mib));
    let _ = writeln!(out, "  }},");

    out.push_str("  \"q3_levels\": ");
    write_q3_levels(&mut out, q3_levels);
    out.push_str(",\n");

    if let Some((phi_cmp, gam_cmp)) = decay_k4_10 {
        out.push_str("  \"decay_fits_k4_10\": {\n    \"one_minus_phi\": ");
        write_decay_comparison(&mut out, phi_cmp);
        out.push_str(",\n    \"one_minus_gamma\": ");
        write_decay_comparison(&mut out, gam_cmp);
        out.push_str("\n  },\n");
    }

    if let Some((phi_cmp, gam_cmp)) = decay_k4_max {
        out.push_str("  \"decay_fits_k4_max\": {\n    \"one_minus_phi\": ");
        write_decay_comparison(&mut out, phi_cmp);
        out.push_str(",\n    \"one_minus_gamma\": ");
        write_decay_comparison(&mut out, gam_cmp);
        out.push_str("\n  },\n");
    }

    let _ = writeln!(
        out,
        "  \"conjugacy_3n_minus_1_max_diff\": {},",
        fmt_f64(conjugacy_max_diff)
    );

    out.push_str("  \"generalized_q\": {\n");
    out.push_str("    \"3n+1\": ");
    write_general_rows(&mut out, gen_3p);
    out.push_str(",\n    \"3n-1\": ");
    write_general_rows(&mut out, gen_3m);
    out.push_str(",\n    \"5n+1\": ");
    write_general_rows(&mut out, gen_5p);
    out.push_str(",\n    \"7n+1\": ");
    write_general_rows(&mut out, gen_7p);
    out.push_str("\n  }\n}\n");
    out
}
