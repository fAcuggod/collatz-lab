//! Minimal zero-dependency JSON serializer for `h017-spine-mixing` results.

use std::fmt::Write as _;

use crate::spine_mixing::{CylinderRecord, FullReport, LevelRecord, SweepResult};

#[inline]
fn fmt_f64(v: f64) -> String {
    if v.is_finite() {
        format!("{v:.17e}")
    } else {
        "null".to_string()
    }
}

#[inline]
fn fmt_opt_f64(v: Option<f64>) -> String {
    match v {
        Some(x) => fmt_f64(x),
        None => "null".to_string(),
    }
}

fn write_cylinders(out: &mut String, cylinders: &[CylinderRecord]) {
    out.push('[');
    for (i, c) in cylinders.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"m\":{},\"kappa_opt\":{},\"u_opt\":{},\"u_fix\":{},\"kappa_fix\":{},\"log10_beta_spread\":{},\"log10_beta_spread_exact\":{},\"log10_min_f\":{},\"spreading_ok\":{}}}",
            c.m,
            fmt_f64(c.kappa_opt),
            c.u_opt,
            c.u_fix,
            fmt_f64(c.kappa_fix),
            fmt_f64(c.log10_beta_spread),
            fmt_f64(c.log10_beta_spread_exact),
            fmt_f64(c.log10_min_f),
            c.spreading_ok,
        );
    }
    out.push(']');
}

fn write_levels(out: &mut String, levels: &[LevelRecord]) {
    out.push('[');
    for (i, lvl) in levels.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"r\":{},\"n_base\":{},\"min_f\":{},\"max_f\":{},\"mass_err\":{},\"marginal_err\":{},\"tv1\":{},\"tv2\":{},\"tv_inf\":{},\"tv1_anchor_m2\":{},\"tv1_anchor_m3\":{},\"cylinders\":",
            lvl.r,
            lvl.n_base,
            fmt_f64(lvl.min_f),
            fmt_f64(lvl.max_f),
            fmt_f64(lvl.mass_err),
            fmt_opt_f64(lvl.marginal_err),
            fmt_opt_f64(lvl.tv1),
            fmt_opt_f64(lvl.tv2),
            fmt_opt_f64(lvl.tv_inf),
            fmt_opt_f64(lvl.tv1_anchor_m2),
            fmt_opt_f64(lvl.tv1_anchor_m3),
        );
        write_cylinders(out, &lvl.cylinders);
        out.push('}');
    }
    out.push(']');
}

fn write_sweeps(out: &mut String, sweeps: &[SweepResult]) {
    out.push('[');
    for (i, sw) in sweeps.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"q\":{},\"d_q\":{},\"w_dq_mod_q\":{},\"regime\":\"{}\",\"lambda\":{},\"rho\":{},\"c1\":{},\"r_max\":{},\"levels\":",
            sw.q,
            sw.d_q,
            sw.w_dq_mod_q,
            sw.regime,
            fmt_f64(sw.lambda),
            fmt_f64(sw.rho),
            fmt_f64(sw.c1),
            sw.r_max,
        );
        write_levels(out, &sw.levels);
        out.push('}');
    }
    out.push(']');
}

/// Serialize the complete H017 native JSON report (`metadata`, `sweeps`).
pub fn serialize_report(report: &FullReport) -> String {
    let m = &report.metadata;
    let mut out = String::with_capacity(64 * 1024);
    let _ = write!(
        out,
        "{{\"metadata\":{{\"crate\":\"{}\",\"threads\":{},\"wall_ms\":{},\"peak_vec_bytes\":{},\"peak_rss_kib\":{},\"max_mass_err\":{},\"max_marginal_err\":{},\"antitone_violations\":{},\"spreading_violations\":{}}},\"sweeps\":",
        m.crate_name,
        m.threads,
        fmt_f64(m.wall_ms),
        m.peak_vec_bytes,
        m.peak_rss_kib,
        fmt_f64(m.max_mass_err),
        fmt_f64(m.max_marginal_err),
        m.antitone_violations,
        m.spreading_violations,
    );
    write_sweeps(&mut out, &report.sweeps);
    out.push_str("}\n");
    out
}
