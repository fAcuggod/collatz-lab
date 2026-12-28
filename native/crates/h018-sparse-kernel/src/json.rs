//! Minimal zero-dependency JSON serializer for `h018-sparse-kernel` reports.

use std::fmt::Write as _;

use crate::dark_band::{DarkBandLevelRecord, DarkBandSweepRecord};
use crate::sparse_kernel::SparseKernelRecord;
use crate::FullReport;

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

fn write_sparse_kernel_sweeps(out: &mut String, sweeps: &[SparseKernelRecord]) {
    out.push('[');
    for (i, rec) in sweeps.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"q\":{},\"regime\":\"{}\",\"mode\":\"{}\",\"precision\":\"{}\",\"d\":{},\"m\":{},\"A\":{},\"rho\":{},\"H_geom\":{},\"entropy_excess_ratio\":{},\"in_entropy_window\":{},\"total_words_exact\":\"{}\",\"total_words\":{},\"max_cnt_exact\":\"{}\",\"max_cnt\":{},\"sum_sq_cnt_exact\":\"{}\",\"sum_sq_cnt\":{},\"p_A\":{},\"K_true\":{},\"M_ratio\":{},\"E2_collision\":{},\"K_concrete_B1\":{},\"ratio_true_over_concrete\":{}}}",
            rec.q,
            rec.regime,
            rec.mode,
            rec.precision,
            rec.d,
            rec.m,
            rec.a_total,
            fmt_f64(rec.rho),
            fmt_f64(rec.h_geom),
            fmt_f64(rec.entropy_excess_ratio),
            rec.in_entropy_window,
            rec.total_words_exact,
            fmt_f64(rec.total_words),
            rec.max_cnt_exact,
            fmt_f64(rec.max_cnt),
            rec.sum_sq_cnt_exact,
            fmt_f64(rec.sum_sq_cnt),
            fmt_f64(rec.p_a),
            fmt_f64(rec.k_true),
            fmt_f64(rec.m_ratio),
            fmt_f64(rec.e2_collision),
            fmt_f64(rec.k_concrete_b1),
            fmt_f64(rec.ratio_true_over_concrete),
        );
    }
    out.push(']');
}

fn write_dark_band_levels(out: &mut String, levels: &[DarkBandLevelRecord]) {
    out.push('[');
    for (i, lvl) in levels.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"r\":{},\"mass_err\":{},\"marginal_err\":{},\"tv1\":{},\"tv2\":{},\"tv_inf\":{},\"min_f\":{},\"max_f\":{},\"l2_energy\":{},\"active_frac_10pct\":{}}}",
            lvl.r,
            fmt_f64(lvl.mass_err),
            fmt_opt_f64(lvl.marginal_err),
            fmt_opt_f64(lvl.tv1),
            fmt_opt_f64(lvl.tv2),
            fmt_opt_f64(lvl.tv_inf),
            fmt_f64(lvl.min_f),
            fmt_f64(lvl.max_f),
            fmt_f64(lvl.l2_energy),
            fmt_f64(lvl.active_frac_10pct),
        );
    }
    out.push(']');
}

fn write_dark_band_sweeps(out: &mut String, sweeps: &[DarkBandSweepRecord]) {
    out.push('[');
    for (i, sw) in sweeps.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"q\":{},\"regime\":\"{}\",\"rho\":{},\"lam\":{},\"H_geom\":{},\"log_q\":{},\"rho_crit\":{},\"rho_H\":{},\"rho_drift\":{},\"C1_q\":{},\"r_max\":{},\"levels\":",
            sw.q,
            sw.regime,
            fmt_f64(sw.rho),
            fmt_f64(sw.lam),
            fmt_f64(sw.h_geom),
            fmt_f64(sw.log_q),
            fmt_f64(sw.rho_crit),
            fmt_f64(sw.rho_h),
            fmt_f64(sw.rho_drift),
            fmt_f64(sw.c1_q),
            sw.r_max,
        );
        write_dark_band_levels(out, &sw.levels);
        out.push('}');
    }
    out.push(']');
}

/// Serialize the complete H018 native JSON report (`meta`, `sparse_kernel_sweeps`, `dark_band_sweeps`).
pub fn serialize_report(report: &FullReport) -> String {
    let m = &report.meta;
    let mut out = String::with_capacity(128 * 1024);
    let _ = write!(
        out,
        "{{\"meta\":{{\"crate\":\"{}\",\"quick\":{},\"threads\":{},\"wall_ms\":{},\"peak_vec_bytes\":{},\"vm_hwm_bytes\":{}}},\"sparse_kernel_sweeps\":",
        m.crate_name,
        m.quick,
        m.threads,
        fmt_f64(m.wall_ms),
        m.peak_vec_bytes,
        m.vm_hwm_bytes,
    );
    write_sparse_kernel_sweeps(&mut out, &report.sparse_kernel_sweeps);
    out.push_str(",\"dark_band_sweeps\":");
    write_dark_band_sweeps(&mut out, &report.dark_band_sweeps);
    out.push_str("}\n");
    out
}
