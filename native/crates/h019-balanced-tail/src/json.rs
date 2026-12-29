//! Minimal zero-dependency JSON serializer for `h019-balanced-tail` reports.

use std::fmt::Write as _;

use crate::multia_kernel::MultiAKernelRecord;
use crate::tail_l2::TailL2Record;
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
fn fmt_opt_u128(v: Option<u128>) -> String {
    match v {
        Some(x) => format!("\"{x}\""),
        None => "null".to_string(),
    }
}

fn write_multia_kernel_sweeps(out: &mut String, sweeps: &[MultiAKernelRecord]) {
    out.push('[');
    for (i, rec) in sweeps.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"q\":{},\"regime\":\"{}\",\"mode\":\"{}\",\"precision\":\"{}\",\"d\":{},\"b\":{},\"m\":{},\"rho\":{},\"H_geom\":{},\"entropy_excess_ratio\":{},\"in_entropy_window\":{},\"anchor_factor_q_rho\":{},\"active_coset_frac\":{},\"A_lo\":{},\"A_hi\":{},\"n_A_slices\":{},\"n_c_buckets\":{},\"total_words_exact\":{},\"total_words\":{},\"max_slice_cnt_exact\":{},\"max_slice_cnt\":{},\"kept_mass_W\":{},\"K_multi_max\":{},\"K_multi_z0\":{},\"R_z\":{},\"K_single_max\":{},\"R_stack\":{},\"K_concrete_multi\":{},\"ratio_multi_over_concrete\":{},\"E2_multi_z0\":{}}}",
            rec.q,
            rec.regime,
            rec.mode,
            rec.precision,
            rec.d,
            rec.b,
            rec.m,
            fmt_f64(rec.rho),
            fmt_f64(rec.h_geom),
            fmt_f64(rec.entropy_excess_ratio),
            rec.in_entropy_window,
            fmt_f64(rec.anchor_factor_q_rho),
            fmt_f64(rec.active_coset_frac),
            rec.a_lo,
            rec.a_hi,
            rec.n_a_slices,
            rec.n_c_buckets,
            fmt_opt_u128(rec.total_words_exact),
            fmt_f64(rec.total_words),
            fmt_opt_u128(rec.max_slice_cnt_exact),
            fmt_f64(rec.max_slice_cnt),
            fmt_f64(rec.kept_mass_w),
            fmt_f64(rec.k_multi_max),
            fmt_f64(rec.k_multi_z0),
            fmt_f64(rec.r_z),
            fmt_f64(rec.k_single_max),
            fmt_f64(rec.r_stack),
            fmt_f64(rec.k_concrete_multi),
            fmt_f64(rec.ratio_multi_over_concrete),
            fmt_f64(rec.e2_multi_z0),
        );
    }
    out.push(']');
}

fn write_tail_l2_sweeps(out: &mut String, sweeps: &[TailL2Record]) {
    out.push('[');
    for (i, rec) in sweeps.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"q\":{},\"regime\":\"{}\",\"mode\":\"{}\",\"n\":{},\"p_used\":{},\"l_n\":{},\"rho\":{},\"H_geom\":{},\"sigma_rho\":{},\"n_A_slices\":{},\"active_residues\":{},\"kept_mass\":{},\"max_prob\":{},\"E2_tail\":{},\"E2_diag\":{},\"E2_offdiag\":{},\"wall6_stopping_diag_lb\":{}}}",
            rec.q,
            rec.regime,
            rec.mode,
            rec.n,
            rec.p_used,
            rec.l_n,
            fmt_f64(rec.rho),
            fmt_f64(rec.h_geom),
            fmt_f64(rec.sigma_rho),
            rec.n_a_slices,
            rec.active_residues,
            fmt_f64(rec.kept_mass),
            fmt_f64(rec.max_prob),
            fmt_f64(rec.e2_tail),
            fmt_f64(rec.e2_diag),
            fmt_f64(rec.e2_offdiag),
            fmt_f64(rec.wall6_stopping_diag_lb),
        );
    }
    out.push(']');
}

/// Serialize the complete H019 native JSON report (`meta`, `multia_kernel_sweeps`, `tail_l2_sweeps`).
pub fn serialize_report(report: &FullReport) -> String {
    let m = &report.meta;
    let mut out = String::with_capacity(128 * 1024);
    let _ = write!(
        out,
        "{{\"meta\":{{\"crate\":\"{}\",\"quick\":{},\"threads\":{},\"wall_ms\":{},\"peak_vec_bytes\":{},\"vm_hwm_bytes\":{}}},\"multia_kernel_sweeps\":",
        m.crate_name,
        m.quick,
        m.threads,
        fmt_f64(m.wall_ms),
        m.peak_vec_bytes,
        m.vm_hwm_bytes,
    );
    write_multia_kernel_sweeps(&mut out, &report.multia_kernel_sweeps);
    out.push_str(",\"tail_l2_sweeps\":");
    write_tail_l2_sweeps(&mut out, &report.tail_l2_sweeps);
    out.push_str("}\n");
    out
}
