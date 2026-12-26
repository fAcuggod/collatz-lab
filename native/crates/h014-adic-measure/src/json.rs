//! Minimal zero-dependency JSON serializer for H014 native benchmark results.

use std::fmt::Write as _;

use crate::fft::H014cRow;
use crate::spine::H014bRow;
use crate::{ALPHA_GRID, ALPHA_KEYS};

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

#[inline]
fn fmt_opt_u64(v: Option<u64>) -> String {
    match v {
        Some(x) => x.to_string(),
        None => "null".to_string(),
    }
}

fn write_f64_grid(out: &mut String, vals: &[f64]) {
    out.push('[');
    for (i, &v) in vals.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{v}");
    }
    out.push(']');
}

fn write_keyed_map(out: &mut String, keys: &[&str], vals: &[f64]) {
    out.push('{');
    for (i, (&k, &v)) in keys.iter().zip(vals.iter()).enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "\"{k}\":{}", fmt_f64(v));
    }
    out.push('}');
}

fn write_h014b_rows(out: &mut String, rows: &[H014bRow]) {
    out.push('[');
    for (i, r) in rows.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"r\":{},\"supp_size\":{},\"mass_err\":{},\"l_r\":{},\"d_kl_q\":{},\"delta_d_kl_q\":{},\"H_alpha\":",
            r.r,
            r.supp_size,
            fmt_f64(r.mass_err),
            fmt_f64(r.l_r),
            fmt_f64(r.d_kl_q),
            fmt_f64(r.delta_d_kl_q),
        );
        write_keyed_map(out, &ALPHA_KEYS, &r.h_alpha);
        out.push_str(",\"D_alpha\":");
        write_keyed_map(out, &ALPHA_KEYS, &r.cap_d_alpha);
        out.push_str(",\"d_alpha\":");
        write_keyed_map(out, &ALPHA_KEYS, &r.diff_d_alpha);
        out.push('}');
    }
    out.push(']');
}

fn write_h014c_rows(out: &mut String, rows: &[H014cRow]) {
    out.push('[');
    for (i, r) in rows.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"r\":{},\"delta_l_r\":{},\"eps_spatial\":{},\"eps_neumann\":{},\"eps_parity_err\":{},\"parseval_err\":{},\"m_inf\":{},\"rms\":{},\"peak_to_rms\":{},\"argmax_a\":{}}}",
            r.r,
            fmt_f64(r.delta_l_r),
            fmt_opt_f64(r.eps_spatial),
            fmt_opt_f64(r.eps_neumann),
            fmt_opt_f64(r.eps_parity_err),
            fmt_opt_f64(r.parseval_err),
            fmt_opt_f64(r.m_inf),
            fmt_opt_f64(r.rms),
            fmt_opt_f64(r.peak_to_rms),
            fmt_opt_u64(r.argmax_a),
        );
    }
    out.push(']');
}

/// Timing summary in milliseconds.
#[derive(Clone, Copy, Debug)]
pub struct TimingMs {
    pub h014b: f64,
    pub h014c: f64,
    pub total: f64,
}

/// Serialize the complete H014 native benchmark JSON document (`H014-b` + `H014-c`).
#[allow(clippy::too_many_arguments)]
pub fn serialize_report(
    threads: usize,
    peak_rss_mib: f64,
    peak_vec_mib: f64,
    timing: TimingMs,
    h014b_q5: &[H014bRow],
    h014b_q7: &[H014bRow],
    h014c_q3: &[H014cRow],
    h014c_q5: &[H014cRow],
    h014c_q7: &[H014cRow],
) -> String {
    let mut out = String::with_capacity(64 * 1024);
    let _ = write!(
        out,
        "{{\"meta\":{{\"threads\":{},\"peak_rss_mib\":{},\"peak_vec_mib\":{},\"timing_ms\":{{\"h014b\":{},\"h014c\":{},\"total\":{}}}}},\"h014b\":{{\"alpha_grid\":",
        threads,
        fmt_f64(peak_rss_mib),
        fmt_f64(peak_vec_mib),
        fmt_f64(timing.h014b),
        fmt_f64(timing.h014c),
        fmt_f64(timing.total),
    );
    write_f64_grid(&mut out, &ALPHA_GRID);
    out.push_str(",\"q5\":");
    write_h014b_rows(&mut out, h014b_q5);
    out.push_str(",\"q7\":");
    write_h014b_rows(&mut out, h014b_q7);
    out.push_str("},\"h014c\":{\"q3\":");
    write_h014c_rows(&mut out, h014c_q3);
    out.push_str(",\"q5\":");
    write_h014c_rows(&mut out, h014c_q5);
    out.push_str(",\"q7\":");
    write_h014c_rows(&mut out, h014c_q7);
    out.push_str("}}\n");
    out
}
