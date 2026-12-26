//! Minimal zero-dependency JSON serializer for `h015-kl-tilted-dual` benchmark results.

use std::fmt::Write as _;

use crate::kl_prime::{KlPrimeFamily, KlPrimeRow};
use crate::math::Q2_THRESHOLD;
use crate::tilted_measure::{TiltedMeasureFamily, TiltedMeasureRow};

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

fn write_kl_rows(out: &mut String, rows: &[KlPrimeRow]) {
    out.push('[');
    for (i, r) in rows.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"k\":{},\"n_states\":{},\"lambda_k\":{},\"gamma_k\":{},\"gap_gamma\":{},\"delta_gamma\":{},\"step_ratio\":{},\"one_minus_phi\":{},\"c_max\":{},\"t5b_err\":{},\"eig_gap\":{},\"wall_ms\":{}}}",
            r.k,
            r.n_states,
            fmt_f64(r.lambda_k),
            fmt_f64(r.gamma_k),
            fmt_f64(r.gap_gamma),
            fmt_opt_f64(r.delta_gamma),
            fmt_opt_f64(r.step_ratio),
            fmt_f64(r.one_minus_phi),
            fmt_f64(r.c_max),
            fmt_f64(r.t5b_err),
            fmt_f64(r.eig_gap),
            fmt_f64(r.wall_ms),
        );
    }
    out.push(']');
}

fn write_h015a_map(out: &mut String, families: &[KlPrimeFamily]) {
    out.push('{');
    for (i, fam) in families.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "\"{}\":{{\"q\":{},\"d_q\":{},\"c_offset\":{},\"wieferich_rem\":{},\"gamma_crit\":{},\"lambda_crit\":{},\"rho_crit\":{},\"alpha2_crit\":{},\"rows\":",
            fam.q,
            fam.q,
            fam.d_q,
            fam.c_offset,
            fam.wieferich_rem,
            fmt_f64(fam.gamma_crit),
            fmt_f64(fam.lambda_crit),
            fmt_f64(fam.rho_crit),
            fmt_f64(fam.alpha2_crit),
        );
        write_kl_rows(out, &fam.rows);
        out.push('}');
    }
    out.push('}');
}

fn write_tilted_rows(out: &mut String, rows: &[TiltedMeasureRow]) {
    out.push('[');
    for (i, r) in rows.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"r\":{},\"n_base\":{},\"mass_err\":{},\"l2_energy\":{},\"delta_l\":{},\"delta_l_ratio\":{},\"eps_defect\":{},\"lp_1_5\":{},\"lp_2_0\":{},\"lp_2_5\":{},\"lp_3_0\":{},\"max_density\":{},\"min_pos_density\":{},\"a_dual_fixed_err\":{},\"wall_ms\":{}}}",
            r.r,
            r.n_base,
            fmt_f64(r.mass_err),
            fmt_f64(r.l2_energy),
            fmt_f64(r.delta_l),
            fmt_opt_f64(r.delta_l_ratio),
            fmt_opt_f64(r.eps_defect),
            fmt_f64(r.lp_1_5),
            fmt_f64(r.lp_2_0),
            fmt_f64(r.lp_2_5),
            fmt_f64(r.lp_3_0),
            fmt_f64(r.max_density),
            fmt_f64(r.min_pos_density),
            fmt_opt_f64(r.a_dual_fixed_err),
            fmt_f64(r.wall_ms),
        );
    }
    out.push(']');
}

fn write_h015b_map(out: &mut String, families: &[TiltedMeasureFamily]) {
    out.push('{');
    for (i, fam) in families.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "\"{}\":{{\"q\":{},\"d_q\":{},\"gamma_crit\":{},\"lambda_crit\":{},\"rho_crit\":{},\"alpha2_crit\":{},\"tri_eps_bound\":{},\"tri_upper_factor\":{},\"rows\":",
            fam.q,
            fam.q,
            fam.d_q,
            fmt_f64(fam.gamma_crit),
            fmt_f64(fam.lambda_crit),
            fmt_f64(fam.rho_crit),
            fmt_f64(fam.alpha2_crit),
            fmt_f64(fam.tri_eps_bound),
            fmt_f64(fam.tri_upper_factor),
        );
        write_tilted_rows(out, &fam.rows);
        out.push('}');
    }
    out.push('}');
}

/// Timing breakdown in milliseconds.
#[derive(Clone, Copy, Debug)]
pub struct TimingMs {
    pub h015a: f64,
    pub h015b: f64,
    pub total: f64,
}

/// Serialize the full H015 native JSON report (`metadata`, `h015a`, `h015b`).
pub fn serialize_report(
    mode: &str,
    threads: usize,
    peak_rss_mib: f64,
    peak_vec_mib: f64,
    timing: TimingMs,
    h015a: &[KlPrimeFamily],
    h015b: &[TiltedMeasureFamily],
) -> String {
    let mut out = String::with_capacity(32 * 1024);
    let _ = write!(
        out,
        "{{\"metadata\":{{\"mode\":\"{}\",\"threads\":{},\"q2_threshold\":{},\"peak_rss_mib\":{},\"peak_vec_mib\":{},\"timing_ms\":{{\"h015a\":{},\"h015b\":{},\"total\":{}}}}},\"h015a\":",
        mode,
        threads,
        fmt_f64(Q2_THRESHOLD),
        fmt_f64(peak_rss_mib),
        fmt_f64(peak_vec_mib),
        fmt_f64(timing.h015a),
        fmt_f64(timing.h015b),
        fmt_f64(timing.total),
    );
    write_h015a_map(&mut out, h015a);
    out.push_str(",\"h015b\":");
    write_h015b_map(&mut out, h015b);
    out.push_str("}\n");
    out
}
