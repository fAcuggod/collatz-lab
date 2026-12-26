//! Minimal zero-dependency JSON serializer for `h016-golden-bridge` benchmark results.

use std::fmt::Write as _;

use crate::atom_floors::{AtomFloorRow, AtomFloorsFamily, BridgeCertifiedRow, RegimeAtomFloors};
use crate::two_step_shells::{TwoStepShellFamily, TwoStepShellRow};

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

fn write_atom_rows(out: &mut String, rows: &[AtomFloorRow]) {
    out.push('[');
    for (i, r) in rows.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"r\":{},\"n_base\":{},\"mass_err\":{},\"min_f\":{},\"max_f\":{},\"alpha_max\":{},\"local_alpha_inc\":{},\"min_f_ratio\":{},\"cesaro_floor\":{},\"bridge_1line_margin\":{},\"bridge_geom_margin\":{},\"wall_ms\":{}}}",
            r.r,
            r.n_base,
            fmt_f64(r.mass_err),
            fmt_f64(r.min_f),
            fmt_f64(r.max_f),
            fmt_f64(r.alpha_max),
            fmt_opt_f64(r.local_alpha_inc),
            fmt_opt_f64(r.min_f_ratio),
            fmt_opt_f64(r.cesaro_floor),
            fmt_opt_f64(r.bridge_1line_margin),
            fmt_opt_f64(r.bridge_geom_margin),
            fmt_f64(r.wall_ms),
        );
    }
    out.push(']');
}

fn write_regimes_map(out: &mut String, regimes: &[RegimeAtomFloors]) {
    out.push('{');
    for (i, reg) in regimes.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "\"{}\":{{\"regime\":\"{}\",\"lam\":{},\"rho\":{},\"phi\":{},\"c1\":{},\"rows\":",
            reg.regime,
            reg.regime,
            fmt_f64(reg.lam),
            fmt_f64(reg.rho),
            fmt_f64(reg.phi),
            fmt_f64(reg.c1),
        );
        write_atom_rows(out, &reg.rows);
        out.push('}');
    }
    out.push('}');
}

fn write_bridge_certified(out: &mut String, rows: &[BridgeCertifiedRow]) {
    out.push('[');
    for (i, r) in rows.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"k\":{},\"n_states\":{},\"lam_1line\":{},\"lam_geom\":{},\"lam_F\":{},\"true_lam\":{},\"gamma_1line\":{},\"gamma_geom\":{},\"gamma_F\":{},\"true_gamma\":{},\"wall_ms\":{}}}",
            r.k,
            r.n_states,
            fmt_f64(r.lam_1line),
            fmt_f64(r.lam_geom),
            fmt_f64(r.lam_f),
            fmt_f64(r.true_lam),
            fmt_f64(r.gamma_1line),
            fmt_f64(r.gamma_geom),
            fmt_f64(r.gamma_f),
            fmt_f64(r.true_gamma),
            fmt_f64(r.wall_ms),
        );
    }
    out.push(']');
}

fn write_h016a_map(out: &mut String, families: &[AtomFloorsFamily]) {
    out.push('{');
    for (i, fam) in families.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "\"{}\":{{\"q\":{},\"d_q\":{},\"wieferich_rem\":{},\"w_dq_mod_q\":{},\"lambda_crit\":{},\"gamma_crit\":{},\"rho_crit\":{},\"regimes\":",
            fam.q,
            fam.q,
            fam.d_q,
            fam.wieferich_rem,
            fam.w_dq_mod_q,
            fmt_f64(fam.lambda_crit),
            fmt_f64(fam.gamma_crit),
            fmt_f64(fam.rho_crit),
        );
        write_regimes_map(out, &fam.regimes);
        out.push_str(",\"bridge_certified\":");
        write_bridge_certified(out, &fam.bridge_certified);
        out.push('}');
    }
    out.push('}');
}

fn write_shell_rows(out: &mut String, rows: &[TwoStepShellRow]) {
    out.push('[');
    for (i, r) in rows.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"r\":{},\"mod_r\":{},\"l_period\":{},\"delta_l_r\":{},\"delta_l_prev\":{},\"delta_l_prev2\":{},\"delta_l_ratio\":{},\"fe_max_err\":{},\"parseval_err\":{},\"exact_ip_dq_re\":{},\"exact_ip_dq_im\":{},\"exact_ip_2dq_re\":{},\"exact_ip_2dq_im\":{},\"two_step_identity_err\":{},\"two_step_2dq_err\":{},\"diag_leakage_err\":{},\"diag_leakage_2dq_err\":{},\"abs_pair_sum\":{},\"eta_sign\":{},\"cs_2step_bound\":{},\"eta_vs_cs\":{},\"abs_t_term_sum\":{},\"surviving_pair_count\":{},\"surviving_pair_count_2dq\":{},\"total_pair_count\":{},\"wall_ms\":{}}}",
            r.r,
            r.mod_r,
            r.l_period,
            fmt_f64(r.delta_l_r),
            fmt_f64(r.delta_l_prev),
            fmt_f64(r.delta_l_prev2),
            fmt_f64(r.delta_l_ratio),
            fmt_f64(r.fe_max_err),
            fmt_f64(r.parseval_err),
            fmt_f64(r.exact_ip_dq_re),
            fmt_f64(r.exact_ip_dq_im),
            fmt_f64(r.exact_ip_2dq_re),
            fmt_f64(r.exact_ip_2dq_im),
            fmt_f64(r.two_step_identity_err),
            fmt_f64(r.two_step_2dq_err),
            fmt_f64(r.diag_leakage_err),
            fmt_f64(r.diag_leakage_2dq_err),
            fmt_f64(r.abs_pair_sum),
            fmt_f64(r.eta_sign),
            fmt_f64(r.cs_2step_bound),
            fmt_f64(r.eta_vs_cs),
            fmt_f64(r.abs_t_term_sum),
            r.surviving_pair_count,
            r.surviving_pair_count_2dq,
            r.total_pair_count,
            fmt_f64(r.wall_ms),
        );
    }
    out.push(']');
}

fn write_h016b_map(out: &mut String, families: &[TwoStepShellFamily]) {
    out.push('{');
    for (i, fam) in families.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "\"{}\":{{\"q\":{},\"d_q\":{},\"wieferich_rem\":{},\"w_dq_mod_q\":{},\"lambda_crit\":{},\"gamma_crit\":{},\"rho_crit\":{},\"alpha2_crit\":{},\"tri1_bound\":{},\"b2_bound\":{},\"xmax_2step\":{},\"rows\":",
            fam.q,
            fam.q,
            fam.d_q,
            fam.wieferich_rem,
            fam.w_dq_mod_q,
            fmt_f64(fam.lambda_crit),
            fmt_f64(fam.gamma_crit),
            fmt_f64(fam.rho_crit),
            fmt_f64(fam.alpha2_crit),
            fmt_f64(fam.tri1_bound),
            fmt_f64(fam.b2_bound),
            fmt_f64(fam.xmax_2step),
        );
        write_shell_rows(out, &fam.rows);
        out.push('}');
    }
    out.push('}');
}

/// Timing breakdown in milliseconds.
#[derive(Clone, Copy, Debug)]
pub struct TimingMs {
    pub h016a: f64,
    pub h016b: f64,
    pub total: f64,
}

/// Serialize the full H016 native JSON report (`metadata`, `h016a`, `h016b`).
pub fn serialize_report(
    mode: &str,
    threads: usize,
    peak_rss_mib: f64,
    peak_vec_mib: f64,
    timing: TimingMs,
    h016a: &[AtomFloorsFamily],
    h016b: &[TwoStepShellFamily],
) -> String {
    let mut out = String::with_capacity(64 * 1024);
    let _ = write!(
        out,
        "{{\"metadata\":{{\"mode\":\"{}\",\"threads\":{},\"peak_rss_mib\":{},\"peak_vec_mib\":{},\"timing_ms\":{{\"h016a\":{},\"h016b\":{},\"total\":{}}}}},\"h016a\":",
        mode,
        threads,
        fmt_f64(peak_rss_mib),
        fmt_f64(peak_vec_mib),
        fmt_f64(timing.h016a),
        fmt_f64(timing.h016b),
        fmt_f64(timing.total),
    );
    write_h016a_map(&mut out, h016a);
    out.push_str(",\"h016b\":");
    write_h016b_map(&mut out, h016b);
    out.push_str("}\n");
    out
}
