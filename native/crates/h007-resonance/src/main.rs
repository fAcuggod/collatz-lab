//! CLI runner for H007 two-branch gamma sweep, A_{SS} DAG nilpotency, causal ablations,
//! exact O(k m d) DP + Bluestein FFT, and multi-cycle Schur bottleneck verification.

use std::f64::consts::PI;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use h007_resonance::{
    arnoldi_top_eigenpair, ass_dag_check, binom_u128, d3_val, dense_qr_top_eigenpair,
    exponential_sums_bluestein, gcd_u64, power_rate_windows, power_windows_batched,
    power_windows_batched_f32, power_windows_batched_f32_3seeds, power_windows_batched_f32_9seeds,
    power_windows_batched_f32_9seeds_single_phi, rolling_c_histogram_u64, schur_trace_mobius,
    smooth_rep_2_3, subgroup_hd, tight_m, C64, DagCheckResult, PrimOp, SpectralEstimate,
};

struct CliArgs {
    threads: usize,
    json_path: Option<PathBuf>,
}

fn parse_args() -> CliArgs {
    let mut threads = 8usize;
    let mut json_path: Option<PathBuf> = None;
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        match flag.as_str() {
            "--threads" => {
                threads = it
                    .next()
                    .expect("Missing --threads")
                    .parse()
                    .expect("Invalid --threads");
            }
            "--json" => {
                json_path = Some(PathBuf::from(it.next().expect("Missing --json")));
            }
            other => panic!("Unknown flag: {other}"),
        }
    }
    CliArgs {
        threads: threads.clamp(1, 8),
        json_path,
    }
}

#[derive(Clone, Debug)]
struct GammaAblationRecord {
    family: &'static str,
    label: String,
    k: u32,
    m: u32,
    d: usize,
    gamma: Option<f64>,
    method: &'static str,
    n_phi: usize,
    ablation_n_phi: usize,
    rand_n_phi: usize,
    rho_full: f64,
    rho_tuned: Option<f64>,
    best_phi: f64,
    conv_delta: f64,
    residual: f64,
    small_mass_1_5: f64,
    small_mass_1_13: f64,
    rho_mm: f64,
    mm_conv_delta: f64,
    rho_omega1_s: f64,
    omega1_s_conv_delta: f64,
    rho_rand_m_mean: f64,
    rho_rand_m_std: f64,
    rho_rand_m_seeds: [f64; 3],
    rand_m_max_conv_delta: f64,
    rho_rand_all_mean: f64,
    rho_rand_all_std: f64,
    rho_rand_all_seeds: [f64; 3],
    rand_all_max_conv_delta: f64,
    rho_rand_s_mean: f64,
    rho_rand_s_std: f64,
    rho_rand_s_seeds: [f64; 3],
    dag: DagCheckResult,
    elapsed_ms: u128,
}

#[derive(Clone, Debug)]
struct AnchorInfo {
    z0: usize,
    ratio: f64,
    in_hd: bool,
    smooth_rep: Option<(i32, u32, u32)>,
}

#[derive(Clone, Debug)]
struct ExpSumRecord {
    family: &'static str,
    label: String,
    k: u32,
    m: u32,
    d: usize,
    binom_km: u128,
    n0: u64,
    e_coll: u128,
    e_coll_ratio: f64,
    h_order: usize,
    m_k_prim: f64,
    m_k_hd: f64,
    argmax_z0: usize,
    argmax_in_hd: bool,
    argmax_smooth_rep: Option<(i32, u32, u32)>,
    rate_1cycle: f64,
    parseval_err1: f64,
    parseval_err2: f64,
    top3_anchors: Vec<AnchorInfo>,
    elapsed_ms: u128,
}

#[derive(Clone, Debug)]
struct SchurCeilingRecord {
    label: String,
    k: usize,
    m: usize,
    d: usize,
    n: usize,
    nk: usize,
    nm: usize,
    mobius_sum: i128,
    integral_val: f64,
    schur_lb: f64,
    ceiling_2_inv_n: f64,
}

fn eval_single_phase(
    op: &PrimOp,
    theta: f64,
    phi: f64,
    custom_phases: Option<&[C64]>,
    mm_only: bool,
    force_power: bool,
    steps: usize,
) -> SpectralEstimate {
    if !force_power && op.d <= 350 {
        dense_qr_top_eigenpair(op, theta, phi, custom_phases, mm_only)
    } else if !force_power && op.d <= 3_500 {
        arnoldi_top_eigenpair(op, theta, phi, custom_phases, mm_only, 80, 6)
    } else {
        power_rate_windows(op, theta, phi, custom_phases, mm_only, steps)
    }
}

fn sweep_phases(
    op: &PrimOp,
    theta: f64,
    phis: &[f64],
    custom_phases: Option<&[C64]>,
    mm_only: bool,
    force_power: bool,
    steps: usize,
    threads: usize,
) -> Vec<(f64, SpectralEstimate)> {
    if op.d > 100_000 {
        let ests = match phis.len() {
            16 => power_windows_batched_f32::<16>(op, theta, phis, custom_phases, mm_only, steps, threads),
            12 => power_windows_batched_f32::<12>(op, theta, phis, custom_phases, mm_only, steps, threads),
            4 => power_windows_batched_f32::<4>(op, theta, phis, custom_phases, mm_only, steps, threads),
            2 => power_windows_batched_f32::<2>(op, theta, phis, custom_phases, mm_only, steps, threads),
            _ => Vec::new(),
        };
        if !ests.is_empty() {
            return phis.iter().copied().zip(ests).collect();
        }
    }
    if force_power || op.d > 3_500 {
        let ests = match phis.len() {
            16 => power_windows_batched::<16>(op, theta, phis, custom_phases, mm_only, steps, threads),
            12 => power_windows_batched::<12>(op, theta, phis, custom_phases, mm_only, steps, threads),
            4 => power_windows_batched::<4>(op, theta, phis, custom_phases, mm_only, steps, threads),
            2 => power_windows_batched::<2>(op, theta, phis, custom_phases, mm_only, steps, threads),
            _ => Vec::new(),
        };
        if !ests.is_empty() {
            return phis.iter().copied().zip(ests).collect();
        }
    }
    let w = threads.min(phis.len()).max(1);
    if w == 1 || (!force_power && op.d <= 350) {
        return phis
            .iter()
            .map(|&phi| (phi, eval_single_phase(op, theta, phi, custom_phases, mm_only, force_power, steps)))
            .collect();
    }
    let mut out = Vec::with_capacity(phis.len());
    std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(w);
        for tid in 0..w {
            handles.push(s.spawn(move || {
                let mut local = Vec::new();
                for (idx, &phi) in phis.iter().enumerate() {
                    if idx % w == tid {
                        local.push((phi, eval_single_phase(op, theta, phi, custom_phases, mm_only, force_power, steps)));
                    }
                }
                local
            }));
        }
        for h in handles {
            out.extend(h.join().unwrap());
        }
    });
    out
}

fn eval_3seeds(
    op: &PrimOp,
    theta: f64,
    rand_phis: &[f64],
    phase_sets: [&Vec<C64>; 3],
    force_power: bool,
    steps: usize,
    threads: usize,
) -> ([f64; 3], f64, f64, f64) {
    let per_seed_best: [SpectralEstimate; 3] = if op.d > 100_000 && rand_phis.len() == 4 {
        let res = power_windows_batched_f32_3seeds::<4, 12>(
            op,
            theta,
            rand_phis,
            [phase_sets[0].as_slice(), phase_sets[1].as_slice(), phase_sets[2].as_slice()],
            steps,
            threads,
        );
        std::array::from_fn(|sd| {
            res[sd]
                .iter()
                .max_by(|a, b| a.abs_lambda.partial_cmp(&b.abs_lambda).unwrap())
                .unwrap()
                .clone()
        })
    } else if op.d > 100_000 && rand_phis.len() == 2 {
        let res = power_windows_batched_f32_3seeds::<2, 6>(
            op,
            theta,
            rand_phis,
            [phase_sets[0].as_slice(), phase_sets[1].as_slice(), phase_sets[2].as_slice()],
            steps,
            threads,
        );
        std::array::from_fn(|sd| {
            res[sd]
                .iter()
                .max_by(|a, b| a.abs_lambda.partial_cmp(&b.abs_lambda).unwrap())
                .unwrap()
                .clone()
        })
    } else {
        std::array::from_fn(|sd| {
            let r_res = sweep_phases(op, theta, rand_phis, Some(phase_sets[sd].as_slice()), false, force_power, steps, threads);
            best_estimate(&r_res).1
        })
    };

    let vals: [f64; 3] = std::array::from_fn(|i| per_seed_best[i].abs_lambda);
    let mean = (vals[0] + vals[1] + vals[2]) / 3.0;
    let std = (vals.iter().map(|&v| (v - mean) * (v - mean)).sum::<f64>() / 3.0).sqrt();
    let max_conv = per_seed_best
        .iter()
        .map(|e| if e.conv_delta.is_finite() { e.conv_delta } else { 0.0 })
        .fold(0.0f64, f64::max);
    (vals, mean, std, max_conv)
}

fn best_estimate(results: &[(f64, SpectralEstimate)]) -> (f64, SpectralEstimate) {
    let mut best = &results[0];
    for item in &results[1..] {
        if item.1.abs_lambda > best.1.abs_lambda {
            best = item;
        }
    }
    (best.0, best.1.clone())
}

fn run_component_a_case(
    family: &'static str,
    label: String,
    k: u32,
    m: u32,
    d: usize,
    threads: usize,
) -> GammaAblationRecord {
    let t0 = Instant::now();
    let th3 = 1.0 / 3.0f64.log2();
    let op = PrimOp::new(d, 3);
    let n_phi = if d <= 500_000 { 16 } else { 12 };
    let phis: Vec<f64> = (0..n_phi)
        .map(|i| 2.0 * PI * (i as f64) / (n_phi as f64))
        .collect();
    let method = if d <= 350 {
        "dense_qr"
    } else if d <= 3_500 {
        "arnoldi"
    } else {
        "power_windows"
    };
    let steps_full = if d == 2_428_309 { 640 } else { 480 };
    let steps_ab = if d > 100_000 { 320 } else { 480 };

    let full_results = sweep_phases(&op, th3, &phis, None, false, false, steps_full, threads);
    let (best_phi, best_full) = best_estimate(&full_results);

    let mut ranked = full_results.clone();
    ranked.sort_by(|a, b| b.1.abs_lambda.partial_cmp(&a.1.abs_lambda).unwrap());
    let tuned_phis: Vec<f64> = if d <= 500_000 {
        phis.clone()
    } else {
        ranked.iter().take(4).map(|x| x.0).collect()
    };
    let ablation_phis: Vec<f64> = if d <= 50_000 {
        phis.clone()
    } else if d <= 1_000_000 {
        ranked.iter().take(4).map(|x| x.0).collect()
    } else {
        ranked.iter().take(2).map(|x| x.0).collect()
    };
    let rand_phis: Vec<f64> = if d <= 50_000 {
        phis.clone()
    } else if d <= 500_000 {
        ranked.iter().take(2).map(|x| x.0).collect()
    } else {
        vec![best_phi]
    };
    let ablation_n_phi = ablation_phis.len();
    let rand_n_phi = rand_phis.len();

    let rho_tuned = if k > 0 {
        let th_tuned = (m as f64) / (k as f64);
        let res = sweep_phases(&op, th_tuned, &tuned_phis, None, false, false, steps_ab, threads);
        Some(best_estimate(&res).1.abs_lambda)
    } else {
        None
    };

    let force_power_mm_om1 = d > 350;
    let mm_res = sweep_phases(&op, th3, &ablation_phis, None, true, force_power_mm_om1, steps_ab, threads);
    let (_, best_mm) = best_estimate(&mm_res);

    let phases_om1 = op.phases_omega1_s();
    let om1_res = sweep_phases(&op, th3, &ablation_phis, Some(&phases_om1), false, force_power_mm_om1, steps_ab, threads);
    let (_, best_om1) = best_estimate(&om1_res);
    drop(phases_om1);

    let seeds = [
        0x9E37_79B9_7F4A_7C15u64,
        0xBF58_476D_1CE4_E5B9u64,
        0x94D0_49BB_1331_11EBu64,
    ];
    let rm_sets = [
        op.phases_rand_m(seeds[0]),
        op.phases_rand_m(seeds[1]),
        op.phases_rand_m(seeds[2]),
    ];
    let ra_sets = [
        op.phases_rand_all(seeds[0]),
        op.phases_rand_all(seeds[1]),
        op.phases_rand_all(seeds[2]),
    ];
    let rs_sets = [
        op.phases_rand_s(seeds[0]),
        op.phases_rand_s(seeds[1]),
        op.phases_rand_s(seeds[2]),
    ];

    let summarize_3 = |arr: [&[SpectralEstimate]; 3]| -> ([f64; 3], f64, f64, f64) {
        let bests: [SpectralEstimate; 3] = std::array::from_fn(|sd| {
            arr[sd]
                .iter()
                .max_by(|a, b| a.abs_lambda.partial_cmp(&b.abs_lambda).unwrap())
                .unwrap()
                .clone()
        });
        let vals: [f64; 3] = std::array::from_fn(|i| bests[i].abs_lambda);
        let mean = (vals[0] + vals[1] + vals[2]) / 3.0;
        let std = (vals.iter().map(|&v| (v - mean) * (v - mean)).sum::<f64>() / 3.0).sqrt();
        let max_conv = bests
            .iter()
            .map(|e| if e.conv_delta.is_finite() { e.conv_delta } else { 0.0 })
            .fold(0.0f64, f64::max);
        (vals, mean, std, max_conv)
    };

    let force_power_rand = d > 100;
    let ((rm_seeds, rm_mean, rm_std, rm_max_conv), (ra_seeds, ra_mean, ra_std, ra_max_conv), (rs_seeds, rs_mean, rs_std, _rs_max_conv)) =
        if op.d > 100_000 && rand_phis.len() == 1 {
            let res9 = power_windows_batched_f32_9seeds_single_phi(
                &op,
                th3,
                rand_phis[0],
                [
                    rm_sets[0].as_slice(),
                    rm_sets[1].as_slice(),
                    rm_sets[2].as_slice(),
                    ra_sets[0].as_slice(),
                    ra_sets[1].as_slice(),
                    ra_sets[2].as_slice(),
                    rs_sets[0].as_slice(),
                    rs_sets[1].as_slice(),
                    rs_sets[2].as_slice(),
                ],
                steps_ab,
                threads,
            );
            (
                summarize_3([&res9[0..1], &res9[1..2], &res9[2..3]]),
                summarize_3([&res9[3..4], &res9[4..5], &res9[5..6]]),
                summarize_3([&res9[6..7], &res9[7..8], &res9[8..9]]),
            )
        } else if op.d > 100_000 && rand_phis.len() == 2 {
            let res9 = power_windows_batched_f32_9seeds::<2, 18>(
                &op,
                th3,
                &rand_phis,
                [
                    rm_sets[0].as_slice(),
                    rm_sets[1].as_slice(),
                    rm_sets[2].as_slice(),
                    ra_sets[0].as_slice(),
                    ra_sets[1].as_slice(),
                    ra_sets[2].as_slice(),
                    rs_sets[0].as_slice(),
                    rs_sets[1].as_slice(),
                    rs_sets[2].as_slice(),
                ],
                steps_ab,
                threads,
            );
            (
                summarize_3([&res9[0], &res9[1], &res9[2]]),
                summarize_3([&res9[3], &res9[4], &res9[5]]),
                summarize_3([&res9[6], &res9[7], &res9[8]]),
            )
        } else {
            (
                eval_3seeds(&op, th3, &rand_phis, [&rm_sets[0], &rm_sets[1], &rm_sets[2]], force_power_rand, steps_ab, threads),
                eval_3seeds(&op, th3, &rand_phis, [&ra_sets[0], &ra_sets[1], &ra_sets[2]], force_power_rand, steps_ab, threads),
                eval_3seeds(&op, th3, &rand_phis, [&rs_sets[0], &rs_sets[1], &rs_sets[2]], force_power_rand, steps_ab, threads),
            )
        };
    drop(rm_sets);
    drop(ra_sets);
    drop(rs_sets);

    let dag = ass_dag_check(d, 3, 1, 5);
    assert!(!dag.has_cycle && dag.within_bound, "DAG check failed at d={d}");

    let gamma = if k > 0 {
        let mut p3 = 1.0f64;
        for _ in 0..m {
            p3 *= 3.0;
        }
        let p2 = (1u128 << k) as f64;
        Some(1.0 - p3 / p2)
    } else {
        None
    };

    GammaAblationRecord {
        family,
        label,
        k,
        m,
        d,
        gamma,
        method,
        n_phi,
        ablation_n_phi,
        rand_n_phi,
        rho_full: best_full.abs_lambda,
        rho_tuned,
        best_phi,
        conv_delta: best_full.conv_delta,
        residual: best_full.residual,
        small_mass_1_5: best_full.small_mass_1_5,
        small_mass_1_13: best_full.small_mass_1_13,
        rho_mm: best_mm.abs_lambda,
        mm_conv_delta: best_mm.conv_delta,
        rho_omega1_s: best_om1.abs_lambda,
        omega1_s_conv_delta: best_om1.conv_delta,
        rho_rand_m_mean: rm_mean,
        rho_rand_m_std: rm_std,
        rho_rand_m_seeds: rm_seeds,
        rand_m_max_conv_delta: rm_max_conv,
        rho_rand_all_mean: ra_mean,
        rho_rand_all_std: ra_std,
        rho_rand_all_seeds: ra_seeds,
        rand_all_max_conv_delta: ra_max_conv,
        rho_rand_s_mean: rs_mean,
        rho_rand_s_std: rs_std,
        rho_rand_s_seeds: rs_seeds,
        dag,
        elapsed_ms: t0.elapsed().as_millis(),
    }
}

fn run_component_b_case(
    family: &'static str,
    label: String,
    k: u32,
    m: u32,
    d: usize,
) -> ExpSumRecord {
    let t0 = Instant::now();
    let th3 = 1.0 / 3.0f64.log2();
    let counts = rolling_c_histogram_u64(d, 3, k as usize, m as usize);
    let binom_km = binom_u128(k, m);
    let n0 = counts[0];
    let e_coll: u128 = counts.iter().map(|&c| (c as u128) * (c as u128)).sum();
    let binom_f = binom_km as f64;
    let e_coll_ratio = (e_coll as f64) * (d as f64) / (binom_f * binom_f);

    let s_vals = exponential_sums_bluestein(&counts, k);
    let mut sum_nz = C64::zero();
    for &s in &s_vals[1..] {
        sum_nz = sum_nz + s;
    }
    let rhs1 = (d as f64) * (n0 as f64) - binom_f;
    let parseval_err1 = (sum_nz - C64::new(rhs1, 0.0)).norm() / ((d as f64) * binom_f);

    let sum_sq: f64 = s_vals.iter().map(|s| s.norm_sq()).sum();
    let rhs2 = (d as f64) * (e_coll as f64);
    let parseval_err2 = (sum_sq - rhs2).abs() / rhs2;
    assert!(
        parseval_err1 < 1e-6 && parseval_err2 < 1e-6,
        "Parseval check failed on {label}: err1={parseval_err1}, err2={parseval_err2}"
    );

    let (in_hd, h_order) = subgroup_hd(d, 3);
    let mut max_prim = 0.0f64;
    let mut argmax_z0 = 0usize;
    let mut argmax_in_hd = false;
    let mut max_hd = 0.0f64;
    let mut top3: Vec<(usize, f64, bool)> = Vec::with_capacity(4);

    for z0 in 1..d {
        if gcd_u64(z0 as u64, d as u64) != 1 {
            continue;
        }
        let val = s_vals[z0].norm();
        let hd = in_hd[z0];
        let tol = 1e-10 * binom_f;
        if val > max_prim + tol || ((val - max_prim).abs() <= tol && hd && !argmax_in_hd) {
            max_prim = val;
            argmax_z0 = z0;
            argmax_in_hd = hd;
        }
        if hd && val > max_hd {
            max_hd = val;
        }
        // Track top-3 conjugate-distinct primitive anchors (canonicalizing z0 vs d - z0)
        let conj = d - z0;
        let is_canon = if in_hd[z0] != in_hd[conj] {
            in_hd[z0]
        } else {
            z0 <= conj
        };
        if is_canon {
            if top3.len() < 3 || val > top3.last().unwrap().1 {
                top3.push((z0, val, hd));
                top3.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
                if top3.len() > 3 {
                    top3.pop();
                }
            }
        }
    }

    let m_k_prim = max_prim / binom_f;
    let m_k_hd = max_hd / binom_f;
    let argmax_smooth_rep = smooth_rep_2_3(argmax_z0, d);
    let log_rate = (((k - m) as f64) * (1.0 - th3).ln()
        + (m as f64) * th3.ln()
        + max_prim.max(1e-300).ln())
        / (k as f64);
    let rate_1cycle = log_rate.exp();

    let top3_anchors = top3
        .into_iter()
        .map(|(z0, val, hd)| AnchorInfo {
            z0,
            ratio: val / binom_f,
            in_hd: hd,
            smooth_rep: smooth_rep_2_3(z0, d),
        })
        .collect();

    ExpSumRecord {
        family,
        label,
        k,
        m,
        d,
        binom_km,
        n0,
        e_coll,
        e_coll_ratio,
        h_order,
        m_k_prim,
        m_k_hd,
        argmax_z0,
        argmax_in_hd,
        argmax_smooth_rep,
        rate_1cycle,
        parseval_err1,
        parseval_err2,
        top3_anchors,
        elapsed_ms: t0.elapsed().as_millis(),
    }
}

fn fmt_opt_f64(v: Option<f64>) -> String {
    match v {
        Some(x) if x.is_finite() => format!("{x:.10}"),
        _ => "null".to_string(),
    }
}

fn fmt_json_f64(v: f64) -> String {
    if v.is_finite() {
        format!("{v:.10}")
    } else {
        "null".to_string()
    }
}

fn fmt_smooth(rep: Option<(i32, u32, u32)>) -> String {
    match rep {
        Some((sign, u, w)) => format!(
            "{{\"sign\": {sign}, \"u\": {u}, \"w\": {w}, \"label\": \"{}2^{u}*3^{w}\"}}",
            if sign < 0 { "-" } else { "+" }
        ),
        None => "null".to_string(),
    }
}

fn main() {
    let args = parse_args();
    let t_start = Instant::now();
    let th3 = 1.0 / 3.0f64.log2();

    // Verify p = 19 (delta = 0.27) and d = 5 (delta = 0.201) cycle sharpness witnesses
    let p19_check = ass_dag_check(19, 3, 27, 100);
    assert!(p19_check.has_cycle, "Expected cycle at p=19, delta=0.27");
    let d5_check = ass_dag_check(5, 3, 201, 1000);
    assert!(d5_check.has_cycle, "Expected cycle at d=5, delta=0.201");

    // --- Component A: Build specifications ---
    let mut specs_a: Vec<(&'static str, String, u32, u32, usize)> = Vec::new();
    for k in 8..=24u32 {
        let m1 = tight_m(k);
        let d1 = d3_val(k, m1);
        if d1 <= 5_000_000 && gcd_u64(d1, 6) == 1 {
            specs_a.push(("tight", format!("D3({k},{m1})={d1}"), k, m1, d1 as usize));
        }
        let m2 = m1 - 1;
        let d2 = d3_val(k, m2);
        if d2 <= 5_000_000 && gcd_u64(d2, 6) == 1 {
            specs_a.push(("loose", format!("D3({k},{m2})={d2}"), k, m2, d2 as usize));
        }
    }
    specs_a.push(("tight", "D3(27,17)=5077565".into(), 27, 17, 5_077_565));
    specs_a.push(("cofactor", "D3(27,17)/5=1015513".into(), 27, 17, 1_015_513));
    for p_ctrl in [6481usize, 6491, 84991, 502841, 1000003] {
        specs_a.push(("control", format!("p={p_ctrl}(ctrl)"), 0, 0, p_ctrl));
    }

    // Small cases (d <= 2_000) run concurrently across threads; d > 2_000 parallelize across phases.
    let small_a: Vec<_> = specs_a.iter().filter(|x| x.4 <= 2_000).cloned().collect();
    let large_a: Vec<_> = specs_a.iter().filter(|x| x.4 > 2_000).cloned().collect();

    let mut gamma_records: Vec<GammaAblationRecord> = Vec::with_capacity(specs_a.len());
    let w_small = args.threads.min(small_a.len()).max(1);
    let mut small_out = Vec::new();
    std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(w_small);
        for tid in 0..w_small {
            let small_ref = &small_a;
            hs.push(s.spawn(move || {
                let mut loc = Vec::new();
                for (idx, item) in small_ref.iter().enumerate() {
                    if idx % w_small == tid {
                        loc.push(run_component_a_case(
                            item.0,
                            item.1.clone(),
                            item.2,
                            item.3,
                            item.4,
                            1,
                        ));
                    }
                }
                loc
            }));
        }
        for h in hs {
            small_out.extend(h.join().unwrap());
        }
    });
    gamma_records.extend(small_out);

    for item in large_a {
        let rec = run_component_a_case(item.0, item.1, item.2, item.3, item.4, args.threads);
        println!(
            "  [A] {:<22} d={:>7} rho={:.6} tuned={} mm={:.6} om1S={:.6} randM={:.6} randAll={:.6} randS={:.6} ({} ms)",
            rec.label,
            rec.d,
            rec.rho_full,
            rec.rho_tuned.map_or("  none  ".into(), |v| format!("{v:.6}")),
            rec.rho_mm,
            rec.rho_omega1_s,
            rec.rho_rand_m_mean,
            rec.rho_rand_all_mean,
            rec.rho_rand_s_mean,
            rec.elapsed_ms
        );
        gamma_records.push(rec);
    }
    gamma_records.sort_by_key(|r| (r.k, r.d));

    // --- Component B: Rolling DP + Bluestein FFT ---
    let mut specs_b: Vec<(&'static str, String, u32, u32, usize)> = Vec::new();
    for k in 5..=24u32 {
        let m1 = tight_m(k);
        let d1 = d3_val(k, m1);
        if d1 <= 2_500_000 && gcd_u64(d1, 6) == 1 {
            specs_b.push(("tight", format!("D3({k},{m1})={d1}"), k, m1, d1 as usize));
        }
        let m2 = m1 - 1;
        let d2 = d3_val(k, m2);
        if d2 <= 2_500_000 && gcd_u64(d2, 6) == 1 {
            specs_b.push(("loose", format!("D3({k},{m2})={d2}"), k, m2, d2 as usize));
        }
    }
    specs_b.push(("cofactor", "D3(24,15)/13=186793".into(), 24, 15, 186_793));
    specs_b.push(("cofactor", "D3(27,17)/5=1015513".into(), 27, 17, 1_015_513));
    specs_b.push(("control", "p=6481(16,10)".into(), 16, 10, 6_481));
    specs_b.push(("control", "p=84991(18,11)".into(), 18, 11, 84_991));
    specs_b.push(("control", "p=502841(21,13)".into(), 21, 13, 502_841));

    let small_b: Vec<_> = specs_b.iter().filter(|x| x.4 <= 150_000).cloned().collect();
    let mut large_b: Vec<_> = specs_b.iter().filter(|x| x.4 > 150_000).cloned().collect();
    large_b.sort_by(|a, b| b.4.cmp(&a.4));

    let mut exp_records: Vec<ExpSumRecord> = Vec::with_capacity(specs_b.len());
    let wb = args.threads.min(small_b.len()).max(1);
    let mut small_b_out = Vec::new();
    std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(wb);
        for tid in 0..wb {
            let sb_ref = &small_b;
            hs.push(s.spawn(move || {
                let mut loc = Vec::new();
                for (idx, item) in sb_ref.iter().enumerate() {
                    if idx % wb == tid {
                        loc.push(run_component_b_case(
                            item.0,
                            item.1.clone(),
                            item.2,
                            item.3,
                            item.4,
                        ));
                    }
                }
                loc
            }));
        }
        for h in hs {
            small_b_out.extend(h.join().unwrap());
        }
    });
    exp_records.extend(small_b_out);

    let wb_large = args.threads.min(3).min(large_b.len()).max(1);
    let next_idx = AtomicUsize::new(0);
    let mut large_b_out = Vec::with_capacity(large_b.len());
    std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(wb_large);
        for _ in 0..wb_large {
            let lb_ref = &large_b;
            let idx_ref = &next_idx;
            hs.push(s.spawn(move || {
                let mut loc = Vec::new();
                loop {
                    let i = idx_ref.fetch_add(1, Ordering::Relaxed);
                    if i >= lb_ref.len() {
                        break;
                    }
                    let item = &lb_ref[i];
                    let rec = run_component_b_case(item.0, item.1.clone(), item.2, item.3, item.4);
                    println!(
                        "  [B] {:<22} d={:>7} M_k_prim={:.6} M_k_Hd={:.6} argmax={} in_hd={} ({} ms)",
                        rec.label, rec.d, rec.m_k_prim, rec.m_k_hd, rec.argmax_z0, rec.argmax_in_hd, rec.elapsed_ms
                    );
                    loc.push(rec);
                }
                loc
            }));
        }
        for h in hs {
            large_b_out.extend(h.join().unwrap());
        }
    });
    exp_records.extend(large_b_out);
    exp_records.sort_by_key(|r| (r.k, r.d));

    // --- Component B2: Multi-Cycle Schur Bottleneck ---
    let mut schur_records = Vec::new();
    for (lbl, k, m, d) in [
        ("D3(8,5)=13", 8usize, 5usize, 13usize),
        ("D3(10,6)=295", 10, 6, 295),
        ("D3(12,7)=1909", 12, 7, 1909),
        ("D3(16,10)=6487", 16, 10, 6487),
    ] {
        for n in [1usize, 2, 4] {
            let (msum, ival, lb, ceil) = schur_trace_mobius(d, 3, k, m, n, th3);
            schur_records.push(SchurCeilingRecord {
                label: lbl.into(),
                k,
                m,
                d,
                n,
                nk: n * k,
                nm: n * m,
                mobius_sum: msum,
                integral_val: ival,
                schur_lb: lb,
                ceiling_2_inv_n: ceil,
            });
        }
    }

    let elapsed_sec = t_start.elapsed().as_secs_f64();
    println!(
        "H007 Rust sweep completed in {elapsed_sec:.2}s (A={}, B={}, Schur={})",
        gamma_records.len(),
        exp_records.len(),
        schur_records.len()
    );

    // Emit JSON
    let mut j = String::new();
    j.push_str("{\n");
    j.push_str(&format!("  \"elapsed_sec\": {elapsed_sec:.3},\n"));
    j.push_str(&format!(
        "  \"p19_cycle_check\": {{\"d\": {}, \"delta\": 0.27, \"s_size\": {}, \"has_cycle\": {}}},\n",
        p19_check.d, p19_check.s_size, p19_check.has_cycle
    ));
    j.push_str(&format!(
        "  \"d5_cycle_check\": {{\"d\": {}, \"delta\": 0.201, \"s_size\": {}, \"has_cycle\": {}}},\n",
        d5_check.d, d5_check.s_size, d5_check.has_cycle
    ));

    j.push_str("  \"gamma_ablation_records\": [\n");
    for (idx, r) in gamma_records.iter().enumerate() {
        let comma = if idx + 1 == gamma_records.len() { "" } else { "," };
        j.push_str(&format!(
            "    {{\"family\": \"{}\", \"label\": \"{}\", \"k\": {}, \"m\": {}, \"d\": {}, \"gamma\": {}, \"method\": \"{}\", \"n_phi\": {}, \"ablation_n_phi\": {}, \"rand_n_phi\": {}, \"rho_full\": {:.10}, \"rho_tuned\": {}, \"best_phi\": {:.10}, \"conv_delta\": {}, \"residual\": {}, \"small_mass_1_5\": {:.10}, \"small_mass_1_13\": {:.10}, \"rho_mm\": {:.10}, \"mm_conv_delta\": {}, \"rho_omega1_s\": {:.10}, \"omega1_s_conv_delta\": {}, \"rho_rand_m_mean\": {:.10}, \"rho_rand_m_std\": {:.10}, \"rho_rand_m_seeds\": [{:.10}, {:.10}, {:.10}], \"rand_m_max_conv_delta\": {}, \"rho_rand_all_mean\": {:.10}, \"rho_rand_all_std\": {:.10}, \"rho_rand_all_seeds\": [{:.10}, {:.10}, {:.10}], \"rand_all_max_conv_delta\": {}, \"rho_rand_s_mean\": {:.10}, \"rho_rand_s_std\": {:.10}, \"rho_rand_s_seeds\": [{:.10}, {:.10}, {:.10}], \"ass_dag_check\": {{\"s_size\": {}, \"has_cycle\": {}, \"longest_path_len\": {}, \"theoretical_bound\": {}, \"within_bound\": {}}}, \"elapsed_ms\": {}}}{}\n",
            r.family,
            r.label,
            r.k,
            r.m,
            r.d,
            fmt_opt_f64(r.gamma),
            r.method,
            r.n_phi,
            r.ablation_n_phi,
            r.rand_n_phi,
            r.rho_full,
            fmt_opt_f64(r.rho_tuned),
            r.best_phi,
            fmt_json_f64(r.conv_delta),
            fmt_json_f64(r.residual),
            r.small_mass_1_5,
            r.small_mass_1_13,
            r.rho_mm,
            fmt_json_f64(r.mm_conv_delta),
            r.rho_omega1_s,
            fmt_json_f64(r.omega1_s_conv_delta),
            r.rho_rand_m_mean,
            r.rho_rand_m_std,
            r.rho_rand_m_seeds[0],
            r.rho_rand_m_seeds[1],
            r.rho_rand_m_seeds[2],
            fmt_json_f64(r.rand_m_max_conv_delta),
            r.rho_rand_all_mean,
            r.rho_rand_all_std,
            r.rho_rand_all_seeds[0],
            r.rho_rand_all_seeds[1],
            r.rho_rand_all_seeds[2],
            fmt_json_f64(r.rand_all_max_conv_delta),
            r.rho_rand_s_mean,
            r.rho_rand_s_std,
            r.rho_rand_s_seeds[0],
            r.rho_rand_s_seeds[1],
            r.rho_rand_s_seeds[2],
            r.dag.s_size,
            r.dag.has_cycle,
            r.dag.longest_path_len,
            r.dag.theoretical_bound,
            r.dag.within_bound,
            r.elapsed_ms,
            comma
        ));
    }
    j.push_str("  ],\n");

    j.push_str("  \"exp_sum_records\": [\n");
    for (idx, r) in exp_records.iter().enumerate() {
        let comma = if idx + 1 == exp_records.len() { "" } else { "," };
        let anchors_json: Vec<String> = r
            .top3_anchors
            .iter()
            .map(|a| {
                format!(
                    "{{\"z0\": {}, \"ratio\": {:.10}, \"in_hd\": {}, \"smooth_rep\": {}}}",
                    a.z0,
                    a.ratio,
                    a.in_hd,
                    fmt_smooth(a.smooth_rep)
                )
            })
            .collect();
        j.push_str(&format!(
            "    {{\"family\": \"{}\", \"label\": \"{}\", \"k\": {}, \"m\": {}, \"d\": {}, \"binom_km\": {}, \"n0\": {}, \"e_coll\": {}, \"e_coll_ratio\": {:.10}, \"h_order\": {}, \"m_k_prim\": {:.10}, \"m_k_hd\": {:.10}, \"argmax_z0\": {}, \"argmax_in_hd\": {}, \"argmax_smooth_rep\": {}, \"rate_1cycle\": {:.10}, \"parseval_err1\": {:.3e}, \"parseval_err2\": {:.3e}, \"top3_anchors\": [{}], \"elapsed_ms\": {}}}{}\n",
            r.family,
            r.label,
            r.k,
            r.m,
            r.d,
            r.binom_km,
            r.n0,
            r.e_coll,
            r.e_coll_ratio,
            r.h_order,
            r.m_k_prim,
            r.m_k_hd,
            r.argmax_z0,
            r.argmax_in_hd,
            fmt_smooth(r.argmax_smooth_rep),
            r.rate_1cycle,
            r.parseval_err1,
            r.parseval_err2,
            anchors_json.join(", "),
            r.elapsed_ms,
            comma
        ));
    }
    j.push_str("  ],\n");

    j.push_str("  \"schur_ceiling_records\": [\n");
    for (idx, r) in schur_records.iter().enumerate() {
        let comma = if idx + 1 == schur_records.len() { "" } else { "," };
        j.push_str(&format!(
            "    {{\"label\": \"{}\", \"k\": {}, \"m\": {}, \"d\": {}, \"n\": {}, \"nk\": {}, \"nm\": {}, \"mobius_sum\": {}, \"integral_val\": {:.10e}, \"schur_lb\": {:.10}, \"ceiling_2_inv_n\": {:.10}}}{}\n",
            r.label,
            r.k,
            r.m,
            r.d,
            r.n,
            r.nk,
            r.nm,
            r.mobius_sum,
            r.integral_val,
            r.schur_lb,
            r.ceiling_2_inv_n,
            comma
        ));
    }
    j.push_str("  ]\n");
    j.push_str("}\n");

    if let Some(path) = args.json_path {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("Failed to create parent directory");
        }
        fs::write(&path, j).expect("Failed to write JSON output");
        println!("Saved JSON to {}", path.display());
    }
}
