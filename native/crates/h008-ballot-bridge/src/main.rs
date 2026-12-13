//! CLI runner for H008: Ballot-Bridge Feshbach-Schur R-coupling (Component A)
//! and Zero-Collatz Primitive Synthetic (k, -m)-Cylinders (Component B).

use std::f64::consts::PI;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use h008_ballot_bridge::{
    arnoldi_top_eigenpair, build_ballot_bridge, build_synthetic_shifts_and_phases,
    c_bridge_loose, c_bridge_tight, compute_eig_metrics, d3_val, dense_qr_top_eigenpair,
    gcd_u64, nearest_valid_prime, pow3_u128, power_f32_batched_padded, power_f64_batched_lanes,
    power_f64_single_parallel, rho_abb_dp, shortest_relation_len, subgroup_hd_order, tight_m,
    top_k_sum, PrimOp, SpectralResult, C64,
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
struct ComponentARecord {
    family: &'static str,
    label: String,
    k: u32,
    m: u32,
    d: usize,
    dim: usize,
    gamma: Option<f64>,
    method: &'static str,
    n_phi: usize,
    steps_full: usize,
    bk_valid: bool,
    c_bridge: Option<usize>,
    b_size: usize,
    disjoint_and_clean: bool,
    rho_abb: Option<f64>,
    rho_full: f64,
    best_phi: f64,
    conv_delta: f64,
    residual: Option<f64>,
    mass_b: Option<f64>,
    mass_smooth_s5: f64,
    cos_alpha_r: Option<f64>,
    ipr: f64,
    top200_mass: f64,
    rho_arr_best_phi: Option<f64>,
    rho_arr_phi0: Option<f64>,
    h_order: Option<usize>,
    elapsed_ms: u128,
}

#[derive(Clone, Debug)]
struct ComponentBRecord {
    kind: &'static str,
    label: String,
    k: u32,
    m: u32,
    n: usize,
    s0: usize,
    s1: usize,
    steps: usize,
    shortest_relation_len: usize,
    rho_mean: f64,
    rho_std: f64,
    rho_seeds: [f64; 3],
    ipr_mean: f64,
    top200_mean: f64,
    elapsed_ms: u128,
}

fn eval_arr_pair(
    op: &PrimOp,
    r_indices: &[u32],
    theta: f64,
    best_phi: f64,
    threads: usize,
) -> (f64, f64) {
    let steps_arr = 480usize;
    if op.d <= 350 {
        let (r_best, _) = dense_qr_top_eigenpair(&op.shift, theta, best_phi, Some(r_indices));
        let r0 = if best_phi == 0.0 {
            r_best.abs_lambda
        } else {
            dense_qr_top_eigenpair(&op.shift, theta, 0.0, Some(r_indices))
                .0
                .abs_lambda
        };
        (r_best.abs_lambda, r0)
    } else if op.d <= 3_500 {
        let (r_best, _) =
            arnoldi_top_eigenpair(&op.shift, theta, best_phi, Some(r_indices), 80, 10);
        let r0 = if best_phi == 0.0 {
            r_best.abs_lambda
        } else {
            arnoldi_top_eigenpair(&op.shift, theta, 0.0, Some(r_indices), 80, 10)
                .0
                .abs_lambda
        };
        (r_best.abs_lambda, r0)
    } else if op.d <= 100_000 {
        let phis = [best_phi, 0.0];
        let p_refs = [op.shift.phases.as_slice(), op.shift.phases.as_slice()];
        let (res, _) = power_f64_batched_lanes::<2>(
            &op.shift,
            theta,
            &phis,
            &p_refs,
            Some(r_indices),
            steps_arr,
            threads,
        );
        (res[0].abs_lambda, res[1].abs_lambda)
    } else {
        let phis = [best_phi, 0.0];
        let (res, _, _) = power_f32_batched_padded::<1, 2, 2>(
            &op.shift,
            theta,
            &phis,
            [op.shift.phases.as_slice()],
            Some(r_indices),
            steps_arr,
            threads,
            false,
        );
        (res[0].abs_lambda, res[1].abs_lambda)
    }
}

fn run_component_a_case(
    family: &'static str,
    label: String,
    k: u32,
    m: u32,
    d: usize,
    threads: usize,
) -> ComponentARecord {
    let t0 = Instant::now();
    let th3 = 1.0 / 3.0f64.log2();
    let op = PrimOp::new(d, 3);
    let gamma = if k > 0 {
        Some((d as f64) / ((1u128 << k) as f64))
    } else {
        None
    };

    // Ballot-bridge construction (never for controls/cofactors).
    let (bk_valid, c_bridge, b_size, disjoint_and_clean, rho_abb, bk_residues) =
        match family {
            "loose" => {
                let c = c_bridge_loose(k);
                let bk = build_ballot_bridge(k, m, d, c, false);
                assert!(
                    bk.disjoint_and_clean && bk.bk_valid,
                    "Loose case {label} failed disjoint_and_clean"
                );
                let r_abb = rho_abb_dp(k, m, d, c, th3);
                (true, Some(c), bk.b_size, true, Some(r_abb), bk.bk_residues)
            }
            "tight" => {
                let c = c_bridge_tight(k, d as u64);
                let bk = build_ballot_bridge(k, m, d, c, true);
                if bk.bk_valid {
                    let r_abb = rho_abb_dp(k, m, d, c, th3);
                    (
                        true,
                        Some(c),
                        bk.b_size,
                        bk.disjoint_and_clean,
                        Some(r_abb),
                        bk.bk_residues,
                    )
                } else {
                    (false, Some(c), 0, bk.disjoint_and_clean, None, Vec::new())
                }
            }
            _ => (false, None, 0, false, None, Vec::new()),
        };

    let n_phi = if d <= 500_000 { 16 } else { 12 };
    let phis: Vec<f64> = (0..n_phi)
        .map(|i| 2.0 * PI * (i as f64) / (n_phi as f64))
        .collect();
    let steps_full = 480usize;
    let method = if d <= 350 {
        "dense_qr"
    } else if d <= 3_500 {
        "arnoldi"
    } else {
        "power_windows"
    };

    let (best_phi, best_est, best_v): (f64, SpectralResult, Vec<C64>) = if d <= 350 {
        let mut best = None;
        for &phi in &phis {
            let (est, v) = dense_qr_top_eigenpair(&op.shift, th3, phi, None);
            if best
                .as_ref()
                .map_or(true, |b: &(f64, SpectralResult, Vec<C64>)| {
                    est.abs_lambda > b.1.abs_lambda
                })
            {
                best = Some((phi, est, v));
            }
        }
        best.unwrap()
    } else if d <= 3_500 {
        let w = threads.min(phis.len()).max(1);
        let all_res: Vec<(f64, SpectralResult, Vec<C64>)> = std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(w);
            for tid in 0..w {
                let ph_ref = &phis;
                let op_ref = &op;
                handles.push(s.spawn(move || {
                    let mut loc = Vec::new();
                    for (idx, &phi) in ph_ref.iter().enumerate() {
                        if idx % w == tid {
                            let (est, v) =
                                arnoldi_top_eigenpair(&op_ref.shift, th3, phi, None, 80, 10);
                            loc.push((phi, est, v));
                        }
                    }
                    loc
                }));
            }
            let mut merged = Vec::with_capacity(phis.len());
            for h in handles {
                merged.extend(h.join().unwrap());
            }
            merged
        });
        all_res
            .into_iter()
            .max_by(|a, b| a.1.abs_lambda.total_cmp(&b.1.abs_lambda))
            .unwrap()
    } else if d <= 100_000 {
        let p_refs: [&[C64]; 16] = std::array::from_fn(|_| op.shift.phases.as_slice());
        let (ests, vecs) = power_f64_batched_lanes::<16>(
            &op.shift,
            th3,
            &phis,
            &p_refs,
            None,
            steps_full,
            threads,
        );
        let (best_idx, best_est) = ests
            .into_iter()
            .enumerate()
            .max_by(|a, b| a.1.abs_lambda.total_cmp(&b.1.abs_lambda))
            .unwrap();
        (phis[best_idx], best_est, vecs[best_idx].clone())
    } else {
        // f32 batched sweep; cap P <= 6 for d > 4_000_000 to keep RSS < 2.0 GiB.
        let ests: Vec<SpectralResult> = if d <= 500_000 {
            power_f32_batched_padded::<1, 16, 16>(
                &op.shift,
                th3,
                &phis,
                [op.shift.phases.as_slice()],
                None,
                steps_full,
                threads,
                false,
            )
            .0
        } else if d <= 4_000_000 {
            power_f32_batched_padded::<1, 12, 12>(
                &op.shift,
                th3,
                &phis,
                [op.shift.phases.as_slice()],
                None,
                steps_full,
                threads,
                false,
            )
            .0
        } else {
            let mut out = Vec::with_capacity(12);
            let c1 = power_f32_batched_padded::<1, 6, 6>(
                &op.shift,
                th3,
                &phis[0..6],
                [op.shift.phases.as_slice()],
                None,
                steps_full,
                threads,
                false,
            )
            .0;
            let c2 = power_f32_batched_padded::<1, 6, 6>(
                &op.shift,
                th3,
                &phis[6..12],
                [op.shift.phases.as_slice()],
                None,
                steps_full,
                threads,
                false,
            )
            .0;
            out.extend(c1);
            out.extend(c2);
            out
        };
        let (best_idx, best_f32) = ests
            .into_iter()
            .enumerate()
            .max_by(|a, b| a.1.abs_lambda.total_cmp(&b.1.abs_lambda))
            .unwrap();
        let best_phi = phis[best_idx];
        // Crisp single-lane 480-step f64 refinement at best_phi for full-precision v & metrics.
        let (est_f64, v_f64) = power_f64_single_parallel(
            &op.shift,
            th3,
            best_phi,
            None,
            None,
            steps_full,
            threads,
        );
        debug_assert!((est_f64.abs_lambda - best_f32.abs_lambda).abs() < 1e-3);
        let _ = best_f32;
        (best_phi, est_f64, v_f64)
    };

    let (in_bk_opt, rho_arr_best_phi, rho_arr_phi0) = if bk_valid {
        let (in_bk, r_indices) = op.bk_mask_and_r_indices(&bk_residues);
        let (r_best, r_zero) = eval_arr_pair(&op, &r_indices, th3, best_phi, threads);
        (Some(in_bk), Some(r_best), Some(r_zero))
    } else {
        (None, None, None)
    };

    let eig_m = compute_eig_metrics(&op, th3, best_phi, &best_v, in_bk_opt.as_deref());
    let h_order = if d <= 1_000_000 {
        Some(subgroup_hd_order(d, 3))
    } else {
        None
    };

    ComponentARecord {
        family,
        label,
        k,
        m,
        d,
        dim: op.dim(),
        gamma,
        method,
        n_phi,
        steps_full,
        bk_valid,
        c_bridge,
        b_size,
        disjoint_and_clean,
        rho_abb,
        rho_full: best_est.abs_lambda,
        best_phi,
        conv_delta: best_est.conv_delta,
        residual: best_est.residual,
        mass_b: eig_m.mass_b,
        mass_smooth_s5: eig_m.mass_smooth_s5,
        cos_alpha_r: eig_m.cos_alpha_r,
        ipr: eig_m.ipr,
        top200_mass: eig_m.top200_mass,
        rho_arr_best_phi,
        rho_arr_phi0,
        h_order,
        elapsed_ms: t0.elapsed().as_millis(),
    }
}

fn run_component_b_case(
    kind: &'static str,
    label: String,
    k: u32,
    m: u32,
    n: usize,
    s0: usize,
    s1: usize,
    sr_len: usize,
    threads: usize,
) -> ComponentBRecord {
    let t0 = Instant::now();
    let th3 = 1.0 / 3.0f64.log2();
    let seeds = [
        0x9E37_79B9_7F4A_7C15u64,
        0xBF58_476D_1CE4_E5B9u64,
        0x94D0_49BB_1331_11EBu64,
    ];
    let steps = if n <= 100_000 { 480 } else { 320 };
    let (op, phase_sets) = build_synthetic_shifts_and_phases(n, s0, s1, seeds);
    let p_refs = [
        phase_sets[0].as_slice(),
        phase_sets[1].as_slice(),
        phase_sets[2].as_slice(),
    ];

    let (rho_seeds, iprs, top200s): ([f64; 3], [f64; 3], [f64; 3]) = if n <= 100_000 {
        let phis = [0.0, 0.0, 0.0];
        let (ests, vecs) =
            power_f64_batched_lanes::<3>(&op, th3, &phis, &p_refs, None, steps, threads);
        let rs = [ests[0].abs_lambda, ests[1].abs_lambda, ests[2].abs_lambda];
        let mut ipr_arr = [0.0f64; 3];
        let mut top_arr = [0.0f64; 3];
        let mut probs = vec![0.0f64; n];
        for sd in 0..3 {
            let mut ipr = 0.0f64;
            for i in 0..n {
                let p = vecs[sd][i].norm_sq();
                probs[i] = p;
                ipr += p * p;
            }
            ipr_arr[sd] = ipr;
            top_arr[sd] = top_k_sum(&mut probs, 200);
        }
        (rs, ipr_arr, top_arr)
    } else {
        let (ests, ipr_v, top_v) = power_f32_batched_padded::<3, 1, 4>(
            &op,
            th3,
            &[0.0],
            p_refs,
            None,
            steps,
            threads,
            true,
        );
        (
            [ests[0].abs_lambda, ests[1].abs_lambda, ests[2].abs_lambda],
            [ipr_v[0], ipr_v[1], ipr_v[2]],
            [top_v[0], top_v[1], top_v[2]],
        )
    };

    let rho_mean = (rho_seeds[0] + rho_seeds[1] + rho_seeds[2]) / 3.0;
    let rho_std = (rho_seeds
        .iter()
        .map(|&v| (v - rho_mean) * (v - rho_mean))
        .sum::<f64>()
        / 3.0)
        .sqrt();
    let ipr_mean = (iprs[0] + iprs[1] + iprs[2]) / 3.0;
    let top200_mean = (top200s[0] + top200s[1] + top200s[2]) / 3.0;

    ComponentBRecord {
        kind,
        label,
        k,
        m,
        n,
        s0,
        s1,
        steps,
        shortest_relation_len: sr_len,
        rho_mean,
        rho_std,
        rho_seeds,
        ipr_mean,
        top200_mean,
        elapsed_ms: t0.elapsed().as_millis(),
    }
}

fn fmt_opt_f64(v: Option<f64>) -> String {
    match v {
        Some(x) if x.is_finite() => format!("{x:.10}"),
        _ => "null".into(),
    }
}

fn fmt_opt_usize(v: Option<usize>) -> String {
    match v {
        Some(x) => format!("{x}"),
        None => "null".into(),
    }
}

fn serialize_comp_a(records: &[ComponentARecord]) -> String {
    let mut out = String::new();
    for (idx, r) in records.iter().enumerate() {
        let comma = if idx + 1 == records.len() { "" } else { "," };
        out.push_str(&format!(
            "    {{\"family\": \"{}\", \"label\": \"{}\", \"k\": {}, \"m\": {}, \"d\": {}, \"dim\": {}, \"gamma\": {}, \"method\": \"{}\", \"n_phi\": {}, \"steps_full\": {}, \"bk_valid\": {}, \"c_bridge\": {}, \"b_size\": {}, \"disjoint_and_clean\": {}, \"rho_abb\": {}, \"rho_full\": {:.10}, \"best_phi\": {:.10}, \"conv_delta\": {:.10e}, \"residual\": {}, \"mass_b\": {}, \"mass_smooth_s5\": {:.10}, \"cos_alpha_r\": {}, \"ipr\": {:.10e}, \"top200_mass\": {:.10}, \"rho_arr_best_phi\": {}, \"rho_arr_phi0\": {}, \"h_order\": {}, \"elapsed_ms\": {}}}{}\n",
            r.family,
            r.label,
            r.k,
            r.m,
            r.d,
            r.dim,
            fmt_opt_f64(r.gamma),
            r.method,
            r.n_phi,
            r.steps_full,
            r.bk_valid,
            fmt_opt_usize(r.c_bridge),
            r.b_size,
            r.disjoint_and_clean,
            fmt_opt_f64(r.rho_abb),
            r.rho_full,
            r.best_phi,
            r.conv_delta,
            fmt_opt_f64(r.residual),
            fmt_opt_f64(r.mass_b),
            r.mass_smooth_s5,
            fmt_opt_f64(r.cos_alpha_r),
            r.ipr,
            r.top200_mass,
            fmt_opt_f64(r.rho_arr_best_phi),
            fmt_opt_f64(r.rho_arr_phi0),
            fmt_opt_usize(r.h_order),
            r.elapsed_ms,
            comma
        ));
    }
    out
}

fn serialize_comp_b(records: &[ComponentBRecord]) -> String {
    let mut out = String::new();
    for (idx, r) in records.iter().enumerate() {
        let comma = if idx + 1 == records.len() { "" } else { "," };
        out.push_str(&format!(
            "    {{\"kind\": \"{}\", \"label\": \"{}\", \"k\": {}, \"m\": {}, \"n\": {}, \"s0\": {}, \"s1\": {}, \"steps\": {}, \"shortest_relation_len\": {}, \"rho_mean\": {:.10}, \"rho_std\": {:.10}, \"rho_seeds\": [{:.10}, {:.10}, {:.10}], \"ipr_mean\": {:.10e}, \"top200_mean\": {:.10}, \"elapsed_ms\": {}}}{}\n",
            r.kind,
            r.label,
            r.k,
            r.m,
            r.n,
            r.s0,
            r.s1,
            r.steps,
            r.shortest_relation_len,
            r.rho_mean,
            r.rho_std,
            r.rho_seeds[0],
            r.rho_seeds[1],
            r.rho_seeds[2],
            r.ipr_mean,
            r.top200_mean,
            r.elapsed_ms,
            comma
        ));
    }
    out
}

fn main() {
    let args = parse_args();
    let t_start = Instant::now();
    println!("H008 native ballot-bridge sweep (threads={})", args.threads);

    // --- Component A: Ballot-Bridge Feshbach-Schur R-Coupling ---
    let mut specs_a: Vec<(&'static str, String, u32, u32, usize)> = Vec::new();
    for k in 12..=23u32 {
        let m = tight_m(k) - 1;
        let d = d3_val(k, m);
        if gcd_u64(d, 6) == 1 {
            assert!(d > (1u64 << (k - 1)));
            specs_a.push(("loose", format!("D3({k},{m})={d}"), k, m, d as usize));
        }
    }
    for k in 12..=24u32 {
        let m = tight_m(k);
        let d = d3_val(k, m);
        if gcd_u64(d, 6) == 1 {
            specs_a.push(("tight", format!("D3({k},{m})={d}"), k, m, d as usize));
        }
    }
    let d27 = d3_val(27, 17);
    assert_eq!(d27, 5_077_565);
    specs_a.push(("tight", format!("D3(27,17)={d27}"), 27, 17, d27 as usize));
    for p in [6_481usize, 84_991, 502_841] {
        specs_a.push(("control", format!("p={p}"), 0, 0, p));
    }

    let small_a: Vec<_> = specs_a.iter().filter(|x| x.4 <= 150_000).cloned().collect();
    let mut large_a: Vec<_> = specs_a.iter().filter(|x| x.4 > 150_000).cloned().collect();
    large_a.sort_by_key(|x| x.4);

    let mut comp_a: Vec<ComponentARecord> = Vec::with_capacity(specs_a.len());
    let next_a = AtomicUsize::new(0);
    let wa = args.threads.min(small_a.len()).max(1);
    let small_a_out: Vec<ComponentARecord> = std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(wa);
        for _ in 0..wa {
            let sa_ref = &small_a;
            let idx_ref = &next_a;
            hs.push(s.spawn(move || {
                let mut loc = Vec::new();
                loop {
                    let i = idx_ref.fetch_add(1, Ordering::Relaxed);
                    if i >= sa_ref.len() {
                        break;
                    }
                    let it = &sa_ref[i];
                    loc.push(run_component_a_case(it.0, it.1.clone(), it.2, it.3, it.4, 1));
                }
                loc
            }));
        }
        let mut merged = Vec::with_capacity(small_a.len());
        for h in hs {
            merged.extend(h.join().unwrap());
        }
        merged
    });
    comp_a.extend(small_a_out);

    for it in large_a {
        let rec = run_component_a_case(it.0, it.1, it.2, it.3, it.4, args.threads);
        println!(
            "  [A] {:<6} {:<20} d={:>7} b={:>2} rho_abb={} rho_full={:.6} rho_arr={} cos={} mB={} mS5={:.4} ({} ms)",
            rec.family,
            rec.label,
            rec.d,
            rec.b_size,
            rec.rho_abb.map_or("  none  ".into(), |v| format!("{v:.6}")),
            rec.rho_full,
            rec.rho_arr_best_phi.map_or("  none  ".into(), |v| format!("{v:.6}")),
            rec.cos_alpha_r.map_or("  none  ".into(), |v| format!("{v:+.4}")),
            rec.mass_b.map_or(" none ".into(), |v| format!("{v:.4}")),
            rec.mass_smooth_s5,
            rec.elapsed_ms
        );
        comp_a.push(rec);
    }
    comp_a.sort_by_key(|r| (r.family, r.k, r.d));

    // --- Component B(i): Fixed-k Volume Sweep ---
    let mut comp_b_fixed = Vec::new();
    for (k, m) in [(16u32, 9u32), (21u32, 13u32)] {
        assert_eq!(gcd_u64(k as u64, m as u64), 1);
        for n in [1_009usize, 6_491, 50_021, 300_007, 1_000_003, 3_000_017] {
            assert_eq!(gcd_u64(m as u64, n as u64), 1);
            let s0 = (m as usize) % n;
            let s1 = (n - ((k - m) as usize) % n) % n;
            let sr = shortest_relation_len(s0, s1, n, (k as usize) + 1)
                .expect("Missing k-relation in fixed-k cylinder");
            assert_eq!(sr, k as usize, "Shorter relation found for ({k},{m}) mod {n}");
            let rec = run_component_b_case(
                "fixed_k",
                format!("({k},{m})_N{n}"),
                k,
                m,
                n,
                s0,
                s1,
                sr,
                args.threads,
            );
            println!(
                "  [B1] {:<18} N={:>7} sr={:>2} rho={:.6}+-{:.6} ipr={:.3e} top200={:.4} ({} ms)",
                rec.label, rec.n, rec.shortest_relation_len, rec.rho_mean, rec.rho_std, rec.ipr_mean, rec.top200_mean, rec.elapsed_ms
            );
            comp_b_fixed.push(rec);
        }
    }

    // --- Component B(ii): Orbit-Matched Coprime (k, m) Sweep + 3 Generic Prime Controls ---
    let orbit_pairs: [(u32, u32); 11] = [
        (11, 6),
        (12, 7),
        (13, 8),
        (15, 8),
        (16, 9),
        (17, 10),
        (18, 11),
        (19, 11),
        (21, 13),
        (22, 13),
        (23, 14),
    ];
    let mut comp_b_orbit = Vec::new();
    for (k, m) in orbit_pairs {
        assert_eq!(gcd_u64(k as u64, m as u64), 1);
        let p2 = 1u128 << k;
        let p3 = pow3_u128(m);
        let target = p2.abs_diff(p3) as u64;
        let n_u64 = nearest_valid_prime(k, m, target, 3_700_000);
        let n = n_u64 as usize;
        let s0 = (m as usize) % n;
        let s1 = (n - ((k - m) as usize) % n) % n;
        let sr = shortest_relation_len(s0, s1, n, (k as usize) + 1).unwrap();
        assert_eq!(sr, k as usize);
        let rec = run_component_b_case(
            "orbit_matched",
            format!("({k},{m})_N{n}"),
            k,
            m,
            n,
            s0,
            s1,
            sr,
            args.threads,
        );
        println!(
            "  [B2] {:<18} N={:>7} sr={:>2} rho={:.6}+-{:.6} ipr={:.3e} top200={:.4} ({} ms)",
            rec.label, rec.n, rec.shortest_relation_len, rec.rho_mean, rec.rho_std, rec.ipr_mean, rec.top200_mean, rec.elapsed_ms
        );
        comp_b_orbit.push(rec);
    }

    for n in [6_491usize, 84_991, 502_841] {
        let mut s0 = ((n as f64) * 0.618_033_988_749_894_9) as usize;
        while gcd_u64(s0 as u64, n as u64) != 1 {
            s0 += 1;
        }
        let mut s1 = ((n as f64) * 0.314_159_265_358_979_3) as usize;
        while gcd_u64(s1 as u64, n as u64) != 1 || s1 == s0 {
            s1 += 1;
        }
        let sr = shortest_relation_len(s0, s1, n, 1000).expect("Expected relation <= 1000");
        assert!(sr >= 30, "Generic control N={n} had sr={sr} < 30");
        let rec = run_component_b_case(
            "generic_control",
            format!("ctrl_N{n}"),
            0,
            0,
            n,
            s0,
            s1,
            sr,
            args.threads,
        );
        println!(
            "  [B2] {:<18} N={:>7} sr={:>3} rho={:.6}+-{:.6} ipr={:.3e} top200={:.4} ({} ms)",
            rec.label, rec.n, rec.shortest_relation_len, rec.rho_mean, rec.rho_std, rec.ipr_mean, rec.top200_mean, rec.elapsed_ms
        );
        comp_b_orbit.push(rec);
    }

    let elapsed_sec = t_start.elapsed().as_secs_f64();
    println!(
        "H008 Rust sweep completed in {elapsed_sec:.2}s (A={}, B_fixed={}, B_orbit={})",
        comp_a.len(),
        comp_b_fixed.len(),
        comp_b_orbit.len()
    );

    let mut json = String::new();
    json.push_str("{\n");
    json.push_str(&format!("  \"elapsed_sec\": {elapsed_sec:.3},\n"));
    json.push_str("  \"component_a\": [\n");
    json.push_str(&serialize_comp_a(&comp_a));
    json.push_str("  ],\n");
    json.push_str("  \"component_b_fixed_k\": [\n");
    json.push_str(&serialize_comp_b(&comp_b_fixed));
    json.push_str("  ],\n");
    json.push_str("  \"component_b_orbit_matched\": [\n");
    json.push_str(&serialize_comp_b(&comp_b_orbit));
    json.push_str("  ]\n");
    json.push_str("}\n");

    if let Some(path) = args.json_path {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("Failed to create parent directory");
        }
        fs::write(&path, json).expect("Failed to write JSON output");
        println!("Saved JSON to {}", path.display());
    }
}
