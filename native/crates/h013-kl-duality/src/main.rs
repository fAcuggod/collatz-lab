//! CLI runner for `h013-kl-duality`:
//! Scales H013 `q = 3` KL-H010 bridge (`k = 2..14`) and generalized `(q, c)` active-coset
//! solvers (`3n-1 k=2..8`, `5n+1 k=2..9`, `7n+1 k=2..8`) with zero external dependencies.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use h013_kl_duality::general_q::run_general_q_family;
use h013_kl_duality::json::serialize_full_report;
use h013_kl_duality::math::{fit_decay_models, read_peak_rss_kib};
use h013_kl_duality::q3::run_q3_bridge;

struct CliArgs {
    threads: usize,
    q3_max: u32,
    q3_minus_max: u32,
    q5_max: u32,
    q7_max: u32,
    out_path: PathBuf,
}

fn parse_args() -> CliArgs {
    let mut threads = 8usize;
    let mut q3_max = 14u32;
    let mut q3_minus_max = 8u32;
    let mut q5_max = 9u32;
    let mut q7_max = 8u32;
    let mut out_path = PathBuf::from("research/H013_kl_spine_duality/native_results.json");

    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        match flag.as_str() {
            "--threads" => {
                threads = it
                    .next()
                    .expect("Missing --threads value")
                    .parse()
                    .expect("Invalid --threads value");
            }
            "--q3-max" => {
                q3_max = it
                    .next()
                    .expect("Missing --q3-max value")
                    .parse()
                    .expect("Invalid --q3-max value");
            }
            "--q3-minus-max" => {
                q3_minus_max = it
                    .next()
                    .expect("Missing --q3-minus-max value")
                    .parse()
                    .expect("Invalid --q3-minus-max value");
            }
            "--q5-max" => {
                q5_max = it
                    .next()
                    .expect("Missing --q5-max value")
                    .parse()
                    .expect("Invalid --q5-max value");
            }
            "--q7-max" => {
                q7_max = it
                    .next()
                    .expect("Missing --q7-max value")
                    .parse()
                    .expect("Invalid --q7-max value");
            }
            "--out" => {
                out_path = PathBuf::from(it.next().expect("Missing --out value"));
            }
            other => panic!("Unknown CLI flag: {other}"),
        }
    }

    CliArgs {
        threads: threads.clamp(1, 8),
        q3_max: q3_max.max(2),
        q3_minus_max: q3_minus_max.max(2),
        q5_max: q5_max.max(2),
        q7_max: q7_max.max(2),
        out_path,
    }
}

fn main() {
    let args = parse_args();
    let t_total = Instant::now();

    let q3_levels = run_q3_bridge(args.q3_max, args.threads);
    let gen_3p = run_general_q_family(3, 1, args.q3_minus_max, args.threads);
    let gen_3m = run_general_q_family(3, -1, args.q3_minus_max, args.threads);
    let gen_5p = run_general_q_family(5, 1, args.q5_max, args.threads);
    let gen_7p = run_general_q_family(7, 1, args.q7_max, args.threads);

    let mut conjugacy_max_diff = 0.0_f64;
    for (p, m) in gen_3p.iter().zip(gen_3m.iter()) {
        conjugacy_max_diff = conjugacy_max_diff
            .max((p.lam_k - m.lam_k).abs())
            .max((p.gamma_k - m.gamma_k).abs())
            .max((p.osc_lhs - m.osc_lhs).abs());
    }

    let fit_k4_10 = if args.q3_max >= 10 {
        let slice: Vec<_> = q3_levels.iter().filter(|r| (4..=10).contains(&r.k)).collect();
        let ks: Vec<u32> = slice.iter().map(|r| r.k).collect();
        let phi_ys: Vec<f64> = slice.iter().map(|r| r.one_minus_phi_rhs).collect();
        let gam_ys: Vec<f64> = slice.iter().map(|r| 1.0 - r.gamma_k).collect();
        Some((fit_decay_models(&ks, &phi_ys), fit_decay_models(&ks, &gam_ys)))
    } else {
        None
    };

    let fit_k4_max = if args.q3_max >= 5 {
        let slice: Vec<_> = q3_levels.iter().filter(|r| r.k >= 4).collect();
        let ks: Vec<u32> = slice.iter().map(|r| r.k).collect();
        let phi_ys: Vec<f64> = slice.iter().map(|r| r.one_minus_phi_rhs).collect();
        let gam_ys: Vec<f64> = slice.iter().map(|r| 1.0 - r.gamma_k).collect();
        Some((fit_decay_models(&ks, &phi_ys), fit_decay_models(&ks, &gam_ys)))
    } else {
        None
    };

    let total_wall_ms = t_total.elapsed().as_secs_f64() * 1000.0;
    let peak_rss_kib = read_peak_rss_kib();

    let json_text = serialize_full_report(
        args.threads,
        total_wall_ms,
        peak_rss_kib,
        &q3_levels,
        fit_k4_10.as_ref().map(|(a, b)| (a, b)),
        fit_k4_max.as_ref().map(|(a, b)| (a, b)),
        &gen_3p,
        &gen_3m,
        &gen_5p,
        &gen_7p,
        conjugacy_max_diff,
    );

    if let Some(parent) = args.out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("Failed to create output directory");
        }
    }
    fs::write(&args.out_path, json_text).expect("Failed to write native JSON output");

    println!("=== H013 Native Rust Scaler (threads={}) ===", args.threads);
    println!("q=3 KL-H010 Bridge (k=2..={}):", args.q3_max);
    for r in &q3_levels {
        let rat = r
            .cmax_ratio_prev
            .map(|x| format!("{x:.4}"))
            .unwrap_or_else(|| "  -   ".to_string());
        println!(
            "  k={:2} N={:7} lam={:.9} gam={:.9} Cmax={:9.4} (x{}) 1-Phi={:.6} t5b={:.1e} gap={:.1e} r_log={:.5} rho_s={:.5} amax={} (v3={}) {:.1}ms",
            r.k,
            r.n_classes,
            r.lam_k,
            r.gamma_k,
            r.c_max,
            rat,
            r.one_minus_phi_rhs,
            r.t5b_residual,
            r.eig_gap,
            r.pearson_log_c_rho,
            r.spearman_c_rho.unwrap_or(f64::NAN),
            r.argmax_m,
            r.argmax_v3_m_plus_1,
            r.elapsed_ms
        );
    }
    println!(
        "3n-1 vs 3n+1 conjugacy max diff (k=2..={}): {:.3e}",
        args.q3_minus_max, conjugacy_max_diff
    );
    for (name, rows) in [("5n+1", &gen_5p), ("7n+1", &gen_7p)] {
        println!(
            "{name} (gamma_crit={:.9}):",
            rows[0].gamma_crit
        );
        for r in rows {
            println!(
                "  k={:2} N={:7} lam={:.9} gam={:.9} Cmax={:9.4} 1-Phi={:.6} t5b={:.1e} gap={:.1e} {:.1}ms",
                r.k,
                r.n_active_classes,
                r.lam_k,
                r.gamma_k,
                r.c_max,
                r.one_minus_phi,
                r.t5b_residual,
                r.eig_gap,
                r.elapsed_ms
            );
        }
    }
    let rss_str = peak_rss_kib
        .map(|kib| format!("{:.2} MiB", (kib as f64) / 1024.0))
        .unwrap_or_else(|| "n/a".to_string());
    println!(
        "Total wall: {:.1} ms | Peak RSS: {} | Output: {}",
        total_wall_ms,
        rss_str,
        args.out_path.display()
    );
}
