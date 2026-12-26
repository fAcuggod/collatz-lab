//! CLI runner for `h016-golden-bridge` (Track B zero-dependency Rust scaler for H016).

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use h016_golden_bridge::atom_floors::run_atom_floors_for_q;
use h016_golden_bridge::json::{serialize_report, TimingMs};
use h016_golden_bridge::math::read_peak_rss_mib;
use h016_golden_bridge::two_step_shells::run_two_step_shells_for_q;
use h016_golden_bridge::{
    H016A_FULL_RANGES, H016A_SMALL_RANGES, H016B_FULL_RANGES, H016B_SMALL_RANGES,
};

struct CliArgs {
    threads: usize,
    out_path: PathBuf,
    small: bool,
}

fn parse_args() -> CliArgs {
    let mut threads = 8usize;
    let mut out_path = PathBuf::from("research/H016_golden_bridge_and_barrier/native_results.json");
    let mut small = false;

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
            "--out" => {
                out_path = PathBuf::from(it.next().expect("Missing --out value"));
            }
            "--small" => {
                small = true;
            }
            other => panic!("Unknown CLI flag: {other}"),
        }
    }

    CliArgs {
        threads: threads.clamp(1, 8),
        out_path,
        small,
    }
}

fn main() {
    let args = parse_args();
    let t_total = Instant::now();
    let mut peak_vec_bytes = 0usize;

    let h016a_ranges = if args.small {
        H016A_SMALL_RANGES
    } else {
        H016A_FULL_RANGES
    };
    let h016b_ranges = if args.small {
        H016B_SMALL_RANGES
    } else {
        H016B_FULL_RANGES
    };
    let mode = if args.small { "small" } else { "full" };

    // Stage 1: H016-a tilted atom floors (mid, sub90, crit) + certified Golden Bridge bounds
    let t_a = Instant::now();
    let mut h016a_families = Vec::with_capacity(h016a_ranges.len());
    for &(q, r_max, cert_k_max) in &h016a_ranges {
        let fam = run_atom_floors_for_q(q, r_max, cert_k_max, args.threads);
        peak_vec_bytes = peak_vec_bytes.max(fam.peak_vec_bytes);
        h016a_families.push(fam);
    }
    let timing_a_ms = t_a.elapsed().as_secs_f64() * 1000.0;

    // Stage 2: H016-b exact tilted Fourier shells + 2-step Fermat-quotient decomposition
    let t_b = Instant::now();
    let mut h016b_families = Vec::with_capacity(h016b_ranges.len());
    for &(q, r_max) in &h016b_ranges {
        let fam = run_two_step_shells_for_q(q, r_max, args.threads);
        h016b_families.push(fam);
    }
    let timing_b_ms = t_b.elapsed().as_secs_f64() * 1000.0;

    let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
    let peak_rss_mib = read_peak_rss_mib();
    let peak_vec_mib = (peak_vec_bytes as f64) / (1024.0 * 1024.0);

    let json_text = serialize_report(
        mode,
        args.threads,
        peak_rss_mib,
        peak_vec_mib,
        TimingMs {
            h016a: timing_a_ms,
            h016b: timing_b_ms,
            total: total_ms,
        },
        &h016a_families,
        &h016b_families,
    );

    if let Some(parent) = args.out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("Failed to create output directory");
        }
    }
    fs::write(&args.out_path, json_text).expect("Failed to write native JSON output");

    let max_mass_err = h016a_families
        .iter()
        .flat_map(|f| f.regimes.iter())
        .flat_map(|reg| reg.rows.iter())
        .map(|r| r.mass_err)
        .fold(0.0_f64, f64::max);
    let max_2step_err = h016b_families
        .iter()
        .flat_map(|f| f.rows.iter())
        .map(|r| r.two_step_identity_err.max(r.two_step_2dq_err))
        .fold(0.0_f64, f64::max);
    let max_diag_leak = h016b_families
        .iter()
        .flat_map(|f| f.rows.iter())
        .map(|r| r.diag_leakage_err.max(r.diag_leakage_2dq_err))
        .fold(0.0_f64, f64::max);

    println!(
        "=== H016 Native Rust Scaler (mode={mode}, threads={}) ===",
        args.threads
    );
    println!(
        "Timing: H016-a={timing_a_ms:.1} ms | H016-b={timing_b_ms:.1} ms | total={total_ms:.1} ms"
    );
    println!("Memory: peak_vec={peak_vec_mib:.2} MiB | VmHWM={peak_rss_mib:.2} MiB");
    println!(
        "Errors: max mass_err={max_mass_err:.3e} | max 2step_err={max_2step_err:.3e} | max diag_leak={max_diag_leak:.3e}"
    );
    println!("Wrote {}", args.out_path.display());
}
