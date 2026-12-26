//! CLI runner for `h015-kl-tilted-dual` (Track B zero-dependency Rust scaler for H015).

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use h015_kl_tilted_dual::json::{serialize_report, TimingMs};
use h015_kl_tilted_dual::kl_prime::run_kl_prime_family;
use h015_kl_tilted_dual::math::read_peak_rss_mib;
use h015_kl_tilted_dual::tilted_measure::run_tilted_measure_for_q;
use h015_kl_tilted_dual::{
    H015A_FULL_RANGES, H015A_SMALL_RANGES, H015B_FULL_RANGES, H015B_SMALL_RANGES,
};

struct CliArgs {
    threads: usize,
    out_path: PathBuf,
    small: bool,
}

fn parse_args() -> CliArgs {
    let mut threads = 8usize;
    let mut out_path =
        PathBuf::from("research/H015_generalized_kl_tilted_duality/native_results.json");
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

    let h015a_ranges = if args.small {
        H015A_SMALL_RANGES
    } else {
        H015A_FULL_RANGES
    };
    let h015b_ranges = if args.small {
        H015B_SMALL_RANGES
    } else {
        H015B_FULL_RANGES
    };
    let mode = if args.small { "small" } else { "full" };

    // Stage 1: H015-a generalized non-Wieferich prime KL hierarchy (c = +1)
    let t_a = Instant::now();
    let mut h015a_families = Vec::with_capacity(h015a_ranges.len());
    for &(q, k_max) in &h015a_ranges {
        let fam = run_kl_prime_family(q, k_max, args.threads);
        peak_vec_bytes = peak_vec_bytes.max(fam.peak_vec_bytes);
        h015a_families.push(fam);
    }
    let timing_a_ms = t_a.elapsed().as_secs_f64() * 1000.0;

    // Stage 2: H015-b tilted stationary measure pi_r^{(q, rho_crit)} + linearized A-duality
    let t_b = Instant::now();
    let mut h015b_families = Vec::with_capacity(h015b_ranges.len());
    for &(q, r_max) in &h015b_ranges {
        let fam = run_tilted_measure_for_q(q, r_max, args.threads);
        peak_vec_bytes = peak_vec_bytes.max(fam.peak_vec_bytes);
        h015b_families.push(fam);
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
            h015a: timing_a_ms,
            h015b: timing_b_ms,
            total: total_ms,
        },
        &h015a_families,
        &h015b_families,
    );

    if let Some(parent) = args.out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("Failed to create output directory");
        }
    }
    fs::write(&args.out_path, json_text).expect("Failed to write native JSON output");

    let max_t5b = h015a_families
        .iter()
        .flat_map(|f| f.rows.iter())
        .map(|r| r.t5b_err)
        .fold(0.0_f64, f64::max);
    let max_mass_err = h015b_families
        .iter()
        .flat_map(|f| f.rows.iter())
        .map(|r| r.mass_err)
        .fold(0.0_f64, f64::max);
    let max_dual_err = h015b_families
        .iter()
        .flat_map(|f| f.rows.iter())
        .filter_map(|r| r.a_dual_fixed_err)
        .fold(0.0_f64, f64::max);

    println!(
        "=== H015 Native Rust Scaler (mode={mode}, threads={}) ===",
        args.threads
    );
    println!(
        "Timing: H015-a={timing_a_ms:.1} ms | H015-b={timing_b_ms:.1} ms | total={total_ms:.1} ms"
    );
    println!("Memory: peak_vec={peak_vec_mib:.2} MiB | VmHWM={peak_rss_mib:.2} MiB");
    println!(
        "Errors: max T5b={max_t5b:.3e} | max mass_err={max_mass_err:.3e} | max a_dual_fixed_err={max_dual_err:.3e}"
    );
    println!("Wrote {}", args.out_path.display());
}
