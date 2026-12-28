//! CLI runner for `h017-spine-mixing` (Track B zero-dependency Rust scaler for H017).

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

use h017_spine_mixing::json::serialize_report;
use h017_spine_mixing::spine_mixing::run_all_sweeps;
use h017_spine_mixing::{H017_FULL_RANGES, H017_SMALL_RANGES};

struct CliArgs {
    threads: usize,
    out_path: PathBuf,
    small: bool,
}

fn parse_args() -> CliArgs {
    let mut threads = 8usize;
    let mut out_path =
        PathBuf::from("research/H017_spine_spreading_and_core_witness/native_results.json");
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
    let ranges = if args.small {
        &H017_SMALL_RANGES
    } else {
        &H017_FULL_RANGES
    };

    let report = run_all_sweeps(ranges, args.threads);
    let json_text = serialize_report(&report);

    if let Some(parent) = args.out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("Failed to create output directory");
        }
    }
    fs::write(&args.out_path, json_text).expect("Failed to write native JSON output");

    let m = &report.metadata;
    let peak_vec_mib = (m.peak_vec_bytes as f64) / (1024.0 * 1024.0);
    let peak_rss_mib = (m.peak_rss_kib as f64) / 1024.0;
    println!(
        "=== H017 Native Rust Scaler (sweeps={}, threads={}) ===",
        report.sweeps.len(),
        m.threads
    );
    println!(
        "Timing: wall_ms={:.1} | Memory: peak_vec={:.2} MiB ({} B) | VmHWM={:.2} MiB ({} KiB)",
        m.wall_ms, peak_vec_mib, m.peak_vec_bytes, peak_rss_mib, m.peak_rss_kib
    );
    println!(
        "Errors: max_mass_err={:.3e} | max_marginal_err={:.3e} | antitone_violations={} | spreading_violations={}",
        m.max_mass_err, m.max_marginal_err, m.antitone_violations, m.spreading_violations
    );
    println!("Wrote {}", args.out_path.display());
}
