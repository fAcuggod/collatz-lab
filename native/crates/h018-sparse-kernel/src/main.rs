//! CLI runner for `h018-sparse-kernel` (Track B zero-dependency Rust scaler for H018).

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

use h018_sparse_kernel::json::serialize_report;
use h018_sparse_kernel::run_full_report;

struct CliArgs {
    threads: usize,
    out_path: PathBuf,
    quick: bool,
}

fn parse_args() -> CliArgs {
    let mut threads = 8usize;
    let mut out_path =
        PathBuf::from("research/H018_entropic_phase_and_sparse_kernel/native_results.json");
    let mut quick = false;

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
            "--quick" => {
                quick = true;
            }
            other => panic!("Unknown CLI flag: {other}"),
        }
    }

    CliArgs {
        threads: threads.clamp(1, 8),
        out_path,
        quick,
    }
}

fn main() {
    let args = parse_args();
    let report = run_full_report(args.threads, args.quick);
    let json_text = serialize_report(&report);

    if let Some(parent) = args.out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("Failed to create output directory");
        }
    }
    fs::write(&args.out_path, json_text).expect("Failed to write native JSON output");

    let m = &report.meta;
    let peak_vec_mib = (m.peak_vec_bytes as f64) / (1024.0 * 1024.0);
    let vm_hwm_mib = (m.vm_hwm_bytes as f64) / (1024.0 * 1024.0);
    println!(
        "=== H018 Native Rust Scaler (quick={}, threads={}, sparse_records={}, dark_band_sweeps={}) ===",
        m.quick,
        m.threads,
        report.sparse_kernel_sweeps.len(),
        report.dark_band_sweeps.len(),
    );
    println!(
        "Timing: wall_ms={:.1} | Memory: peak_vec={:.2} MiB ({} B) | VmHWM={:.2} MiB ({} B)",
        m.wall_ms, peak_vec_mib, m.peak_vec_bytes, vm_hwm_mib, m.vm_hwm_bytes
    );
    println!("Wrote {}", args.out_path.display());
}
