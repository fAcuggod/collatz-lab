//! CLI runner for `h014-adic-measure` (Track B zero-dependency Rust scaler for H014).

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use h014_adic_measure::fft::run_h014c_for_q;
use h014_adic_measure::json::{serialize_report, TimingMs};
use h014_adic_measure::math::read_peak_rss_mib;
use h014_adic_measure::spine::{compute_delta_l_series, run_h014b_for_q};

struct CliArgs {
    threads: usize,
    out_path: PathBuf,
    q3_max: u32,
    q3_fft_max: u32,
    q5_max: u32,
    q5_fft_max: u32,
    q7_max: u32,
    q7_fft_max: u32,
}

fn parse_args() -> CliArgs {
    let mut threads = 8usize;
    let mut out_path = PathBuf::from("research/H014_qadic_projective_measure/native_results.json");
    let mut q3_max = 18u32;
    let mut q3_fft_max = 16u32;
    let mut q5_max = 12u32;
    let mut q5_fft_max = 11u32;
    let mut q7_max = 10u32;
    let mut q7_fft_max = 9u32;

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
            "--q3-max" => {
                q3_max = it
                    .next()
                    .expect("Missing --q3-max value")
                    .parse()
                    .expect("Invalid --q3-max value");
            }
            "--q3-fft-max" => {
                q3_fft_max = it
                    .next()
                    .expect("Missing --q3-fft-max value")
                    .parse()
                    .expect("Invalid --q3-fft-max value");
            }
            "--q5-max" => {
                q5_max = it
                    .next()
                    .expect("Missing --q5-max value")
                    .parse()
                    .expect("Invalid --q5-max value");
            }
            "--q5-fft-max" => {
                q5_fft_max = it
                    .next()
                    .expect("Missing --q5-fft-max value")
                    .parse()
                    .expect("Invalid --q5-fft-max value");
            }
            "--q7-max" => {
                q7_max = it
                    .next()
                    .expect("Missing --q7-max value")
                    .parse()
                    .expect("Invalid --q7-max value");
            }
            "--q7-fft-max" => {
                q7_fft_max = it
                    .next()
                    .expect("Missing --q7-fft-max value")
                    .parse()
                    .expect("Invalid --q7-fft-max value");
            }
            other => panic!("Unknown CLI flag: {other}"),
        }
    }

    CliArgs {
        threads: threads.clamp(1, 8),
        out_path,
        q3_max: q3_max.max(2),
        q3_fft_max: q3_fft_max.min(q3_max).max(1),
        q5_max: q5_max.max(2),
        q5_fft_max: q5_fft_max.min(q5_max).max(1),
        q7_max: q7_max.max(2),
        q7_fft_max: q7_fft_max.min(q7_max).max(1),
    }
}

fn main() {
    let args = parse_args();
    let t_total = Instant::now();
    let mut peak_vec_bytes = 0usize;

    // Stage 1: H014-b (q = 5: r = 1..=12; q = 7: r = 1..=10)
    let t_b = Instant::now();
    let out_b_q5 = run_h014b_for_q(5, args.q5_max, args.threads);
    peak_vec_bytes = peak_vec_bytes.max(out_b_q5.peak_vec_bytes);
    let dl_q5: Vec<f64> = out_b_q5.rows.iter().map(|r| r.delta_l_r).collect();

    let out_b_q7 = run_h014b_for_q(7, args.q7_max, args.threads);
    peak_vec_bytes = peak_vec_bytes.max(out_b_q7.peak_vec_bytes);
    let dl_q7: Vec<f64> = out_b_q7.rows.iter().map(|r| r.delta_l_r).collect();
    let timing_b_ms = t_b.elapsed().as_secs_f64() * 1000.0;

    // Stage 2: H014-c (Lemma A3 radix-q FFT + Neumann S_{r-1} parity across q = 3 baseline, 5, 7)
    let t_c = Instant::now();
    let dl_q3_out = compute_delta_l_series(3, args.q3_max, args.threads);
    peak_vec_bytes = peak_vec_bytes.max(dl_q3_out.peak_vec_bytes);
    let out_c_q3 = run_h014c_for_q(
        3,
        args.q3_max,
        args.q3_fft_max,
        &dl_q3_out.delta_l_r,
        args.threads,
    );
    peak_vec_bytes = peak_vec_bytes.max(out_c_q3.peak_vec_bytes);

    let out_c_q5 = run_h014c_for_q(5, args.q5_max, args.q5_fft_max, &dl_q5, args.threads);
    peak_vec_bytes = peak_vec_bytes.max(out_c_q5.peak_vec_bytes);

    let out_c_q7 = run_h014c_for_q(7, args.q7_max, args.q7_fft_max, &dl_q7, args.threads);
    peak_vec_bytes = peak_vec_bytes.max(out_c_q7.peak_vec_bytes);
    let timing_c_ms = t_c.elapsed().as_secs_f64() * 1000.0;

    let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
    let peak_rss_mib = read_peak_rss_mib();
    let peak_vec_mib = (peak_vec_bytes as f64) / (1024.0 * 1024.0);

    let json_text = serialize_report(
        args.threads,
        peak_rss_mib,
        peak_vec_mib,
        TimingMs {
            h014b: timing_b_ms,
            h014c: timing_c_ms,
            total: total_ms,
        },
        &out_b_q5.rows,
        &out_b_q7.rows,
        &out_c_q3.rows,
        &out_c_q5.rows,
        &out_c_q7.rows,
    );

    if let Some(parent) = args.out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("Failed to create output directory");
        }
    }
    fs::write(&args.out_path, json_text).expect("Failed to write native JSON output");

    let max_mass_err = out_b_q5
        .rows
        .iter()
        .map(|r| r.mass_err)
        .chain(out_b_q7.rows.iter().map(|r| r.mass_err))
        .fold(dl_q3_out.max_mass_err, f64::max);

    let max_err_for = |rows: &[h014_adic_measure::fft::H014cRow]| -> (f64, f64) {
        let ep = rows
            .iter()
            .filter_map(|r| r.eps_parity_err)
            .fold(0.0_f64, f64::max);
        let pe = rows
            .iter()
            .filter_map(|r| r.parseval_err)
            .fold(0.0_f64, f64::max);
        (ep, pe)
    };
    let (ep3, pe3) = max_err_for(&out_c_q3.rows);
    let (ep5, pe5) = max_err_for(&out_c_q5.rows);
    let (ep7, pe7) = max_err_for(&out_c_q7.rows);

    println!("=== H014 Native Rust Scaler (threads={}) ===", args.threads);
    println!(
        "Timing (ms): h014b={:.1} h014c={:.1} total={:.1}",
        timing_b_ms, timing_c_ms, total_ms
    );
    println!(
        "Memory (MiB): peak_rss={:.2} peak_vec={:.2} (cap 4096 MiB)",
        peak_rss_mib, peak_vec_mib
    );
    println!("Max mass_err = {max_mass_err:.3e}");
    println!("q=3: max eps_parity_err={ep3:.3e}, max parseval_err={pe3:.3e}");
    println!("q=5: max eps_parity_err={ep5:.3e}, max parseval_err={pe5:.3e}");
    println!("q=7: max eps_parity_err={ep7:.3e}, max parseval_err={pe7:.3e}");
    println!("Wrote {}", args.out_path.display());
}
