//! CLI runner for H010 (`h010-transfer`):
//! Component 1 (spine-folded cyclic transfer sweep r=1..18) and
//! Component 2 (parallel nilpotent deterministic windows up to X=2^32).

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use h010_transfer::{
    run_deterministic_windows, run_transfer_sweep, DeterministicWindowRecord, TransferLevelRecord,
};

struct CliArgs {
    threads: usize,
    r_max: u32,
    out_path: PathBuf,
}

fn parse_args() -> CliArgs {
    let mut threads = 8usize;
    let mut r_max = 18u32;
    let mut out_path = PathBuf::from("research/H010_spine_folded_transfer/native_results.json");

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
            "--r-max" => {
                r_max = it
                    .next()
                    .expect("Missing --r-max value")
                    .parse()
                    .expect("Invalid --r-max value");
            }
            "--out" => {
                out_path = PathBuf::from(it.next().expect("Missing --out value"));
            }
            other => panic!("Unknown CLI flag: {other}"),
        }
    }

    CliArgs {
        threads: threads.clamp(1, 8),
        r_max: r_max.clamp(10, 18),
        out_path,
    }
}

#[inline]
fn fmt_f64(v: f64) -> String {
    assert!(v.is_finite(), "Non-finite float encountered in JSON output");
    format!("{v:.16e}")
}

fn serialize_transfer_levels(levels: &[TransferLevelRecord]) -> String {
    let mut s = String::new();
    for (idx, row) in levels.iter().enumerate() {
        let comma = if idx + 1 < levels.len() { "," } else { "" };
        writeln!(
            s,
            "    {{\"r\": {}, \"m_size\": {}, \"n_size\": {}, \"min_density\": {}, \"min_y\": {}, \"alpha_eff\": {}, \"max_density\": {}, \"max_y\": {}, \"max_over_pow32\": {}, \"pi_minus_one\": {}, \"L_r\": {}, \"delta_L_direct\": {}, \"delta_L_diff\": {}, \"delta2_L\": {}, \"L3_root\": {}, \"H3\": {}, \"D_KL\": {}, \"D_KL_units\": {}, \"r_delta_D_KL\": {}, \"sum_err\": {}, \"marginal_max_err\": {}, \"l2_identity_err\": {}, \"wall_ms\": {}}}{comma}",
            row.r,
            row.m_size,
            row.n_size,
            fmt_f64(row.min_density),
            row.min_y,
            fmt_f64(row.alpha_eff),
            fmt_f64(row.max_density),
            row.max_y,
            fmt_f64(row.max_over_pow32),
            fmt_f64(row.pi_minus_one),
            fmt_f64(row.l_r),
            fmt_f64(row.delta_l_direct),
            fmt_f64(row.delta_l_diff),
            fmt_f64(row.delta2_l),
            fmt_f64(row.l3_root),
            fmt_f64(row.h3),
            fmt_f64(row.d_kl),
            fmt_f64(row.d_kl_units),
            fmt_f64(row.r_delta_d_kl),
            fmt_f64(row.sum_err),
            fmt_f64(row.marginal_max_err),
            fmt_f64(row.l2_identity_err),
            fmt_f64(row.wall_ms),
        )
        .unwrap();
    }
    s
}

fn serialize_windows(windows: &[DeterministicWindowRecord]) -> String {
    let mut s = String::new();
    for (idx, w) in windows.iter().enumerate() {
        let comma = if idx + 1 < windows.len() { "," } else { "" };
        writeln!(
            s,
            "    {{\"exp\": {}, \"X\": {}, \"three_X\": {}, \"total_odd\": {}, \"r\": {}, \"k\": {}, \"unabsorbed_total\": {}, \"absorbed_total\": {}, \"abs_frac\": {}, \"count_minus_one\": {}, \"count_min_y\": {}, \"min_y\": {}, \"l1_err\": {}, \"rat_minus_one\": {}, \"l2_rat\": {}, \"min_rat\": {}, \"wall_ms\": {}}}{comma}",
            w.exp,
            w.x,
            w.three_x,
            w.total_odd,
            w.r,
            w.k,
            w.unabsorbed_total,
            w.absorbed_total,
            fmt_f64(w.abs_frac),
            w.count_minus_one,
            w.count_min_y,
            w.min_y,
            fmt_f64(w.l1_err),
            fmt_f64(w.rat_minus_one),
            fmt_f64(w.l2_rat),
            fmt_f64(w.min_rat),
            fmt_f64(w.wall_ms),
        )
        .unwrap();
    }
    s
}

fn main() {
    let args = parse_args();
    let total_t0 = Instant::now();

    let transfer = run_transfer_sweep(args.r_max, &[4, 6, 8, 10], args.threads);
    let comp1_ms = total_t0.elapsed().as_secs_f64() * 1_000.0;

    let exps = [16u32, 18, 20, 22, 26, 30, 32];
    let comp2_t0 = Instant::now();
    let windows = run_deterministic_windows(&exps, &transfer, args.threads);
    let comp2_ms = comp2_t0.elapsed().as_secs_f64() * 1_000.0;

    let total_wall_ms = total_t0.elapsed().as_secs_f64() * 1_000.0;

    let json = format!(
        "{{\n  \"metadata\": {{\n    \"threads\": {},\n    \"r_max\": {},\n    \"peak_ram_est_bytes\": {},\n    \"total_wall_ms\": {}\n  }},\n  \"transfer_levels\": [\n{}  ],\n  \"deterministic_windows\": [\n{}  ]\n}}\n",
        args.threads,
        args.r_max,
        transfer.peak_ram_est_bytes,
        fmt_f64(total_wall_ms),
        serialize_transfer_levels(&transfer.levels),
        serialize_windows(&windows),
    );

    if let Some(parent) = args.out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("Failed to create output directory");
        }
    }
    fs::write(&args.out_path, json).expect("Failed to write native_results.json");

    let r18 = transfer.levels.last().unwrap();
    eprintln!(
        "h010-transfer done: comp1={comp1_ms:.1}ms comp2={comp2_ms:.1}ms total={total_wall_ms:.1}ms peak_ram={}B",
        transfer.peak_ram_est_bytes
    );
    eprintln!(
        "r={}: min_density={:.6e} alpha_eff={:.6} L_r={:.6} D_KL={:.6} sum_err={:.3e} marg_err={:.3e} l2_err={:.3e}",
        r18.r, r18.min_density, r18.alpha_eff, r18.l_r, r18.d_kl, r18.sum_err, r18.marginal_max_err, r18.l2_identity_err
    );
}
