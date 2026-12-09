//! CLI runner for H002 scaled Rust cycle modular obstructions and CRT independence scans.

use std::fs;
use std::path::PathBuf;

use h002_cycles::run_h002_scaling;

struct CliArgs {
    threads: usize,
    max_m: u32,
    max_cf_k: u32,
    max_d: u64,
    max_exact_d: u64,
    json_path: Option<PathBuf>,
}

fn parse_args() -> CliArgs {
    let mut threads = 8usize;
    let mut max_m = 60u32;
    let mut max_cf_k = 120u32;
    let mut max_d = 1_000_000u64;
    let mut max_exact_d = 50_000u64;
    let mut json_path: Option<PathBuf> = None;

    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        match flag.as_str() {
            "--threads" => {
                threads = it.next().expect("Missing --threads").parse().expect("Invalid --threads");
            }
            "--max-m" => {
                max_m = it.next().expect("Missing --max-m").parse().expect("Invalid --max-m");
            }
            "--max-cf-k" => {
                max_cf_k = it.next().expect("Missing --max-cf-k").parse().expect("Invalid --max-cf-k");
            }
            "--max-d" => {
                max_d = it.next().expect("Missing --max-d").parse().expect("Invalid --max-d");
            }
            "--max-exact-d" => {
                max_exact_d = it.next().expect("Missing --max-exact-d").parse().expect("Invalid --max-exact-d");
            }
            "--json" => {
                json_path = Some(PathBuf::from(it.next().expect("Missing --json")));
            }
            other => panic!("Unknown CLI flag: {other}"),
        }
    }

    CliArgs {
        threads: threads.clamp(1, 8),
        max_m,
        max_cf_k,
        max_d,
        max_exact_d,
        json_path,
    }
}

fn fmt_opt_u128(v: Option<u128>) -> String {
    match v {
        Some(x) => format!("\"{x}\""),
        None => "null".to_string(),
    }
}

fn fmt_opt_f64(v: Option<f64>) -> String {
    match v {
        Some(x) if x.is_finite() => format!("{x:.12e}"),
        _ => "null".to_string(),
    }
}

fn main() {
    let args = parse_args();
    println!(
        "=== H002 Native Rust Scaling (threads={}, max_m={}, max_cf_k={}, max_d={}, max_exact_d={}) ===",
        args.threads, args.max_m, args.max_cf_k, args.max_d, args.max_exact_d
    );

    let report = run_h002_scaling(
        args.max_m,
        args.max_cf_k,
        args.max_d,
        args.max_exact_d,
        args.threads,
    );

    let fully_factored = report
        .factored
        .iter()
        .filter(|f| f.cofactor == 1 || f.cofactor_status == "certified_prime_64bit")
        .count();
    let single_obs: Vec<_> = report.single_primes.iter().filter(|r| r.obstructed).collect();
    let single_dense_obs = single_obs.iter().filter(|r| r.density >= 20.0).count();
    let comp_obs: Vec<_> = report.composites.iter().filter(|r| r.obstructed).collect();
    let exact_crt_count = report
        .composites
        .iter()
        .filter(|r| r.abs_r_minus_1.is_some())
        .count();

    println!(
        "Catalog pairs: {} ({} completely factored/64-bit-certified)",
        report.catalog_count, fully_factored
    );
    println!(
        "Single primes evaluated (p <= {}): {} (obstructions: {}, dense>=20: {})",
        args.max_d,
        report.single_primes.len(),
        single_obs.len(),
        single_dense_obs
    );
    for r in &single_obs {
        println!(
            "  SINGLE OBS: ({:3},{:2}) [{:<14}] p={:<7} fullD={:<5} dens={:.4e}",
            r.k, r.m, r.pair_kind, r.p, r.full_d, r.density
        );
    }

    println!(
        "Square-free composites evaluated (d <= {}, all proper primes N_0>0): {} (CRT obstructions: {}, exact_R count: {})",
        args.max_d,
        report.composites.len(),
        comp_obs.len(),
        exact_crt_count
    );
    for r in &comp_obs {
        println!(
            "  CRT OBS:    ({:3},{:2}) [{:<14}] d={:<7} factors={:?} fullD={:<5} dens={:.4e} N0={:?}",
            r.k, r.m, r.pair_kind, r.d, r.factors, r.full_d, r.density, r.exact_n0_d
        );
    }

    let mut dense_exact: Vec<_> = report
        .composites
        .iter()
        .filter(|r| r.density >= 20.0 && r.abs_r_minus_1.is_some())
        .collect();
    dense_exact.sort_by(|a, b| a.k.cmp(&b.k).then_with(|| a.d.cmp(&b.d)));
    println!("Dense exact CRT pairs (dens >= 20, d <= {}): {}", args.max_exact_d, dense_exact.len());
    for r in dense_exact.iter().take(10) {
        println!(
            "  ({:3},{:2}) d={:<6} factors={:?} dens={:10.3} |R-1|={:.4e}",
            r.k,
            r.m,
            r.d,
            r.factors,
            r.density,
            r.abs_r_minus_1.unwrap()
        );
    }
    if dense_exact.len() > 10 {
        println!("  ...");
        for r in dense_exact.iter().rev().take(6).collect::<Vec<_>>().into_iter().rev() {
            println!(
                "  ({:3},{:2}) d={:<6} factors={:?} dens={:10.3} |R-1|={:.4e}",
                r.k,
                r.m,
                r.d,
                r.factors,
                r.density,
                r.abs_r_minus_1.unwrap()
            );
        }
    }
    println!("Total elapsed: {:.3}s", report.elapsed_sec);

    if let Some(path) = args.json_path {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("Failed to create JSON directory");
        }
        let mut json = String::new();
        json.push_str("{\n");
        json.push_str(&format!("  \"threads\": {},\n", args.threads));
        json.push_str(&format!("  \"max_m\": {},\n", args.max_m));
        json.push_str(&format!("  \"max_cf_k\": {},\n", args.max_cf_k));
        json.push_str(&format!("  \"max_d\": {},\n", args.max_d));
        json.push_str(&format!("  \"max_exact_d\": {},\n", args.max_exact_d));
        json.push_str(&format!("  \"catalog_count\": {},\n", report.catalog_count));
        json.push_str(&format!("  \"fully_factored_count\": {},\n", fully_factored));
        json.push_str(&format!("  \"elapsed_sec\": {:.3},\n", report.elapsed_sec));

        json.push_str("  \"factored\": [\n");
        for (i, f) in report.factored.iter().enumerate() {
            let comma = if i + 1 < report.factored.len() { "," } else { "" };
            let pf_str = f
                .small_prime_factors
                .iter()
                .map(|&(p, e)| format!("[{p}, {e}]"))
                .collect::<Vec<_>>()
                .join(", ");
            json.push_str(&format!(
                "    {{\"k\": {}, \"m\": {}, \"pair_kind\": \"{}\", \"denominator\": \"{}\", \"small_prime_factors\": [{}], \"cofactor\": \"{}\", \"cofactor_status\": \"{}\"}}{}\n",
                f.k, f.m, f.pair_kind, f.denominator, pf_str, f.cofactor, f.cofactor_status, comma
            ));
        }
        json.push_str("  ],\n");

        json.push_str("  \"single_primes\": [\n");
        for (i, r) in report.single_primes.iter().enumerate() {
            let comma = if i + 1 < report.single_primes.len() { "," } else { "" };
            json.push_str(&format!(
                "    {{\"k\": {}, \"m\": {}, \"pair_kind\": \"{}\", \"p\": {}, \"full_d\": {}, \"obstructed\": {}, \"density\": {:.8e}, \"exact_n0\": {}}}{}\n",
                r.k, r.m, r.pair_kind, r.p, r.full_d, r.obstructed, r.density, fmt_opt_u128(r.exact_n0), comma
            ));
        }
        json.push_str("  ],\n");

        json.push_str("  \"composites\": [\n");
        for (i, r) in report.composites.iter().enumerate() {
            let comma = if i + 1 < report.composites.len() { "," } else { "" };
            let f_str = r
                .factors
                .iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(", ");
            let n0_str = match &r.factor_n0s {
                Some(v) => format!(
                    "[{}]",
                    v.iter().map(|x| format!("\"{x}\"")).collect::<Vec<_>>().join(", ")
                ),
                None => "null".to_string(),
            };
            json.push_str(&format!(
                "    {{\"k\": {}, \"m\": {}, \"pair_kind\": \"{}\", \"d\": {}, \"factors\": [{}], \"full_d\": {}, \"obstructed\": {}, \"density\": {:.8e}, \"exact_n0_d\": {}, \"factor_n0s\": {}, \"abs_r_minus_1\": {}}}{}\n",
                r.k,
                r.m,
                r.pair_kind,
                r.d,
                f_str,
                r.full_d,
                r.obstructed,
                r.density,
                fmt_opt_u128(r.exact_n0_d),
                n0_str,
                fmt_opt_f64(r.abs_r_minus_1),
                comma
            ));
        }
        json.push_str("  ]\n");
        json.push_str("}\n");

        fs::write(&path, json).expect("Failed to write JSON");
        println!("Wrote JSON results to {}", path.display());
    }
}
