//! CLI runner for H003 scaled Rust experiments (`pre(r)`, `A/B(k)`, lookahead, Pareto, CPU bench).

use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use h003_sieve::{
    compute_extended_pareto, compute_lookahead_table, run_binary_sieves_scaled,
    run_cpu_benchmark, run_preimage_sieve_scaled,
};

struct CliArgs {
    threads: usize,
    max_r: u32,
    max_k: u32,
    bench_n: u64,
    json_path: Option<PathBuf>,
}

fn parse_args() -> CliArgs {
    let mut threads = 8usize;
    let mut max_r = 20u32;
    let mut max_k = 24u32;
    let mut bench_n = 100_000_000u64;
    let mut json_path: Option<PathBuf> = None;

    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        match flag.as_str() {
            "--threads" => {
                threads = it.next().expect("Missing --threads value").parse().expect("Invalid --threads");
            }
            "--max-r" => {
                max_r = it.next().expect("Missing --max-r value").parse().expect("Invalid --max-r");
            }
            "--max-k" => {
                max_k = it.next().expect("Missing --max-k value").parse().expect("Invalid --max-k");
            }
            "--bench-n" => {
                bench_n = it.next().expect("Missing --bench-n value").parse().expect("Invalid --bench-n");
            }
            "--json" => {
                json_path = Some(PathBuf::from(it.next().expect("Missing --json value")));
            }
            other => panic!("Unknown CLI argument: {other}"),
        }
    }

    CliArgs {
        threads: threads.clamp(1, 8),
        max_r,
        max_k,
        bench_n,
        json_path,
    }
}

fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            _ => out.push(ch),
        }
    }
    out
}

fn main() {
    let args = parse_args();
    let t_total = Instant::now();

    println!(
        "=== H003 Native Rust Scaling (threads={}, max_r={}, max_k={}, bench_n={}) ===",
        args.threads, args.max_r, args.max_k, args.bench_n
    );

    let pre_rows = run_preimage_sieve_scaled(args.max_r, args.threads);
    println!("\n--- pre(r) mod 3^r (Plateau Theorem + Ballot Bitsets) ---");
    for row in &pre_rows {
        let pct = 100.0 * (row.surviving as f64) / (row.modulus as f64);
        println!(
            "r={:2} a_max={:2} plateau={:<5} M={:>11} surv={:>11} ({:.6}%) new_elim={:>9} bs={:.2} MB time={:.1} ms",
            row.r,
            row.a_max,
            row.is_plateau,
            row.modulus,
            row.surviving,
            pct,
            row.new_eliminated_at_r,
            (row.bitset_bytes as f64) / (1024.0 * 1024.0),
            row.elapsed_ms
        );
    }

    let t_bin = Instant::now();
    let (bin_rows, a_bs, b_bs) = run_binary_sieves_scaled(args.max_k, args.threads);
    let bin_ms = t_bin.elapsed().as_secs_f64() * 1000.0;
    println!("\n--- Binary Sieves A(k) vs B(k) mod 2^k (computed in {:.1} ms) ---", bin_ms);
    for row in &bin_rows {
        let sa = 100.0 * (row.a_surviving as f64) / (row.modulus as f64);
        let sb = 100.0 * (row.b_surviving as f64) / (row.modulus as f64);
        let rel = 100.0 * ((row.a_surviving - row.b_surviving) as f64) / (row.a_surviving as f64);
        println!(
            "k={:2} M={:>8}: A={:>7} ({:.4}%, thr={:3}) | B={:>7} ({:.4}%, thr={:3}, contr={:>7}, slope1={}) rel=-{:.2}%",
            row.k,
            row.modulus,
            row.a_surviving,
            sa,
            row.a_threshold,
            row.b_surviving,
            sb,
            row.b_threshold,
            row.b_contractions,
            row.b_slope1,
            rel
        );
    }

    let la_rows = compute_lookahead_table(&bin_rows, &a_bs, &b_bs, args.max_k.saturating_sub(4).min(20), &[1, 2, 4]);
    println!("\n--- Bottom-Up Lookahead Highlights (k in {{8, 12, 16, 18, 20}}) ---");
    for e in &la_rows {
        if matches!(e.k, 8 | 12 | 16 | 18 | 20) {
            let red_b = 100.0 * ((e.b_base_surv - e.b_lookahead_surv) as f64) / (e.b_base_surv as f64);
            let frac_b = 100.0 * (e.b_lookahead_surv as f64) / ((1u64 << e.k) as f64);
            println!(
                "k={:2} delta={}: B_base={:>6} -> B_la={:>6} ({:.4}% of 2^k, -{:.2}% vs base, eff_thr={})",
                e.k, e.delta, e.b_base_surv, e.b_lookahead_surv, frac_b, red_b, e.b_lookahead_thr
            );
        }
    }

    let max_pareto_budget = 1u128 << args.max_k;
    let pareto = compute_extended_pareto(&bin_rows, &pre_rows, max_pareto_budget);
    println!("\n--- Extended {{A,B,C,BC}} Single-Modulus Pareto Frontier (M <= {}) [count={}] ---", max_pareto_budget, pareto.len());
    for pt in pareto.iter().rev().take(18).collect::<Vec<_>>().into_iter().rev() {
        let pct = 100.0 * (pt.surv_num as f64) / (pt.surv_den as f64);
        println!(
            "M={:>8} (bits={:5.2}): {:2}({:2},{:2}) -> surv={:.5}% thr={}",
            pt.budget,
            (pt.budget as f64).log2(),
            pt.regime,
            pt.k,
            pt.r,
            pct,
            pt.threshold
        );
    }

    let max_bench_thr = bin_rows.iter().map(|r| r.b_threshold).max().unwrap_or(0);
    let n_start = (max_bench_thr as u64 + 1).max(1_000_000);
    assert!(
        (n_start as u128) > max_bench_thr,
        "Benchmark start {n_start} must exceed max sieve threshold {max_bench_thr}"
    );
    let bench_rows = if args.max_k >= 24 {
        println!("\n--- Real CPU Benchmark (N={}, n_start={}, 3-trial median, 1 thread) ---", args.bench_n, n_start);
        let rows = run_cpu_benchmark(n_start, args.bench_n, &a_bs, &b_bs);
        for row in &rows {
            let pct = 100.0 * (row.surviving_in_range as f64) / (args.bench_n as f64);
            println!(
                "{:<26} surv={:>10} ({:6.3}%) | sieve={:6.2} ns/int | e2e={:6.2} ns/int | chk={}",
                row.name,
                row.surviving_in_range,
                pct,
                row.sieve_only_ns_per_int,
                row.end_to_end_ns_per_int,
                row.checksum
            );
        }
        rows
    } else {
        Vec::new()
    };

    if let Some(path) = args.json_path {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("Failed to create JSON parent directory");
        }
        let mut json = String::new();
        json.push_str("{\n");
        json.push_str(&format!("  \"threads\": {},\n", args.threads));
        json.push_str(&format!("  \"max_r\": {},\n", args.max_r));
        json.push_str(&format!("  \"max_k\": {},\n", args.max_k));
        json.push_str(&format!("  \"bench_n\": {},\n", args.bench_n));
        json.push_str(&format!("  \"bench_n_start\": {},\n", n_start));
        json.push_str(&format!("  \"total_elapsed_sec\": {:.3},\n", t_total.elapsed().as_secs_f64()));

        json.push_str("  \"pre_results\": [\n");
        for (i, r) in pre_rows.iter().enumerate() {
            let comma = if i + 1 < pre_rows.len() { "," } else { "" };
            json.push_str(&format!(
                "    {{\"r\": {}, \"a_max\": {}, \"is_plateau\": {}, \"modulus\": \"{}\", \"surviving\": \"{}\", \"eliminated\": \"{}\", \"new_eliminated_at_r\": {}, \"bitset_bytes\": {}, \"elapsed_ms\": {:.3}}}{}\n",
                r.r, r.a_max, r.is_plateau, r.modulus, r.surviving, r.eliminated, r.new_eliminated_at_r, r.bitset_bytes, r.elapsed_ms, comma
            ));
        }
        json.push_str("  ],\n");

        json.push_str("  \"binary_results\": [\n");
        for (i, r) in bin_rows.iter().enumerate() {
            let comma = if i + 1 < bin_rows.len() { "," } else { "" };
            json.push_str(&format!(
                "    {{\"k\": {}, \"modulus\": {}, \"a_surviving\": {}, \"a_threshold\": {}, \"b_surviving\": {}, \"b_threshold\": {}, \"b_contractions\": {}, \"b_slope1\": {}}}{}\n",
                r.k, r.modulus, r.a_surviving, r.a_threshold, r.b_surviving, r.b_threshold, r.b_contractions, r.b_slope1, comma
            ));
        }
        json.push_str("  ],\n");

        json.push_str("  \"lookahead_results\": [\n");
        for (i, e) in la_rows.iter().enumerate() {
            let comma = if i + 1 < la_rows.len() { "," } else { "" };
            json.push_str(&format!(
                "    {{\"k\": {}, \"delta\": {}, \"a_base_surv\": {}, \"a_lookahead_surv\": {}, \"a_lookahead_thr\": {}, \"b_base_surv\": {}, \"b_lookahead_surv\": {}, \"b_lookahead_thr\": {}}}{}\n",
                e.k, e.delta, e.a_base_surv, e.a_lookahead_surv, e.a_lookahead_thr, e.b_base_surv, e.b_lookahead_surv, e.b_lookahead_thr, comma
            ));
        }
        json.push_str("  ],\n");

        json.push_str("  \"extended_pareto\": [\n");
        for (i, p) in pareto.iter().enumerate() {
            let comma = if i + 1 < pareto.len() { "," } else { "" };
            json.push_str(&format!(
                "    {{\"regime\": \"{}\", \"k\": {}, \"r\": {}, \"budget\": \"{}\", \"surv_num\": \"{}\", \"surv_den\": \"{}\", \"threshold\": {}}}{}\n",
                escape_json(&p.regime), p.k, p.r, p.budget, p.surv_num, p.surv_den, p.threshold, comma
            ));
        }
        json.push_str("  ],\n");

        json.push_str("  \"benchmark\": [\n");
        for (i, b) in bench_rows.iter().enumerate() {
            let comma = if i + 1 < bench_rows.len() { "," } else { "" };
            json.push_str(&format!(
                "    {{\"name\": \"{}\", \"category\": \"{}\", \"surviving_in_range\": {}, \"sieve_only_ns_per_int\": {:.4}, \"end_to_end_ns_per_int\": {:.4}, \"checksum\": {}}}{}\n",
                escape_json(&b.name), escape_json(&b.category), b.surviving_in_range, b.sieve_only_ns_per_int, b.end_to_end_ns_per_int, b.checksum, comma
            ));
        }
        json.push_str("  ]\n");
        json.push_str("}\n");

        fs::write(&path, json).expect("Failed to write JSON output");
        println!("\nWrote JSON results to {}", path.display());
    }

    println!("Total elapsed: {:.3}s", t_total.elapsed().as_secs_f64());
}
