//! CLI runner for H004 Meet-in-the-Middle & generalized affine cycle maps T_{a, c}.

use std::fs;
use std::path::PathBuf;

use h004_mitm::{run_h004_scaling, CycleWitness};

struct CliArgs {
    threads: usize,
    max_k: u32,
    valve_max_k: u32,
    json_path: Option<PathBuf>,
}

fn parse_args() -> CliArgs {
    let mut threads = 8usize;
    let mut max_k = 53u32;
    let mut valve_max_k = 31u32;
    let mut json_path: Option<PathBuf> = None;

    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        match flag.as_str() {
            "--threads" => {
                threads = it.next().expect("Missing --threads").parse().expect("Invalid --threads");
            }
            "--max-k" => {
                max_k = it.next().expect("Missing --max-k").parse().expect("Invalid --max-k");
            }
            "--valve-max-k" => {
                valve_max_k = it
                    .next()
                    .expect("Missing --valve-max-k")
                    .parse()
                    .expect("Invalid --valve-max-k");
            }
            "--json" => {
                json_path = Some(PathBuf::from(it.next().expect("Missing --json")));
            }
            other => panic!("Unknown CLI flag: {other}"),
        }
    }

    CliArgs {
        threads: threads.clamp(1, 8),
        max_k,
        valve_max_k,
        json_path,
    }
}

fn format_witnesses_json(ws: &[CycleWitness]) -> String {
    let items: Vec<String> = ws
        .iter()
        .map(|w| {
            format!(
                "{{\"k\": {}, \"m\": {}, \"a\": {}, \"c\": {}, \"n_min\": \"{}\", \"parity_bits\": \"{}\", \"minimal_period\": {}, \"scale_primitive\": {}}}",
                w.k, w.m, w.a, w.c, w.n_min, w.parity_bits, w.minimal_period, w.scale_primitive
            )
        })
        .collect();
    format!("[{}]", items.join(", "))
}

fn main() {
    let args = parse_args();
    println!(
        "=== H004 Native Rust MitM & Generalized T_{{a,c}} (threads={}, max_k={}, valve_max_k={}) ===",
        args.threads, args.max_k, args.valve_max_k
    );

    let report = run_h004_scaling(args.max_k, args.valve_max_k, args.threads);

    let a3_gt_1m: Vec<_> = report.mitm_a3_scans.iter().filter(|r| r.d > 1_000_000).collect();
    let a3_gt_1m_obs: Vec<_> = a3_gt_1m.iter().filter(|r| r.obstructed).collect();
    let a3_gt_1m_dense_obs: Vec<_> = a3_gt_1m_obs.iter().filter(|r| r.density >= 20.0).collect();

    println!(
        "Scan 1 (a=3 MitM d > 10^6): {} divisors tested, {} obstructed (dense>=20 obstructed: {})",
        a3_gt_1m.len(),
        a3_gt_1m_obs.len(),
        a3_gt_1m_dense_obs.len()
    );
    for r in report
        .mitm_a3_scans
        .iter()
        .filter(|r| r.d > 1_000_000 && (!r.full_d || r.k <= 35))
    {
        println!(
            "  a=3 ({:2},{:2}) d={:<16} ({:2}b) fullD={:<5} prime={:<5} dens={:.3e} N0={} ms={:.1}",
            r.k, r.m, r.d, r.d_bits, r.full_d, r.is_prime_d, r.density, r.n0, r.elapsed_ms
        );
    }

    let n_obs = report
        .valves_3n_plus_c
        .iter()
        .filter(|v| v.classification == "Obstructed")
        .count();
    let n_mir = report
        .valves_3n_plus_c
        .iter()
        .filter(|v| v.classification == "RepetitionMirage")
        .count();
    let n_unl = report
        .valves_3n_plus_c
        .iter()
        .filter(|v| v.classification == "PrimitiveUnlocked")
        .count();
    println!(
        "Scan 2 (3n+c valves, k <= {}): {} divisors -> Obstructed={}, Mirage={}, PrimitiveUnlocked={}",
        args.valve_max_k,
        report.valves_3n_plus_c.len(),
        n_obs,
        n_mir,
        n_unl
    );

    for a in [3u64, 5, 7] {
        let rows: Vec<_> = report
            .generalized_full
            .iter()
            .filter(|r| r.a == a)
            .collect();
        let obs = rows.iter().filter(|r| r.obstructed).count();
        let prim_hits: Vec<_> = rows
            .iter()
            .filter(|r| r.period_primitive_n0 > 0)
            .collect();
        println!(
            "Scan 3 (a={}, c=1): {} upper pairs, {} obstructed, {} pairs with primitive positive integer cycles:",
            a,
            rows.len(),
            obs,
            prim_hits.len()
        );
        for r in prim_hits {
            let prim_mins: Vec<u128> = r
                .sample_witnesses
                .iter()
                .filter(|w| w.minimal_period == w.k)
                .map(|w| w.n_min)
                .collect();
            println!(
                "    ({:2},{:2}) D={:<10} dens={:.3e} totalN0={} primN0={} n_mins={:?}",
                r.k, r.m, r.denominator, r.density, r.total_n0, r.period_primitive_n0, prim_mins
            );
        }
    }
    let dense_gen_obs = report.generalized_dense_divisors.iter().filter(|r| r.obstructed).count();
    println!(
        "Scan 3B (a in {{5,7}} dense>=20 divisors, k<=48): {} evaluated, {} obstructed",
        report.generalized_dense_divisors.len(),
        dense_gen_obs
    );
    println!("Total elapsed: {:.3}s", report.elapsed_sec);

    if let Some(path) = args.json_path {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("Failed to create JSON directory");
        }
        let mut json = String::new();
        json.push_str("{\n");
        json.push_str(&format!("  \"threads\": {},\n", args.threads));
        json.push_str(&format!("  \"max_k\": {},\n", args.max_k));
        json.push_str(&format!("  \"valve_max_k\": {},\n", args.valve_max_k));
        json.push_str(&format!("  \"elapsed_sec\": {:.3},\n", report.elapsed_sec));

        json.push_str("  \"pairs_by_a\": [\n");
        for (i, p) in report.pairs_by_a.iter().enumerate() {
            let comma = if i + 1 < report.pairs_by_a.len() { "," } else { "" };
            let pf_str = p
                .prime_factors
                .iter()
                .map(|&(pr, ex)| format!("[{pr}, {ex}]"))
                .collect::<Vec<_>>()
                .join(", ");
            json.push_str(&format!(
                "    {{\"a\": {}, \"k\": {}, \"m\": {}, \"pair_kind\": \"{}\", \"denominator\": \"{}\", \"prime_factors\": [{}]}}{}\n",
                p.a, p.k, p.m, p.pair_kind, p.denominator, pf_str, comma
            ));
        }
        json.push_str("  ],\n");

        json.push_str("  \"mitm_a3_scans\": [\n");
        for (i, r) in report.mitm_a3_scans.iter().enumerate() {
            let comma = if i + 1 < report.mitm_a3_scans.len() { "," } else { "" };
            json.push_str(&format!(
                "    {{\"a\": {}, \"k\": {}, \"m\": {}, \"pair_kind\": \"{}\", \"d\": \"{}\", \"full_d\": {}, \"is_prime_d\": {}, \"d_bits\": {}, \"n0\": \"{}\", \"obstructed\": {}, \"density\": {:.8e}, \"elapsed_ms\": {:.3}}}{}\n",
                r.a, r.k, r.m, r.pair_kind, r.d, r.full_d, r.is_prime_d, r.d_bits, r.n0, r.obstructed, r.density, r.elapsed_ms, comma
            ));
        }
        json.push_str("  ],\n");

        json.push_str("  \"valves_3n_plus_c\": [\n");
        for (i, v) in report.valves_3n_plus_c.iter().enumerate() {
            let comma = if i + 1 < report.valves_3n_plus_c.len() { "," } else { "" };
            json.push_str(&format!(
                "    {{\"k\": {}, \"m\": {}, \"denominator\": \"{}\", \"c\": \"{}\", \"d_eff\": \"{}\", \"total_n0\": \"{}\", \"scale_primitive_n0\": \"{}\", \"period_primitive_n0\": \"{}\", \"double_primitive_n0\": \"{}\", \"classification\": \"{}\", \"sample_witnesses\": {}}}{}\n",
                v.k,
                v.m,
                v.denominator,
                v.c,
                v.d_eff,
                v.total_n0,
                v.scale_primitive_n0,
                v.period_primitive_n0,
                v.double_primitive_n0,
                v.classification,
                format_witnesses_json(&v.sample_witnesses),
                comma
            ));
        }
        json.push_str("  ],\n");

        json.push_str("  \"generalized_full\": [\n");
        for (i, g) in report.generalized_full.iter().enumerate() {
            let comma = if i + 1 < report.generalized_full.len() { "," } else { "" };
            json.push_str(&format!(
                "    {{\"a\": {}, \"k\": {}, \"m\": {}, \"pair_kind\": \"{}\", \"denominator\": \"{}\", \"total_n0\": \"{}\", \"period_primitive_n0\": \"{}\", \"obstructed\": {}, \"density\": {:.8e}, \"elapsed_ms\": {:.3}, \"sample_witnesses\": {}}}{}\n",
                g.a,
                g.k,
                g.m,
                g.pair_kind,
                g.denominator,
                g.total_n0,
                g.period_primitive_n0,
                g.obstructed,
                g.density,
                g.elapsed_ms,
                format_witnesses_json(&g.sample_witnesses),
                comma
            ));
        }
        json.push_str("  ],\n");

        json.push_str("  \"generalized_dense_divisors\": [\n");
        for (i, r) in report.generalized_dense_divisors.iter().enumerate() {
            let comma = if i + 1 < report.generalized_dense_divisors.len() { "," } else { "" };
            json.push_str(&format!(
                "    {{\"a\": {}, \"k\": {}, \"m\": {}, \"pair_kind\": \"{}\", \"d\": \"{}\", \"full_d\": {}, \"is_prime_d\": {}, \"d_bits\": {}, \"n0\": \"{}\", \"obstructed\": {}, \"density\": {:.8e}, \"elapsed_ms\": {:.3}}}{}\n",
                r.a, r.k, r.m, r.pair_kind, r.d, r.full_d, r.is_prime_d, r.d_bits, r.n0, r.obstructed, r.density, r.elapsed_ms, comma
            ));
        }
        json.push_str("  ]\n");
        json.push_str("}\n");

        fs::write(&path, json).expect("Failed to write JSON");
        println!("Wrote JSON results to {}", path.display());
    }
}
