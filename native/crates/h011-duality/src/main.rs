//! CLI runner for `h011-duality`:
//! `--mode <h011a|h011b|h011c|all>` (default `all`)
//! `--threads <N>` (capped at 8, default 8)
//! `--json <path>` (optional JSON output path)

use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use h011_duality::h011a::run_h011a;
use h011_duality::h011b::run_h011b;
use h011_duality::h011c::run_h011c;
use h011_duality::{serialize_h011a_json, serialize_h011b_json, serialize_h011c_json};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RunMode {
    H011a,
    H011b,
    H011c,
    All,
}

impl RunMode {
    fn as_str(self) -> &'static str {
        match self {
            RunMode::H011a => "h011a",
            RunMode::H011b => "h011b",
            RunMode::H011c => "h011c",
            RunMode::All => "all",
        }
    }
}

struct CliArgs {
    mode: RunMode,
    threads: usize,
    json_path: Option<PathBuf>,
}

fn parse_args() -> CliArgs {
    let mut mode = RunMode::All;
    let mut threads = 8usize;
    let mut json_path: Option<PathBuf> = None;

    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        match flag.as_str() {
            "--mode" => {
                let val = it.next().expect("Missing --mode value");
                mode = match val.as_str() {
                    "h011a" => RunMode::H011a,
                    "h011b" => RunMode::H011b,
                    "h011c" => RunMode::H011c,
                    "all" => RunMode::All,
                    other => panic!("Invalid --mode '{other}'; expected h011a|h011b|h011c|all"),
                };
            }
            "--threads" => {
                threads = it
                    .next()
                    .expect("Missing --threads value")
                    .parse()
                    .expect("Invalid --threads value");
            }
            "--json" => {
                json_path = Some(PathBuf::from(it.next().expect("Missing --json value")));
            }
            "--help" | "-h" => {
                eprintln!("Usage: h011-duality [--mode <h011a|h011b|h011c|all>] [--threads <1..=8>] [--json <path>]");
                std::process::exit(0);
            }
            other => panic!("Unknown CLI flag: {other}"),
        }
    }

    CliArgs {
        mode,
        threads: threads.clamp(1, 8),
        json_path,
    }
}

fn read_vm_hwm_bytes() -> Option<u64> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            let kb: u64 = rest.split_whitespace().next()?.parse().ok()?;
            return Some(kb * 1024);
        }
    }
    None
}

fn main() {
    let args = parse_args();
    let t0 = Instant::now();

    let res_a = if matches!(args.mode, RunMode::H011a | RunMode::All) {
        Some(run_h011a(args.threads))
    } else {
        None
    };

    let res_b = if matches!(args.mode, RunMode::H011b | RunMode::All) {
        Some(run_h011b(args.threads))
    } else {
        None
    };

    let res_c = if matches!(args.mode, RunMode::H011c | RunMode::All) {
        Some(run_h011c(args.threads))
    } else {
        None
    };

    let total_wall_ms = t0.elapsed().as_secs_f64() * 1_000.0;
    let peak_ram_est_bytes = [
        res_a.as_ref().map_or(0, |r| r.peak_ram_est_bytes),
        res_b.as_ref().map_or(0, |r| r.peak_ram_est_bytes),
        res_c.as_ref().map_or(0, |r| r.peak_ram_est_bytes),
    ]
    .into_iter()
    .max()
    .unwrap_or(0);
    let peak_rss_bytes = read_vm_hwm_bytes().unwrap_or(peak_ram_est_bytes);

    let mut sections: Vec<String> = Vec::new();
    if let Some(ref a) = res_a {
        sections.push(serialize_h011a_json(a));
    }
    if let Some(ref b) = res_b {
        sections.push(serialize_h011b_json(b));
    }
    if let Some(ref c) = res_c {
        sections.push(serialize_h011c_json(c));
    }

    let body = sections.join(",\n");
    let json = format!(
        "{{\n  \"metadata\": {{\n    \"mode\": \"{}\",\n    \"threads\": {},\n    \"peak_ram_est_bytes\": {},\n    \"peak_rss_bytes\": {},\n    \"total_wall_ms\": {:.16e}\n  }},\n{}\n}}\n",
        args.mode.as_str(),
        args.threads,
        peak_ram_est_bytes,
        peak_rss_bytes,
        total_wall_ms,
        body
    );

    if let Some(ref path) = args.json_path {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("Failed to create parent directory for --json");
            }
        }
        fs::write(path, &json).expect("Failed to write JSON output");
    } else {
        print!("{json}");
    }

    eprintln!(
        "h011-duality mode={} threads={} wall={:.1}ms peak_est={:.2}MiB peak_rss={:.2}MiB",
        args.mode.as_str(),
        args.threads,
        total_wall_ms,
        (peak_ram_est_bytes as f64) / (1024.0 * 1024.0),
        (peak_rss_bytes as f64) / (1024.0 * 1024.0),
    );
    if let Some(ref a) = res_a {
        let last = a.records.last().unwrap();
        eprintln!(
            "  [h011a] {:.1}ms | s={}: N_1={} N_-1={} shot_s1/E_s1={:.3} E_s/E_s1={:.3} E_s1/DeltaL_s1={:.4}",
            a.total_wall_ms,
            last.s,
            last.n_mod_1,
            last.n_mod_minus1,
            last.shot_s1_over_es1,
            last.es_over_es1,
            last.es1_over_delta_ls1,
        );
    }
    if let Some(ref b) = res_b {
        eprint!("  [h011b] {:.1}ms |", b.total_wall_ms);
        for p in &b.pairs {
            eprint!(
                " ({},{}):slopeTV={:.3},slopeCL2={:.3},var={:.1}%,jump={:.2}x",
                p.r,
                p.k_bits,
                p.slope_tv,
                p.slope_c_l2,
                p.s_tv_tail_var_pct,
                p.overlap_jump_ratio,
            );
        }
        eprintln!();
    }
    if let Some(ref c) = res_c {
        let f60 = c.forward_sweep.last().unwrap();
        let u30 = c.unit_contrast.last().unwrap();
        eprintln!(
            "  [h011c] {:.1}ms | s=60: N_mod={} N_prim={} chi2_prim_unif={:.2} | s=30: ens_mean={:.3}x+-{:.3} a=-1:{:.2}x a=1:{:.3}x",
            c.total_wall_ms,
            f60.n_mod,
            f60.n_prim,
            f60.chi2_prim_vs_unif,
            u30.ensemble_mean_ratio,
            u30.ensemble_se_ratio,
            u30.ratio_minus1,
            u30.ratio_1,
        );
    }
}
