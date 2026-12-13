//! CLI runner for H009 (`H009_multibridge_quasimode_nogo`):
//! Component A (loose k=12..23 on H_d), Component B (crossover k=24..100 + BFS shells),
//! and Component C (Artin / Bourgain-Konyagin scale k=12..72 + selected 74..100).

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use h009_multibridge::{
    analyze_modulus_c, run_component_a, run_component_b_crossover, run_component_b_shell,
    ComponentARecord, ComponentBCrossoverRecord, ComponentBShellRecord, ComponentCRecord,
};

struct CliArgs {
    threads: usize,
    json_path: Option<PathBuf>,
}

fn parse_args() -> CliArgs {
    let mut threads = 8usize;
    let mut json_path: Option<PathBuf> = None;
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        match flag.as_str() {
            "--threads" => {
                threads = it
                    .next()
                    .expect("Missing --threads")
                    .parse()
                    .expect("Invalid --threads");
            }
            "--json" => {
                json_path = Some(PathBuf::from(it.next().expect("Missing --json")));
            }
            other => panic!("Unknown flag: {other}"),
        }
    }
    CliArgs {
        threads: threads.clamp(1, 8),
        json_path,
    }
}

fn parallel_map<T, R, F>(items: &[T], threads: usize, f: F) -> Vec<R>
where
    T: Sync,
    R: Send,
    F: Fn(&T) -> R + Sync,
{
    let n = items.len();
    let w = threads.clamp(1, 8).min(n.max(1));
    let next = AtomicUsize::new(0);
    let mut chunks: Vec<Vec<(usize, R)>> = std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(w);
        for _ in 0..w {
            let next_ref = &next;
            let f_ref = &f;
            hs.push(s.spawn(move || {
                let mut loc = Vec::new();
                loop {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= n {
                        break;
                    }
                    loc.push((idx, f_ref(&items[idx])));
                }
                loc
            }));
        }
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut indexed: Vec<(usize, R)> = Vec::with_capacity(n);
    for c in &mut chunks {
        indexed.append(c);
    }
    indexed.sort_by_key(|(idx, _)| *idx);
    indexed.into_iter().map(|(_, r)| r).collect()
}

fn opt_u128_str_json(v: Option<u128>) -> String {
    match v {
        Some(x) => format!("\"{x}\""),
        None => "null".to_string(),
    }
}

fn opt_f64_json(v: Option<f64>) -> String {
    match v {
        Some(x) if x.is_finite() => format!("{x:.12e}"),
        _ => "null".to_string(),
    }
}

fn serialize_comp_a(recs: &[ComponentARecord]) -> String {
    let mut s = String::new();
    for (idx, r) in recs.iter().enumerate() {
        let comma = if idx + 1 < recs.len() { "," } else { "" };
        writeln!(
            &mut s,
            "    {{\"k\": {}, \"m\": {}, \"d\": {}, \"h_order\": {}, \"neg_one_in_h\": {}, \
            \"s_multi_size\": {}, \"s_pm_size\": {}, \"h_breaks_s_multi\": {}, \"method\": \"{}\", \
            \"rho_h_phi0\": {:.12}, \"rho_h_max_phi\": {:.12}, \"rho_h_min_phi\": {:.12}, \
            \"phi_dispersion\": {:.12e}, \"rho_s_multi\": {:.12}, \
            \"rho_h_minus_s_multi_phi0\": {:.12}, \"rho_h_minus_s_multi_max_phi\": {:.12}, \
            \"rho_h_minus_s_pm_phi0\": {:.12}, \"rho_h_minus_s_pm_max_phi\": {:.12}, \
            \"elapsed_ms\": {}}}{comma}",
            r.k,
            r.m,
            r.d,
            r.h_order,
            r.neg_one_in_h,
            r.s_multi_size,
            r.s_pm_size,
            r.h_breaks_s_multi,
            r.method,
            r.rho_h_phi0,
            r.rho_h_max_phi,
            r.rho_h_min_phi,
            r.phi_dispersion,
            r.rho_s_multi,
            r.rho_h_minus_s_multi_phi0,
            r.rho_h_minus_s_multi_max_phi,
            r.rho_h_minus_s_pm_phi0,
            r.rho_h_minus_s_pm_max_phi,
            r.elapsed_ms
        )
        .unwrap();
    }
    s
}

fn serialize_comp_b_cross(recs: &[ComponentBCrossoverRecord]) -> String {
    let mut s = String::new();
    for (idx, r) in recs.iter().enumerate() {
        let comma = if idx + 1 < recs.len() { "," } else { "" };
        let rb = r.rho_randbr_vals;
        writeln!(
            &mut s,
            "    {{\"k\": {}, \"m\": {}, \"d\": \"{}\", \"d_bits\": {}, \"c_min\": {}, \"c_k\": {}, \
            \"s_multi_size\": {}, \"h_breaks\": {}, \"rho_true\": {:.12}, \
            \"rho_randbr_vals\": [{:.12}, {:.12}, {:.12}, {:.12}, {:.12}], \
            \"rho_randbr_mean\": {:.12}, \"rho_randbr_min\": {:.12}, \"rho_randbr_max\": {:.12}, \
            \"rho_cohbr\": {:.12}, \"lambda_r_re\": {:.12}, \"lambda_r_im\": {:.12}, \
            \"lambda_l_re\": {:.12}, \"lambda_l_im\": {:.12}, \"lam_match_err\": {:.6e}, \
            \"r_res_rel\": {:.6e}, \"l_res_rel\": {:.6e}, \"w_dot_u_abs\": {:.6e}, \
            \"r_leak\": {:.12e}, \"l_leak\": {:.12e}, \"kappa_s\": {:.12e}, \
            \"elapsed_ms\": {}}}{comma}",
            r.k,
            r.m,
            r.d,
            r.d_bits,
            r.c_min,
            r.c_k,
            r.s_multi_size,
            r.h_breaks,
            r.rho_true,
            rb[0],
            rb[1],
            rb[2],
            rb[3],
            rb[4],
            r.rho_randbr_mean,
            r.rho_randbr_min,
            r.rho_randbr_max,
            r.rho_cohbr,
            r.lambda_r.re,
            r.lambda_r.im,
            r.lambda_l.re,
            r.lambda_l.im,
            r.lam_match_err,
            r.r_res_rel,
            r.l_res_rel,
            r.w_dot_u_abs,
            r.r_leak,
            r.l_leak,
            r.kappa_s,
            r.elapsed_ms
        )
        .unwrap();
    }
    s
}

fn serialize_comp_b_shells(recs: &[ComponentBShellRecord]) -> String {
    let mut s = String::new();
    for (idx, r) in recs.iter().enumerate() {
        let comma = if idx + 1 < recs.len() { "," } else { "" };
        let rb = r.rho_rand_bath_vals;
        writeln!(
            &mut s,
            "    {{\"k\": {}, \"L\": {}, \"n_nodes\": {}, \"in_rim_size\": {}, \"out_rim_size\": {}, \
            \"h_breaks\": {}, \"rho_dirichlet\": {:.12}, \
            \"rho_rand_bath_vals\": [{:.12}, {:.12}, {:.12}], \
            \"rho_rand_bath_mean\": {:.12}, \"rho_rand_bath_min\": {:.12}, \"rho_rand_bath_max\": {:.12}, \
            \"elapsed_ms\": {}}}{comma}",
            r.k,
            r.l,
            r.n_nodes,
            r.in_rim_size,
            r.out_rim_size,
            r.h_breaks,
            r.rho_dirichlet,
            rb[0],
            rb[1],
            rb[2],
            r.rho_rand_bath_mean,
            r.rho_rand_bath_min,
            r.rho_rand_bath_max,
            r.elapsed_ms
        )
        .unwrap();
    }
    s
}

fn serialize_comp_c(recs: &[ComponentCRecord]) -> String {
    let mut s = String::new();
    for (idx, r) in recs.iter().enumerate() {
        let comma = if idx + 1 < recs.len() { "," } else { "" };
        let facs: Vec<String> = r
            .factors
            .iter()
            .map(|(p, e)| format!("[\"{p}\", {e}]"))
            .collect();
        writeln!(
            &mut s,
            "    {{\"k\": {}, \"m\": {}, \"d\": \"{}\", \"d_bits\": {}, \"factored\": {}, \
            \"factors\": [{}], \"min_ord_p_2\": {}, \"min_ord_p_2_over_log2p\": {}, \
            \"ord_d_2\": {}, \"ord_d_3\": {}, \"lcm_ord_23\": {}, \"lcm_h_prime_powers\": {}, \
            \"prod_h_prime_powers_log2\": {}, \"exact_h_order\": {}, \
            \"log2_lcm_ord_23\": {}, \"log2_phi_d\": {}, \
            \"eta_lb\": {}, \"eta_ub\": {}, \"eta_exact\": {}, \
            \"w_torus_lb\": {}, \"w_torus_ub\": {}, \"w_torus_exact\": {}, \
            \"elapsed_ms\": {}}}{comma}",
            r.k,
            r.m,
            r.d,
            r.d_bits,
            r.factored,
            facs.join(", "),
            opt_u128_str_json(r.min_ord_p_2),
            opt_f64_json(r.min_ord_p_2_over_log2p),
            opt_u128_str_json(r.ord_d_2),
            opt_u128_str_json(r.ord_d_3),
            opt_u128_str_json(r.lcm_ord_23),
            opt_u128_str_json(r.lcm_h_prime_powers),
            opt_f64_json(r.prod_h_prime_powers_log2),
            opt_u128_str_json(r.exact_h_order),
            opt_f64_json(r.log2_lcm_ord_23),
            opt_f64_json(r.log2_phi_d),
            opt_f64_json(r.eta_lb),
            opt_f64_json(r.eta_ub),
            opt_f64_json(r.eta_exact),
            opt_f64_json(r.w_torus_lb),
            opt_f64_json(r.w_torus_ub),
            opt_f64_json(r.w_torus_exact),
            r.elapsed_ms
        )
        .unwrap();
    }
    s
}

fn main() {
    let args = parse_args();
    let t_start = Instant::now();
    println!("H009 native multibridge sweep (threads={})", args.threads);

    // --- Component A: Loose k=12..23 on exact principal coset H_{d_k} ---
    let mut comp_a = Vec::with_capacity(12);
    for k in 12..=23u32 {
        let r = run_component_a(k, args.threads);
        println!(
            "  [A] k={:>2} d={:>7} |H|={:>7} -1inH={:<5} S={:>3} rhoH={:.5} disp={:.2e} rhoS={:.5} rho(H\\Spm)={:.5} ({} ms)",
            r.k, r.d, r.h_order, r.neg_one_in_h, r.s_multi_size, r.rho_h_max_phi, r.phi_dispersion,
            r.rho_s_multi, r.rho_h_minus_s_pm_max_phi, r.elapsed_ms
        );
        comp_a.push(r);
    }

    // --- Component B(i): Crossover S_multi(k) ---
    let ks_b_cross = [24u32, 30, 36, 42, 48, 54, 60, 72, 84, 100];
    let comp_b_cross = parallel_map(&ks_b_cross, args.threads, |&k| run_component_b_crossover(k));
    for r in &comp_b_cross {
        println!(
            "  [B1] k={:>3} |S|={:>4} rho_true={:.6} randbr={:.6} cohbr={:.6} r_leak={:.2e} l_leak={:.2e} kappa={:.2e} err={:.1e} ({} ms)",
            r.k, r.s_multi_size, r.rho_true, r.rho_randbr_mean, r.rho_cohbr,
            r.r_leak, r.l_leak, r.kappa_s, r.lam_match_err, r.elapsed_ms
        );
    }

    // --- Component B(ii): BFS Shells L=0,1,2 with Unitary Random-Bath Rewiring ---
    let mut shell_specs = Vec::new();
    for k in [24u32, 30, 36, 42, 48, 60, 72] {
        for l in 0..=2usize {
            shell_specs.push((k, l));
        }
    }
    let comp_b_shells = parallel_map(&shell_specs, args.threads, |&(k, l)| {
        run_component_b_shell(k, l)
    });
    for r in &comp_b_shells {
        println!(
            "  [B2] k={:>2} L={} n={:>4} h_br={:>2} rho_dir={:.6} rho_bath={:.6} [{:.6},{:.6}] ({} ms)",
            r.k, r.l, r.n_nodes, r.h_breaks, r.rho_dirichlet, r.rho_rand_bath_mean,
            r.rho_rand_bath_min, r.rho_rand_bath_max, r.elapsed_ms
        );
    }

    // --- Component C: Global Artin / Bourgain-Konyagin Scale ---
    let mut ks_c: Vec<u32> = (12..=72).collect();
    ks_c.extend([74u32, 78, 84, 90, 96, 100]);
    let comp_c = parallel_map(&ks_c, args.threads, |&k| analyze_modulus_c(k));
    let factored_c = comp_c.iter().filter(|r| r.factored).count();
    let exact_c = comp_c.iter().filter(|r| r.exact_h_order.is_some()).count();
    println!(
        "  [C] analyzed {} moduli: factored={}/{}, exact_H={}/{}",
        comp_c.len(),
        factored_c,
        comp_c.len(),
        exact_c,
        comp_c.len()
    );

    let elapsed_sec = t_start.elapsed().as_secs_f64();
    println!("H009 Rust sweep completed in {elapsed_sec:.2}s");

    let mut json = String::new();
    json.push_str("{\n");
    writeln!(&mut json, "  \"elapsed_sec\": {elapsed_sec:.3},").unwrap();
    json.push_str("  \"component_a\": [\n");
    json.push_str(&serialize_comp_a(&comp_a));
    json.push_str("  ],\n");
    json.push_str("  \"component_b_crossover\": [\n");
    json.push_str(&serialize_comp_b_cross(&comp_b_cross));
    json.push_str("  ],\n");
    json.push_str("  \"component_b_shells\": [\n");
    json.push_str(&serialize_comp_b_shells(&comp_b_shells));
    json.push_str("  ],\n");
    json.push_str("  \"component_c\": [\n");
    json.push_str(&serialize_comp_c(&comp_c));
    json.push_str("  ]\n");
    json.push_str("}\n");

    if let Some(path) = args.json_path {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("Failed to create parent directory");
        }
        fs::write(&path, json).expect("Failed to write JSON output");
        println!("Saved JSON to {}", path.display());
    }
}
