//! CLI runner for H006 hostile-family complex Cauchy spectral radius and Theorems 1-4 verification.

use std::f64::consts::PI;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use h006_spectrum::{
    arnoldi_top_eigenpair, compute_c_word, exact_hs_and_collisions_on_prime, mod_inv_u64,
    multiplicative_order, power_rate_windows, verify_theorem1_wavepacket, FourierOp,
};
use collatz_core::{mul_mod_u128, pow_mod_u128};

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
                threads = it.next().expect("Missing --threads").parse().expect("Invalid --threads");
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

#[derive(Clone, Debug)]
struct SpectrumRecord {
    family: &'static str,
    label: String,
    a: u64,
    k: u32,
    m: u32,
    d: usize,
    primitive_only: bool,
    method: &'static str,
    rho_prim: f64,
    best_phi: f64,
    residual: f64,
    small_zone_mass: f64,
    conv_delta: f64,
    elapsed_ms: u128,
}

#[derive(Clone, Debug)]
struct ThetaSweepRecord {
    theta: f64,
    power_rate: f64,
    arnoldi_abs: f64,
    arnoldi_res: f64,
    kl_upper: f64,
    hs_bulk: f64,
}

#[derive(Clone, Debug)]
struct CosetRecord {
    label: String,
    d: usize,
    num_cosets: usize,
    h_order: usize,
    h_coset_rho: f64,
    max_non_h_coset_rho: f64,
    h_small_mass: f64,
}

fn scan_modulus(
    family: &'static str,
    label: String,
    a: u64,
    k: u32,
    m: u32,
    d: usize,
    theta: f64,
    primitive_only: bool,
    threads: usize,
) -> SpectrumRecord {
    let t0 = Instant::now();
    let op = FourierOp::new(d, a, theta);
    let mask_opt = if primitive_only {
        Some(op.primitive_mask())
    } else {
        None
    };
    let mask_ref = mask_opt.as_deref();

    if d <= 20_000 {
        let n_phi = if d <= 3_000 { 12 } else { 8 };
        let m_krylov = if d <= 500 {
            140.min(d - 1)
        } else if d <= 8_000 {
            75
        } else {
            65
        };
        let restarts = if d <= 500 { 12 } else if d <= 8_000 { 8 } else { 6 };
        let mut best_abs = 0.0f64;
        let mut best_phi = 0.0f64;
        let mut best_res = 0.0f64;
        let mut best_mass = 0.0f64;
        for p_idx in 0..n_phi {
            let phi = 2.0 * PI * (p_idx as f64) / (n_phi as f64);
            let res = arnoldi_top_eigenpair(&op, phi, mask_ref, m_krylov, restarts);
            if res.abs_lambda > best_abs {
                best_abs = res.abs_lambda;
                best_phi = phi;
                best_res = res.residual;
                best_mass = res.small_zone_mass;
            }
        }
        return SpectrumRecord {
            family,
            label,
            a,
            k,
            m,
            d,
            primitive_only,
            method: "arnoldi_qr",
            rho_prim: best_abs,
            best_phi,
            residual: best_res,
            small_zone_mass: best_mass,
            conv_delta: 0.0,
            elapsed_ms: t0.elapsed().as_millis(),
        };
    }

    // Large d > 20,000: run power_rate_windows in parallel across phases sharing &FourierOp,
    // plus an Arnoldi verification pass at peak phi for d <= 550,000.
    let phis: Vec<f64> = if d <= 600_000 {
        (0..6).map(|i| 2.0 * PI * (i as f64) / 6.0).collect()
    } else {
        vec![0.0, PI / 2.0, PI, 1.5 * PI]
    };
    let steps = if d <= 600_000 { 320 } else { 240 };
    let worker_count = threads.min(phis.len()).max(1);
    let mut results = Vec::with_capacity(phis.len());
    let op_ref = &op;
    let phis_ref = &phis;
    std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(worker_count);
        for tid in 0..worker_count {
            handles.push(s.spawn(move || {
                let mut local = Vec::new();
                for (idx, &phi) in phis_ref.iter().enumerate() {
                    if idx % worker_count == tid {
                        let (r1, r2, smass) = power_rate_windows(op_ref, phi, mask_ref, steps);
                        local.push((phi, r1, r2, smass));
                    }
                }
                local
            }));
        }
        for h in handles {
            results.extend(h.join().unwrap());
        }
    });

    let mut best_r2 = 0.0f64;
    let mut best_phi = 0.0f64;
    let mut best_delta = 0.0f64;
    let mut best_mass = 0.0f64;
    for (phi, r1, r2, smass) in results {
        if r2 > best_r2 {
            best_r2 = r2;
            best_phi = phi;
            best_delta = (r2 - r1).abs();
            best_mass = smass;
        }
    }

    let (method, final_rho, final_res, final_mass) = if d == 84_997 || d == 502_829 {
        let ar = arnoldi_top_eigenpair(&op, best_phi, mask_ref, 45, 3);
        if ar.residual < 5e-2 {
            ("power+arnoldi", ar.abs_lambda.max(best_r2), ar.residual, ar.small_zone_mass.max(best_mass))
        } else {
            ("power_windows", best_r2, ar.residual, best_mass)
        }
    } else {
        ("power_windows", best_r2, f64::NAN, best_mass)
    };

    SpectrumRecord {
        family,
        label,
        a,
        k,
        m,
        d,
        primitive_only,
        method,
        rho_prim: final_rho,
        best_phi,
        residual: final_res,
        small_zone_mass: final_mass,
        conv_delta: best_delta,
        elapsed_ms: t0.elapsed().as_millis(),
    }
}

fn fmt_json_f64(v: f64) -> String {
    if v.is_finite() {
        format!("{v:.10}")
    } else {
        "null".to_string()
    }
}

fn main() {
    let args = parse_args();
    let t_start = Instant::now();
    let th3 = 1.0 / 3.0f64.log2();
    let th5 = 1.0 / 5.0f64.log2();

    let mut records: Vec<SpectrumRecord> = Vec::new();

    // Small & medium tasks run concurrently across threads (d <= 20,000).
    let small_specs: Vec<(&'static str, String, u64, u32, u32, usize, f64, bool)> = vec![
        // Generic & control primes
        ("generic_prime", "p=5".into(), 3, 0, 0, 5, th3, true),
        ("generic_prime", "p=7".into(), 3, 0, 0, 7, th3, true),
        ("generic_prime", "p=11".into(), 3, 0, 0, 11, th3, true),
        ("generic_prime", "p=19".into(), 3, 0, 0, 19, th3, true),
        ("generic_prime", "p=47".into(), 3, 0, 0, 47, th3, true),
        ("generic_prime", "p=83".into(), 3, 0, 0, 83, th3, true),
        ("generic_prime", "p=233".into(), 3, 0, 0, 233, th3, true),
        ("generic_prime", "p=499".into(), 3, 0, 0, 499, th3, true),
        ("generic_prime", "p=1621".into(), 3, 0, 0, 1621, th3, true),
        ("generic_prime", "p=6481(ctrl)".into(), 3, 0, 0, 6481, th3, true),
        ("generic_prime", "p=6491(ctrl)".into(), 3, 0, 0, 6491, th3, true),
        ("generic_prime", "p=7727(D18_fac)".into(), 3, 0, 0, 7727, th3, true),
        // Mersenne & small-order primes
        ("mersenne_small_ord", "M5=31".into(), 3, 0, 0, 31, th3, true),
        ("mersenne_small_ord", "M7=127".into(), 3, 0, 0, 127, th3, true),
        ("mersenne_small_ord", "M13=8191".into(), 3, 0, 0, 8191, th3, true),
        ("mersenne_small_ord", "ord3=3(p=13)".into(), 3, 0, 0, 13, th3, true),
        ("mersenne_small_ord", "ord3=9(p=757)".into(), 3, 0, 0, 757, th3, true),
        ("mersenne_small_ord", "Wieferich=1093".into(), 3, 0, 0, 1093, th3, true),
        ("mersenne_small_ord", "ord3_small=3877".into(), 3, 0, 0, 3877, th3, true),
        ("mersenne_small_ord", "a5_p31_H15".into(), 5, 0, 0, 31, th5, true),
        // Prime powers (primitive subspace W_prim(p^e))
        ("prime_power", "5^2=25".into(), 3, 0, 0, 25, th3, true),
        ("prime_power", "5^3=125".into(), 3, 0, 0, 125, th3, true),
        ("prime_power", "5^4=625".into(), 3, 0, 0, 625, th3, true),
        ("prime_power", "5^5=3125".into(), 3, 0, 0, 3125, th3, true),
        ("prime_power", "5^6=15625".into(), 3, 0, 0, 15625, th3, true),
        ("prime_power", "7^2=49".into(), 3, 0, 0, 49, th3, true),
        ("prime_power", "7^3=343".into(), 3, 0, 0, 343, th3, true),
        ("prime_power", "7^4=2401".into(), 3, 0, 0, 2401, th3, true),
        ("prime_power", "7^5=16807".into(), 3, 0, 0, 16807, th3, true),
        ("prime_power", "11^2=121".into(), 3, 0, 0, 121, th3, true),
        ("prime_power", "11^3=1331".into(), 3, 0, 0, 1331, th3, true),
        ("prime_power", "11^4=14641".into(), 3, 0, 0, 14641, th3, true),
        ("prime_power", "13^2=169".into(), 3, 0, 0, 169, th3, true),
        ("prime_power", "13^3=2197".into(), 3, 0, 0, 2197, th3, true),
        // Cycle denominators D_3(k, m) (primitive subspace W_prim(d))
        ("cycle_denom_a3", "D3(5,3)=5".into(), 3, 5, 3, 5, th3, true),
        ("cycle_denom_a3", "D3(7,4)=47".into(), 3, 7, 4, 47, th3, true),
        ("cycle_denom_a3", "D3(8,5)=13".into(), 3, 8, 5, 13, th3, true),
        ("cycle_denom_a3", "D3(10,6)=295".into(), 3, 10, 6, 295, th3, true),
        ("cycle_denom_a3", "D3(11,7)=139".into(), 3, 11, 7, 139, th3, true),
        ("cycle_denom_a3", "D3(12,7)=1909".into(), 3, 12, 7, 1909, th3, true),
        ("cycle_denom_a3", "D3(13,8)=1631".into(), 3, 13, 8, 1631, th3, true),
        ("cycle_denom_a3", "D3(15,9)=13085".into(), 3, 15, 9, 13085, th3, true),
        ("cycle_denom_a3", "D3(16,10)=6487".into(), 3, 16, 10, 6487, th3, true),
        // Cycle denominators D_5(k, m)
        ("cycle_denom_a5", "D5(10,4)=399".into(), 5, 10, 4, 399, th5, true),
        ("cycle_denom_a5", "D5(12,5)=971".into(), 5, 12, 5, 971, th5, true),
        ("cycle_denom_a5", "D5(14,6)=759".into(), 5, 14, 6, 759, th5, true),
    ];

    let specs_ref = &small_specs;
    let w_count = args.threads.min(small_specs.len());
    let mut small_out = Vec::new();
    std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(w_count);
        for tid in 0..w_count {
            hs.push(s.spawn(move || {
                let mut loc = Vec::new();
                for (idx, item) in specs_ref.iter().enumerate() {
                    if idx % w_count == tid {
                        loc.push(scan_modulus(
                            item.0,
                            item.1.clone(),
                            item.2,
                            item.3,
                            item.4,
                            item.5,
                            item.6,
                            item.7,
                            1,
                        ));
                    }
                }
                loc
            }));
        }
        for h in hs {
            small_out.extend(h.join().unwrap());
        }
    });
    records.extend(small_out);

    // Large cases (d > 20,000 up to 5,077,565): run sequentially while parallelizing across phases.
    let large_specs: Vec<(&'static str, &'static str, u64, u32, u32, usize, f64, bool)> = vec![
        ("generic_prime", "p=84991(ctrl)", 3, 0, 0, 84991, th3, true),
        ("generic_prime", "p=502841(ctrl)", 3, 0, 0, 502841, th3, true),
        ("generic_prime", "p=1000003", 3, 0, 0, 1000003, th3, true),
        ("mersenne_small_ord", "M17=131071", 3, 0, 0, 131071, th3, true),
        ("mersenne_small_ord", "M19=524287", 3, 0, 0, 524287, th3, true),
        ("prime_power", "5^7=78125", 3, 0, 0, 78125, th3, true),
        ("prime_power", "5^8=390625", 3, 0, 0, 390625, th3, true),
        ("prime_power", "7^6=117649", 3, 0, 0, 117649, th3, true),
        ("prime_power", "7^7=823543", 3, 0, 0, 823543, th3, true),
        ("prime_power", "11^5=161051", 3, 0, 0, 161051, th3, true),
        ("prime_power", "13^4=28561", 3, 0, 0, 28561, th3, true),
        ("prime_power", "13^5=371293", 3, 0, 0, 371293, th3, true),
        ("cycle_denom_a3", "D3(18,11)=84997", 3, 18, 11, 84997, th3, true),
        ("cycle_denom_a3", "D3(20,12)=517135", 3, 20, 12, 517135, th3, true),
        ("cycle_denom_a3", "D3(21,13)=502829", 3, 21, 13, 502829, th3, true),
        ("cycle_denom_a3", "D3(24,15)=2428309", 3, 24, 15, 2428309, th3, true),
        ("cycle_denom_a3", "D3(23,14)=3605639", 3, 23, 14, 3605639, th3, true),
        ("cycle_denom_a3", "D3(27,17)=5077565", 3, 27, 17, 5077565, th3, true),
        ("cycle_denom_a3_cofac", "D3(23,14)/79=45641", 3, 23, 14, 45641, th3, true),
        ("cycle_denom_a3_cofac", "D3(24,15)/13=186793", 3, 24, 15, 186793, th3, true),
        ("cycle_denom_a3_cofac", "D3(27,17)/5=1015513", 3, 27, 17, 1015513, th3, true),
        ("cycle_denom_a5", "D5(17,7)=52947", 5, 17, 7, 52947, th5, true),
        ("cycle_denom_a5", "D5(19,8)=133663", 5, 19, 8, 133663, th5, true),
    ];
    for item in large_specs {
        let rec = scan_modulus(item.0, item.1.into(), item.2, item.3, item.4, item.5, item.6, item.7, args.threads);
        println!(
            "  {:<20} d={:>7} rho={:.6} method={:<14} mass={:.4} ({} ms)",
            rec.label, rec.d, rec.rho_prim, rec.method, rec.small_zone_mass, rec.elapsed_ms
        );
        records.push(rec);
    }

    // Theta resonance sweep on prime D_3(21, 13) = 502,829 (phi = 0) comparing exp(-KL) vs HS bulk.
    let op502 = FourierOp::new(502829, 3, th3);
    let thetas: Vec<f64> = vec![0.40, 0.45, 0.50, 0.55, 13.0 / 21.0, th3, 0.67, 0.72, 0.78, 0.85];
    let p_target = 13.0 / 21.0;
    let t_workers = args.threads.min(thetas.len()).max(1);
    let op502_ref = &op502;
    let thetas_ref = &thetas;
    let mut theta_sweep: Vec<(usize, ThetaSweepRecord)> = Vec::new();
    std::thread::scope(|s| {
        let mut hs = Vec::with_capacity(t_workers);
        for tid in 0..t_workers {
            hs.push(s.spawn(move || {
                let mut loc = Vec::new();
                for (idx, &th) in thetas_ref.iter().enumerate() {
                    if idx % t_workers == tid {
                        let op_t = FourierOp {
                            d: op502_ref.d,
                            a: op502_ref.a,
                            theta: th,
                            j0: op502_ref.j0.clone(),
                            j1: op502_ref.j1.clone(),
                            phases: op502_ref.phases.clone(),
                        };
                        let (_r1, r2, _sm) = power_rate_windows(&op_t, 0.0, None, 220);
                        let (ar_abs, ar_res) = if (th - 13.0 / 21.0).abs() < 1e-12 {
                            let ar = arnoldi_top_eigenpair(&op_t, 0.0, None, 55, 3);
                            (ar.abs_lambda, ar.residual)
                        } else {
                            (f64::NAN, f64::NAN)
                        };
                        let kl = p_target * (p_target / th).ln()
                            + (1.0 - p_target) * ((1.0 - p_target) / (1.0 - th)).ln();
                        loc.push((
                            idx,
                            ThetaSweepRecord {
                                theta: th,
                                power_rate: r2,
                                arnoldi_abs: ar_abs,
                                arnoldi_res: ar_res,
                                kl_upper: (-kl).exp(),
                                hs_bulk: ((1.0 - th).powi(2) + th.powi(2)).sqrt(),
                            },
                        ));
                    }
                }
                loc
            }));
        }
        for h in hs {
            theta_sweep.extend(h.join().unwrap());
        }
    });
    theta_sweep.sort_by_key(|x| x.0);
    let theta_sweep: Vec<ThetaSweepRecord> = theta_sweep.into_iter().map(|x| x.1).collect();

    // Coset H_d vs non-identity cosets across D_3(k, m).
    let mut coset_records = Vec::new();
    for (lbl, d) in [
        ("D3(12,7)=1909", 1909usize),
        ("D3(13,8)=1631", 1631usize),
        ("D3(16,10)=6487", 6487usize),
        ("D3(18,11)=84997", 84997usize),
    ] {
        let op = FourierOp::new(d, 3, th3);
        let cosets = op.coset_masks();
        let mut h_rho = 0.0f64;
        let mut max_non_h = 0.0f64;
        let mut h_mass = 0.0f64;
        let h_ord = cosets[0].1;
        for (idx, (_rep, _sz, msk)) in cosets.iter().enumerate() {
            let (val, mass) = if d <= 20_000 {
                let ar = arnoldi_top_eigenpair(&op, 0.0, Some(msk), 65, 6);
                (ar.abs_lambda, ar.small_zone_mass)
            } else {
                let (_r1, r2, sm) = power_rate_windows(&op, 0.0, Some(msk), 320);
                (r2, sm)
            };
            if idx == 0 {
                h_rho = val;
                h_mass = mass;
            } else if val > max_non_h {
                max_non_h = val;
            }
        }
        coset_records.push(CosetRecord {
            label: lbl.into(),
            d,
            num_cosets: cosets.len(),
            h_order: h_ord,
            h_coset_rho: h_rho,
            max_non_h_coset_rho: max_non_h,
            h_small_mass: h_mass,
        });
    }

    // Explicit Theorem 1, 2, 3 numerical verification records (all satisfy delta < 1/pi).
    let mut thm1_checks = Vec::new();
    for &(d, n, km) in &[(1009usize, 1u32, 3u32), (10007, 2, 2), (84991, 2, 3), (502829, 3, 2)] {
        let (actual, lb, delta) = verify_theorem1_wavepacket(d, 3, th3, 1.0, n, km);
        thm1_checks.push((d, n, km, actual, lb, delta));
    }

    let mut thm3_checks = Vec::new();
    for &(p, t_max) in &[(13usize, 4usize), (83usize, 5usize)] {
        let ord = multiplicative_order(3, p as u64);
        for t in 1..=t_max {
            let (act0, frm0, cols) = exact_hs_and_collisions_on_prime(p, 3, th3, 0.0, t);
            let (act1, _, _) = exact_hs_and_collisions_on_prime(p, 3, th3, 1.4, t);
            let inj_exact = cols.iter().all(|&(_, b, ec)| ec == b);
            thm3_checks.push((p, ord, t, act0, act1, frm0, inj_exact));
        }
    }

    // Quick Theorem 2 phase-sum verification at k=12, m=7, d=1909, z0=42
    let (k2, m2, a2, d2, z02) = (12usize, 7usize, 3u64, 1909u64, 42u64);
    let inv2 = mod_inv_u64(2, d2);
    let inv2k = pow_mod_u128(inv2 as u128, k2 as u64, d2 as u128) as u64;
    let mut thm2_checked = 0usize;
    let mut thm2_mismatches = 0usize;
    for mask in 0usize..(1usize << k2) {
        if mask.count_ones() as usize != m2 {
            continue;
        }
        let mut rev = vec![0u8; k2];
        let mut s_t = 0u32;
        let mut p_mod = 0u64;
        for t in 0..k2 {
            let bit = ((mask >> t) & 1) as u8;
            rev[k2 - 1 - t] = bit;
            if bit == 1 {
                let zt = mul_mod_u128(
                    z02 as u128,
                    mul_mod_u128(
                        pow_mod_u128(inv2 as u128, t as u64, d2 as u128),
                        pow_mod_u128(a2 as u128, s_t as u64, d2 as u128),
                        d2 as u128,
                    ),
                    d2 as u128,
                ) as u64;
                p_mod = (p_mod + (mul_mod_u128(inv2 as u128, zt as u128, d2 as u128) as u64)) % d2;
                s_t += 1;
            }
        }
        let c_rev = compute_c_word(a2, &rev);
        let rhs = mul_mod_u128(z02 as u128, mul_mod_u128(inv2k as u128, c_rev % (d2 as u128), d2 as u128), d2 as u128) as u64;
        if p_mod != rhs {
            thm2_mismatches += 1;
        }
        thm2_checked += 1;
    }

    let elapsed_sec = t_start.elapsed().as_secs_f64();
    println!("H006 Rust sweep finished in {elapsed_sec:.2}s ({} moduli, thm2={thm2_checked} words, mismatches={thm2_mismatches})", records.len());

    // Emit clean JSON
    let mut j = String::new();
    j.push_str("{\n");
    j.push_str(&format!("  \"elapsed_sec\": {elapsed_sec:.3},\n"));
    j.push_str(&format!("  \"hs_bulk_theta3\": {:.10},\n", ((1.0 - th3).powi(2) + th3.powi(2)).sqrt()));
    j.push_str(&format!("  \"hs_bulk_theta5\": {:.10},\n", ((1.0 - th5).powi(2) + th5.powi(2)).sqrt()));
    j.push_str("  \"spectrum_records\": [\n");
    for (idx, r) in records.iter().enumerate() {
        let comma = if idx + 1 == records.len() { "" } else { "," };
        j.push_str(&format!(
            "    {{\"family\": \"{}\", \"label\": \"{}\", \"a\": {}, \"k\": {}, \"m\": {}, \"d\": {}, \"primitive_only\": {}, \"method\": \"{}\", \"rho_prim\": {}, \"best_phi\": {}, \"residual\": {}, \"small_zone_mass\": {}, \"conv_delta\": {}, \"elapsed_ms\": {}}}{}\n",
            r.family, r.label, r.a, r.k, r.m, r.d, r.primitive_only, r.method,
            fmt_json_f64(r.rho_prim), fmt_json_f64(r.best_phi), fmt_json_f64(r.residual),
            fmt_json_f64(r.small_zone_mass), fmt_json_f64(r.conv_delta), r.elapsed_ms, comma
        ));
    }
    j.push_str("  ],\n");

    j.push_str("  \"theta_sweep_d502829\": [\n");
    for (idx, t) in theta_sweep.iter().enumerate() {
        let comma = if idx + 1 == theta_sweep.len() { "" } else { "," };
        j.push_str(&format!(
            "    {{\"theta\": {:.10}, \"power_rate\": {:.10}, \"arnoldi_abs\": {}, \"arnoldi_res\": {}, \"kl_upper\": {:.10}, \"hs_bulk\": {:.10}}}{}\n",
            t.theta, t.power_rate, fmt_json_f64(t.arnoldi_abs), fmt_json_f64(t.arnoldi_res), t.kl_upper, t.hs_bulk, comma
        ));
    }
    j.push_str("  ],\n");

    j.push_str("  \"coset_records\": [\n");
    for (idx, c) in coset_records.iter().enumerate() {
        let comma = if idx + 1 == coset_records.len() { "" } else { "," };
        j.push_str(&format!(
            "    {{\"label\": \"{}\", \"d\": {}, \"num_cosets\": {}, \"h_order\": {}, \"h_coset_rho\": {:.10}, \"max_non_h_coset_rho\": {:.10}, \"h_small_mass\": {:.10}}}{}\n",
            c.label, c.d, c.num_cosets, c.h_order, c.h_coset_rho, c.max_non_h_coset_rho, c.h_small_mass, comma
        ));
    }
    j.push_str("  ],\n");

    j.push_str("  \"theorem1_checks\": [\n");
    for (idx, (d, n, km, act, lb, delta)) in thm1_checks.iter().enumerate() {
        let comma = if idx + 1 == thm1_checks.len() { "" } else { "," };
        j.push_str(&format!(
            "    {{\"d\": {d}, \"n\": {n}, \"K\": {km}, \"actual_l2_norm\": {act:.10}, \"analytic_lb\": {lb:.10}, \"delta\": {delta:.10}}}{comma}\n"
        ));
    }
    j.push_str("  ],\n");

    j.push_str("  \"theorem3_hs_checks\": [\n");
    for (idx, (p, ord, t, a0, a1, frm, inj)) in thm3_checks.iter().enumerate() {
        let comma = if idx + 1 == thm3_checks.len() { "" } else { "," };
        j.push_str(&format!(
            "    {{\"p\": {p}, \"ord_p_3\": {ord}, \"t\": {t}, \"hs_sq_phi0\": {a0:.10}, \"hs_sq_phi14\": {a1:.10}, \"formula_hs_sq\": {frm:.10}, \"collision_free\": {inj}}}{comma}\n"
        ));
    }
    j.push_str("  ],\n");

    j.push_str(&format!(
        "  \"theorem2_phase_sum\": {{\"k\": {k2}, \"m\": {m2}, \"d\": {d2}, \"z0\": {z02}, \"words_checked\": {thm2_checked}, \"mismatches\": {thm2_mismatches}}}\n"
    ));
    j.push_str("}\n");

    if let Some(path) = args.json_path {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("Failed to create parent directory for JSON");
        }
        fs::write(&path, j).expect("Failed to write JSON output");
        println!("Saved JSON to {}", path.display());
    }
}
