//! Track B native Rust scaler for H012 (zero external dependencies).

mod h012a;
mod h012b;
mod h012c;
mod json;
mod math;

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use h012a::{ConjugacyInfo, H012aOutput, ShadowInfo, TransferRow};
use h012b::{DecouplingBlock, Dp2dRow, H012bOutput, ShellRow};
use h012c::{H012cA1TailOutput, H012cOutput, IntRootRow, RootSeries};
use json::{
    fmt_f64, fmt_f64_array, fmt_opt_f64, fmt_pair_array, fmt_quad_array, fmt_triple_array,
    fmt_u128_array, fmt_u64_array, json_str,
};

fn write_transfer_rows(out: &mut String, rows: &[TransferRow]) {
    out.push('[');
    for (i, r) in rows.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"q\":{},\"c\":{},\"r\":{},\"d_q\":{},\"mass_err\":{},\"L_r\":{},\"delta_L_r\":{},\"L_ratio\":{},\"L_cross_diff\":{},\"D_KL_q\":{},\"delta_D_KL_q\":{},\"kl_floor\":{},\"kl_strict_ok\":{},\"m_r\":{},\"M_r\":{},\"alpha_eff\":{},\"m_star_mod\":{},\"f_m_star\":{}}}",
            r.q,
            r.c,
            r.r,
            r.d_q,
            fmt_f64(r.mass_err),
            fmt_f64(r.l_r),
            fmt_f64(r.delta_l_r),
            fmt_f64(r.l_ratio),
            fmt_f64(r.l_cross_diff),
            fmt_f64(r.d_kl_q),
            fmt_f64(r.delta_d_kl_q),
            fmt_f64(r.kl_floor),
            r.kl_strict_ok,
            fmt_f64(r.m_r),
            fmt_f64(r.big_m_r),
            fmt_f64(r.alpha_eff),
            r.m_star_mod,
            fmt_f64(r.f_m_star),
        );
    }
    out.push(']');
}

fn write_shadow(out: &mut String, sh: &ShadowInfo) {
    let _ = write!(
        out,
        "{{\"q\":{},\"c\":{},\"d_q\":{},\"D0\":{},\"D1\":{},\"B2_size\":{},\"d1_count\":{},\"d1_d1_pairs\":{},\"c1_in_d0\":{},\"b2_b2_pairs\":{},\"triple_dead_chains\":{}}}",
        sh.q,
        sh.c,
        sh.d_q,
        fmt_u64_array(&sh.d0),
        fmt_u64_array(&sh.d1),
        sh.b2_size,
        sh.d1_count,
        fmt_triple_array(&sh.d1_d1_pairs),
        fmt_pair_array(&sh.c1_in_d0),
        fmt_triple_array(&sh.b2_b2_pairs),
        fmt_quad_array(&sh.triple_dead_chains),
    );
}

fn write_conjugacy(out: &mut String, conj: &ConjugacyInfo) {
    let _ = write!(
        out,
        "{{\"transfer_r8_max_diff\":{},\"transfer_r10_max_diff\":{},\"shell_max_diff\":{},\"dp2d_max_diff\":{},\"overall_max_diff\":{}}}",
        fmt_f64(conj.transfer_r8_max_diff),
        fmt_f64(conj.transfer_r10_max_diff),
        fmt_f64(conj.shell_max_diff),
        fmt_f64(conj.dp2d_max_diff),
        fmt_f64(conj.overall_max_diff),
    );
}

fn write_shells(out: &mut String, rows: &[ShellRow]) {
    out.push('[');
    for (i, r) in rows.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"q\":{},\"c\":{},\"s\":{},\"V\":{},\"total\":{},\"E\":{},\"shot_sm1\":{},\"shot_s\":{},\"rebound_top\":{},\"cutoff_sm1\":{},\"shot_ratio_sm1\":{}}}",
            r.q,
            r.c,
            r.s,
            r.v_total,
            r.total,
            fmt_f64_array(&r.energies),
            fmt_f64(r.shot_sm1),
            fmt_f64(r.shot_s),
            fmt_f64(r.rebound_top),
            fmt_f64(r.cutoff_sm1),
            fmt_f64(r.shot_ratio_sm1),
        );
    }
    out.push(']');
}

fn write_dp2d_row(out: &mut String, r: &Dp2dRow) {
    let _ = write!(
        out,
        "{{\"q\":{},\"c\":{},\"r\":{},\"K\":{},\"s\":{},\"V\":{},\"mode\":{},\"TV_indep\":{},\"C_L2\":{},\"s_TV\":{},\"s2_C_L2\":{}}}",
        r.q,
        r.c,
        r.r,
        r.k_bits,
        r.s,
        r.v_total,
        json_str(r.mode),
        fmt_f64(r.tv_indep),
        fmt_f64(r.c_l2),
        fmt_f64(r.s_tv),
        fmt_f64(r.s2_c_l2),
    );
}

fn write_decoupling(out: &mut String, blocks: &[DecouplingBlock]) {
    out.push('[');
    for (i, b) in blocks.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"q\":{},\"alpha\":{},\"r\":{},\"K\":{},\"slope_TV\":{},\"slope_C_L2\":{},\"s_TV_variation\":{},\"overlap_s\":{},\"overlap_jump\":{},\"overlap_row\":",
            b.q,
            b.alpha,
            b.r,
            b.k_bits,
            fmt_f64(b.slope_tv),
            fmt_f64(b.slope_c_l2),
            fmt_f64(b.s_tv_variation),
            b.overlap_s,
            fmt_f64(b.overlap_jump),
        );
        write_dp2d_row(out, &b.overlap_row);
        out.push_str(",\"tail_rows\":[");
        for (j, tr) in b.tail_rows.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            write_dp2d_row(out, tr);
        }
        out.push_str("]}");
    }
    out.push(']');
}

fn write_int_root_rows(out: &mut String, rows: &[IntRootRow]) {
    for (j, r) in rows.iter().enumerate() {
        if j > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"q\":{},\"c\":{},\"root\":{},\"s\":{},\"V\":{},\"active_exp\":{},\"N_mod\":{},\"N_pos\":{},\"N_prim\":{},\"ratio\":{},\"leak_frac\":{},\"mod32_all\":{},\"mod32_prim\":{},\"chi2_all\":{},\"chi2_prim\":{}}}",
            r.q,
            r.c,
            r.root,
            r.s,
            r.v_total,
            fmt_f64(r.active_exp),
            r.n_mod,
            r.n_pos,
            r.n_prim,
            fmt_f64(r.ratio),
            fmt_f64(r.leak_frac),
            fmt_u128_array(&r.mod32_all),
            fmt_u128_array(&r.mod32_prim),
            fmt_opt_f64(r.chi2_all),
            fmt_opt_f64(r.chi2_prim),
        );
    }
}

fn write_roots_map(out: &mut String, series: &[(String, RootSeries)]) {
    out.push('{');
    for (i, (label, data)) in series.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&json_str(label));
        out.push_str(":[");
        match data {
            RootSeries::Integer(rows) => write_int_root_rows(out, rows),
            RootSeries::Modular(rows) => {
                for (j, r) in rows.iter().enumerate() {
                    if j > 0 {
                        out.push(',');
                    }
                    let _ = write!(
                        out,
                        "{{\"q\":{},\"s\":{},\"V\":{},\"N_mod\":{},\"active_exp\":{},\"ratio\":{}}}",
                        r.q,
                        r.s,
                        r.v_total,
                        r.n_mod,
                        fmt_f64(r.active_exp),
                        fmt_f64(r.ratio),
                    );
                }
            }
        }
        out.push(']');
    }
    out.push('}');
}

struct RunOutputs<'a> {
    a: Option<&'a H012aOutput>,
    b: Option<&'a H012bOutput>,
    c: Option<&'a H012cOutput>,
    tail: Option<&'a H012cA1TailOutput>,
}

fn serialize_json(
    mode: &str,
    threads: usize,
    total_ms: f64,
    est_peak_bytes: usize,
    outs: &RunOutputs<'_>,
) -> String {
    let a_opt = outs.a;
    let b_opt = outs.b;
    let c_opt = outs.c;
    let tail_opt = outs.tail;
    let mut out = String::with_capacity(256 * 1024);
    let _ = write!(
        out,
        "{{\"mode\":{},\"threads\":{},\"est_peak_bytes\":{},\"timing_ms\":{{\"h012a\":{},\"h012b\":{},\"h012c\":{},\"total\":{}}}",
        json_str(mode),
        threads,
        est_peak_bytes,
        fmt_f64(a_opt.map_or(0.0, |a| a.timing_ms)),
        fmt_f64(b_opt.map_or(0.0, |b| b.timing_ms)),
        fmt_f64(c_opt.map_or(0.0, |c| c.timing_ms)),
        fmt_f64(total_ms),
    );

    if let Some(a) = a_opt {
        out.push_str(",\"h012a\":{\"transfer\":{\"q3\":");
        write_transfer_rows(&mut out, &a.q3);
        out.push_str(",\"q5\":");
        write_transfer_rows(&mut out, &a.q5);
        out.push_str(",\"q7\":");
        write_transfer_rows(&mut out, &a.q7);
        out.push_str("},\"shadows\":{\"q3\":");
        write_shadow(&mut out, &a.shadow_q3);
        out.push_str(",\"q5\":");
        write_shadow(&mut out, &a.shadow_q5);
        out.push_str(",\"q7\":");
        write_shadow(&mut out, &a.shadow_q7);
        out.push_str("},\"conjugacy_err\":");
        write_conjugacy(&mut out, &a.conjugacy);
        out.push('}');
    }

    if let Some(b) = b_opt {
        out.push_str(",\"h012b\":{\"shells\":{\"q3\":");
        write_shells(&mut out, &b.shells_q3);
        out.push_str(",\"q5\":");
        write_shells(&mut out, &b.shells_q5);
        out.push_str(",\"q7\":");
        write_shells(&mut out, &b.shells_q7);
        out.push_str("},\"decoupling_2d\":");
        write_decoupling(&mut out, &b.decoupling_2d);
        out.push_str(",\"stationary_delta_L\":{\"q3\":");
        out.push_str(&fmt_f64_array(&b.stat_dl_q3));
        out.push_str(",\"q5\":");
        out.push_str(&fmt_f64_array(&b.stat_dl_q5));
        out.push_str(",\"q7\":");
        out.push_str(&fmt_f64_array(&b.stat_dl_q7));
        out.push_str("}}");
    }

    if let Some(c) = c_opt {
        out.push_str(",\"h012c\":{");
        if let Some(a) = a_opt {
            out.push_str("\"conjugacy\":");
            write_conjugacy(&mut out, &a.conjugacy);
            out.push(',');
        }
        out.push_str("\"roots_q3\":");
        write_roots_map(&mut out, &c.roots_q3);
        out.push_str(",\"roots_q5\":");
        write_roots_map(&mut out, &c.roots_q5);
        out.push_str(",\"roots_q7\":");
        write_roots_map(&mut out, &c.roots_q7);
        out.push('}');
    }

    if let Some(t) = tail_opt {
        let _ = write!(
            out,
            ",\"h012c_a1_tail\":{{\"s_min\":{},\"s_max\":{},\"timing_ms\":{},\"rows\":[",
            t.s_min,
            t.s_max,
            fmt_f64(t.timing_ms),
        );
        write_int_root_rows(&mut out, &t.rows);
        out.push_str("]}");
    }

    out.push('}');
    out
}

fn parse_args() -> (String, usize, Option<PathBuf>) {
    let args: Vec<String> = std::env::args().collect();
    let mut mode = "all".to_string();
    let mut threads = 8usize;
    let mut json_out = None;

    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" => {
                i += 1;
                assert!(i < args.len(), "Missing value for --mode");
                mode = args[i].clone();
            }
            "--threads" => {
                i += 1;
                assert!(i < args.len(), "Missing value for --threads");
                threads = args[i].parse().expect("Invalid integer for --threads");
            }
            "--json-out" => {
                i += 1;
                assert!(i < args.len(), "Missing value for --json-out");
                json_out = Some(PathBuf::from(&args[i]));
            }
            other => {
                panic!("Unknown argument: {other} (expected --mode, --threads, --json-out)");
            }
        }
        i += 1;
    }
    assert!(
        matches!(mode.as_str(), "all" | "a" | "b" | "c" | "h012c_a1_tail"),
        "Invalid --mode {mode} (expected all|a|b|c|h012c_a1_tail)"
    );
    assert!(
        (1..=8).contains(&threads),
        "Workflow cap requires 1 <= --threads <= 8, got {threads}"
    );
    (mode, threads, json_out)
}

fn main() {
    let (mode, threads, json_out) = parse_args();
    let t_start = Instant::now();

    let a_out = if mode == "all" || mode == "a" {
        let a = h012a::run_h012a();
        let q3_top = a.q3.last().unwrap();
        let q5_top = a.q5.last().unwrap();
        let q7_top = a.q7.last().unwrap();
        println!(
            "[h012a] {:.1} ms | peak_vecs={:.1} MiB | conj_r10={:.2e}",
            a.timing_ms,
            (a.peak_vec_bytes as f64) / (1024.0 * 1024.0),
            a.conjugacy.transfer_r10_max_diff,
        );
        for top in [q3_top, q5_top, q7_top] {
            println!(
                "  q={} r={} L={:.4} ratio={:.5} dD_KL={:.5} (floor {:.5}) alpha_eff={:.4} mass_err={:.2e}",
                top.q, top.r, top.l_r, top.l_ratio, top.delta_d_kl_q, top.kl_floor, top.alpha_eff, top.mass_err
            );
        }
        Some(a)
    } else {
        None
    };

    let b_out = if mode == "all" || mode == "b" {
        let (dl3, dl5, dl7) = if let Some(ref a) = a_out {
            (
                a.q3.iter().map(|r| r.delta_l_r).collect::<Vec<_>>(),
                a.q5.iter().map(|r| r.delta_l_r).collect::<Vec<_>>(),
                a.q7.iter().map(|r| r.delta_l_r).collect::<Vec<_>>(),
            )
        } else {
            let (r3, _) = h012a::solve_single_coset_transfer(3, 1, 10);
            let (r5, _) = h012a::solve_single_coset_transfer(5, 1, 8);
            let (r7, _) = h012a::solve_single_coset_transfer(7, 1, 6);
            (
                r3.iter().map(|r| r.delta_l_r).collect(),
                r5.iter().map(|r| r.delta_l_r).collect(),
                r7.iter().map(|r| r.delta_l_r).collect(),
            )
        };
        let b = h012b::run_h012b(&dl3, &dl5, &dl7);
        println!(
            "[h012b] {:.1} ms | peak_vecs={:.1} MiB | 2d_blocks={}",
            b.timing_ms,
            (b.peak_vec_bytes as f64) / (1024.0 * 1024.0),
            b.decoupling_2d.len(),
        );
        for rows in [&b.shells_q3, &b.shells_q5, &b.shells_q7] {
            let top = rows.last().unwrap();
            println!(
                "  shell q={} s={} V={} total={} rebound={:.3}x cutoff={:.4} shot_ratio={:.3}",
                top.q, top.s, top.v_total, top.total, top.rebound_top, top.cutoff_sm1, top.shot_ratio_sm1
            );
        }
        Some(b)
    } else {
        None
    };

    let c_out = if mode == "all" || mode == "c" {
        let c = h012c::run_h012c(threads);
        println!(
            "[h012c] {:.1} ms | threads={} | q3_anchors={} q5_series={} q7_series={}",
            c.timing_ms,
            threads,
            c.roots_q3.len(),
            c.roots_q5.len(),
            c.roots_q7.len(),
        );
        Some(c)
    } else {
        None
    };

    let tail_out = if mode == "h012c_a1_tail" {
        let t = h012c::run_h012c_a1_tail(threads);
        let top = t.rows.last().unwrap();
        println!(
            "[h012c_a1_tail] {:.1} ms | threads={} | s={}..{} | top s={} N_mod={} N_prim={} chi2_prim={}",
            t.timing_ms,
            threads,
            t.s_min,
            t.s_max,
            top.s,
            top.n_mod,
            top.n_prim,
            fmt_opt_f64(top.chi2_prim),
        );
        Some(t)
    } else {
        None
    };

    let total_ms = t_start.elapsed().as_secs_f64() * 1000.0;
    let est_peak_bytes = a_out
        .as_ref()
        .map_or(0, |a| a.peak_vec_bytes)
        .max(b_out.as_ref().map_or(0, |b| b.peak_vec_bytes));

    if let Some(path) = json_out {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).expect("Failed to create JSON output directory");
            }
        }
        let payload = serialize_json(
            &mode,
            threads,
            total_ms,
            est_peak_bytes,
            &RunOutputs {
                a: a_out.as_ref(),
                b: b_out.as_ref(),
                c: c_out.as_ref(),
                tail: tail_out.as_ref(),
            },
        );
        fs::write(&path, payload).expect("Failed to write JSON output");
        println!("[json] saved {} | total={:.1} ms", path.display(), total_ms);
    } else {
        println!("[done] total={:.1} ms", total_ms);
    }
}

#[cfg(test)]
mod tests {
    use crate::h012a::{classify_mod_q2_shadows, solve_single_coset_transfer};
    use crate::h012b::{
        exact_2d_disjoint_dp_gen, exact_2d_overlap_dp_gen, horner_1d_counts_gen, shell_metrics_gen,
    };
    use crate::h012c::{enum_integer_root_dfs, enum_modular_root_dfs, forward_syracuse_a1_sweep};
    use crate::math::{
        chi2_odd_mod32, comb_u128, inv_mod_u128, lifting_val, m_star_mod, ord_mod, pow_u128,
    };

    #[test]
    fn test_math_primitives_and_large_m_star() {
        assert_eq!(ord_mod(2, 3), 2);
        assert_eq!(ord_mod(2, 5), 4);
        assert_eq!(ord_mod(2, 7), 3);
        assert_eq!(lifting_val(3, 2), 1);
        assert_eq!(lifting_val(5, 4), 1);
        assert_eq!(lifting_val(7, 3), 1);

        // Verify m_* = c / (2 - q) satisfies (2 - q) * m_* == c (mod q^s) at top scaling exponents.
        let mod5_28 = pow_u128(5, 28);
        let ms5 = m_star_mod(5, 1, mod5_28);
        assert_eq!((mod5_28 - collatz_core::mul_mod_u128(3, ms5, mod5_28)) % mod5_28, 1);

        let mod7_22 = pow_u128(7, 22);
        let ms7 = m_star_mod(7, 1, mod7_22);
        assert_eq!((mod7_22 - collatz_core::mul_mod_u128(5, ms7, mod7_22)) % mod7_22, 1);

        // Check inv_mod_u128 across values > 2^64.
        let inv3 = inv_mod_u128(3, mod5_28);
        assert_eq!(collatz_core::mul_mod_u128(3, inv3, mod5_28), 1);

        // Exact overflow-safe binomials at H012-b/c upper bounds.
        assert_eq!(comb_u128(0, 0), 1);
        assert_eq!(comb_u128(19, 9), 92_378);
        assert_eq!(comb_u128(23, 7), 245_157);
        assert_eq!(comb_u128(23, 5), 33_649);
        assert_eq!(comb_u128(119, 29), 4_243_634_690_199_352_227_365_018_524u128);
        assert_eq!(chi2_odd_mod32(&[0; 16]), None);
        assert_eq!(chi2_odd_mod32(&[10; 16]), Some(0.0));
    }

    #[test]
    fn test_h012a_exact_r1_and_warmup_agreement() {
        // Check exact r=1 closed forms:
        // q=3, c=1, r=1: active coset has y=1,2; g_0 = (1/4)/(1-1/4) = 1/3; pi(1)=1/3, pi(2)=2/3.
        // L_1 = 3*(1/9 + 4/9) = 5/3.
        let (rows3, _) = solve_single_coset_transfer(3, 1, 8);
        assert!((rows3[0].l_r - 5.0 / 3.0).abs() < 1e-14);
        assert!(rows3[0].mass_err < 1e-14);
        for row in &rows3 {
            assert!(row.mass_err < 1e-13, "q=3 r={} mass_err={}", row.r, row.mass_err);
            assert!(
                row.l_cross_diff < 1e-12,
                "q=3 r={} cross_diff={}",
                row.r,
                row.l_cross_diff
            );
            assert!(row.kl_strict_ok);
        }
        // Check warmup branch (q=3, r=7 has n*d_q = 729*2 = 1458 >= 700).
        // Verify L_r cross identity and mass conservation hold to < 1e-12.
        assert!(rows3[6].mass_err < 1e-13);
        assert!(rows3[6].l_cross_diff < 1e-12);

        // q=5, r=1..=5 (r=4 has n*d_q = 125*4 = 500 < 700; r=5 has 625*4 = 2500 >= 700).
        let (rows5, _) = solve_single_coset_transfer(5, 1, 5);
        assert!((rows5[0].l_r - 85.0 / 45.0).abs() < 1e-14); // 5 * 85 / 15^2 = 425 / 225 = 17/9
        for row in &rows5 {
            assert!(row.mass_err < 1e-13);
            assert!(row.l_cross_diff < 1e-12);
            assert!(row.kl_strict_ok);
        }

        // q=7, r=1..=5 (r=4 has 343*3 = 1029 >= 700).
        let (rows7, _) = solve_single_coset_transfer(7, 1, 5);
        assert!((rows7[0].l_r - 3.0).abs() < 1e-14); // 7 * 21 / 7^2 = 3.0
        for row in &rows7 {
            assert!(row.mass_err < 1e-13);
            assert!(row.l_cross_diff < 1e-12);
            assert!(row.kl_strict_ok);
        }
    }

    #[test]
    fn test_h012a_conjugacy_and_shadows() {
        let (b, _) = solve_single_coset_transfer(3, 1, 7);
        for &c in &[-1i64, 5, 7] {
            let (o, _) = solve_single_coset_transfer(3, c, 7);
            for (rb, ro) in b.iter().zip(o.iter()) {
                assert!((rb.l_r - ro.l_r).abs() < 1e-13);
                assert!((rb.d_kl_q - ro.d_kl_q).abs() < 1e-13);
                assert!((rb.m_r - ro.m_r).abs() < 1e-13);
                assert!((rb.big_m_r - ro.big_m_r).abs() < 1e-13);
            }
        }

        let s3 = classify_mod_q2_shadows(3, 1);
        assert_eq!(s3.d0, vec![0]);
        assert_eq!(s3.d1_count, 2);
        assert!(s3.d1_d1_pairs.is_empty());
        assert!(s3.c1_in_d0.is_empty());
        assert!(s3.b2_b2_pairs.is_empty());

        let s5 = classify_mod_q2_shadows(5, 1);
        assert_eq!(s5.d0, vec![0]);
        assert_eq!(s5.d1_count, 4);
        assert_eq!(s5.d1_d1_pairs.len(), 2);
        assert!(s5.c1_in_d0.is_empty());
        assert_eq!(s5.b2_b2_pairs.len(), 2);

        let s7 = classify_mod_q2_shadows(7, 1);
        assert_eq!(s7.d0, vec![0, 3, 5, 6]);
        assert_eq!(s7.d1_count, 12);
        assert!(s7.d1_d1_pairs.is_empty());
        assert_eq!(s7.c1_in_d0.len(), 6);
        assert_eq!(s7.b2_b2_pairs.len(), 5);
        assert!(!s7.triple_dead_chains.is_empty());
    }

    #[test]
    fn test_h012b_shells_and_2d_dp_consistency() {
        // Cross-check 2D disjoint DP against full 2D overlap DP when disjoint holds.
        for &q in &[3u64, 5, 7] {
            let (r, k_bits, s, v) = (2u32, 4u32, 7u32, 14u32);
            let dj = exact_2d_disjoint_dp_gen(q, 1, r, k_bits, s, v);
            let ov = exact_2d_overlap_dp_gen(q, 1, r, k_bits, s, v);
            assert!((dj.tv_indep - ov.tv_indep).abs() < 1e-14);
            assert!((dj.c_l2 - ov.c_l2).abs() < 1e-14);
        }

        // c-conjugacy for 2D DP.
        let base_2d = exact_2d_disjoint_dp_gen(3, 1, 2, 4, 10, 20);
        for &c in &[-1i64, 5, 7] {
            let other = exact_2d_disjoint_dp_gen(3, c, 2, 4, 10, 20);
            assert!((base_2d.tv_indep - other.tv_indep).abs() < 1e-14);
            assert!((base_2d.c_l2 - other.c_l2).abs() < 1e-14);
        }

        // Shell DP sum check & energy conservation.
        let (rows3, _) = solve_single_coset_transfer(3, 1, 6);
        let dl3: Vec<f64> = rows3.iter().map(|r| r.delta_l_r).collect();
        let cnt = horner_1d_counts_gen(3, 5, 10);
        let sh = shell_metrics_gen(3, 1, 5, 10, &cnt, &dl3);
        assert_eq!(sh.total, comb_u128(9, 4));
        assert_eq!(sh.energies.len(), 5);
        assert!(sh.energies.iter().all(|&e| e.is_finite() && e >= -1e-15));
    }

    #[test]
    fn test_h012c_integer_vs_modular_and_negative_roots() {
        // Exact agreement between integer DFS and modular DFS for 3n+1 a=1, 3n+1 a=-1, 3n-1 a=5.
        for &(q, c, root, s, v) in &[
            (3u64, 1i64, 1i128, 8u32, 16u32),
            (3, 1, -1, 8, 16),
            (3, -1, 5, 8, 16),
            (5, 1, 1, 6, 18),
            (7, 1, 1, 6, 24),
        ] {
            let int_row = enum_integer_root_dfs(q, c, root, s, v, &[root]);
            let mod_qs = pow_u128(q as u128, s);
            let root_mod = if root >= 0 {
                (root as u128) % mod_qs
            } else {
                mod_qs - (root.unsigned_abs() % mod_qs)
            };
            let mod_cnt = enum_modular_root_dfs(q, c, root_mod, s, v);
            assert_eq!(int_row.n_mod, mod_cnt, "q={q} c={c} root={root} s={s}");
        }

        // Sharp positivity boundary: 3n+5 a=1 has sign leakage; 3n+1 a=1 has zero leakage.
        let pos_ok = enum_integer_root_dfs(3, 1, 1, 12, 24, &[1]);
        assert_eq!(pos_ok.n_mod, pos_ok.n_pos);
        assert_eq!(pos_ok.leak_frac, 0.0);

        let leak = enum_integer_root_dfs(3, 5, 1, 12, 24, &[1]);
        assert!(leak.n_pos < leak.n_mod);
        assert!(leak.leak_frac > 0.0);
        assert_eq!(leak.mod32_all.iter().sum::<u128>(), leak.n_mod);
        assert_eq!(leak.mod32_prim.iter().sum::<u128>(), leak.n_prim);
    }

    #[test]
    fn test_h012c_a1_forward_vs_inverse_dfs() {
        let rows = forward_syracuse_a1_sweep(18, 30, 4);
        assert_eq!(rows.len(), 13);
        for fwd in rows {
            let inv = enum_integer_root_dfs(3, 1, 1, fwd.s, 2 * fwd.s, &[1]);
            assert_eq!(fwd.n_mod, inv.n_mod, "s={}", fwd.s);
            assert_eq!(fwd.n_pos, inv.n_pos, "s={}", fwd.s);
            assert_eq!(fwd.n_prim, inv.n_prim, "s={}", fwd.s);
            assert_eq!(fwd.mod32_all, inv.mod32_all, "s={}", fwd.s);
            assert_eq!(fwd.mod32_prim, inv.mod32_prim, "s={}", fwd.s);
            assert_eq!(fwd.chi2_all, inv.chi2_all, "s={}", fwd.s);
            assert_eq!(fwd.chi2_prim, inv.chi2_prim, "s={}", fwd.s);
        }
    }
}
