//! Module A (H012-a): Single-coset spine transfer, mod-q^2 dead shadows, and phi_c conjugacy.

use std::time::Instant;

use collatz_core::{mul_mod_u128, pow_mod_u128};

use crate::h012b::{exact_2d_disjoint_dp_gen, horner_1d_counts_gen, shell_metrics_gen};
use crate::math::{c_mod_u128, inv_pow2_mod_odd, lifting_val, m_star_mod, ord_mod, pow_u64, v0_table};

/// One level `r` row of the single-coset spine transfer solver.
#[derive(Clone, Debug)]
pub struct TransferRow {
    pub q: u64,
    pub c: i64,
    pub r: u32,
    pub d_q: u64,
    pub mass_err: f64,
    pub l_r: f64,
    pub delta_l_r: f64,
    pub l_ratio: f64,
    pub l_cross_diff: f64,
    pub d_kl_q: f64,
    pub delta_d_kl_q: f64,
    pub kl_floor: f64,
    pub kl_strict_ok: bool,
    pub m_r: f64,
    pub big_m_r: f64,
    pub alpha_eff: f64,
    pub m_star_mod: u64,
    pub f_m_star: f64,
}

/// Unified mod-`q^2` dead-shadow classification.
#[derive(Clone, Debug)]
pub struct ShadowInfo {
    pub q: u64,
    pub c: i64,
    pub d_q: u64,
    pub d0: Vec<u64>,
    pub d1: Vec<u64>,
    pub b2_size: usize,
    pub d1_count: usize,
    pub d1_d1_pairs: Vec<(u64, u64, u64)>,
    pub c1_in_d0: Vec<(u64, u64)>,
    pub b2_b2_pairs: Vec<(u64, u64, u64)>,
    pub triple_dead_chains: Vec<(u64, u64, u64, u64)>,
}

/// `phi_c` conjugacy diagnostics across `(3, 1), (3, -1), (3, 5), (3, 7)`.
#[derive(Clone, Debug)]
pub struct ConjugacyInfo {
    pub transfer_r8_max_diff: f64,
    pub transfer_r10_max_diff: f64,
    pub shell_max_diff: f64,
    pub dp2d_max_diff: f64,
    pub overall_max_diff: f64,
}

/// Full H012-a output bundle.
#[derive(Clone, Debug)]
pub struct H012aOutput {
    pub q3: Vec<TransferRow>,
    pub q5: Vec<TransferRow>,
    pub q7: Vec<TransferRow>,
    pub shadow_q3: ShadowInfo,
    pub shadow_q5: ShadowInfo,
    pub shadow_q7: ShadowInfo,
    pub conjugacy: ConjugacyInfo,
    pub peak_vec_bytes: usize,
    pub timing_ms: f64,
}

/// Solve `pi_r^{(q, c)}` on the single base coset `y == c (mod q)` for `r = 1..=max_r`.
///
/// Strictly maintains ONLY TWO `Vec<f64>` (`prev_coset` of length `q^{r-2}` and
/// `curr_coset` of length `q^{r-1}`), walking the coset backward using `inv_step = 2^{-d_q} mod q^r`.
/// Returns `(rows, peak_bytes_of_two_vecs)`.
pub fn solve_single_coset_transfer(q: u64, c: i64, max_r: u32) -> (Vec<TransferRow>, usize) {
    assert!(q >= 3 && (q & 1) == 1, "Expected odd q >= 3, got {q}");
    let d_q = ord_mod(2, q);
    assert_eq!(
        lifting_val(q, d_q),
        1,
        "Single-coset solver requires e_q = 1, violated for q={q}"
    );
    assert!(
        collatz_core::gcd_u128((c as i128).unsigned_abs(), q as u128) == 1,
        "Expected gcd(c, q) = 1, got (q={q}, c={c})"
    );

    let c_mod_q = c_mod_u128(c, q as u128) as u64;
    let v0_map = v0_table(q, c);
    let step_mul = 1u64 << d_q;
    let factor = 2.0f64.powi(-(d_q as i32));
    let ln_q = (q as f64).ln();
    let inv_ln_q = 1.0 / ln_q;
    let log2_q = (q as f64).log2();
    let kl_floor = 1.0 - 2.0 / log2_q;
    let double_sq_sum = ((4u128.pow(d_q as u32) - 1) as f64) / 3.0;
    let double_lin_sum = ((1u64 << d_q) - 1) as f64;
    let double_ent_shift = (0..d_q)
        .map(|j| (j * (1u64 << j)) as f64)
        .sum::<f64>()
        / log2_q;

    let q_usize = q as usize;
    let q_i64 = q as i64;
    let mut prev_coset = vec![1.0f64];
    let mut prev_l = 1.0f64;
    let mut prev_d_kl = 0.0f64;
    let mut peak_bytes = prev_coset.len() * std::mem::size_of::<f64>();
    let mut rows = Vec::with_capacity(max_r as usize);

    // Precomputed per-level lookup tables of length `q`
    let mut j_by_rem = vec![-1i32; q_usize];
    let mut inv2j_by_rem = vec![0u64; q_usize];
    let mut scale_by_rem = vec![0.0f64; q_usize];

    for r in 1..=max_r {
        let modulus = pow_u64(q, r);
        assert!(
            modulus <= 1_000_000_000,
            "modulus {modulus} exceeds u64 fast-mul bound 1e9 for q={q}, r={r}"
        );
        let prev_mod = pow_u64(q, r - 1);
        let n = prev_mod as usize;
        let inv_step = inv_pow2_mod_odd(d_q, modulus as u128) as u64;

        if r >= 2 {
            j_by_rem.fill(-1);
            inv2j_by_rem.fill(0);
            scale_by_rem.fill(0.0);
            for (ym, &v0) in v0_map.iter().enumerate() {
                if v0 < 0 {
                    continue;
                }
                let j = ((d_q as i32 - v0).rem_euclid(d_q as i32)) as u64;
                j_by_rem[ym] = j as i32;
                inv2j_by_rem[ym] = inv_pow2_mod_odd(j, prev_mod as u128) as u64;
                scale_by_rem[ym] = (1u64 << j) as f64;
            }
        }

        // Helper evaluating pi_{r-1}(c_0(yk)) without allocating any arrays.
        let eval_p_prev = |yk: u64, prev: &[f64]| -> f64 {
            assert!(d_q < 63, "d_q={d_q} exceeds safe shift bound in eval_p_prev");
            let num = (yk as i64)
                .checked_shl(d_q as u32)
                .and_then(|v| v.checked_sub(c))
                .expect("i64 overflow in eval_p_prev");
            debug_assert_eq!(num.rem_euclid(q_i64), 0);
            let mut c0 = num.div_euclid(q_i64);
            if r == 1 {
                return prev[0];
            }
            let pm_i64 = prev_mod as i64;
            c0 = c0.rem_euclid(pm_i64);
            let c0_u = c0 as u64;
            let rem = (c0_u % q) as usize;
            let j = j_by_rem[rem];
            if j < 0 {
                return 0.0;
            }
            let base = if j == 0 {
                c0_u
            } else {
                (c0_u * inv2j_by_rem[rem]) % prev_mod
            };
            debug_assert!(base >= c_mod_q && (base - c_mod_q).is_multiple_of(q));
            let idx = ((base - c_mod_q) / q) as usize;
            scale_by_rem[rem] * prev[idx]
        };

        // Step 1: Compute g_0 without storing `ys` or `a_k`.
        let g0 = if (n as u128) * (d_q as u128) < 700 {
            let mut y = c_mod_q;
            let mut g_acc = 0.0f64;
            for _ in 0..n {
                y = (y * inv_step) % modulus;
                let ak = factor * eval_p_prev(y, &prev_coset);
                g_acc = ak + factor * g_acc;
            }
            assert_eq!(y, c_mod_q, "Spine cycle failed to close for q={q}, r={r}");
            let denom = 1.0 - factor.powi(n as i32);
            g_acc / denom
        } else {
            // factor^200 <= 2^{-400} < 1e-120, well below f64 precision relative to any g_0.
            let warmup_w: u64 = 200;
            let start_mul = pow_mod_u128(step_mul as u128, warmup_w, modulus as u128) as u64;
            let mut y = ((c_mod_q as u128 * start_mul as u128) % modulus as u128) as u64;
            let mut g_acc = 0.0f64;
            for _ in 0..warmup_w {
                y = (y * inv_step) % modulus;
                let ak = factor * eval_p_prev(y, &prev_coset);
                g_acc = ak + factor * g_acc;
            }
            assert_eq!(y, c_mod_q, "Warmup walk failed to return to y_0 for q={q}, r={r}");
            g_acc
        };

        // Step 2: Allocate `curr_coset` (size q^{r-1}) and perform the single backward pass.
        let mut curr_coset = vec![0.0f64; n];
        let this_bytes = (prev_coset.len() + curr_coset.len()) * std::mem::size_of::<f64>();
        if this_bytes > peak_bytes {
            peak_bytes = this_bytes;
        }
        curr_coset[0] = g0;
        let p_prev_0 = eval_p_prev(c_mod_q, &prev_coset);

        let mut g_next = g0;
        let mut g_sq_sum = g0 * g0;
        let mut g_sum = g0;
        let mut g_min = g0;
        let mut g_max = g0;
        let mut ent_ln_sum = if g0 > 0.0 { g0 * g0.ln() } else { 0.0 };
        let mut cross_sum = 0.0f64;

        let mut y = c_mod_q;
        for _ in 1..n {
            y = (y * inv_step) % modulus;
            let p_prev = eval_p_prev(y, &prev_coset);
            let gk = factor * (p_prev + g_next);
            debug_assert!(y >= c_mod_q && (y - c_mod_q).is_multiple_of(q));
            curr_coset[((y - c_mod_q) / q) as usize] = gk;
            cross_sum += p_prev * g_next;
            g_sq_sum += gk * gk;
            g_sum += gk;
            if gk < g_min {
                g_min = gk;
            }
            if gk > g_max {
                g_max = gk;
            }
            if gk > 0.0 {
                ent_ln_sum += gk * gk.ln();
            }
            g_next = gk;
        }
        cross_sum += p_prev_0 * g_next;
        // Verify cycle closes cleanly on final backward step.
        debug_assert_eq!((y * inv_step) % modulus, c_mod_q);

        let mod_f = modulus as f64;
        let total_mass = double_lin_sum * g_sum;
        let l_r = mod_f * double_sq_sum * g_sq_sum;
        let l_ratio = l_r / prev_l;
        let l_cross_rhs = (2.0 * mod_f / 3.0) * cross_sum;
        let l_cross_diff = ((l_r - ((q as f64) / 3.0) * prev_l) - l_cross_rhs).abs();
        let h_q = -(double_lin_sum * (ent_ln_sum * inv_ln_q) + g_sum * double_ent_shift);
        let d_kl_q = (r as f64) - h_q;
        let delta_d_kl_q = d_kl_q - prev_d_kl;
        let m_r = mod_f * g_min;
        let big_m_r = mod_f * ((1u64 << (d_q - 1)) as f64) * g_max;
        let alpha_eff = -(m_r.ln() * inv_ln_q) / (r as f64);

        let m_star = m_star_mod(q, c, modulus as u128) as u64;
        let j_star = d_q - 1;
        let inv2_jstar = inv_pow2_mod_odd(j_star, modulus as u128) as u64;
        let base_star = mul_mod_u128(m_star as u128, inv2_jstar as u128, modulus as u128) as u64;
        let f_m_star = mod_f
            * ((1u64 << j_star) as f64)
            * curr_coset[((base_star - c_mod_q) / q) as usize];

        rows.push(TransferRow {
            q,
            c,
            r,
            d_q,
            mass_err: (total_mass - 1.0).abs(),
            l_r,
            delta_l_r: l_r - prev_l,
            l_ratio,
            l_cross_diff,
            d_kl_q,
            delta_d_kl_q,
            kl_floor,
            kl_strict_ok: delta_d_kl_q > kl_floor,
            m_r,
            big_m_r,
            alpha_eff,
            m_star_mod: m_star,
            f_m_star,
        });

        // Old `prev_coset` is dropped here before next iteration allocates.
        prev_coset = curr_coset;
        prev_l = l_r;
        prev_d_kl = d_kl_q;
    }

    (rows, peak_bytes)
}

/// Compute unified depth-0, depth-1, and depth-`<=2` dead-shadow sets mod `q^2`.
pub fn classify_mod_q2_shadows(q: u64, c: i64) -> ShadowInfo {
    let d_q = ord_mod(2, q);
    let v0_map = v0_table(q, c);
    let q_i64 = q as i64;
    let q2 = q * q;
    let q2_i64 = q2 as i64;
    let step_mul = 1i64 << d_q;
    let step_add = (c * (step_mul - 1)).div_euclid(q_i64);

    let mut d0 = Vec::new();
    let mut in_d0 = vec![false; q as usize];
    for y in 0..q {
        if v0_map[y as usize] < 0 {
            d0.push(y);
            in_d0[y as usize] = true;
        }
    }

    let mut d1 = Vec::new();
    let mut in_d1 = vec![false; q2 as usize];
    for y in 0..q2 {
        let ym = (y % q) as usize;
        let v0 = v0_map[ym];
        if v0 < 0 {
            continue;
        }
        let c0 = (((y as i64) << (v0 as u32)) - c).div_euclid(q_i64);
        let c0_mod_q = c0.rem_euclid(q_i64) as usize;
        if in_d0[c0_mod_q] {
            d1.push(y);
            in_d1[y as usize] = true;
        }
    }

    let mut in_b2 = vec![false; q2 as usize];
    let mut b2_size = 0usize;
    for z in 0..q2 {
        if in_d0[(z % q) as usize] || in_d1[z as usize] {
            in_b2[z as usize] = true;
            b2_size += 1;
        }
    }

    let mut d1_d1_pairs = Vec::new();
    let mut c1_in_d0 = Vec::new();
    let mut b2_b2_pairs = Vec::new();
    let mut triple_dead_chains = Vec::new();

    for &y in &d1 {
        let v0 = v0_map[(y % q) as usize] as u32;
        let c0 = (((y as i64) << v0) - c).div_euclid(q_i64);
        let c1 = (step_mul * c0 + step_add).rem_euclid(q2_i64) as u64;
        let c2 = (step_mul * (c1 as i64) + step_add).rem_euclid(q2_i64) as u64;
        let c3 = (step_mul * (c2 as i64) + step_add).rem_euclid(q2_i64) as u64;
        if in_d0[(c1 % q) as usize] {
            c1_in_d0.push((y, c1));
        }
        if in_d1[c1 as usize] && in_d1[c2 as usize] {
            d1_d1_pairs.push((y, c1, c2));
        }
        if in_b2[c1 as usize] && in_b2[c2 as usize] {
            b2_b2_pairs.push((y, c1, c2));
            if in_b2[c3 as usize] {
                triple_dead_chains.push((y, c1, c2, c3));
            }
        }
    }

    let d1_count = d1.len();
    ShadowInfo {
        q,
        c,
        d_q,
        d0,
        d1,
        b2_size,
        d1_count,
        d1_d1_pairs,
        c1_in_d0,
        b2_b2_pairs,
        triple_dead_chains,
    }
}

/// Verify `phi_c` conjugacy across `(3, 1), (3, -1), (3, 5), (3, 7)` up to `r = 10`.
pub fn verify_c_conjugacy() -> ConjugacyInfo {
    let cs = [-1i64, 5, 7];
    let (base_rows, _) = solve_single_coset_transfer(3, 1, 10);
    let mut transfer_r8_max_diff = 0.0f64;
    let mut transfer_r10_max_diff = 0.0f64;
    for &c in &cs {
        let (other_rows, _) = solve_single_coset_transfer(3, c, 10);
        for (rb, ro) in base_rows.iter().zip(other_rows.iter()) {
            let d = (rb.l_r - ro.l_r)
                .abs()
                .max((rb.d_kl_q - ro.d_kl_q).abs())
                .max((rb.m_r - ro.m_r).abs())
                .max((rb.big_m_r - ro.big_m_r).abs());
            if d > transfer_r10_max_diff {
                transfer_r10_max_diff = d;
            }
            if rb.r <= 8 && d > transfer_r8_max_diff {
                transfer_r8_max_diff = d;
            }
        }
    }

    let stat_dl: Vec<f64> = base_rows.iter().map(|r| r.delta_l_r).collect();
    let base_counts = horner_1d_counts_gen(3, 6, 12);
    let base_sh = shell_metrics_gen(3, 1, 6, 12, &base_counts, &stat_dl);
    let mut shell_max_diff = 0.0f64;
    for &c in &cs {
        let other_sh = shell_metrics_gen(3, c, 6, 12, &base_counts, &stat_dl);
        for (&a, &b) in base_sh.energies.iter().zip(other_sh.energies.iter()) {
            shell_max_diff = shell_max_diff.max((a - b).abs());
        }
    }

    let base_2d = exact_2d_disjoint_dp_gen(3, 1, 2, 4, 12, 24);
    let mut dp2d_max_diff = 0.0f64;
    for &c in &cs {
        let other_2d = exact_2d_disjoint_dp_gen(3, c, 2, 4, 12, 24);
        dp2d_max_diff = dp2d_max_diff
            .max((base_2d.tv_indep - other_2d.tv_indep).abs())
            .max((base_2d.c_l2 - other_2d.c_l2).abs());
    }

    let overall_max_diff = transfer_r10_max_diff
        .max(shell_max_diff)
        .max(dp2d_max_diff);

    ConjugacyInfo {
        transfer_r8_max_diff,
        transfer_r10_max_diff,
        shell_max_diff,
        dp2d_max_diff,
        overall_max_diff,
    }
}

/// Run full sequential H012-a sweep dropping each `q`'s arrays before the next starts.
pub fn run_h012a() -> H012aOutput {
    let t0 = Instant::now();
    let (q3, peak3) = solve_single_coset_transfer(3, 1, 18);
    let (q5, peak5) = solve_single_coset_transfer(5, 1, 12);
    let (q7, peak7) = solve_single_coset_transfer(7, 1, 10);
    let shadow_q3 = classify_mod_q2_shadows(3, 1);
    let shadow_q5 = classify_mod_q2_shadows(5, 1);
    let shadow_q7 = classify_mod_q2_shadows(7, 1);
    let conjugacy = verify_c_conjugacy();
    let peak_vec_bytes = peak3.max(peak5).max(peak7);
    let timing_ms = t0.elapsed().as_secs_f64() * 1000.0;

    H012aOutput {
        q3,
        q5,
        q7,
        shadow_q3,
        shadow_q5,
        shadow_q7,
        conjugacy,
        peak_vec_bytes,
        timing_ms,
    }
}
