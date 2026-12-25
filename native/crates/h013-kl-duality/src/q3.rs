//! Fast spine-order `q = 3` nonlinear Perron-Frobenius & `H010` bridge solver (`k = 2..14`).

use std::thread;
use std::time::Instant;

use collatz_core::{pow3_u64, pow_mod_u128};

use crate::math::{
    pearson_log_neumaier, phi_balance, spearman_exact, v3_u64, NeumaierSum, ALPHA_3,
};

const PARALLEL_THRESHOLD: usize = 32_768;

/// Precomputed spine-order branch structure for `q = 3` at level `k >= 2`.
///
/// In spine order `i = 0..N-1` (`m_i = 2 * 4^i mod 3^k`):
/// - `i % 3 == 0` <=> `m_i == 2 (mod 9)` (target index `btgt2[i / 3]` in level `k-1` spine)
/// - `i % 3 == 1` <=> `m_i == 8 (mod 9)` (target index `btgt8[i / 3]` in level `k-1` spine)
/// - `i % 3 == 2` <=> `m_i == 5 (mod 9)` (dead leaf, branch weight 0)
/// - Fiber of `s in 0..N_prev` is `{s, s + N_prev, s + 2 * N_prev}`.
pub struct Q3SpineLevel {
    pub k: u32,
    pub m_mod: u64,
    pub n: usize,
    pub n_prev: usize,
    pub pos_m1: usize,
    pub btgt2: Vec<u32>,
    pub btgt8: Vec<u32>,
}

impl Q3SpineLevel {
    /// Build spine-order branch targets in `O(3^(k-1))` with exact `u128` modular arithmetic.
    pub fn build(k: u32) -> Self {
        assert!(k >= 2, "q = 3 KL level requires k >= 2");
        let m_mod = pow3_u64(k);
        let m_prev = pow3_u64(k - 1);
        let n = usize::try_from(m_prev).expect("3^(k-1) exceeds usize");
        let n_prev = n / 3;

        // Map residue idx `(m_prev - 2) / 3` -> spine position `s` at level `k - 1`.
        let mut pos_prev = vec![0u32; n_prev];
        let mut cur_prev = 2u128 % (m_prev as u128);
        for s in 0..n_prev {
            debug_assert_eq!(cur_prev % 3, 2);
            pos_prev[((cur_prev - 2) / 3) as usize] = s as u32;
            cur_prev = (cur_prev * 4) % (m_prev as u128);
        }
        debug_assert_eq!(cur_prev, 2u128 % (m_prev as u128));

        let mut btgt2 = vec![0u32; n_prev];
        let mut btgt8 = vec![0u32; n_prev];
        let mut pos_m1 = usize::MAX;

        let m_u128 = m_mod as u128;
        let m_prev_u128 = m_prev as u128;
        let mut cur = 2u128;
        for i in 0..n {
            if cur == m_u128 - 1 {
                pos_m1 = i;
            }
            match i % 3 {
                0 => {
                    debug_assert_eq!(cur % 9, 2);
                    let r_prev = ((4 * cur - 2) / 3) % m_prev_u128;
                    debug_assert_eq!(r_prev % 3, 2);
                    btgt2[i / 3] = pos_prev[((r_prev - 2) / 3) as usize];
                }
                1 => {
                    debug_assert_eq!(cur % 9, 8);
                    let r_prev = ((2 * cur - 1) / 3) % m_prev_u128;
                    debug_assert_eq!(r_prev % 3, 2);
                    btgt8[i / 3] = pos_prev[((r_prev - 2) / 3) as usize];
                }
                _ => {
                    debug_assert_eq!(cur % 9, 5);
                }
            }
            cur = (cur * 4) % m_u128;
        }
        assert_eq!(cur, 2u128, "Level k={k} spine did not close at N={n}");
        assert_ne!(pos_m1, usize::MAX, "m = -1 not found on spine for k={k}");

        Self {
            k,
            m_mod,
            n,
            n_prev,
            pos_m1,
            btgt2,
            btgt8,
        }
    }

    /// Reconstruct residue `m_i = 2 * 4^i mod 3^k` for a spine index `i`.
    #[inline]
    pub fn residue_at(&self, spine_idx: usize) -> u64 {
        let p = pow_mod_u128(4, spine_idx as u64, self.m_mod as u128);
        ((2 * p) % (self.m_mod as u128)) as u64
    }
}

/// Compute `H010` stationary density `rho_k` (mean 1) on `[3^k]` in spine order from `prev_rho`.
pub fn solve_h010_rho_step(level: &Q3SpineLevel, prev_rho: &[f64]) -> Vec<f64> {
    assert_eq!(prev_rho.len(), level.n_prev);
    let n = level.n;
    let n_prev = level.n_prev;
    let btgt2 = &level.btgt2;
    let btgt8 = &level.btgt8;
    let mut y = vec![0.0_f64; n];

    // Exact 2-pass for small N where 0.25^N > 1e-18; single-pass exact boundary seed for large N.
    if n < 64 {
        let mut acc = 0.0_f64;
        for t in (0..n_prev).rev() {
            let base = 3 * t;
            acc *= 0.25;
            y[base + 2] = acc;
            acc = 1.5 * prev_rho[btgt8[t] as usize] + 0.25 * acc;
            y[base + 1] = acc;
            acc = 0.75 * prev_rho[btgt2[t] as usize] + 0.25 * acc;
            y[base] = acc;
        }
        let denom = 1.0 - 0.25_f64.powi(n as i32);
        acc = y[0] / denom;
        for t in (0..n_prev).rev() {
            let base = 3 * t;
            acc *= 0.25;
            y[base + 2] = acc;
            acc = 1.5 * prev_rho[btgt8[t] as usize] + 0.25 * acc;
            y[base + 1] = acc;
            acc = 0.75 * prev_rho[btgt2[t] as usize] + 0.25 * acc;
            y[base] = acc;
        }
    } else {
        // 0.25^45 < 1e-27 << f64 machine epsilon.
        let w_triples = 20usize.min(n_prev);
        let mut acc = 0.0_f64;
        for t in (0..w_triples).rev() {
            acc *= 0.25;
            acc = 1.5 * prev_rho[btgt8[t] as usize] + 0.25 * acc;
            acc = 0.75 * prev_rho[btgt2[t] as usize] + 0.25 * acc;
        }
        for t in (0..n_prev).rev() {
            let base = 3 * t;
            acc *= 0.25;
            y[base + 2] = acc;
            acc = 1.5 * prev_rho[btgt8[t] as usize] + 0.25 * acc;
            y[base + 1] = acc;
            acc = 0.75 * prev_rho[btgt2[t] as usize] + 0.25 * acc;
            y[base] = acc;
        }
    }
    y
}

/// Compute `cbar[s] = min(c[s], c[s + n_prev], c[s + 2 * n_prev])` in spine order.
fn compute_cbar_q3(c: &[f64], cbar: &mut [f64], n_prev: usize, threads: usize) {
    let (c0, rest) = c.split_at(n_prev);
    let (c1, c2) = rest.split_at(n_prev);
    if threads <= 1 || n_prev * 3 < PARALLEL_THRESHOLD {
        for s in 0..n_prev {
            cbar[s] = c0[s].min(c1[s]).min(c2[s]);
        }
        return;
    }
    let chunk_len = n_prev.div_ceil(threads);
    thread::scope(|scope| {
        for (idx, cbar_chunk) in cbar.chunks_mut(chunk_len).enumerate() {
            let start = idx * chunk_len;
            let end = start + cbar_chunk.len();
            let s0 = &c0[start..end];
            let s1 = &c1[start..end];
            let s2 = &c2[start..end];
            scope.spawn(move || {
                for j in 0..cbar_chunk.len() {
                    cbar_chunk[j] = s0[j].min(s1[j]).min(s2[j]);
                }
            });
        }
    });
}

/// One spine-folded nonlinear operator application `y = G_{k, lam}(c)`, returning `(rmin, rmax, min_y)`.
#[allow(clippy::too_many_arguments)]
fn apply_q3_operator(
    level: &Q3SpineLevel,
    c: &[f64],
    cbar: &[f64],
    y: &mut [f64],
    lm2: f64,
    la2: f64,
    la1: f64,
    threads: usize,
) -> (f64, f64, f64) {
    apply_q3_operator_impl(level, c, cbar, y, lm2, la2, la1, threads, PARALLEL_THRESHOLD)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn apply_q3_operator_impl(
    level: &Q3SpineLevel,
    c: &[f64],
    cbar: &[f64],
    y: &mut [f64],
    lm2: f64,
    la2: f64,
    la1: f64,
    threads: usize,
    parallel_threshold: usize,
) -> (f64, f64, f64) {
    let n = level.n;
    let n_prev = level.n_prev;
    let btgt2 = &level.btgt2;
    let btgt8 = &level.btgt8;

    // Small N: exact 2-pass single-threaded (matches Python bit-for-bit).
    if n < 400 {
        let mut acc = 0.0_f64;
        for t in (0..n_prev).rev() {
            let base = 3 * t;
            acc *= lm2;
            y[base + 2] = acc;
            acc = la1 * cbar[btgt8[t] as usize] + lm2 * acc;
            y[base + 1] = acc;
            acc = la2 * cbar[btgt2[t] as usize] + lm2 * acc;
            y[base] = acc;
        }
        let denom = 1.0 - lm2.powi(n as i32);
        acc = y[0] / denom;
        let mut rmin = f64::INFINITY;
        let mut rmax = 0.0_f64;
        let mut min_y = f64::INFINITY;
        for t in (0..n_prev).rev() {
            let base = 3 * t;
            acc *= lm2;
            y[base + 2] = acc;
            let r2 = acc / c[base + 2];
            rmin = rmin.min(r2);
            rmax = rmax.max(r2);
            min_y = min_y.min(acc);

            acc = la1 * cbar[btgt8[t] as usize] + lm2 * acc;
            y[base + 1] = acc;
            let r1 = acc / c[base + 1];
            rmin = rmin.min(r1);
            rmax = rmax.max(r1);
            min_y = min_y.min(acc);

            acc = la2 * cbar[btgt2[t] as usize] + lm2 * acc;
            y[base] = acc;
            let r0 = acc / c[base];
            rmin = rmin.min(r0);
            rmax = rmax.max(r0);
            min_y = min_y.min(acc);
        }
        return (rmin, rmax, min_y);
    }

    // Choose lookahead window W triples so lm2^(3*W) < 1e-26 (exact in IEEE-754 f64).
    let w_steps = ((-62.0_f64) / lm2.ln()).ceil().max(64.0) as usize;
    let w_triples = w_steps.div_ceil(3).min(n_prev);

    // Helper: compute exact boundary seed `y[3 * start_triple % N]` using `w_triples` lookahead.
    let seed_at_triple = |start_triple: usize| -> f64 {
        let mut acc = 0.0_f64;
        let start_mod = start_triple % n_prev;
        if start_mod + w_triples <= n_prev {
            for t in (start_mod..start_mod + w_triples).rev() {
                acc *= lm2;
                acc = la1 * cbar[btgt8[t] as usize] + lm2 * acc;
                acc = la2 * cbar[btgt2[t] as usize] + lm2 * acc;
            }
        } else {
            for off in (0..w_triples).rev() {
                let t = (start_mod + off) % n_prev;
                acc *= lm2;
                acc = la1 * cbar[btgt8[t] as usize] + lm2 * acc;
                acc = la2 * cbar[btgt2[t] as usize] + lm2 * acc;
            }
        }
        acc
    };

    if threads <= 1 || n < parallel_threshold {
        let mut acc = seed_at_triple(0);
        let mut rmin = f64::INFINITY;
        let mut rmax = 0.0_f64;
        let mut min_y = f64::INFINITY;
        for t in (0..n_prev).rev() {
            let base = 3 * t;
            acc *= lm2;
            y[base + 2] = acc;
            let r2 = acc / c[base + 2];
            rmin = rmin.min(r2);
            rmax = rmax.max(r2);
            min_y = min_y.min(acc);

            acc = la1 * cbar[btgt8[t] as usize] + lm2 * acc;
            y[base + 1] = acc;
            let r1 = acc / c[base + 1];
            rmin = rmin.min(r1);
            rmax = rmax.max(r1);
            min_y = min_y.min(acc);

            acc = la2 * cbar[btgt2[t] as usize] + lm2 * acc;
            y[base] = acc;
            let r0 = acc / c[base];
            rmin = rmin.min(r0);
            rmax = rmax.max(r0);
            min_y = min_y.min(acc);
        }
        return (rmin, rmax, min_y);
    }

    // Parallel chunks aligned to whole triples (3 elements per triple).
    let chunk_triples = n_prev.div_ceil(threads);
    let chunk_elems = chunk_triples * 3;
    let mut partials = [(f64::INFINITY, 0.0_f64, f64::INFINITY); 8];
    let mut n_chunks = 0usize;

    thread::scope(|scope| {
        let mut handles = Vec::with_capacity(threads);
        for (chunk_idx, y_chunk) in y.chunks_mut(chunk_elems).enumerate() {
            let t_start = chunk_idx * chunk_triples;
            let t_len = y_chunk.len() / 3;
            let t_end = t_start + t_len;
            let c_chunk = &c[t_start * 3..t_end * 3];
            let seed = seed_at_triple(t_end);
            handles.push(scope.spawn(move || {
                let mut acc = seed;
                let mut rmin = f64::INFINITY;
                let mut rmax = 0.0_f64;
                let mut min_y = f64::INFINITY;
                for local_t in (0..t_len).rev() {
                    let t = t_start + local_t;
                    let base = 3 * local_t;

                    acc *= lm2;
                    y_chunk[base + 2] = acc;
                    let r2 = acc / c_chunk[base + 2];
                    rmin = rmin.min(r2);
                    rmax = rmax.max(r2);
                    min_y = min_y.min(acc);

                    acc = la1 * cbar[btgt8[t] as usize] + lm2 * acc;
                    y_chunk[base + 1] = acc;
                    let r1 = acc / c_chunk[base + 1];
                    rmin = rmin.min(r1);
                    rmax = rmax.max(r1);
                    min_y = min_y.min(acc);

                    acc = la2 * cbar[btgt2[t] as usize] + lm2 * acc;
                    y_chunk[base] = acc;
                    let r0 = acc / c_chunk[base];
                    rmin = rmin.min(r0);
                    rmax = rmax.max(r0);
                    min_y = min_y.min(acc);
                }
                (rmin, rmax, min_y)
            }));
        }
        n_chunks = handles.len();
        for (idx, h) in handles.into_iter().enumerate() {
            partials[idx] = h.join().unwrap();
        }
    });

    let mut rmin = f64::INFINITY;
    let mut rmax = 0.0_f64;
    let mut min_y = f64::INFINITY;
    for &(lo, hi, mn) in partials.iter().take(n_chunks) {
        rmin = rmin.min(lo);
        rmax = rmax.max(hi);
        min_y = min_y.min(mn);
    }
    (rmin, rmax, min_y)
}

/// Normalize `c[i] = y[i] / min_y` in parallel when large.
fn normalize_from_y(c: &mut [f64], y: &[f64], min_y: f64, threads: usize) {
    let n = c.len();
    if threads <= 1 || n < PARALLEL_THRESHOLD {
        for i in 0..n {
            c[i] = y[i] / min_y;
        }
        return;
    }
    let chunk_len = n.div_ceil(threads);
    thread::scope(|scope| {
        for (idx, c_chunk) in c.chunks_mut(chunk_len).enumerate() {
            let start = idx * chunk_len;
            let y_chunk = &y[start..start + c_chunk.len()];
            scope.spawn(move || {
                for j in 0..c_chunk.len() {
                    c_chunk[j] = y_chunk[j] / min_y;
                }
            });
        }
    });
}

/// Run nonlinear Perron-Frobenius power iteration for `G_{k, lam}` starting from `c` in-place.
///
/// When `early_bisect_exit` is true, exploits the rigorous Collatz-Wielandt enclosure
/// `rmin <= rho(G_{k, lam}) <= rmax` to stop as soon as `rmin >= 1 + margin` or `rmax <= 1 - margin`.
#[allow(clippy::too_many_arguments)]
fn spectral_radius_q3(
    level: &Q3SpineLevel,
    lam: f64,
    c: &mut [f64],
    cbar: &mut [f64],
    y: &mut [f64],
    max_it: usize,
    stop_gap: f64,
    early_bisect_exit: bool,
    threads: usize,
) -> (f64, f64) {
    let lm2 = lam.powf(-2.0);
    let la2 = lam.powf(ALPHA_3 - 2.0);
    let la1 = lam.powf(ALPHA_3 - 1.0);
    let mut rmin = 0.0;
    let mut rmax = 0.0;
    let cw_margin = 1e-13;

    for _ in 0..max_it {
        compute_cbar_q3(c, cbar, level.n_prev, threads);
        let (lo, hi, min_y) = apply_q3_operator(level, c, cbar, y, lm2, la2, la1, threads);
        rmin = lo;
        rmax = hi;
        normalize_from_y(c, y, min_y, threads);
        if rmax - rmin <= stop_gap {
            break;
        }
        if early_bisect_exit && (rmin >= 1.0 + cw_margin || rmax <= 1.0 - cw_margin) {
            break;
        }
    }
    (rmin, rmax)
}

/// Solve `(lam_k, c_k*, eig_gap)` for `q = 3` at level `k` using optional lifted `prev_c` & `prev_lam`.
pub fn solve_q3_eigen(
    level: &Q3SpineLevel,
    prev_c: Option<&[f64]>,
    prev_lam: Option<f64>,
    prev_delta: Option<f64>,
    threads: usize,
) -> (f64, Vec<f64>, f64) {
    let threads = threads.clamp(1, 8);
    let n = level.n;
    let n_prev = level.n_prev;
    let mut c = vec![1.0_f64; n];
    if let Some(pc) = prev_c {
        assert_eq!(pc.len(), n_prev);
        // Exact fiber lift in spine order: c[s + j * n_prev] = prev_c[s].
        c[..n_prev].copy_from_slice(pc);
        c[n_prev..2 * n_prev].copy_from_slice(pc);
        c[2 * n_prev..].copy_from_slice(pc);
    }
    let mut cbar = vec![0.0_f64; n_prev];
    let mut y = vec![0.0_f64; n];

    // Safe tight bracket using monotonicity lam_k >= lam_{k-1} with verified fallback.
    let mut lo = match prev_lam {
        Some(pl) => (pl - 1e-5).max(1.30),
        None => 1.30,
    };
    let mut hi = match (prev_lam, prev_delta) {
        (Some(pl), Some(pd)) => (pl + 2.5 * pd.max(0.01)).min(1.999),
        _ => 1.98,
    };

    // Verify bracket endpoints rigorously.
    if lo > 1.30 {
        let (rmin, rmax) =
            spectral_radius_q3(level, lo, &mut c, &mut cbar, &mut y, 400, 1e-12, true, threads);
        if 0.5 * (rmin + rmax) < 1.0 {
            lo = 1.30;
        }
    }
    if hi < 1.98 {
        let (rmin, rmax) =
            spectral_radius_q3(level, hi, &mut c, &mut cbar, &mut y, 400, 1e-12, true, threads);
        if 0.5 * (rmin + rmax) >= 1.0 {
            lo = hi;
            hi = 1.98;
        }
    }

    let bisect_tol = 1e-14;
    let polish_tol = 1e-13;
    for step in 0..64 {
        let mid = 0.5 * (lo + hi);
        let tight = hi - lo < 1e-10;
        let max_it = if tight { 1200 } else { 400 };
        let stop_gap = if tight { polish_tol } else { 1e-12 };
        let (rmin, rmax) = spectral_radius_q3(
            level,
            mid,
            &mut c,
            &mut cbar,
            &mut y,
            max_it,
            stop_gap,
            true,
            threads,
        );
        if 0.5 * (rmin + rmax) >= 1.0 {
            lo = mid;
        } else {
            hi = mid;
        }
        if hi - lo <= bisect_tol {
            break;
        }
        let _ = step;
    }

    let lam_k = 0.5 * (lo + hi);
    let (rmin, rmax) = spectral_radius_q3(
        level,
        lam_k,
        &mut c,
        &mut cbar,
        &mut y,
        2500,
        polish_tol,
        false,
        threads,
    );
    (lam_k, c, (rmax - rmin).abs())
}

/// Complete diagnostics record for `q = 3` at level `k`.
#[derive(Clone, Debug)]
pub struct Q3LevelRecord {
    pub k: u32,
    pub n_classes: usize,
    pub lam_k: f64,
    pub gamma_k: f64,
    pub c_max: f64,
    pub cmax_ratio_prev: Option<f64>,
    pub mean_c: f64,
    pub mean_cbar: f64,
    pub osc_ratio_lhs: f64,
    pub one_minus_phi_rhs: f64,
    pub t5b_residual: f64,
    pub eig_gap: f64,
    pub argmax_m: u64,
    pub argmin_m: u64,
    pub argmax_mod9: u64,
    pub argmin_mod9: u64,
    pub argmax_is_minus_one: bool,
    pub argmax_spine_dist_from_minus_one: usize,
    pub argmax_v3_m_plus_1: u32,
    pub lam_alpha_minus_1: f64,
    pub pearson_log_c_rho: f64,
    pub spearman_c_rho: Option<f64>,
    pub osc_share_mod9_2: f64,
    pub osc_share_mod9_5: f64,
    pub osc_share_mod9_8: f64,
    pub elapsed_ms: f64,
}

/// Run full `q = 3` KL-H010 bridge diagnostics for `k = 2..=k_max`.
pub fn run_q3_bridge(k_max: u32, threads: usize) -> Vec<Q3LevelRecord> {
    assert!(k_max >= 2);
    let threads = threads.clamp(1, 8);
    let mut results = Vec::with_capacity((k_max - 1) as usize);
    let mut prev_rho = vec![1.0_f64];
    let mut prev_c: Option<Vec<f64>> = None;
    let mut prev_lam: Option<f64> = None;
    let mut prev_delta: Option<f64> = None;
    let mut prev_cmax: Option<f64> = None;

    for k in 2..=k_max {
        let t0 = Instant::now();
        let level = Q3SpineLevel::build(k);
        let rho_k = solve_h010_rho_step(&level, &prev_rho);

        let (lam_k, c_star, eig_gap) = solve_q3_eigen(
            &level,
            prev_c.as_deref(),
            prev_lam,
            prev_delta,
            threads,
        );

        let n = level.n;
        let n_prev = level.n_prev;
        let gamma_k = lam_k.log2();

        // Argmax / argmin and Neumaier sums over c_star and fibers.
        let mut argmax_i = 0usize;
        let mut argmin_i = 0usize;
        let mut c_max = f64::NEG_INFINITY;
        let mut c_min = f64::INFINITY;
        let mut sum_c = NeumaierSum::new();
        for (i, &val) in c_star.iter().enumerate() {
            sum_c.add(val);
            if val > c_max {
                c_max = val;
                argmax_i = i;
            }
            if val < c_min {
                c_min = val;
                argmin_i = i;
            }
        }
        let sum_c_tot = sum_c.total();
        let mean_c = sum_c_tot / (n as f64);

        let mut sum_cbar = NeumaierSum::new();
        let mut sum_osc = NeumaierSum::new();
        let mut osc_mod9_2 = NeumaierSum::new();
        let mut osc_mod9_5 = NeumaierSum::new();
        let mut osc_mod9_8 = NeumaierSum::new();

        for s in 0..n_prev {
            let v0 = c_star[s];
            let v1 = c_star[s + n_prev];
            let v2 = c_star[s + 2 * n_prev];
            let cb = v0.min(v1).min(v2);
            let osc = (v0 + v1 + v2) / 3.0 - cb;
            sum_cbar.add(cb);
            sum_osc.add(osc);
            if k >= 3 {
                // In level k-1 spine order: s%3==0 -> 2 mod 9, s%3==1 -> 8 mod 9, s%3==2 -> 5 mod 9.
                match s % 3 {
                    0 => osc_mod9_2.add(osc),
                    1 => osc_mod9_8.add(osc),
                    _ => osc_mod9_5.add(osc),
                }
            }
        }

        let mean_cbar = sum_cbar.total() / (n_prev as f64);
        let osc_sum = sum_osc.total();
        let osc_ratio_lhs = osc_sum / (sum_c_tot / 3.0);
        let one_minus_phi_rhs = 1.0 - phi_balance(3, lam_k);
        let t5b_residual = (osc_ratio_lhs - one_minus_phi_rhs).abs();

        let (s2, s5, s8) = if k >= 3 && osc_sum > 0.0 {
            (
                osc_mod9_2.total() / osc_sum,
                osc_mod9_5.total() / osc_sum,
                osc_mod9_8.total() / osc_sum,
            )
        } else {
            (1.0, 0.0, 0.0)
        };

        let argmax_m = level.residue_at(argmax_i);
        let argmin_m = level.residue_at(argmin_i);
        let argmax_spine_dist = (argmax_i + n - level.pos_m1) % n;
        let argmax_v3 = v3_u64(argmax_m + 1);

        let pearson_log = pearson_log_neumaier(&c_star, &rho_k);
        let spearman = Some(spearman_exact(&c_star, &rho_k));

        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

        results.push(Q3LevelRecord {
            k,
            n_classes: n,
            lam_k,
            gamma_k,
            c_max,
            cmax_ratio_prev: prev_cmax.map(|p| c_max / p),
            mean_c,
            mean_cbar,
            osc_ratio_lhs,
            one_minus_phi_rhs,
            t5b_residual,
            eig_gap,
            argmax_m,
            argmin_m,
            argmax_mod9: argmax_m % 9,
            argmin_mod9: argmin_m % 9,
            argmax_is_minus_one: argmax_m == level.m_mod - 1,
            argmax_spine_dist_from_minus_one: argmax_spine_dist,
            argmax_v3_m_plus_1: argmax_v3,
            lam_alpha_minus_1: lam_k.powf(ALPHA_3 - 1.0),
            pearson_log_c_rho: pearson_log,
            spearman_c_rho: spearman,
            osc_share_mod9_2: s2,
            osc_share_mod9_5: s5,
            osc_share_mod9_8: s8,
            elapsed_ms,
        });

        prev_delta = prev_lam.map(|pl| (lam_k - pl).abs());
        prev_lam = Some(lam_k);
        prev_cmax = Some(c_max);
        prev_c = Some(c_star);
        prev_rho = rho_k;
    }

    results
}
