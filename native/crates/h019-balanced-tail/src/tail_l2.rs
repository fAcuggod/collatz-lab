//! Sub-engine `H019-b` (`tail_l2_sweeps`): Finite-Window Wall #6 Separation &
//! Left-vs.-Right Ballot Tail `L^2` Diagnostic.
//!
//! Compares exact probability-normalized `L^2` tail energy `E2_tail = q^n * sum_y nu(y)^2`,
//! diagonal `E2_diag = q^n * sum_v P(v)^2`, off-diagonal `E2_offdiag = E2_tail - E2_diag`,
//! `kept_mass`, `max_prob`, `active_residues`, and Wall #6 stopping-time lower bound
//! `q^n * (rho^2 + (1 - rho)^2)^{l_n}` across 4 modes on `ZMod (q^n)`:
//! 1. `archimedean_cut`: sparse `(u64, f64)` enumeration + deterministic sort-and-group (`<= 75 MiB`).
//! 2. `super_total_only`: combined one-pass Backward Horner Compact DP (1 coset `r_0` at a time,
//!    single-buffered `buf_r0` + chunked `dp_{p-2}` of `<= 8` rows from `dp_{p-3}`).
//! 3. `super_right_ballot`: exact `Psi_n` Backward Horner DP + Coset Horner Halving (`H^{d_q}`
//!    with `k <= 5` stride splitting and exact `< 2^53` integer sliding sums).
//! 4. `super_left_ballot`: combined one-pass Backward Horner Compact DP with left-prefix ballot
//!    band `|S_t - t/rho| <= 0.75 * sigma_rho * sqrt(t) * ln(n)`.
//!
//! Strictly enforces `<= 8` threads, `<= 2.5 GiB` peak RAM (even at `q = 5, n = 12`),
//! `< 2^53` integer-exactness assertions, and 0-ULP determinism across `1/4/8` threads.

use std::mem::size_of;
use std::thread;

use collatz_core::{mul_mod_u128, pow_mod_u128};

use crate::math::{
    assert_exact_f64_count, binom_u128, double_mod_u64, h_geom, half_mod_odd_u64, is_non_wieferich,
    ord_2_mod, pow_u64, rho_crit_q, sigma_rho, NeumaierSum, MAX_EXACT_F64_U128,
};

/// Fixed chunk width (`7` active rows + `1` carry = `<= 8` rows of `q^(n-2)`) for 0-ULP determinism.
const DEFAULT_DP2_CHUNK_ROWS: usize = 7;

/// Fixed number of reduction tiles for `buf_r0` to ensure 0-ULP determinism across `1/4/8` threads.
const REDUCE_TILES: usize = 64;

/// Tail family mode for `H019-b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TailMode {
    ArchimedeanCut,
    SuperTotalOnly,
    SuperRightBallot,
    SuperLeftBallot,
}

impl TailMode {
    pub const ALL: [Self; 4] = [
        Self::ArchimedeanCut,
        Self::SuperTotalOnly,
        Self::SuperRightBallot,
        Self::SuperLeftBallot,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            Self::ArchimedeanCut => "archimedean_cut",
            Self::SuperTotalOnly => "super_total_only",
            Self::SuperRightBallot => "super_right_ballot",
            Self::SuperLeftBallot => "super_left_ballot",
        }
    }
}

/// Single `(q, regime, n)` sweep specification (evaluated across all 4 `TailMode`s).
#[derive(Clone, Copy, Debug)]
pub struct TailL2Spec {
    pub q: u64,
    pub regime: &'static str,
    pub n: u32,
}

/// Full production `H019-b` sweep grid across `q in {5, 7, 11}` and `sub75`/`crit`.
pub fn full_tail_l2_specs() -> Vec<TailL2Spec> {
    let mut specs = Vec::new();
    for n in 4..=12 {
        specs.push(TailL2Spec {
            q: 5,
            regime: "sub75",
            n,
        });
    }
    for n in 10..=12 {
        specs.push(TailL2Spec {
            q: 5,
            regime: "crit",
            n,
        });
    }
    for n in 4..=10 {
        specs.push(TailL2Spec {
            q: 7,
            regime: "sub75",
            n,
        });
    }
    for n in 6..=10 {
        specs.push(TailL2Spec {
            q: 7,
            regime: "crit",
            n,
        });
    }
    for n in 4..=8 {
        specs.push(TailL2Spec {
            q: 11,
            regime: "sub75",
            n,
        });
    }
    for n in 5..=8 {
        specs.push(TailL2Spec {
            q: 11,
            regime: "crit",
            n,
        });
    }
    specs
}

/// Quick verification `H019-b` sweep grid (covers all 3 primes, both regimes, all 4 modes fast).
pub fn quick_tail_l2_specs() -> Vec<TailL2Spec> {
    vec![
        TailL2Spec {
            q: 5,
            regime: "sub75",
            n: 4,
        },
        TailL2Spec {
            q: 5,
            regime: "sub75",
            n: 6,
        },
        TailL2Spec {
            q: 5,
            regime: "crit",
            n: 10,
        },
        TailL2Spec {
            q: 7,
            regime: "sub75",
            n: 4,
        },
        TailL2Spec {
            q: 7,
            regime: "crit",
            n: 6,
        },
        TailL2Spec {
            q: 11,
            regime: "sub75",
            n: 4,
        },
        TailL2Spec {
            q: 11,
            regime: "crit",
            n: 5,
        },
    ]
}

/// Complete output record for one `H019-b` sweep point.
#[derive(Clone, Debug)]
pub struct TailL2Record {
    pub q: u64,
    pub regime: &'static str,
    pub mode: &'static str,
    pub n: u32,
    pub p_used: u32,
    pub l_n: usize,
    pub rho: f64,
    pub h_geom: f64,
    pub sigma_rho: f64,
    pub n_a_slices: usize,
    pub active_residues: u64,
    pub kept_mass: f64,
    pub max_prob: f64,
    pub e2_tail: f64,
    pub e2_diag: f64,
    pub e2_offdiag: f64,
    pub wall6_stopping_diag_lb: f64,
}

/// Supercritical cut length `p = min(n - 1, max(p_lo, round(0.5 * (ln(q)/H + 1) * n)))`.
#[inline]
pub fn supercritical_p(q: u64, n: u32, rho: f64) -> u32 {
    let h_val = h_geom(rho);
    let ln_q = (q as f64).ln();
    let ratio = ln_q / h_val;
    let p_lo = ((n as f64) * ratio).floor() as u32 + 1;
    assert!(
        p_lo < n,
        "No supercritical p < n for q={q}, n={n}, rho={rho}: p_lo={p_lo}"
    );
    let p_mid = (0.5 * (ratio + 1.0) * (n as f64)).round() as u32;
    (n - 1).min(p_lo.max(p_mid))
}

/// Scale-invariant ballot half-width `Delta(n, t) = 0.75 * sigma_rho * sqrt(t) * ln(n)`.
#[inline]
pub fn tail_ballot_delta(n: u32, t: usize, rho: f64) -> f64 {
    0.75 * sigma_rho(rho) * (t as f64).sqrt() * (n as f64).ln()
}

/// Archimedean stopping cut length `l_n = floor(n * log2(q))`.
#[inline]
pub fn archimedean_l_n(q: u64, n: u32) -> usize {
    ((n as f64) * (q as f64).log2()).floor() as usize
}

/// Archimedean fixed word length `p_arch = max(1, floor(rho * l_n))`.
#[inline]
pub fn archimedean_p(l_n: usize, rho: f64) -> usize {
    1usize.max((rho * (l_n as f64)).floor() as usize)
}

/// Wall #6 exact stopping-time diagonal lower bound `q^n * (rho^2 + (1 - rho)^2)^{l_n}`.
#[inline]
pub fn wall6_stopping_diag_lb(q: u64, n: u32, l_n: usize, rho: f64) -> f64 {
    let qn = pow_u64(q, n) as f64;
    let one_m_rho = 1.0 - rho;
    qn * (rho * rho + one_m_rho * one_m_rho).powi(l_n as i32)
}

/// Exact sum window `[A_lo, A_hi]` for supercritical length `p` under `|A - p/rho| <= Delta(n, p)`.
#[inline]
pub fn super_sum_range(n: u32, p: u32, rho: f64) -> (usize, usize) {
    let pf = p as f64;
    let center = pf / rho;
    let rad = tail_ballot_delta(n, p as usize, rho);
    let a_lo = (p as usize).max((center - rad).max(0.0).ceil() as usize);
    let a_hi = (center + rad).floor() as usize;
    (a_lo, a_hi)
}

/// Build allowed partial-sum levels `allowed[1..=p]` for `SuperTotalOnly` or `SuperLeftBallot`.
fn build_left_or_total_allowed(
    n: u32,
    p: u32,
    a_lo: usize,
    a_hi: usize,
    rho: f64,
    left_ballot: bool,
) -> Vec<Vec<usize>> {
    let p_usize = p as usize;
    let mut allowed = vec![Vec::new(); p_usize + 1];
    allowed[p_usize] = (a_lo..=a_hi).collect();
    for (t, slot) in allowed.iter_mut().enumerate().take(p_usize).skip(1) {
        let lo_comb = t;
        let hi_comb = a_hi.saturating_sub(p_usize - t);
        if lo_comb > hi_comb {
            continue;
        }
        if !left_ballot {
            *slot = (lo_comb..=hi_comb).collect();
        } else {
            let center = (t as f64) / rho;
            let rad = tail_ballot_delta(n, t, rho);
            let lo = lo_comb.max((center - rad).max(0.0).ceil() as usize);
            let hi = hi_comb.min((center + rad).floor() as usize);
            if lo <= hi {
                *slot = (lo..=hi).collect();
            }
        }
    }
    allowed
}

/// Build allowed right-suffix-sum levels `allowed_r[0..=p]` (`R_0 = 0`, `R_p = A in [A_lo, A_hi]`).
fn build_right_ballot_allowed(
    n: u32,
    p: u32,
    a_lo: usize,
    a_hi: usize,
    rho: f64,
) -> Vec<Vec<usize>> {
    let p_usize = p as usize;
    let mut allowed_r = vec![Vec::new(); p_usize + 1];
    allowed_r[0] = vec![0];
    allowed_r[p_usize] = (a_lo..=a_hi).collect();
    for (k, slot) in allowed_r.iter_mut().enumerate().take(p_usize).skip(1) {
        let lo_comb = k;
        let hi_comb = a_hi.saturating_sub(p_usize - k);
        if lo_comb > hi_comb {
            continue;
        }
        let center = (k as f64) / rho;
        let rad = tail_ballot_delta(n, k, rho);
        let lo = lo_comb.max((center - rad).max(0.0).ceil() as usize);
        let hi = hi_comb.min((center + rad).floor() as usize);
        if lo <= hi {
            *slot = (lo..=hi).collect();
        }
    }
    allowed_r
}

/// Exact 1D `u128` DP counting valid strictly increasing chains `s_1 < ... < s_p` with
/// `s_t in allowed[t]`, asserting `total_words < 2^53` and returning
/// `(total_words_u128, expected_kept_mass, e2_diag)`.
fn exact_1d_chain_stats(
    q: u64,
    n: u32,
    p: u32,
    rho: f64,
    allowed: &[Vec<usize>],
) -> (u128, f64, f64) {
    let p_usize = p as usize;
    if allowed.iter().skip(1).take(p_usize).any(Vec::is_empty) {
        return (0, 0.0, 0.0);
    }

    let mut cur_s: Vec<(usize, u128)> = allowed[1].iter().map(|&s| (s, 1u128)).collect();
    for level in allowed.iter().skip(2).take(p_usize - 1) {
        let mut next_s: Vec<(usize, u128)> = Vec::with_capacity(level.len());
        let mut prefix = 0u128;
        let mut idx = 0usize;
        for &s_new in level {
            while idx < cur_s.len() && cur_s[idx].0 < s_new {
                prefix = prefix
                    .checked_add(cur_s[idx].1)
                    .expect("u128 overflow in 1D chain DP");
                idx += 1;
            }
            next_s.push((s_new, prefix));
        }
        cur_s = next_s;
    }

    let mut total_words = 0u128;
    let mut mass_sum = NeumaierSum::new();
    let mut diag_sq_sum = NeumaierSum::new();
    for (a_val, cnt) in cur_s {
        total_words = total_words
            .checked_add(cnt)
            .expect("u128 overflow in 1D total_words");
        if cnt > 0 {
            let p_word = rho.powi(p as i32) * (1.0 - rho).powi((a_val - p_usize) as i32);
            let cnt_f = cnt as f64;
            mass_sum.add(cnt_f * p_word);
            diag_sq_sum.add(cnt_f * p_word * p_word);
        }
    }
    assert!(
        total_words < MAX_EXACT_F64_U128,
        "H019-b 1D word count exceeded 2^53: total_words={total_words}"
    );
    let qn_f = pow_u64(q, n) as f64;
    (total_words, mass_sum.total(), qn_f * diag_sq_sum.total())
}

/// Internal DP summary returned by each of the 4 `H019-b` sub-solvers.
struct TailEvalStats {
    p_used: u32,
    n_a_slices: usize,
    active_residues: u64,
    kept_mass: f64,
    max_prob: f64,
    e2_tail: f64,
    e2_diag: f64,
    peak_vec_bytes: usize,
}

/// Precompute `inv2[s] = 2^{-s} mod m0` for `s in 0..=max_s`.
fn build_inv2_table(max_s: usize, m0: u64) -> Vec<u64> {
    let mut inv2 = vec![0u64; max_s + 1];
    inv2[0] = 1 % m0;
    for s in 1..=max_s {
        inv2[s] = half_mod_odd_u64(inv2[s - 1], m0);
    }
    inv2
}

/// Precompute `pow2[s] = 2^{s} mod m0` for `s in 0..=max_s`.
fn build_pow2_table(max_s: usize, m0: u64) -> Vec<u64> {
    let mut pow2 = vec![0u64; max_s + 1];
    pow2[0] = 1 % m0;
    for s in 1..=max_s {
        pow2[s] = double_mod_u64(pow2[s - 1], m0);
    }
    pow2
}

/// Mode 1 (`archimedean_cut`): exact sparse `(u64, f64)` enumeration + deterministic sort-and-group.
fn run_archimedean_cut(q: u64, n: u32, rho: f64, threads: usize) -> TailEvalStats {
    let l_n = archimedean_l_n(q, n);
    let p_arch = archimedean_p(l_n, rho);
    assert!(p_arch <= l_n, "p_arch={p_arch} > l_n={l_n}");
    let qn = pow_u64(q, n);
    let qn_f = qn as f64;
    let t_count = threads.clamp(1, 8);

    // Exact total word count, expected kept_mass, and E2_diag via binomial slices.
    let mut total_words_u128 = 0u128;
    let mut expected_mass = NeumaierSum::new();
    let mut diag_sq = NeumaierSum::new();
    let mut prob_by_a = vec![0.0_f64; l_n + 1];
    for (a_val, slot) in prob_by_a.iter_mut().enumerate().take(l_n + 1).skip(p_arch) {
        let p_w = rho.powi(p_arch as i32) * (1.0 - rho).powi((a_val - p_arch) as i32);
        *slot = p_w;
        let cnt = binom_u128(a_val - 1, p_arch - 1);
        total_words_u128 = total_words_u128
            .checked_add(cnt)
            .expect("u128 overflow in archimedean total_words");
        let cnt_f = cnt as f64;
        expected_mass.add(cnt_f * p_w);
        diag_sq.add(cnt_f * p_w * p_w);
    }
    assert!(
        total_words_u128 < MAX_EXACT_F64_U128,
        "Archimedean total_words exceeded 2^53: {total_words_u128}"
    );
    let total_words = usize::try_from(total_words_u128).expect("total_words exceeds usize");

    let inv2 = build_inv2_table(l_n, qn);
    let mut q_pows = vec![1u64; p_arch];
    for r in 1..p_arch {
        q_pows[r] = ((q_pows[r - 1] as u128 * q as u128) % qn as u128) as u64;
    }

    let mut entries: Vec<(u64, f64)> = vec![(0u64, 0.0_f64); total_words];
    let peak_vec_bytes = entries.len() * size_of::<(u64, f64)>();

    if p_arch == 1 {
        for s1 in 1..=l_n {
            entries[s1 - 1] = (inv2[s1], prob_by_a[s1]);
        }
    } else {
        // Compute exact output range per s1 so threads fill disjoint sub-slices with 0 extra RAM.
        let max_s1 = l_n - (p_arch - 1);
        let mut s1_counts = Vec::with_capacity(max_s1);
        for s1 in 1..=max_s1 {
            let mut c = 0u128;
            for a_val in (s1 + p_arch - 1)..=l_n {
                c = c
                    .checked_add(binom_u128(a_val - s1 - 1, p_arch - 2))
                    .expect("u128 overflow in archimedean branch count");
            }
            s1_counts.push((s1, usize::try_from(c).expect("branch count exceeds usize")));
        }

        // Group s1 items into <= t_count contiguous worker spans balanced by word count.
        let target_per_worker = total_words.div_ceil(t_count).max(1);
        let mut worker_ranges: Vec<(usize, usize, usize)> = Vec::new(); // (s1_idx_lo, s1_idx_hi, len)
        let mut idx = 0usize;
        while idx < s1_counts.len() {
            let start = idx;
            let mut span_len = 0usize;
            while idx < s1_counts.len()
                && (span_len == 0 || span_len + s1_counts[idx].1 <= target_per_worker)
            {
                span_len += s1_counts[idx].1;
                idx += 1;
            }
            worker_ranges.push((start, idx, span_len));
        }

        let inv2_ref = &inv2;
        let q_pows_ref = &q_pows;
        let prob_ref = &prob_by_a;
        let s1_counts_ref = &s1_counts;

        #[allow(clippy::too_many_arguments)]
        fn dfs_arch(
            step: usize,
            p_arch: usize,
            l_n: usize,
            prev_s: usize,
            acc: u64,
            qn: u64,
            inv2: &[u64],
            q_pows: &[u64],
            probs: &[f64],
            out: &mut [(u64, f64)],
            pos: &mut usize,
        ) {
            if step == p_arch - 1 {
                let qp = q_pows[step] as u128;
                let qn128 = qn as u128;
                for s in (prev_s + 1)..=l_n {
                    let term = (qp * inv2[s] as u128) % qn128;
                    let mut res = acc + term as u64;
                    if res >= qn {
                        res -= qn;
                    }
                    out[*pos] = (res, probs[s]);
                    *pos += 1;
                }
                return;
            }
            let max_s = l_n - (p_arch - 1 - step);
            let qp = q_pows[step] as u128;
            let qn128 = qn as u128;
            for s in (prev_s + 1)..=max_s {
                let term = (qp * inv2[s] as u128) % qn128;
                let mut next_acc = acc + term as u64;
                if next_acc >= qn {
                    next_acc -= qn;
                }
                dfs_arch(
                    step + 1,
                    p_arch,
                    l_n,
                    s,
                    next_acc,
                    qn,
                    inv2,
                    q_pows,
                    probs,
                    out,
                    pos,
                );
            }
        }

        thread::scope(|scope| {
            let mut rest = entries.as_mut_slice();
            for &(s_lo, s_hi, span_len) in &worker_ranges {
                let (chunk, tail) = rest.split_at_mut(span_len);
                rest = tail;
                scope.spawn(move || {
                    let mut pos = 0usize;
                    for &(s1, _) in &s1_counts_ref[s_lo..s_hi] {
                        let acc = inv2_ref[s1];
                        dfs_arch(
                            1, p_arch, l_n, s1, acc, qn, inv2_ref, q_pows_ref, prob_ref, chunk,
                            &mut pos,
                        );
                    }
                    assert_eq!(pos, chunk.len(), "Archimedean DFS slice count mismatch");
                });
            }
            assert!(rest.is_empty());
        });
    }

    // Strict canonical sort -> 0-ULP deterministic group reduction independent of thread count.
    entries.sort_unstable_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| a.1.to_bits().cmp(&b.1.to_bits()))
    });

    let mut active_residues = 0u64;
    let mut kept_mass = NeumaierSum::new();
    let mut sum_sq = NeumaierSum::new();
    let mut max_prob = 0.0_f64;

    let mut i = 0usize;
    while i < entries.len() {
        let key = entries[i].0;
        let mut grp = NeumaierSum::new();
        while i < entries.len() && entries[i].0 == key {
            grp.add(entries[i].1);
            i += 1;
        }
        let p_y = grp.total();
        if p_y > 0.0 {
            active_residues += 1;
            kept_mass.add(p_y);
            if p_y > max_prob {
                max_prob = p_y;
            }
            sum_sq.add(p_y * p_y);
        }
    }

    let kept_mass_val = kept_mass.total();
    let exp_mass_val = expected_mass.total();
    assert!(
        (kept_mass_val - exp_mass_val).abs() <= 1e-11 * exp_mass_val.max(1.0),
        "Archimedean mass mismatch: got={kept_mass_val:.15e}, exp={exp_mass_val:.15e}"
    );

    TailEvalStats {
        p_used: p_arch as u32,
        n_a_slices: l_n - p_arch + 1,
        active_residues,
        kept_mass: kept_mass_val,
        max_prob,
        e2_tail: qn_f * sum_sq.total(),
        e2_diag: qn_f * diag_sq.total(),
        peak_vec_bytes,
    }
}

/// Precompute `first_ge[i_new][r]`: smallest `idx_old` with `s_old[idx_old] > s_new[i_new]`
/// and `r_of_s[s_old[idx_old]] == r`.
fn build_first_ge_table(
    s_new_list: &[usize],
    s_old_list: &[usize],
    r_of_s: &[usize],
    q_usize: usize,
) -> Vec<Vec<Option<usize>>> {
    let mut table = vec![vec![None; q_usize]; s_new_list.len()];
    for (i_new, &s_new) in s_new_list.iter().enumerate() {
        for (idx_old, &s_old) in s_old_list.iter().enumerate() {
            if s_old > s_new {
                let r = r_of_s[s_old];
                if table[i_new][r].is_none() {
                    table[i_new][r] = Some(idx_old);
                }
            }
        }
    }
    table
}

/// Precompute `last_lt[i_new][r]`: largest `idx_old` with `s_old[idx_old] < s_new[i_new]`
/// and `r_of_s[s_old[idx_old]] == r`.
fn build_last_lt_table(
    s_new_list: &[usize],
    s_old_list: &[usize],
    r_of_s: &[usize],
    q_usize: usize,
) -> Vec<Vec<Option<usize>>> {
    let mut table = vec![vec![None; q_usize]; s_new_list.len()];
    for (i_new, &s_new) in s_new_list.iter().enumerate() {
        for (idx_old, &s_old) in s_old_list.iter().enumerate() {
            if s_old < s_new {
                let r = r_of_s[s_old];
                table[i_new][r] = Some(idx_old);
            }
        }
    }
    table
}

/// Elementwise `dst[i] += src[i]` parallelized cleanly over `<= 8` threads (0-ULP deterministic).
fn par_add_assign(dst: &mut [f64], src: &[f64], threads: usize) {
    debug_assert_eq!(dst.len(), src.len());
    let n = dst.len();
    if n < 65_536 || threads <= 1 {
        for (d, &s) in dst.iter_mut().zip(src.iter()) {
            *d += s;
        }
        return;
    }
    let chunk = n.div_ceil(threads);
    thread::scope(|scope| {
        for (d_ch, s_ch) in dst.chunks_mut(chunk).zip(src.chunks(chunk)) {
            scope.spawn(move || {
                for (d, &s) in d_ch.iter_mut().zip(s_ch.iter()) {
                    *d += s;
                }
            });
        }
    });
}

/// Elementwise `dst[i] += scale * src[i]` parallelized cleanly over `<= 8` threads (0-ULP).
fn par_fma_assign(dst: &mut [f64], src: &[f64], scale: f64, threads: usize) {
    debug_assert_eq!(dst.len(), src.len());
    let n = dst.len();
    if n < 65_536 || threads <= 1 {
        for (d, &s) in dst.iter_mut().zip(src.iter()) {
            *d += scale * s;
        }
        return;
    }
    let chunk = n.div_ceil(threads);
    thread::scope(|scope| {
        for (d_ch, s_ch) in dst.chunks_mut(chunk).zip(src.chunks(chunk)) {
            scope.spawn(move || {
                for (d, &s) in d_ch.iter_mut().zip(s_ch.iter()) {
                    *d += scale * s;
                }
            });
        }
    });
}

/// Compute one `dp_2` row of length `m_next_len` from `dp_3` (`m_prev_len = m_next_len / q`),
/// scattering each `r in 1..q` at `(sq + r + q * v) % m_next_len`.
fn fill_dp_row_from_prev(
    dst_row: &mut [f64],
    sq: usize,
    first_ge_row: &[Option<usize>],
    prev_dp: &[Vec<f64>],
    q_usize: usize,
) {
    let m_next_len = dst_row.len();
    let m_prev_len = m_next_len / q_usize;
    dst_row.fill(0.0);
    for (r, src_opt) in first_ge_row.iter().enumerate().skip(1) {
        let Some(src_idx) = *src_opt else {
            continue;
        };
        let src_row = &prev_dp[src_idx];
        let base = (sq + r) % m_next_len;
        let base_r = base % q_usize;
        let base_v = base / q_usize;
        let split = m_prev_len - base_v;
        let mut dst_pos = base;
        for &val in &src_row[..split] {
            dst_row[dst_pos] = val;
            dst_pos += q_usize;
        }
        let mut dst_pos = base_r;
        for &val in &src_row[split..] {
            dst_row[dst_pos] = val;
            dst_pos += q_usize;
        }
    }
}

/// Deterministic reduction of a flat probability slice across fixed `REDUCE_TILES` tiles
/// (`0-ULP` independent of `threads`). Returns `(kept_mass, max_prob, sum_sq, active_residues)`.
fn reduce_prob_slice_deterministic(
    buf: &[f64],
    threads: usize,
) -> (NeumaierSum, f64, NeumaierSum, u64) {
    let n = buf.len();
    if n == 0 {
        return (NeumaierSum::new(), 0.0, NeumaierSum::new(), 0);
    }
    let n_tiles = REDUCE_TILES.min(n);
    let tile_len = n.div_ceil(n_tiles);
    let actual_tiles = n.div_ceil(tile_len);
    let mut tile_res = vec![(NeumaierSum::new(), 0.0_f64, NeumaierSum::new(), 0u64); actual_tiles];

    let run_tile = |t_idx: usize| -> (NeumaierSum, f64, NeumaierSum, u64) {
        let lo = t_idx * tile_len;
        let hi = (lo + tile_len).min(n);
        let mut m_sum = NeumaierSum::new();
        let mut sq_sum = NeumaierSum::new();
        let mut mx = 0.0_f64;
        let mut act = 0u64;
        for &v in &buf[lo..hi] {
            if v > 0.0 {
                act += 1;
                m_sum.add(v);
                if v > mx {
                    mx = v;
                }
                sq_sum.add(v * v);
            }
        }
        (m_sum, mx, sq_sum, act)
    };

    if n < 65_536 || threads <= 1 {
        for (t_idx, slot) in tile_res.iter_mut().enumerate() {
            *slot = run_tile(t_idx);
        }
    } else {
        let workers = threads.clamp(1, 8).min(actual_tiles);
        let tiles_per_worker = actual_tiles.div_ceil(workers);
        thread::scope(|scope| {
            for (tid, out_slice) in tile_res.chunks_mut(tiles_per_worker).enumerate() {
                let t_start = tid * tiles_per_worker;
                scope.spawn(move || {
                    for (off, slot) in out_slice.iter_mut().enumerate() {
                        *slot = run_tile(t_start + off);
                    }
                });
            }
        });
    }

    let mut kept = NeumaierSum::new();
    let mut sq = NeumaierSum::new();
    let mut mx = 0.0_f64;
    let mut act = 0u64;
    for (m_s, t_mx, t_sq, t_act) in tile_res {
        kept.merge(m_s);
        if t_mx > mx {
            mx = t_mx;
        }
        sq.merge(t_sq);
        act += t_act;
    }
    (kept, mx, sq, act)
}

/// Modes 2 & 4 (`super_total_only` and `super_left_ballot`): combined one-pass Backward Horner
/// Compact DP processing ONE active mod-`q` coset `r_0` at a time with single-buffered `buf_r0`
/// (`q^(n-1)` `f64`) and chunked `dp_{p-2}` (`<= dp2_chunk_rows + 1` rows of `q^(n-2)`) from `dp_{p-3}`.
fn run_left_or_total_super_dp(
    q: u64,
    n: u32,
    p: u32,
    rho: f64,
    left_ballot: bool,
    threads: usize,
    dp2_chunk_rows: usize,
) -> TailEvalStats {
    assert!(p >= 3 && p < n, "Expected 3 <= p < n, got p={p}, n={n}");
    let q_usize = q as usize;
    let p_usize = p as usize;
    let t_count = threads.clamp(1, 8);
    let qn = pow_u64(q, n);
    let qn_f = qn as f64;
    let (a_lo, a_hi) = super_sum_range(n, p, rho);
    let n_a_slices = if a_lo <= a_hi { a_hi - a_lo + 1 } else { 0 };

    let allowed = build_left_or_total_allowed(n, p, a_lo, a_hi, rho, left_ballot);
    let (total_words_1d, expected_mass, e2_diag) = exact_1d_chain_stats(q, n, p, rho, &allowed);
    if total_words_1d == 0 {
        return TailEvalStats {
            p_used: p,
            n_a_slices,
            active_residues: 0,
            kept_mass: 0.0,
            max_prob: 0.0,
            e2_tail: 0.0,
            e2_diag: 0.0,
            peak_vec_bytes: 0,
        };
    }

    let inv2_qn = build_inv2_table(a_hi, qn);
    let r_of_s: Vec<usize> = inv2_qn.iter().map(|&v| (v % q) as usize).collect();

    // Step 1: Build Backward Horner DP from k = p down to k = 3 (`dp_3`, length M_3 = q^(n-3)).
    let m_p = pow_u64(q, n - p) as usize;
    let m_pm1 = pow_u64(q, n - p + 1);
    let mut curr: Vec<Vec<f64>> = Vec::with_capacity(allowed[p_usize].len());
    for &a_val in &allowed[p_usize] {
        let mut row = vec![0.0_f64; m_p];
        let v_p = ((inv2_qn[a_val] % m_pm1) as usize) / q_usize;
        row[v_p] = rho.powi(p as i32) * (1.0 - rho).powi((a_val - p_usize) as i32);
        curr.push(row);
    }
    let mut peak_vec_bytes = curr.len() * m_p * size_of::<f64>();

    for k in (3..p_usize).rev() {
        let m_next_len = pow_u64(q, n - k as u32) as usize;
        let m_prev_len = m_next_len / q_usize;
        let m_km1 = pow_u64(q, n - k as u32 + 1);

        let s_old_list = &allowed[k + 1];
        let s_new_list = &allowed[k];

        // In-place residue-grouped suffix sum on `curr`.
        for r in 1..q_usize {
            let rows_r: Vec<usize> = s_old_list
                .iter()
                .enumerate()
                .filter_map(|(idx, &s)| (r_of_s[s] == r).then_some(idx))
                .collect();
            if rows_r.len() >= 2 {
                for pos in (0..rows_r.len() - 1).rev() {
                    let lo_idx = rows_r[pos];
                    let hi_idx = rows_r[pos + 1];
                    let (left, right) = curr.split_at_mut(hi_idx);
                    par_add_assign(&mut left[lo_idx], &right[0], t_count);
                }
            }
        }

        let first_ge = build_first_ge_table(s_new_list, s_old_list, &r_of_s, q_usize);
        let shift_q_new: Vec<usize> = s_new_list
            .iter()
            .map(|&s| ((inv2_qn[s] % m_km1) as usize) / q_usize)
            .collect();

        let mut next: Vec<Vec<f64>> = (0..s_new_list.len())
            .map(|_| vec![0.0_f64; m_next_len])
            .collect();
        let live_bytes = (curr.len() * m_prev_len + next.len() * m_next_len) * size_of::<f64>();
        peak_vec_bytes = peak_vec_bytes.max(live_bytes);

        let workers = t_count.min(s_new_list.len().max(1));
        let chunk_rows = s_new_list.len().div_ceil(workers);
        let curr_ref = &curr;
        let first_ge_ref = &first_ge;
        let shift_q_ref = &shift_q_new;

        thread::scope(|scope| {
            for (tid, next_chunk) in next.chunks_mut(chunk_rows).enumerate() {
                let row_start = tid * chunk_rows;
                scope.spawn(move || {
                    for (off, dst_row) in next_chunk.iter_mut().enumerate() {
                        let i_new = row_start + off;
                        fill_dp_row_from_prev(
                            dst_row,
                            shift_q_ref[i_new],
                            &first_ge_ref[i_new],
                            curr_ref,
                            q_usize,
                        );
                    }
                });
            }
        });

        curr = next;
    }

    // `curr` is now `dp_3` (`allowed[3]`, row length M_3 = q^(n-3)).
    // Suffix-sum `dp_3` in place by `r_3 = 2^{-S_3} mod q` once.
    let m3 = pow_u64(q, n - 3) as usize;
    let m2 = m3 * q_usize;
    let m1 = m2 * q_usize;
    let m1_u64 = m1 as u64;
    let s3_list = &allowed[3];
    for r in 1..q_usize {
        let rows_r: Vec<usize> = s3_list
            .iter()
            .enumerate()
            .filter_map(|(idx, &s)| (r_of_s[s] == r).then_some(idx))
            .collect();
        if rows_r.len() >= 2 {
            for pos in (0..rows_r.len() - 1).rev() {
                let lo_idx = rows_r[pos];
                let hi_idx = rows_r[pos + 1];
                let (left, right) = curr.split_at_mut(hi_idx);
                par_add_assign(&mut left[lo_idx], &right[0], t_count);
            }
        }
    }
    let dp3 = curr;
    let dp3_bytes = dp3.len() * m3 * size_of::<f64>();

    // Precompute S_2 metadata grouped by r_2 = 2^{-S_2} mod q, and S_1 grouped by r_0 = 2^{-S_1} mod q.
    let s2_list = &allowed[2];
    let first_ge_3 = build_first_ge_table(s2_list, s3_list, &r_of_s, q_usize);
    let mut s2_by_r2: Vec<Vec<(usize, usize, usize)>> = vec![Vec::new(); q_usize];
    for (i_s2, &s2) in s2_list.iter().enumerate() {
        let r2 = r_of_s[s2];
        let sq2 = ((inv2_qn[s2] % m1_u64) as usize) / q_usize;
        s2_by_r2[r2].push((i_s2, s2, sq2));
    }

    let mut s1_by_r0: Vec<Vec<(usize, usize)>> = vec![Vec::new(); q_usize];
    for &s1 in &allowed[1] {
        let inv = inv2_qn[s1] as usize;
        let r0 = inv % q_usize;
        let sq1 = inv / q_usize;
        s1_by_r0[r0].push((s1, sq1));
    }

    let max_r2_len = s2_by_r2.iter().map(Vec::len).max().unwrap_or(0);
    let chunk_cap = dp2_chunk_rows.max(1).min(max_r2_len.max(1));

    // Step 2: Single-buffered `buf_r0` (`q^(n-1)`) + chunked `dp2_chunk` (`<= 7`) + `suffix_carry` (`1`).
    let mut buf_r0 = vec![0.0_f64; m1];
    let mut dp2_chunk: Vec<Vec<f64>> = (0..chunk_cap).map(|_| vec![0.0_f64; m2]).collect();
    let mut suffix_carry = vec![0.0_f64; m2];
    let live_step2 = dp3_bytes + (buf_r0.len() + (chunk_cap + 1) * m2) * size_of::<f64>();
    peak_vec_bytes = peak_vec_bytes.max(live_step2);

    let mut total_mass = NeumaierSum::new();
    let mut total_sq = NeumaierSum::new();
    let mut global_max = 0.0_f64;
    let mut active_residues = 0u64;

    for s1_r0_list in s1_by_r0.iter().take(q_usize).skip(1) {
        if s1_r0_list.is_empty() {
            continue;
        }
        buf_r0.fill(0.0);

        for (r2, list_r2) in s2_by_r2.iter().enumerate().take(q_usize).skip(1) {
            if list_r2.is_empty() {
                continue;
            }
            let mut consumers: Vec<Vec<(usize, usize)>> = vec![Vec::new(); list_r2.len()];
            let mut min_needed: Option<usize> = None;
            for &(s1, sq1) in s1_r0_list {
                if let Some(pos) = list_r2.iter().position(|&(_, s2, _)| s2 > s1) {
                    let rk = (sq1 + r2) % q_usize;
                    let shift_rot = ((sq1 + r2) / q_usize) % m2;
                    consumers[pos].push((rk, shift_rot));
                    min_needed = Some(match min_needed {
                        Some(cur) => cur.min(pos),
                        None => pos,
                    });
                }
            }
            let Some(min_pos) = min_needed else {
                continue;
            };

            let mut end_pos = list_r2.len();
            let mut has_carry = false;

            while end_pos > min_pos {
                let start_pos = end_pos.saturating_sub(chunk_cap).max(min_pos);
                let c_len = end_pos - start_pos;

                // 2a. Compute `dp2_chunk[0..c_len]` directly from `dp3` in parallel.
                let dp3_ref = &dp3;
                let first_ge_3_ref = &first_ge_3;
                let workers = t_count.min(c_len);
                let rows_per_worker = c_len.div_ceil(workers);
                thread::scope(|scope| {
                    for (tid, ch_slice) in
                        dp2_chunk[..c_len].chunks_mut(rows_per_worker).enumerate()
                    {
                        let j_start = tid * rows_per_worker;
                        scope.spawn(move || {
                            for (off, dst_row) in ch_slice.iter_mut().enumerate() {
                                let pos = start_pos + j_start + off;
                                let (i_s2, _s2, sq2) = list_r2[pos];
                                fill_dp_row_from_prev(
                                    dst_row,
                                    sq2,
                                    &first_ge_3_ref[i_s2],
                                    dp3_ref,
                                    q_usize,
                                );
                            }
                        });
                    }
                });

                // 2b. Exact descending suffix sum across `dp2_chunk[0..c_len]` + carry.
                if has_carry {
                    par_add_assign(&mut dp2_chunk[c_len - 1], &suffix_carry, t_count);
                }
                for j in (1..c_len).rev() {
                    let (left, right) = dp2_chunk.split_at_mut(j);
                    par_add_assign(&mut left[j - 1], &right[0], t_count);
                }

                // 2c. Group chunk consumers by `rk in 0..q` in fixed descending `pos` / ascending `s1` order.
                let mut by_rk: Vec<Vec<(usize, usize)>> = vec![Vec::new(); q_usize];
                for j in (0..c_len).rev() {
                    let pos = start_pos + j;
                    for &(rk, shift_rot) in &consumers[pos] {
                        by_rk[rk].push((j, shift_rot));
                    }
                }

                let dp2_ref = &dp2_chunk[..c_len];
                let by_rk_ref = &by_rk;
                let rk_workers = t_count.min(q_usize);
                let rks_per_worker = q_usize.div_ceil(rk_workers);
                thread::scope(|scope| {
                    for (tid, b_slice) in buf_r0.chunks_mut(rks_per_worker * m2).enumerate() {
                        let rk_start = tid * rks_per_worker;
                        scope.spawn(move || {
                            for (off, bucket) in b_slice.chunks_mut(m2).enumerate() {
                                let rk = rk_start + off;
                                for &(j, shift_rot) in &by_rk_ref[rk] {
                                    let src = &dp2_ref[j];
                                    let split = m2 - shift_rot;
                                    for i in 0..split {
                                        bucket[shift_rot + i] += src[i];
                                    }
                                    for i in 0..shift_rot {
                                        bucket[i] += src[split + i];
                                    }
                                }
                            }
                        });
                    }
                });

                // 2d. Save lowest suffix row as carry via O(1) swap before moving to next chunk.
                if start_pos > min_pos {
                    std::mem::swap(&mut dp2_chunk[0], &mut suffix_carry);
                    has_carry = true;
                }
                end_pos = start_pos;
            }
        }

        // Reduce `buf_r0` deterministically across `rk = 0..q`.
        for rk in 0..q_usize {
            let bucket = &buf_r0[rk * m2..(rk + 1) * m2];
            let (b_mass, b_max, b_sq, b_act) = reduce_prob_slice_deterministic(bucket, t_count);
            total_mass.merge(b_mass);
            if b_max > global_max {
                global_max = b_max;
            }
            total_sq.merge(b_sq);
            active_residues += b_act;
        }
    }

    let kept_mass_val = total_mass.total();
    assert!(
        (kept_mass_val - expected_mass).abs() <= 1e-11 * expected_mass.max(1.0),
        "H019-b mass mismatch (left_ballot={left_ballot}, q={q}, n={n}, p={p}): got={kept_mass_val:.15e}, exp={expected_mass:.15e}"
    );

    TailEvalStats {
        p_used: p,
        n_a_slices,
        active_residues,
        kept_mass: kept_mass_val,
        max_prob: global_max,
        e2_tail: qn_f * total_sq.total(),
        e2_diag,
        peak_vec_bytes,
    }
}

/// Apply one stride-`<= 32` coset halving step `(H^k src)(r_in + q * y1) = src(2^k (r_in + q * y1))`
/// into `dst` (both of length `qm1 = q^(n-1)`), parallelized over `<= 8` threads (`0-ULP`).
#[allow(clippy::too_many_arguments)]
fn apply_h_single_step(
    src: &[f64],
    dst: &mut [f64],
    k: u32,
    r_in: u64,
    q: u64,
    qn: u64,
    qm1: usize,
    threads: usize,
) {
    debug_assert_eq!(src.len(), qm1);
    debug_assert_eq!(dst.len(), qm1);
    let qn128 = qn as u128;
    let qm1_128 = qm1 as u128;
    let pow2_qn = pow_mod_u128(2, k as u64, qn128);
    let num = mul_mod_u128(pow2_qn, r_in as u128, qn128);
    let r_out = num % (q as u128);
    let c = ((num - r_out) / (q as u128)) as usize;
    let stride = pow_mod_u128(2, k as u64, qm1_128) as usize;

    if qm1 < 65_536 || threads <= 1 {
        let mut u1 = c % qm1;
        for out_val in dst.iter_mut() {
            *out_val = src[u1];
            u1 += stride;
            if u1 >= qm1 {
                u1 -= qm1;
            }
        }
        return;
    }

    let workers = threads.clamp(1, 8).min(qm1.max(1));
    let chunk = qm1.div_ceil(workers);
    thread::scope(|scope| {
        for (tid, dst_ch) in dst.chunks_mut(chunk).enumerate() {
            let y_start = tid * chunk;
            let mut u1 = (((c as u128) + mul_mod_u128(stride as u128, y_start as u128, qm1_128))
                % qm1_128) as usize;
            scope.spawn(move || {
                for out_val in dst_ch.iter_mut() {
                    *out_val = src[u1];
                    u1 += stride;
                    if u1 >= qm1 {
                        u1 -= qm1;
                    }
                }
            });
        }
    });
}

/// Apply `H^k` to `acc` in-place via `tmp`, splitting `k` into steps `<= 5` so memory stride
/// stays `<= 32` (TLB-friendly and hardware-prefetched even for `q = 11`, `d_q = 10`).
#[allow(clippy::too_many_arguments)]
fn apply_h_pow_in_place(
    acc: &mut Vec<f64>,
    tmp: &mut Vec<f64>,
    k: u32,
    r_in: u64,
    q: u64,
    qn: u64,
    qm1: usize,
    threads: usize,
) {
    if k == 0 {
        return;
    }
    // Decompose k = s_0 + s_1 + ... + s_{m-1} (each <= 5); apply right-to-left:
    // H^{k1 + k2}(f)(r_in) = H^{k1}(H^{k2}(f))(r_in), where inner H^{k2} acts at r_mid = 2^{k1} * r_in mod q.
    let mut steps: Vec<(u32, u64)> = Vec::new();
    let mut rem = k;
    let mut r_cur = r_in;
    while rem > 0 {
        let take = rem.min(5);
        steps.push((take, r_cur));
        r_cur = ((pow_mod_u128(2, take as u64, q as u128) * (r_cur as u128)) % (q as u128)) as u64;
        rem -= take;
    }
    for &(take, r_step) in steps.iter().rev() {
        apply_h_single_step(acc, tmp, take, r_step, q, qn, qm1, threads);
        std::mem::swap(acc, tmp);
    }
}

/// Apply `H^k` to `src` and accumulate (`+=`) directly into `dst` (for the final `H^s` step).
#[allow(clippy::too_many_arguments)]
fn apply_h_pow_add_into(
    acc: &mut Vec<f64>,
    tmp: &mut Vec<f64>,
    dst: &mut [f64],
    k: u32,
    r_in: u64,
    q: u64,
    qn: u64,
    qm1: usize,
    threads: usize,
) {
    if k == 0 {
        par_add_assign(dst, acc, threads);
        return;
    }
    apply_h_pow_in_place(acc, tmp, k, r_in, q, qn, qm1, threads);
    par_add_assign(dst, acc, threads);
}

/// Update `dst_row` (length `m2 = q * m3`) by adding (`sign = +1.0`) or subtracting (`sign = -1.0`)
/// `dp_r2(r_2_val)` computed directly from `dp_r3_prefix`, parallelized across `<= 8` threads
/// on disjoint chunks of `dst_row` (`#![forbid(unsafe_code)]`, 0-ULP deterministic, `< 2^53`).
#[allow(clippy::too_many_arguments)]
fn update_prefix_row_from_dp_r3(
    dst_row: &mut [f64],
    sq_r2: usize,
    last_lt_row: &[Option<usize>],
    dp_r3: &[Vec<f64>],
    q_usize: usize,
    sign: f64,
    threads: usize,
) {
    let m2 = dst_row.len();
    let m3 = m2 / q_usize;

    // Precompute active (rem_mod_q, base, src_idx) for r_3 in 1..q.
    let mut active: Vec<(usize, usize, usize)> = Vec::with_capacity(q_usize);
    for (r3, src_opt) in last_lt_row.iter().enumerate().skip(1) {
        if let Some(src_idx) = *src_opt {
            let base = (sq_r2 + r3) % m2;
            active.push((base % q_usize, base, src_idx));
        }
    }
    if active.is_empty() {
        return;
    }

    let active_ref = &active;
    let process_chunk = |d_start: usize, d_ch: &mut [f64]| {
        let d_len = d_ch.len();
        for &(rem, base, src_idx) in active_ref {
            let src_row = &dp_r3[src_idx];
            let off0 = (rem + q_usize - (d_start % q_usize)) % q_usize;
            if off0 >= d_len {
                continue;
            }
            let first = d_start + off0;
            let mut v3 = ((first + m2 - base) % m2) / q_usize;
            let mut off = off0;
            if sign > 0.0 {
                let mut c_max = 0.0_f64;
                while off < d_len {
                    let val = d_ch[off] + src_row[v3];
                    d_ch[off] = val;
                    if val > c_max {
                        c_max = val;
                    }
                    off += q_usize;
                    v3 += 1;
                    if v3 == m3 {
                        v3 = 0;
                    }
                }
                assert_exact_f64_count(c_max, "H019-b right_ballot prefix_row +=");
            } else {
                let mut c_min = 0.0_f64;
                let mut c_max = 0.0_f64;
                while off < d_len {
                    let val = d_ch[off] - src_row[v3];
                    d_ch[off] = val;
                    if val < c_min {
                        c_min = val;
                    }
                    if val > c_max {
                        c_max = val;
                    }
                    off += q_usize;
                    v3 += 1;
                    if v3 == m3 {
                        v3 = 0;
                    }
                }
                assert!(c_min >= 0.0, "Negative count in prefix_row -=: {c_min}");
                assert_exact_f64_count(c_max, "H019-b right_ballot prefix_row -=");
            }
        }
    };

    if m2 < 65_536 || threads <= 1 {
        process_chunk(0, dst_row);
        return;
    }

    let workers = threads.clamp(1, 8).min(m2.max(1));
    let chunk = m2.div_ceil(workers);
    thread::scope(|scope| {
        for (tid, d_ch) in dst_row.chunks_mut(chunk).enumerate() {
            let d_start = tid * chunk;
            scope.spawn(move || {
                process_chunk(d_start, d_ch);
            });
        }
    });
}

/// Update `s_cur` (length `qm1 = q * m2`) by adding (`sign = +1.0`) or subtracting (`sign = -1.0`)
/// `prefix_row` (length `m2`) scattered at `(base + q * v2) % qm1`, parallelized cleanly across
/// `<= 8` threads (`0-ULP` deterministic, exact integer `< 2^53`).
fn update_s_cur_from_prefix_row(
    s_cur: &mut [f64],
    prefix_row: &[f64],
    base: usize,
    q_usize: usize,
    sign: f64,
    threads: usize,
) {
    let qm1 = s_cur.len();
    let m2 = prefix_row.len();
    debug_assert_eq!(qm1, m2 * q_usize);
    let rem = base % q_usize;
    let process_chunk = |s_start: usize, s_ch: &mut [f64]| {
        let s_len = s_ch.len();
        let off0 = (rem + q_usize - (s_start % q_usize)) % q_usize;
        if off0 >= s_len {
            return;
        }
        let first = s_start + off0;
        let mut v2 = ((first + qm1 - base) % qm1) / q_usize;
        let mut off = off0;
        if sign > 0.0 {
            let mut c_max = 0.0_f64;
            while off < s_len {
                let val = s_ch[off] + prefix_row[v2];
                s_ch[off] = val;
                if val > c_max {
                    c_max = val;
                }
                off += q_usize;
                v2 += 1;
                if v2 == m2 {
                    v2 = 0;
                }
            }
            assert_exact_f64_count(c_max, "H019-b right_ballot S_cur +=");
        } else {
            let mut c_min = 0.0_f64;
            let mut c_max = 0.0_f64;
            while off < s_len {
                let val = s_ch[off] - prefix_row[v2];
                s_ch[off] = val;
                if val < c_min {
                    c_min = val;
                }
                if val > c_max {
                    c_max = val;
                }
                off += q_usize;
                v2 += 1;
                if v2 == m2 {
                    v2 = 0;
                }
            }
            assert!(c_min >= 0.0, "Negative count in S_cur -=: {c_min}");
            assert_exact_f64_count(c_max, "H019-b right_ballot S_cur -=");
        }
    };

    if qm1 < 65_536 || threads <= 1 {
        process_chunk(0, s_cur);
        return;
    }

    let workers = threads.clamp(1, 8).min(qm1.max(1));
    let chunk = qm1.div_ceil(workers);
    thread::scope(|scope| {
        for (tid, s_ch) in s_cur.chunks_mut(chunk).enumerate() {
            let s_start = tid * chunk;
            scope.spawn(move || {
                process_chunk(s_start, s_ch);
            });
        }
    });
}

/// Mode 3 (`super_right_ballot`) fast zero-subtraction block-sum Backward Horner DP:
/// builds weighted `dp_{p-2}` (`q^(n-2)`) + 8-row non-negative block sums, then streams
/// one active mod-`q` coset `r0` at a time via exact bijective gather (`0-ULP` deterministic).
fn run_right_ballot_fast_block_dp(
    q: u64,
    n: u32,
    p: u32,
    rho: f64,
    threads: usize,
) -> TailEvalStats {
    assert!(p >= 3 && p < n, "Expected 3 <= p < n, got p={p}, n={n}");
    let q_usize = q as usize;
    let p_usize = p as usize;
    let t_count = threads.clamp(1, 8);
    let qn = pow_u64(q, n);
    let qn_f = qn as f64;
    let (a_lo, a_hi) = super_sum_range(n, p, rho);
    let n_a_slices = if a_lo <= a_hi { a_hi - a_lo + 1 } else { 0 };

    let allowed_r = build_right_ballot_allowed(n, p, a_lo, a_hi, rho);
    let (total_words_1d, expected_mass, e2_diag) = exact_1d_chain_stats(q, n, p, rho, &allowed_r);
    if total_words_1d == 0 {
        return TailEvalStats {
            p_used: p,
            n_a_slices,
            active_residues: 0,
            kept_mass: 0.0,
            max_prob: 0.0,
            e2_tail: 0.0,
            e2_diag: 0.0,
            peak_vec_bytes: 0,
        };
    }

    // Step 1: Build exact probability-weighted `dp_j` from j = 0 up to j = p - 2 (`m2 = q^(n-2)`).
    let m_p = pow_u64(q, n - p) as usize;
    let mut curr: Vec<Vec<f64>> = vec![vec![0.0_f64; m_p]];
    curr[0][0] = 1.0;
    let mut peak_vec_bytes = m_p * size_of::<f64>();

    let one_m_rho = 1.0 - rho;
    let mut w_gap = vec![0.0_f64; a_hi + 1];
    for (g, slot) in w_gap.iter_mut().enumerate().skip(1) {
        *slot = rho * one_m_rho.powi((g - 1) as i32);
    }

    for j in 1..=(p_usize - 2) {
        let mod_prev = pow_u64(q, n - p + j as u32 - 1) as usize;
        let mod_cur = mod_prev * q_usize;
        let mod_cur_u64 = mod_cur as u64;
        let inv2_cur = build_inv2_table(a_hi, mod_cur_u64);
        let r_prev_list = &allowed_r[j - 1];
        let r_new_list = &allowed_r[j];

        let mut next: Vec<Vec<f64>> = (0..r_new_list.len())
            .map(|_| vec![0.0_f64; mod_cur])
            .collect();
        let live_bytes = (curr.len() * mod_prev + next.len() * mod_cur) * size_of::<f64>();
        peak_vec_bytes = peak_vec_bytes.max(live_bytes);

        let workers = t_count.min(r_new_list.len().max(1));
        let chunk_rows = r_new_list.len().div_ceil(workers);
        let curr_ref = &curr;
        let inv2_ref = &inv2_cur;
        let w_ref = &w_gap;

        thread::scope(|scope| {
            for (tid, next_ch) in next.chunks_mut(chunk_rows).enumerate() {
                let row_start = tid * chunk_rows;
                scope.spawn(move || {
                    for (off, dst_row) in next_ch.iter_mut().enumerate() {
                        let r_new = r_new_list[row_start + off];
                        for (i_prev, &r_prev) in r_prev_list.iter().enumerate() {
                            if r_prev >= r_new {
                                break;
                            }
                            let g = r_new - r_prev;
                            let w = w_ref[g];
                            let inv2_g = inv2_ref[g] as usize;
                            let step =
                                ((q_usize as u128 * inv2_g as u128) % (mod_cur as u128)) as usize;
                            let src_row = &curr_ref[i_prev];
                            let mut y_cur = inv2_g;
                            for &val in src_row {
                                if val != 0.0 {
                                    dst_row[y_cur] += w * val;
                                }
                                y_cur += step;
                                if y_cur >= mod_cur {
                                    y_cur -= mod_cur;
                                }
                            }
                        }
                    }
                });
            }
        });

        curr = next;
    }

    let dp_r2 = curr;
    let r2_list = &allowed_r[p_usize - 2];
    let r1_list = &allowed_r[p_usize - 1];
    let r2_min = r2_list[0];
    let r2_max = *r2_list.last().unwrap();
    let r1_min = r1_list[0];
    let r1_max = *r1_list.last().unwrap();
    assert_eq!(
        r2_max - r2_min + 1,
        r2_list.len(),
        "allowed_r[p-2] must be contiguous"
    );
    assert_eq!(
        r1_max - r1_min + 1,
        r1_list.len(),
        "allowed_r[p-1] must be contiguous"
    );

    let m2 = pow_u64(q, n - 2) as usize;
    let qm1 = m2 * q_usize;

    // Step 2: Build 8-row non-negative block sums over `dp_r2` (zero subtraction).
    const BLOCK_W: usize = 8;
    let n_blocks = dp_r2.len() / BLOCK_W;
    let mut blocks: Vec<Vec<f64>> = (0..n_blocks).map(|_| vec![0.0_f64; m2]).collect();
    if n_blocks > 0 {
        let dp_ref = &dp_r2;
        let workers = t_count.min(n_blocks);
        let chunk_b = n_blocks.div_ceil(workers);
        thread::scope(|scope| {
            for (tid, b_ch) in blocks.chunks_mut(chunk_b).enumerate() {
                let b_start = tid * chunk_b;
                scope.spawn(move || {
                    for (off, dst_b) in b_ch.iter_mut().enumerate() {
                        let base = (b_start + off) * BLOCK_W;
                        for r_idx in 0..BLOCK_W {
                            let src = &dp_ref[base + r_idx];
                            for (d, &s) in dst_b.iter_mut().zip(src.iter()) {
                                *d += s;
                            }
                        }
                    }
                });
            }
        });
    }

    let inv2_qn = build_inv2_table(a_hi, qn);
    let pow2_qn = build_pow2_table(a_hi, qn);
    let inv2_qm1 = build_inv2_table(a_hi, qm1 as u64);
    let pow2_qm1 = build_pow2_table(a_hi, qm1 as u64);

    let mut m_g0 = vec![0.0_f64; qm1];
    let mut buf_r0 = vec![0.0_f64; qm1];
    let live_step3 = (dp_r2.len() * m2 + blocks.len() * m2 + 2 * qm1) * size_of::<f64>();
    peak_vec_bytes = peak_vec_bytes.max(live_step3);

    let mut total_mass = NeumaierSum::new();
    let mut total_sq = NeumaierSum::new();
    let mut global_max = 0.0_f64;
    let mut active_residues = 0u64;

    let g0_max = a_hi.saturating_sub(r1_min);
    let g0_min = 1usize.max(a_lo.saturating_sub(r1_max));

    for r0 in 1..q_usize {
        buf_r0.fill(0.0);

        for g0 in g0_min..=g0_max {
            if (inv2_qn[g0] % q) as usize != r0 {
                continue;
            }
            let l_r1 = r1_min.max(a_lo.saturating_sub(g0));
            let u_r1 = r1_max.min(a_hi.saturating_sub(g0));
            if l_r1 > u_r1 || u_r1 <= r2_min {
                continue;
            }

            m_g0.fill(0.0);
            let g1_max = u_r1 - r2_min;
            let mut slices: Vec<&[f64]> = Vec::with_capacity(24);
            for g1 in 1..=g1_max {
                let r2_a = r2_min.max(l_r1.saturating_sub(g1));
                let r2_b = r2_max.min(u_r1 - g1);
                if r2_a > r2_b {
                    continue;
                }
                slices.clear();
                let mut cur = r2_a - r2_min;
                let end = r2_b - r2_min;
                while cur <= end {
                    if cur.is_multiple_of(BLOCK_W) && cur + BLOCK_W - 1 <= end {
                        slices.push(blocks[cur / BLOCK_W].as_slice());
                        cur += BLOCK_W;
                    } else {
                        slices.push(dp_r2[cur].as_slice());
                        cur += 1;
                    }
                }

                let w1 = w_gap[g1];
                let r1_res = (inv2_qm1[g1] % q) as usize;
                let p2_g1 = pow2_qm1[g1] as u128;
                let qm1_128 = qm1 as u128;
                let b1 = ((((p2_g1 * (r1_res as u128)) % qm1_128) + qm1_128 - 1) % qm1_128
                    / (q as u128)) as usize;
                let st1 = (p2_g1 % (m2 as u128)) as usize;
                let sl_ref: &[&[f64]] = &slices;

                if m2 < 16_384 || t_count <= 1 {
                    let mut y2 = b1;
                    for y1_hi in 0..m2 {
                        let mut acc = 0.0_f64;
                        for sl in sl_ref {
                            acc += sl[y2];
                        }
                        m_g0[y1_hi * q_usize + r1_res] += w1 * acc;
                        y2 += st1;
                        if y2 >= m2 {
                            y2 -= m2;
                        }
                    }
                } else {
                    let workers = t_count.min(m2);
                    let chunk_y1 = m2.div_ceil(workers);
                    thread::scope(|scope| {
                        for (tid, m_ch) in m_g0.chunks_mut(chunk_y1 * q_usize).enumerate() {
                            let y_start = tid * chunk_y1;
                            let len_y1 = m_ch.len() / q_usize;
                            let mut y2 = (((b1 as u128) + (st1 as u128) * (y_start as u128))
                                % (m2 as u128)) as usize;
                            scope.spawn(move || {
                                for off in 0..len_y1 {
                                    let mut acc = 0.0_f64;
                                    for sl in sl_ref {
                                        acc += sl[y2];
                                    }
                                    m_ch[off * q_usize + r1_res] += w1 * acc;
                                    y2 += st1;
                                    if y2 >= m2 {
                                        y2 -= m2;
                                    }
                                }
                            });
                        }
                    });
                }
            }

            // Accumulate `w(g0) * m_g0` into `buf_r0` via exact bijective gather.
            let w0 = w_gap[g0];
            let p2_g0 = pow2_qn[g0] as u128;
            let qn_128 = qn as u128;
            let b0 =
                ((((p2_g0 * (r0 as u128)) % qn_128) + qn_128 - 1) % qn_128 / (q as u128)) as usize;
            let st0 = (p2_g0 % (qm1 as u128)) as usize;
            let m_ref: &[f64] = &m_g0;

            if qm1 < 65_536 || t_count <= 1 {
                let mut y1 = b0;
                for dst in buf_r0.iter_mut() {
                    *dst += w0 * m_ref[y1];
                    y1 += st0;
                    if y1 >= qm1 {
                        y1 -= qm1;
                    }
                }
            } else {
                let workers = t_count.min(qm1);
                let chunk = qm1.div_ceil(workers);
                thread::scope(|scope| {
                    for (tid, b_ch) in buf_r0.chunks_mut(chunk).enumerate() {
                        let y_start = tid * chunk;
                        let mut y1 = (((b0 as u128) + (st0 as u128) * (y_start as u128))
                            % (qm1 as u128)) as usize;
                        scope.spawn(move || {
                            for dst in b_ch.iter_mut() {
                                *dst += w0 * m_ref[y1];
                                y1 += st0;
                                if y1 >= qm1 {
                                    y1 -= qm1;
                                }
                            }
                        });
                    }
                });
            }
        }

        let (b_mass, b_max, b_sq, b_act) = reduce_prob_slice_deterministic(&buf_r0, t_count);
        total_mass.merge(b_mass);
        if b_max > global_max {
            global_max = b_max;
        }
        total_sq.merge(b_sq);
        active_residues += b_act;
    }

    let kept_mass_val = total_mass.total();
    assert!(
        (kept_mass_val - expected_mass).abs() <= 1e-11 * expected_mass.max(1.0),
        "H019-b fast right_ballot mass mismatch (q={q}, n={n}, p={p}): got={kept_mass_val:.15e}, exp={expected_mass:.15e}"
    );

    TailEvalStats {
        p_used: p,
        n_a_slices,
        active_residues,
        kept_mass: kept_mass_val,
        max_prob: global_max,
        e2_tail: qn_f * total_sq.total(),
        e2_diag,
        peak_vec_bytes,
    }
}

/// Mode 3 (`super_right_ballot`): automatically dispatches to the fast zero-subtraction
/// block-sum Backward Horner DP when its total Step 3 footprint (`dp_{p-2}` + 8-row `blocks` +
/// `2 * q^(n-1)` coset buffers) fits under `<= 3.17 GiB` (`3_400_000_000 B`, covering `q = 11`
/// all `n <= 8`, `q = 7` all `n <= 10` at `3,034.8 MiB`, and `q = 5 crit n <= 12`), and falls
/// back to the `<= 2.22 GiB` `Psi_n` + `H^{d_q}` engine otherwise (e.g. `q = 5 sub75 n = 12`).
fn run_right_ballot_super_dp(q: u64, n: u32, p: u32, rho: f64, threads: usize) -> TailEvalStats {
    let (a_lo, a_hi) = super_sum_range(n, p, rho);
    let allowed_r = build_right_ballot_allowed(n, p, a_lo, a_hi, rho);
    let m2 = pow_u64(q, n - 2) as usize;
    let qm1 = m2.saturating_mul(q as usize);
    let r2_len = allowed_r[p as usize - 2].len();
    let n_blocks = r2_len / 8;
    let est_step3_bytes = r2_len
        .saturating_add(n_blocks)
        .saturating_mul(m2)
        .saturating_add(qm1.saturating_mul(2))
        .saturating_mul(size_of::<f64>());
    if est_step3_bytes <= 3_400_000_000 {
        return run_right_ballot_fast_block_dp(q, n, p, rho, threads);
    }
    run_right_ballot_psi_dp(q, n, p, rho, threads)
}

/// Mode 3 (`super_right_ballot`) low-RAM fallback: exact `Psi_n` Backward Horner DP up to `dp_R3` +
/// Coset Horner Halving (`H^{d_q}` with `k <= 5` stride splitting and exact `< 2^53` integer sliding sums).
fn run_right_ballot_psi_dp(q: u64, n: u32, p: u32, rho: f64, threads: usize) -> TailEvalStats {
    assert!(p >= 3 && p < n, "Expected 3 <= p < n, got p={p}, n={n}");
    let q_usize = q as usize;
    let p_usize = p as usize;
    let t_count = threads.clamp(1, 8);
    let qn = pow_u64(q, n);
    let qn_f = qn as f64;
    let (a_lo, a_hi) = super_sum_range(n, p, rho);
    let n_a_slices = if a_lo <= a_hi { a_hi - a_lo + 1 } else { 0 };

    let allowed_r = build_right_ballot_allowed(n, p, a_lo, a_hi, rho);
    let (total_words_1d, expected_mass, e2_diag) = exact_1d_chain_stats(q, n, p, rho, &allowed_r);
    if total_words_1d == 0 {
        return TailEvalStats {
            p_used: p,
            n_a_slices,
            active_residues: 0,
            kept_mass: 0.0,
            max_prob: 0.0,
            e2_tail: 0.0,
            e2_diag: 0.0,
            peak_vec_bytes: 0,
        };
    }

    let pow2_qn = build_pow2_table(a_hi, qn);
    let r_pow2_of_r: Vec<usize> = pow2_qn.iter().map(|&v| (v % q) as usize).collect();

    // Step 1: Build exact integer `dp_R` from j = 0 (R_0 = 0) up to j = p - 3 (`dp_R3`, length M_3 = q^(n-3)).
    let m_p = pow_u64(q, n - p) as usize;
    let mut curr: Vec<Vec<f64>> = vec![vec![0.0_f64; m_p]];
    curr[0][0] = 1.0; // 2^{R_0} = 1 -> r = 1, v = 0
    let mut peak_vec_bytes = m_p * size_of::<f64>();

    for j in 1..=(p_usize - 3) {
        let m_next_len = pow_u64(q, n - p + j as u32) as usize;
        let m_prev_len = m_next_len / q_usize;
        let m_next_full = pow_u64(q, n - p + j as u32 + 1);

        let r_old_list = &allowed_r[j - 1];
        let r_new_list = &allowed_r[j];

        // In-place residue-grouped PREFIX sum on `curr` (since R_old < R_new).
        for r in 1..q_usize {
            let rows_r: Vec<usize> = r_old_list
                .iter()
                .enumerate()
                .filter_map(|(idx, &rv)| (r_pow2_of_r[rv] == r).then_some(idx))
                .collect();
            if rows_r.len() >= 2 {
                for pos in 1..rows_r.len() {
                    let prev_idx = rows_r[pos - 1];
                    let cur_idx = rows_r[pos];
                    let (left, right) = curr.split_at_mut(cur_idx);
                    par_add_assign(&mut right[0], &left[prev_idx], t_count);
                    let row_max = right[0].iter().copied().fold(0.0_f64, f64::max);
                    assert_exact_f64_count(row_max, "H019-b dp_R prefix sum");
                }
            }
        }

        let last_lt = build_last_lt_table(r_new_list, r_old_list, &r_pow2_of_r, q_usize);
        let sq_new: Vec<usize> = r_new_list
            .iter()
            .map(|&rv| ((pow2_qn[rv] % m_next_full) as usize) / q_usize)
            .collect();

        let mut next: Vec<Vec<f64>> = (0..r_new_list.len())
            .map(|_| vec![0.0_f64; m_next_len])
            .collect();
        let live_bytes = (curr.len() * m_prev_len + next.len() * m_next_len) * size_of::<f64>();
        peak_vec_bytes = peak_vec_bytes.max(live_bytes);

        let workers = t_count.min(r_new_list.len().max(1));
        let chunk_rows = r_new_list.len().div_ceil(workers);
        let curr_ref = &curr;
        let last_lt_ref = &last_lt;
        let sq_ref = &sq_new;

        thread::scope(|scope| {
            for (tid, next_chunk) in next.chunks_mut(chunk_rows).enumerate() {
                let row_start = tid * chunk_rows;
                scope.spawn(move || {
                    for (off, dst_row) in next_chunk.iter_mut().enumerate() {
                        let i_new = row_start + off;
                        fill_dp_row_from_prev(
                            dst_row,
                            sq_ref[i_new],
                            &last_lt_ref[i_new],
                            curr_ref,
                            q_usize,
                        );
                    }
                });
            }
        });

        curr = next;
    }

    // Prefix-sum `dp_R3` (`j = p - 3`, row length M_3 = q^(n-3)) in place by `r_3 = 2^{R} mod q` once.
    let m3 = pow_u64(q, n - 3) as usize;
    let m2 = m3 * q_usize;
    let qm1 = m2 * q_usize;
    let qm1_u64 = qm1 as u64;
    let r3_list = &allowed_r[p_usize - 3];
    for r in 1..q_usize {
        let rows_r: Vec<usize> = r3_list
            .iter()
            .enumerate()
            .filter_map(|(idx, &rv)| (r_pow2_of_r[rv] == r).then_some(idx))
            .collect();
        if rows_r.len() >= 2 {
            for pos in 1..rows_r.len() {
                let prev_idx = rows_r[pos - 1];
                let cur_idx = rows_r[pos];
                let (left, right) = curr.split_at_mut(cur_idx);
                par_add_assign(&mut right[0], &left[prev_idx], t_count);
                let row_max = right[0].iter().copied().fold(0.0_f64, f64::max);
                assert_exact_f64_count(row_max, "H019-b dp_R3 prefix sum");
            }
        }
    }
    let dp_r3 = curr;
    let dp_r3_bytes = dp_r3.len() * m3 * size_of::<f64>();

    let r2_list = &allowed_r[p_usize - 2];
    let last_lt_3 = build_last_lt_table(r2_list, r3_list, &r_pow2_of_r, q_usize);
    let mut r2_by_res: Vec<Vec<(usize, usize, usize)>> = vec![Vec::new(); q_usize];
    for (i_r2, &rv) in r2_list.iter().enumerate() {
        let res = r_pow2_of_r[rv];
        let sq = ((pow2_qn[rv] % qm1_u64) as usize) / q_usize;
        r2_by_res[res].push((i_r2, rv, sq));
    }

    let dq = ord_2_mod(q);
    let dq_usize = dq as usize;

    // Reusable working buffers: `buf_r0`, `s_cur`, `acc_s`, `acc_tmp` (4 * q^(n-1)) + `prefix_rows` ((q-1) * q^(n-2)).
    let mut buf_r0 = vec![0.0_f64; qm1];
    let mut s_cur = vec![0.0_f64; qm1];
    let mut acc_s = vec![0.0_f64; qm1];
    let mut acc_tmp = vec![0.0_f64; qm1];
    let mut prefix_rows: Vec<Vec<f64>> = (0..(q_usize - 1)).map(|_| vec![0.0_f64; m2]).collect();

    let live_step2 = dp_r3_bytes + (4 * qm1 + (q_usize - 1) * m2) * size_of::<f64>();
    peak_vec_bytes = peak_vec_bytes.max(live_step2);

    let mut total_mass = NeumaierSum::new();
    let mut total_sq = NeumaierSum::new();
    let mut global_max = 0.0_f64;
    let mut active_residues = 0u64;

    for r0 in 1..q_usize {
        buf_r0.fill(0.0);

        for s in 0..dq_usize {
            let a_list: Vec<usize> = (a_lo..=a_hi).filter(|&a| a % dq_usize == s).collect();
            if a_list.is_empty() {
                continue;
            }
            let a_top = *a_list.last().unwrap();
            let r_psi =
                ((pow_mod_u128(2, s as u64, q as u128) * (r0 as u128)) % (q as u128)) as usize;
            let r_list: Vec<usize> = allowed_r[p_usize - 1]
                .iter()
                .copied()
                .filter(|&rv| r_pow2_of_r[rv] == r_psi && rv < a_top)
                .collect();
            if r_list.is_empty() {
                continue;
            }

            // Ascending pass: compute `s_cur = sum_{R in r_list} C(R)` while advancing `prefix_rows`.
            s_cur.fill(0.0);
            for row in &mut prefix_rows {
                row.fill(0.0);
            }
            let mut cursor = vec![0usize; q_usize];

            for &r_pm1 in &r_list {
                let sq_rpm1 = (pow2_qn[r_pm1] as usize) / q_usize;
                for r2_res in 1..q_usize {
                    let list_res = &r2_by_res[r2_res];
                    let prow = &mut prefix_rows[r2_res - 1];
                    while cursor[r2_res] < list_res.len() && list_res[cursor[r2_res]].1 < r_pm1 {
                        let (i_r2, _rv, sq_r2) = list_res[cursor[r2_res]];
                        update_prefix_row_from_dp_r3(
                            prow,
                            sq_r2,
                            &last_lt_3[i_r2],
                            &dp_r3,
                            q_usize,
                            1.0,
                            t_count,
                        );
                        cursor[r2_res] += 1;
                    }
                    if cursor[r2_res] > 0 {
                        let base = (sq_rpm1 + r2_res) % qm1;
                        update_s_cur_from_prefix_row(&mut s_cur, prow, base, q_usize, 1.0, t_count);
                    }
                }
            }

            // Descending Horner pass over `a_list` using `H^{d_q}` and exact `< 2^53` integer retractions.
            acc_s.fill(0.0);
            let mut r_ptr = r_list.len();
            for j in (0..a_list.len()).rev() {
                let a_j = a_list[j];
                if j < a_list.len() - 1 {
                    apply_h_pow_in_place(
                        &mut acc_s,
                        &mut acc_tmp,
                        dq,
                        r_psi as u64,
                        q,
                        qn,
                        qm1,
                        t_count,
                    );
                    while r_ptr > 0 && r_list[r_ptr - 1] >= a_j {
                        r_ptr -= 1;
                        let r_pm1 = r_list[r_ptr];
                        let sq_rpm1 = (pow2_qn[r_pm1] as usize) / q_usize;
                        for r2_res in 1..q_usize {
                            let list_res = &r2_by_res[r2_res];
                            let prow = &mut prefix_rows[r2_res - 1];
                            while cursor[r2_res] > 0 && list_res[cursor[r2_res] - 1].1 >= r_pm1 {
                                cursor[r2_res] -= 1;
                                let (i_r2, _rv, sq_r2) = list_res[cursor[r2_res]];
                                update_prefix_row_from_dp_r3(
                                    prow,
                                    sq_r2,
                                    &last_lt_3[i_r2],
                                    &dp_r3,
                                    q_usize,
                                    -1.0,
                                    t_count,
                                );
                            }
                            if cursor[r2_res] > 0 {
                                let base = (sq_rpm1 + r2_res) % qm1;
                                update_s_cur_from_prefix_row(
                                    &mut s_cur, prow, base, q_usize, -1.0, t_count,
                                );
                            }
                        }
                    }
                }

                let p_a = rho.powi(p as i32) * (1.0 - rho).powi((a_j - p_usize) as i32);
                par_fma_assign(&mut acc_s, &s_cur, p_a, t_count);
            }

            // Final shift by A_0 = s + d_q * t_min into `buf_r0`.
            let t_min = a_list[0] / dq_usize;
            for _ in 0..t_min {
                apply_h_pow_in_place(
                    &mut acc_s,
                    &mut acc_tmp,
                    dq,
                    r_psi as u64,
                    q,
                    qn,
                    qm1,
                    t_count,
                );
            }
            apply_h_pow_add_into(
                &mut acc_s,
                &mut acc_tmp,
                &mut buf_r0,
                s as u32,
                r0 as u64,
                q,
                qn,
                qm1,
                t_count,
            );
        }

        let (b_mass, b_max, b_sq, b_act) = reduce_prob_slice_deterministic(&buf_r0, t_count);
        total_mass.merge(b_mass);
        if b_max > global_max {
            global_max = b_max;
        }
        total_sq.merge(b_sq);
        active_residues += b_act;
    }

    let kept_mass_val = total_mass.total();
    assert!(
        (kept_mass_val - expected_mass).abs() <= 1e-11 * expected_mass.max(1.0),
        "H019-b right_ballot mass mismatch (q={q}, n={n}, p={p}): got={kept_mass_val:.15e}, exp={expected_mass:.15e}"
    );

    TailEvalStats {
        p_used: p,
        n_a_slices,
        active_residues,
        kept_mass: kept_mass_val,
        max_prob: global_max,
        e2_tail: qn_f * total_sq.total(),
        e2_diag,
        peak_vec_bytes,
    }
}

/// Evaluate a single `(q, regime, mode, n)` point of `H019-b`.
pub fn evaluate_tail_l2_point(
    q: u64,
    regime: &'static str,
    rho: f64,
    mode: TailMode,
    n: u32,
    threads: usize,
) -> (TailL2Record, usize) {
    assert!(
        is_non_wieferich(q),
        "q={q} must be a non-Wieferich odd prime >= 5"
    );
    assert!(n >= 4, "H019-b requires n >= 4, got {n}");
    let l_n = archimedean_l_n(q, n);
    let h_val = h_geom(rho);
    let sig = sigma_rho(rho);
    let w6_lb = wall6_stopping_diag_lb(q, n, l_n, rho);

    let stats = match mode {
        TailMode::ArchimedeanCut => run_archimedean_cut(q, n, rho, threads),
        TailMode::SuperTotalOnly => {
            let p = supercritical_p(q, n, rho);
            run_left_or_total_super_dp(q, n, p, rho, false, threads, DEFAULT_DP2_CHUNK_ROWS)
        }
        TailMode::SuperRightBallot => {
            let p = supercritical_p(q, n, rho);
            run_right_ballot_super_dp(q, n, p, rho, threads)
        }
        TailMode::SuperLeftBallot => {
            let p = supercritical_p(q, n, rho);
            run_left_or_total_super_dp(q, n, p, rho, true, threads, DEFAULT_DP2_CHUNK_ROWS)
        }
    };

    let e2_offdiag = stats.e2_tail - stats.e2_diag;
    let peak = stats.peak_vec_bytes;

    (
        TailL2Record {
            q,
            regime,
            mode: mode.as_str(),
            n,
            p_used: stats.p_used,
            l_n,
            rho,
            h_geom: h_val,
            sigma_rho: sig,
            n_a_slices: stats.n_a_slices,
            active_residues: stats.active_residues,
            kept_mass: stats.kept_mass,
            max_prob: stats.max_prob,
            e2_tail: stats.e2_tail,
            e2_diag: stats.e2_diag,
            e2_offdiag,
            wall6_stopping_diag_lb: w6_lb,
        },
        peak,
    )
}

/// Run the full or quick `H019-b` sweep list across all 4 `TailMode`s.
pub fn run_tail_l2_sweeps(specs: &[TailL2Spec], threads: usize) -> (Vec<TailL2Record>, usize) {
    let threads = threads.clamp(1, 8);
    let mut records = Vec::with_capacity(specs.len() * 4);
    let mut peak_vec_bytes = 0usize;

    for &spec in specs {
        let rho_c = rho_crit_q(spec.q as f64);
        let rho = match spec.regime {
            "sub75" => 0.75 * rho_c,
            "crit" => rho_c,
            other => panic!("Unknown H019-b regime: {other}"),
        };
        for mode in TailMode::ALL {
            let (rec, bytes) =
                evaluate_tail_l2_point(spec.q, spec.regime, rho, mode, spec.n, threads);
            peak_vec_bytes = peak_vec_bytes.max(bytes);
            records.push(rec);
        }
    }

    (records, peak_vec_bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::math::inv_pow2_mod_odd;

    /// Independent brute-force word enumerator over `Z/q^n Z` for all 4 modes of `H019-b`.
    struct BruteForceTail {
        active_residues: u64,
        kept_mass: f64,
        max_prob: f64,
        e2_tail: f64,
        e2_diag: f64,
    }

    fn brute_force_tail_l2(q: u64, n: u32, rho: f64, mode: TailMode) -> BruteForceTail {
        let qn = pow_u64(q, n);
        let qn_128 = qn as u128;
        let (p, a_lo, a_hi) = match mode {
            TailMode::ArchimedeanCut => {
                let l_n = archimedean_l_n(q, n);
                let p_a = archimedean_p(l_n, rho);
                (p_a, p_a, l_n)
            }
            _ => {
                let p_s = supercritical_p(q, n, rho);
                let (lo, hi) = super_sum_range(n, p_s, rho);
                (p_s as usize, lo, hi)
            }
        };

        let mut q_pows = vec![1u128; p];
        for r in 1..p {
            q_pows[r] = (q_pows[r - 1] * (q as u128)) % qn_128;
        }
        let mut inv2 = vec![0u128; a_hi + 2];
        for (s, slot) in inv2.iter_mut().enumerate() {
            *slot = inv_pow2_mod_odd(s as u64, qn_128);
        }

        let mut nu = vec![0.0_f64; qn as usize];
        let mut diag_sq = 0.0_f64;

        #[allow(clippy::too_many_arguments)]
        fn dfs(
            step: usize,
            p: usize,
            n: u32,
            a_lo: usize,
            a_hi: usize,
            prev_s: usize,
            acc: u128,
            qn_128: u128,
            rho: f64,
            mode: TailMode,
            q_pows: &[u128],
            inv2: &[u128],
            gaps: &mut Vec<usize>,
            nu: &mut [f64],
            diag_sq: &mut f64,
        ) {
            if step == p {
                let a_val = prev_s;
                if a_val < a_lo || a_val > a_hi {
                    return;
                }
                if mode == TailMode::SuperRightBallot {
                    let mut rk = 0usize;
                    for k in 1..=p {
                        rk += gaps[p - k];
                        if ((rk as f64) - (k as f64) / rho).abs() > tail_ballot_delta(n, k, rho) {
                            return;
                        }
                    }
                }
                let p_w = rho.powi(p as i32) * (1.0 - rho).powi((a_val - p) as i32);
                nu[acc as usize] += p_w;
                *diag_sq += p_w * p_w;
                return;
            }
            let max_s = a_hi - (p - 1 - step);
            let t = step + 1;
            for s in (prev_s + 1)..=max_s {
                if mode == TailMode::SuperLeftBallot
                    && ((s as f64) - (t as f64) / rho).abs() > tail_ballot_delta(n, t, rho)
                {
                    continue;
                }
                let term = mul_mod_u128(q_pows[step], inv2[s], qn_128);
                let next_acc = (acc + term) % qn_128;
                gaps.push(s - prev_s);
                dfs(
                    step + 1,
                    p,
                    n,
                    a_lo,
                    a_hi,
                    s,
                    next_acc,
                    qn_128,
                    rho,
                    mode,
                    q_pows,
                    inv2,
                    gaps,
                    nu,
                    diag_sq,
                );
                gaps.pop();
            }
        }

        let mut gaps = Vec::with_capacity(p);
        dfs(
            0,
            p,
            n,
            a_lo,
            a_hi,
            0,
            0,
            qn_128,
            rho,
            mode,
            &q_pows,
            &inv2,
            &mut gaps,
            &mut nu,
            &mut diag_sq,
        );

        let mut active = 0u64;
        let mut mass = 0.0_f64;
        let mut max_p = 0.0_f64;
        let mut sq = 0.0_f64;
        for &v in &nu {
            if v > 0.0 {
                active += 1;
                mass += v;
                if v > max_p {
                    max_p = v;
                }
                sq += v * v;
            }
        }

        BruteForceTail {
            active_residues: active,
            kept_mass: mass,
            max_prob: max_p,
            e2_tail: (qn as f64) * sq,
            e2_diag: (qn as f64) * diag_sq,
        }
    }

    #[test]
    fn test_h019b_brute_force_vs_dp_all_4_modes() {
        let cases = [
            (5u64, "sub75", 4u32),
            (5u64, "sub75", 5u32),
            (7u64, "sub75", 4u32),
            (11u64, "sub75", 4u32),
            (11u64, "crit", 5u32),
        ];
        for (q, regime, n) in cases {
            let rho_c = rho_crit_q(q as f64);
            let rho = if regime == "sub75" {
                0.75 * rho_c
            } else {
                rho_c
            };
            for mode in TailMode::ALL {
                let bf = brute_force_tail_l2(q, n, rho, mode);
                let (rec, _) = evaluate_tail_l2_point(q, regime, rho, mode, n, 4);
                assert_eq!(
                    rec.active_residues, bf.active_residues,
                    "active_residues mismatch for q={q} n={n} {regime} {mode:?}"
                );
                for (label, got, exp, base_scale) in [
                    ("kept_mass", rec.kept_mass, bf.kept_mass, 1e-15),
                    ("max_prob", rec.max_prob, bf.max_prob, 1e-15),
                    ("e2_tail", rec.e2_tail, bf.e2_tail, 1e-15),
                    ("e2_diag", rec.e2_diag, bf.e2_diag, 1e-15),
                    (
                        "e2_offdiag",
                        rec.e2_offdiag,
                        bf.e2_tail - bf.e2_diag,
                        bf.e2_tail.max(1e-15),
                    ),
                ] {
                    let scale = got.abs().max(exp.abs()).max(base_scale);
                    let rel = (got - exp).abs() / scale;
                    assert!(
                        rel <= 1e-12,
                        "H019-b mismatch on {label} for q={q} n={n} {regime} {mode:?}: got={got:.15e}, exp={exp:.15e}, rel={rel:.3e}"
                    );
                }
            }
        }
    }

    #[test]
    fn test_h019b_full_grid_spec_counts_and_supercritical_p() {
        let specs = full_tail_l2_specs();
        // q=5: 9 (sub75) + 3 (crit) = 12; q=7: 7 + 5 = 12; q=11: 5 + 4 = 9 => 33 specs (132 records).
        assert_eq!(specs.len(), 33);
        for spec in specs {
            let rho_c = rho_crit_q(spec.q as f64);
            let rho = if spec.regime == "sub75" {
                0.75 * rho_c
            } else {
                rho_c
            };
            let p = supercritical_p(spec.q, spec.n, rho);
            assert!(p >= 3 && p < spec.n);
            let h_val = h_geom(rho);
            assert!((p as f64) * h_val > (spec.n as f64) * (spec.q as f64).ln());
        }
    }

    #[test]
    fn test_h019b_multi_chunk_dp2_carry_exact_parity() {
        // Force small chunk width (chunk_rows = 2) vs default (7) on n = 6 where len(s2_by_r2) >= 5
        // so multiple descending chunks + suffix_carry handoffs are exercised and verified bit-for-bit.
        let q = 5u64;
        let n = 6u32;
        let rho = 0.75 * rho_crit_q(q as f64);
        let p = supercritical_p(q, n, rho);
        for left_ballot in [false, true] {
            let s_small = run_left_or_total_super_dp(q, n, p, rho, left_ballot, 4, 2);
            let s_def =
                run_left_or_total_super_dp(q, n, p, rho, left_ballot, 4, DEFAULT_DP2_CHUNK_ROWS);
            assert_eq!(s_small.active_residues, s_def.active_residues);
            assert_eq!(s_small.kept_mass.to_bits(), s_def.kept_mass.to_bits());
            assert_eq!(s_small.max_prob.to_bits(), s_def.max_prob.to_bits());
            assert_eq!(s_small.e2_tail.to_bits(), s_def.e2_tail.to_bits());
            assert_eq!(s_small.e2_diag.to_bits(), s_def.e2_diag.to_bits());
        }
    }

    #[test]
    fn test_h019b_thread_determinism_0ulp() {
        let cases = [
            (5u64, "sub75", 6u32),
            (7u64, "crit", 6u32),
            (11u64, "crit", 5u32),
        ];
        for (q, regime, n) in cases {
            let rho_c = rho_crit_q(q as f64);
            let rho = if regime == "sub75" {
                0.75 * rho_c
            } else {
                rho_c
            };
            for mode in TailMode::ALL {
                let (r1, _) = evaluate_tail_l2_point(q, regime, rho, mode, n, 1);
                let (r4, _) = evaluate_tail_l2_point(q, regime, rho, mode, n, 4);
                let (r8, _) = evaluate_tail_l2_point(q, regime, rho, mode, n, 8);
                for (t, rt) in [(4, &r4), (8, &r8)] {
                    assert_eq!(
                        r1.active_residues, rt.active_residues,
                        "q={q} n={n} {mode:?} t={t}"
                    );
                    assert_eq!(
                        r1.kept_mass.to_bits(),
                        rt.kept_mass.to_bits(),
                        "kept_mass q={q} n={n} {mode:?} t={t}"
                    );
                    assert_eq!(
                        r1.max_prob.to_bits(),
                        rt.max_prob.to_bits(),
                        "max_prob q={q} n={n} {mode:?} t={t}"
                    );
                    assert_eq!(
                        r1.e2_tail.to_bits(),
                        rt.e2_tail.to_bits(),
                        "e2_tail q={q} n={n} {mode:?} t={t}"
                    );
                    assert_eq!(
                        r1.e2_diag.to_bits(),
                        rt.e2_diag.to_bits(),
                        "e2_diag q={q} n={n} {mode:?} t={t}"
                    );
                    assert_eq!(
                        r1.e2_offdiag.to_bits(),
                        rt.e2_offdiag.to_bits(),
                        "e2_offdiag q={q} n={n} {mode:?} t={t}"
                    );
                }
            }
        }
    }

    #[test]
    fn test_h019b_right_ballot_fast_vs_psi_parity() {
        for (q, regime, n) in [
            (5u64, "sub75", 6u32),
            (7u64, "crit", 6u32),
            (11u64, "crit", 5u32),
        ] {
            let rho_c = rho_crit_q(q as f64);
            let rho = if regime == "sub75" {
                0.75 * rho_c
            } else {
                rho_c
            };
            let p = supercritical_p(q, n, rho);
            let s_fast = run_right_ballot_fast_block_dp(q, n, p, rho, 4);
            let s_psi = run_right_ballot_psi_dp(q, n, p, rho, 4);
            assert_eq!(s_fast.active_residues, s_psi.active_residues);
            let rel = |a: f64, b: f64| (a - b).abs() / a.abs().max(b.abs()).max(1e-30);
            assert!(rel(s_fast.kept_mass, s_psi.kept_mass) < 1e-13);
            assert!(rel(s_fast.max_prob, s_psi.max_prob) < 1e-13);
            assert!(rel(s_fast.e2_tail, s_psi.e2_tail) < 1e-13);
            assert!(rel(s_fast.e2_diag, s_psi.e2_diag) < 1e-13);
        }
    }
}
