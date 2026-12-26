//! In-place iterative radix-`q` Cooley-Tukey FFT (`+2 pi i` convention) and H014-c Fourier / Neumann engine.

use std::f64::consts::TAU;
use std::time::Instant;

use collatz_core::{mul_mod_u128, pow_mod_u128};

use crate::math::{half_mod_odd_u64, ord_mod, pow_u128, pow_u64, NeumaierSum};
use crate::spine::{advance_base_level, BaseMeasure};

/// Complex multiply `(a.0 + i a.1) * (b.0 + i b.1)`.
#[inline]
fn cmul(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

/// Complex add.
#[inline]
fn cadd(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 + b.0, a.1 + b.1)
}

/// Complex subtract.
#[inline]
fn csub(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 - b.0, a.1 - b.1)
}

/// In-place base-`q` digit-reversal permutation of `buf` (length `q^r`).
fn digit_reverse_inplace(buf: &mut [(f64, f64)], q: usize, r: u32) {
    let n = buf.len();
    if r <= 1 || n <= 1 {
        return;
    }
    let top_bit = n / q;
    let q_minus_1 = q - 1;
    let mut rev = 0usize;
    for i in 0..n {
        if i < rev {
            buf.swap(i, rev);
        }
        if i + 1 < n {
            let mut bit = top_bit;
            while rev >= q_minus_1 * bit {
                rev -= q_minus_1 * bit;
                bit /= q;
            }
            rev += bit;
        }
    }
}

/// Precomputed constants for specialized size-3, size-5, size-7 butterflies (`+2 pi i / q`).
struct RadixConstants {
    // q = 3
    s3: f64,
    // q = 5
    c5_1: f64,
    s5_1: f64,
    c5_2: f64,
    s5_2: f64,
    // q = 7
    c7_1: f64,
    s7_1: f64,
    c7_2: f64,
    s7_2: f64,
    c7_3: f64,
    s7_3: f64,
    // Generic fallback table W_q^{(u*j) % q}
    wq: Vec<(f64, f64)>,
}

impl RadixConstants {
    fn new(q: usize) -> Self {
        let (s5_1, c5_1) = (TAU / 5.0).sin_cos();
        let (s5_2, c5_2) = (2.0 * TAU / 5.0).sin_cos();
        let (s7_1, c7_1) = (TAU / 7.0).sin_cos();
        let (s7_2, c7_2) = (2.0 * TAU / 7.0).sin_cos();
        let (s7_3, c7_3) = (3.0 * TAU / 7.0).sin_cos();
        let wq = (0..q)
            .map(|m| {
                let (si, co) = (TAU * (m as f64) / (q as f64)).sin_cos();
                (co, si)
            })
            .collect();
        Self {
            s3: 3.0_f64.sqrt() * 0.5,
            c5_1,
            s5_1,
            c5_2,
            s5_2,
            c7_1,
            s7_1,
            c7_2,
            s7_2,
            c7_3,
            s7_3,
            wq,
        }
    }

    /// Apply size-3 DFT (`+2 pi i / 3`) to `(t0, t1, t2)`.
    #[inline]
    fn dft3(&self, t0: (f64, f64), t1: (f64, f64), t2: (f64, f64)) -> [(f64, f64); 3] {
        let s = cadd(t1, t2);
        let d = csub(t1, t2);
        let y0 = cadd(t0, s);
        let m = (t0.0 - 0.5 * s.0, t0.1 - 0.5 * s.1);
        let ip = (-self.s3 * d.1, self.s3 * d.0);
        [y0, cadd(m, ip), csub(m, ip)]
    }

    /// Apply size-5 DFT (`+2 pi i / 5`) to `[t0, t1, t2, t3, t4]`.
    #[inline]
    fn dft5(&self, t: [(f64, f64); 5]) -> [(f64, f64); 5] {
        let a1 = cadd(t[1], t[4]);
        let b1 = csub(t[1], t[4]);
        let a2 = cadd(t[2], t[3]);
        let b2 = csub(t[2], t[3]);

        let y0 = cadd(t[0], cadd(a1, a2));

        let r1 = (
            t[0].0 + self.c5_1 * a1.0 + self.c5_2 * a2.0,
            t[0].1 + self.c5_1 * a1.1 + self.c5_2 * a2.1,
        );
        let i1 = (
            -(self.s5_1 * b1.1 + self.s5_2 * b2.1),
            self.s5_1 * b1.0 + self.s5_2 * b2.0,
        );

        let r2 = (
            t[0].0 + self.c5_2 * a1.0 + self.c5_1 * a2.0,
            t[0].1 + self.c5_2 * a1.1 + self.c5_1 * a2.1,
        );
        let i2 = (
            -(self.s5_2 * b1.1 - self.s5_1 * b2.1),
            self.s5_2 * b1.0 - self.s5_1 * b2.0,
        );

        [y0, cadd(r1, i1), cadd(r2, i2), csub(r2, i2), csub(r1, i1)]
    }

    /// Apply size-7 DFT (`+2 pi i / 7`) to `[t0..t6]`.
    #[inline]
    fn dft7(&self, t: [(f64, f64); 7]) -> [(f64, f64); 7] {
        let a1 = cadd(t[1], t[6]);
        let b1 = csub(t[1], t[6]);
        let a2 = cadd(t[2], t[5]);
        let b2 = csub(t[2], t[5]);
        let a3 = cadd(t[3], t[4]);
        let b3 = csub(t[3], t[4]);

        let y0 = cadd(t[0], cadd(a1, cadd(a2, a3)));

        let r1 = (
            t[0].0 + self.c7_1 * a1.0 + self.c7_2 * a2.0 + self.c7_3 * a3.0,
            t[0].1 + self.c7_1 * a1.1 + self.c7_2 * a2.1 + self.c7_3 * a3.1,
        );
        let i1 = (
            -(self.s7_1 * b1.1 + self.s7_2 * b2.1 + self.s7_3 * b3.1),
            self.s7_1 * b1.0 + self.s7_2 * b2.0 + self.s7_3 * b3.0,
        );

        let r2 = (
            t[0].0 + self.c7_2 * a1.0 + self.c7_3 * a2.0 + self.c7_1 * a3.0,
            t[0].1 + self.c7_2 * a1.1 + self.c7_3 * a2.1 + self.c7_1 * a3.1,
        );
        let i2 = (
            -(self.s7_2 * b1.1 - self.s7_3 * b2.1 - self.s7_1 * b3.1),
            self.s7_2 * b1.0 - self.s7_3 * b2.0 - self.s7_1 * b3.0,
        );

        let r3 = (
            t[0].0 + self.c7_3 * a1.0 + self.c7_1 * a2.0 + self.c7_2 * a3.0,
            t[0].1 + self.c7_3 * a1.1 + self.c7_1 * a2.1 + self.c7_2 * a3.1,
        );
        let i3 = (
            -(self.s7_3 * b1.1 - self.s7_1 * b2.1 + self.s7_2 * b3.1),
            self.s7_3 * b1.0 - self.s7_1 * b2.0 + self.s7_2 * b3.0,
        );

        [
            y0,
            cadd(r1, i1),
            cadd(r2, i2),
            cadd(r3, i3),
            csub(r3, i3),
            csub(r2, i2),
            csub(r1, i1),
        ]
    }
}

/// Apply one radix-`q` butterfly at twiddle `w1 = exp(+2 pi i k / step)` on `q` branch slices at `pos`.
#[inline]
fn butterfly_on_slices(
    q: usize,
    rc: &RadixConstants,
    subs: &mut [&mut [(f64, f64)]],
    pos: usize,
    w1: (f64, f64),
    t_scratch: &mut [(f64, f64)],
) {
    match q {
        3 => {
            let t0 = subs[0][pos];
            let t1 = cmul(subs[1][pos], w1);
            let w2 = cmul(w1, w1);
            let t2 = cmul(subs[2][pos], w2);
            let y = rc.dft3(t0, t1, t2);
            subs[0][pos] = y[0];
            subs[1][pos] = y[1];
            subs[2][pos] = y[2];
        }
        5 => {
            let w2 = cmul(w1, w1);
            let w3 = cmul(w2, w1);
            let w4 = cmul(w2, w2);
            let t = [
                subs[0][pos],
                cmul(subs[1][pos], w1),
                cmul(subs[2][pos], w2),
                cmul(subs[3][pos], w3),
                cmul(subs[4][pos], w4),
            ];
            let y = rc.dft5(t);
            for u in 0..5 {
                subs[u][pos] = y[u];
            }
        }
        7 => {
            let w2 = cmul(w1, w1);
            let w3 = cmul(w2, w1);
            let w4 = cmul(w2, w2);
            let w5 = cmul(w3, w2);
            let w6 = cmul(w3, w3);
            let t = [
                subs[0][pos],
                cmul(subs[1][pos], w1),
                cmul(subs[2][pos], w2),
                cmul(subs[3][pos], w3),
                cmul(subs[4][pos], w4),
                cmul(subs[5][pos], w5),
                cmul(subs[6][pos], w6),
            ];
            let y = rc.dft7(t);
            for u in 0..7 {
                subs[u][pos] = y[u];
            }
        }
        _ => {
            t_scratch[0] = subs[0][pos];
            let mut wj = (1.0_f64, 0.0_f64);
            for j in 1..q {
                wj = cmul(wj, w1);
                t_scratch[j] = cmul(subs[j][pos], wj);
            }
            for u in 0..q {
                let mut acc = t_scratch[0];
                for j in 1..q {
                    let w = rc.wq[(u * j) % q];
                    acc = cadd(acc, cmul(t_scratch[j], w));
                }
                subs[u][pos] = acc;
            }
        }
    }
}

/// Apply one radix-`q` butterfly inside a contiguous block slice of length `q * stride` at offset `k`.
#[inline]
fn butterfly_in_block(
    q: usize,
    rc: &RadixConstants,
    block: &mut [(f64, f64)],
    stride: usize,
    k: usize,
    w1: (f64, f64),
    t_scratch: &mut [(f64, f64)],
) {
    match q {
        3 => {
            let i0 = k;
            let i1 = k + stride;
            let i2 = i1 + stride;
            let t0 = block[i0];
            let t1 = cmul(block[i1], w1);
            let w2 = cmul(w1, w1);
            let t2 = cmul(block[i2], w2);
            let y = rc.dft3(t0, t1, t2);
            block[i0] = y[0];
            block[i1] = y[1];
            block[i2] = y[2];
        }
        5 => {
            let w2 = cmul(w1, w1);
            let w3 = cmul(w2, w1);
            let w4 = cmul(w2, w2);
            let i0 = k;
            let i1 = i0 + stride;
            let i2 = i1 + stride;
            let i3 = i2 + stride;
            let i4 = i3 + stride;
            let t = [
                block[i0],
                cmul(block[i1], w1),
                cmul(block[i2], w2),
                cmul(block[i3], w3),
                cmul(block[i4], w4),
            ];
            let y = rc.dft5(t);
            block[i0] = y[0];
            block[i1] = y[1];
            block[i2] = y[2];
            block[i3] = y[3];
            block[i4] = y[4];
        }
        7 => {
            let w2 = cmul(w1, w1);
            let w3 = cmul(w2, w1);
            let w4 = cmul(w2, w2);
            let w5 = cmul(w3, w2);
            let w6 = cmul(w3, w3);
            let i0 = k;
            let i1 = i0 + stride;
            let i2 = i1 + stride;
            let i3 = i2 + stride;
            let i4 = i3 + stride;
            let i5 = i4 + stride;
            let i6 = i5 + stride;
            let t = [
                block[i0],
                cmul(block[i1], w1),
                cmul(block[i2], w2),
                cmul(block[i3], w3),
                cmul(block[i4], w4),
                cmul(block[i5], w5),
                cmul(block[i6], w6),
            ];
            let y = rc.dft7(t);
            block[i0] = y[0];
            block[i1] = y[1];
            block[i2] = y[2];
            block[i3] = y[3];
            block[i4] = y[4];
            block[i5] = y[5];
            block[i6] = y[6];
        }
        _ => {
            t_scratch[0] = block[k];
            let mut wj = (1.0_f64, 0.0_f64);
            for j in 1..q {
                wj = cmul(wj, w1);
                t_scratch[j] = cmul(block[k + j * stride], wj);
            }
            for u in 0..q {
                let mut acc = t_scratch[0];
                for j in 1..q {
                    let w = rc.wq[(u * j) % q];
                    acc = cadd(acc, cmul(t_scratch[j], w));
                }
                block[k + u * stride] = acc;
            }
        }
    }
}

/// In-place iterative radix-`q` Cooley-Tukey FFT (`phi[a] = sum_y x[y] exp(+2 pi i a y / q^r)`).
///
/// Parallelizes every stage across `<= 8` threads via `std::thread::scope` with zero `unsafe`.
pub fn fft_radix_q_inplace(buf: &mut [(f64, f64)], q: usize, r: u32, threads: usize) {
    assert!(q >= 2, "Radix q must be >= 2");
    let expected_len = pow_u64(q as u64, r) as usize;
    assert_eq!(buf.len(), expected_len, "FFT buffer length must equal q^r");
    if r == 0 {
        return;
    }

    digit_reverse_inplace(buf, q, r);
    let rc = RadixConstants::new(q);
    let t_count = threads.clamp(1, 8);
    let n = buf.len();

    let mut stride = 1usize;
    for _stage in 0..r {
        let step = stride * q;
        let num_blocks = n / step;
        let step_f = step as f64;

        // Precompute exact twiddle table when stride <= 65536 (<= 1 MiB)
        let twiddle_table: Option<Vec<(f64, f64)>> = if stride <= 65_536 {
            Some(
                (0..stride)
                    .map(|k| {
                        let (si, co) = (TAU * (k as f64) / step_f).sin_cos();
                        (co, si)
                    })
                    .collect(),
            )
        } else {
            None
        };
        let (inc_s, inc_c) = (TAU / step_f).sin_cos();
        let w_inc = (inc_c, inc_s);

        if t_count == 1 || n < 2048 {
            let mut t_scratch = vec![(0.0_f64, 0.0_f64); q];
            for block in buf.chunks_exact_mut(step) {
                if let Some(ref tw) = twiddle_table {
                    for (k, &w1) in tw.iter().enumerate() {
                        butterfly_in_block(q, &rc, block, stride, k, w1, &mut t_scratch);
                    }
                } else {
                    let mut w1 = (1.0_f64, 0.0_f64);
                    for k in 0..stride {
                        if (k & 31) == 0 {
                            let (si, co) = (TAU * (k as f64) / step_f).sin_cos();
                            w1 = (co, si);
                        }
                        butterfly_in_block(q, &rc, block, stride, k, w1, &mut t_scratch);
                        w1 = cmul(w1, w_inc);
                    }
                }
            }
        } else if num_blocks >= t_count {
            let blocks_per_thread = num_blocks.div_ceil(t_count);
            let chunk_elems = blocks_per_thread * step;
            let tw_ref = twiddle_table.as_deref();
            let rc_ref = &rc;
            std::thread::scope(|s| {
                for chunk in buf.chunks_mut(chunk_elems) {
                    s.spawn(move || {
                        let mut t_scratch = vec![(0.0_f64, 0.0_f64); q];
                        for block in chunk.chunks_exact_mut(step) {
                            if let Some(tw) = tw_ref {
                                for (k, &w1) in tw.iter().enumerate() {
                                    butterfly_in_block(
                                        q,
                                        rc_ref,
                                        block,
                                        stride,
                                        k,
                                        w1,
                                        &mut t_scratch,
                                    );
                                }
                            } else {
                                let mut w1 = (1.0_f64, 0.0_f64);
                                for k in 0..stride {
                                    if (k & 31) == 0 {
                                        let (si, co) = (TAU * (k as f64) / step_f).sin_cos();
                                        w1 = (co, si);
                                    }
                                    butterfly_in_block(
                                        q,
                                        rc_ref,
                                        block,
                                        stride,
                                        k,
                                        w1,
                                        &mut t_scratch,
                                    );
                                    w1 = cmul(w1, w_inc);
                                }
                            }
                        }
                    });
                }
            });
        } else {
            // Few large blocks (final 1-2 stages): split each block's q branches across threads!
            let chunk_k = stride.div_ceil(t_count);
            let tw_ref = twiddle_table.as_deref();
            let rc_ref = &rc;
            for block in buf.chunks_exact_mut(step) {
                let mut per_thread: Vec<Vec<&mut [(f64, f64)]>> =
                    (0..t_count).map(|_| Vec::with_capacity(q)).collect();
                for branch_slice in block.chunks_exact_mut(stride) {
                    for (tid, sub) in branch_slice.chunks_mut(chunk_k).enumerate() {
                        per_thread[tid].push(sub);
                    }
                }
                std::thread::scope(|s| {
                    for (tid, mut subs) in per_thread.into_iter().enumerate() {
                        if subs.is_empty() {
                            continue;
                        }
                        let k_start = tid * chunk_k;
                        s.spawn(move || {
                            let sub_len = subs[0].len();
                            let mut t_scratch = vec![(0.0_f64, 0.0_f64); q];
                            if let Some(tw) = tw_ref {
                                for pos in 0..sub_len {
                                    let w1 = tw[k_start + pos];
                                    butterfly_on_slices(
                                        q,
                                        rc_ref,
                                        &mut subs,
                                        pos,
                                        w1,
                                        &mut t_scratch,
                                    );
                                }
                            } else {
                                let mut w1 = (1.0_f64, 0.0_f64);
                                for pos in 0..sub_len {
                                    let k = k_start + pos;
                                    if (pos & 31) == 0 {
                                        let (si, co) = (TAU * (k as f64) / step_f).sin_cos();
                                        w1 = (co, si);
                                    }
                                    butterfly_on_slices(
                                        q,
                                        rc_ref,
                                        &mut subs,
                                        pos,
                                        w1,
                                        &mut t_scratch,
                                    );
                                    w1 = cmul(w1, w_inc);
                                }
                            }
                        });
                    }
                });
            }
        }

        stride = step;
    }
}

/// Populate `buf` (length `q^r`) from `base` (length `q^{r-1}`) across the `d_q` active cosets.
pub fn populate_fft_from_base(q: u64, r: u32, base: &BaseMeasure, buf: &mut [(f64, f64)]) {
    let d_q = ord_mod(2, q);
    let mod_r = pow_u64(q, r);
    assert_eq!(buf.len(), mod_r as usize);
    let y_base = q.div_ceil(2);
    for i in 0..base.len() {
        let mut val = base.get(i);
        let mut y = y_base + q * (i as u64);
        for _ in 0..d_q {
            buf[y as usize] = (val, 0.0);
            y = half_mod_odd_u64(y, mod_r);
            val *= 0.5;
        }
    }
}

/// Shell statistics computed on `S_r = {a in 0..q^r : a % q != 0}`.
#[derive(Clone, Copy, Debug)]
pub struct ShellStats {
    pub m_inf: f64,
    pub argmax_a: u64,
    pub dl_fourier: f64,
    pub parseval_err: f64,
    pub rms: f64,
    pub peak_to_rms: f64,
}

/// Parallel computation of `m_inf`, `argmax_a`, Parseval shell sum, `rms`, and `peak_to_rms` on `S_r`.
pub fn compute_shell_stats(
    phi: &[(f64, f64)],
    q: u64,
    r: u32,
    delta_l_r: f64,
    threads: usize,
) -> ShellStats {
    let mod_r = phi.len();
    let q_usize = q as usize;
    let t_count = threads.clamp(1, 8).min(mod_r.max(1));
    let chunk = mod_r.div_ceil(t_count);

    let mut partials: Vec<(NeumaierSum, f64, u64)> = Vec::with_capacity(t_count);
    std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(t_count);
        for tid in 0..t_count {
            let lo = tid * chunk;
            let hi = (lo + chunk).min(mod_r);
            if lo >= hi {
                continue;
            }
            handles.push(s.spawn(move || {
                let mut dl_sum = NeumaierSum::new();
                let mut best_sq = -1.0_f64;
                let mut best_a = 0u64;
                let mut rem = lo % q_usize;
                for (offset, &(re, im)) in phi[lo..hi].iter().enumerate() {
                    if rem != 0 {
                        let mag2 = re * re + im * im;
                        dl_sum.add(mag2);
                        if mag2 > best_sq {
                            best_sq = mag2;
                            best_a = (lo + offset) as u64;
                        }
                    }
                    rem += 1;
                    if rem == q_usize {
                        rem = 0;
                    }
                }
                (dl_sum, best_sq, best_a)
            }));
        }
        for h in handles {
            partials.push(h.join().expect("Shell stats worker panicked"));
        }
    });

    let mut total_dl = NeumaierSum::new();
    let mut best_sq = -1.0_f64;
    let mut best_a = 0u64;
    for (s_dl, sq, a) in partials {
        total_dl.merge(s_dl);
        // Tie-break deterministically toward smaller `a` (matching sequential scan)
        if sq > best_sq || (sq == best_sq && a < best_a) {
            best_sq = sq;
            best_a = a;
        }
    }
    let dl_fourier = total_dl.total();
    let m_inf = best_sq.max(0.0).sqrt();
    let shell_len = (q - 1) * pow_u64(q, r - 1);
    let rms = (dl_fourier / (shell_len as f64)).sqrt();
    let peak_to_rms = if rms > 0.0 { m_inf / rms } else { 0.0 };
    let parseval_err = (dl_fourier - delta_l_r).abs();

    ShellStats {
        m_inf,
        argmax_a: best_a,
        dl_fourier,
        parseval_err,
        rms,
        peak_to_rms,
    }
}

/// Exact Lemma A3.3 `S_r` Neumann formula computing `eps_neumann(r + 1)` from level-`r` FFT `phi`.
///
/// Uses the exact bijection `u = 2^{-k} a mod q^r` (`a = 2^k u mod q^r`) and real conjugate
/// symmetry `phi[q^r - u] = conj(phi[u])`, parallelized across `<= 8` threads with `NeumaierSum`.
pub fn compute_eps_neumann_next(
    phi: &[(f64, f64)],
    q: u64,
    r: u32,
    delta_l_r: f64,
    threads: usize,
) -> f64 {
    let d_q = ord_mod(2, q);
    let m_r = pow_u64(q, r);
    let m_r_128 = m_r as u128;
    let m_next_128 = pow_u128(q as u128, r + 1);
    assert_eq!(phi.len(), m_r as usize);

    let half = (m_r - 1) / 2; // u runs over 1..=half (m_r is always odd)
    let m_terms = 56u64.div_ceil(d_q).max(1);
    let t_count = threads.clamp(1, 8).min((half as usize).max(1));
    let m_r_f = m_r as f64;
    let inv_m_r_tau = -TAU / m_r_f;

    let mut eps_acc = NeumaierSum::new();
    for m_idx in 1..=m_terms {
        let k = m_idx * d_q;
        let rem_next = pow_mod_u128(2, k, m_next_128);
        debug_assert!((rem_next - 1).is_multiple_of(q as u128));
        let b_k_mod = (((rem_next - 1) / (q as u128)) % m_r_128) as u64;
        let pow2k = pow_mod_u128(2, k, m_r_128) as u64;

        let (step_si, step_co) = (inv_m_r_tau * (b_k_mod as f64)).sin_cos();
        let step_phase = (step_co, step_si);

        let chunk = (half as usize).div_ceil(t_count);
        let mut term_sum = NeumaierSum::new();

        if t_count == 1 || half < 2048 {
            let mut local = NeumaierSum::new();
            let mut a = pow2k % m_r;
            let mut ang_num = b_k_mod % m_r;
            let mut rem_q = 1u64 % q;
            let (si0, co0) = (inv_m_r_tau * (ang_num as f64)).sin_cos();
            let mut phase = (co0, si0);
            let mut refresh = 0u32;

            for u in 1..=half {
                if rem_q != 0 {
                    let pu = phi[u as usize];
                    let pa = phi[a as usize];
                    let zr = pu.0 * pa.0 + pu.1 * pa.1;
                    let zi = pu.1 * pa.0 - pu.0 * pa.1;
                    local.add(phase.0 * zr - phase.1 * zi);
                }
                a += pow2k;
                if a >= m_r {
                    a -= m_r;
                }
                rem_q += 1;
                if rem_q == q {
                    rem_q = 0;
                }
                ang_num += b_k_mod;
                if ang_num >= m_r {
                    ang_num -= m_r;
                }
                refresh += 1;
                if refresh == 64 {
                    refresh = 0;
                    let (si, co) = (inv_m_r_tau * (ang_num as f64)).sin_cos();
                    phase = (co, si);
                } else {
                    phase = cmul(phase, step_phase);
                }
            }
            term_sum.merge(local);
        } else {
            let mut partials: Vec<NeumaierSum> = Vec::with_capacity(t_count);
            std::thread::scope(|s| {
                let mut handles = Vec::with_capacity(t_count);
                for tid in 0..t_count {
                    let u_lo = 1u64 + (tid * chunk) as u64;
                    let u_hi = (u_lo + chunk as u64).min(half + 1);
                    if u_lo >= u_hi {
                        continue;
                    }
                    handles.push(s.spawn(move || {
                        let mut local = NeumaierSum::new();
                        let mut a = mul_mod_u128(pow2k as u128, u_lo as u128, m_r_128) as u64;
                        let mut ang_num =
                            mul_mod_u128(b_k_mod as u128, u_lo as u128, m_r_128) as u64;
                        let mut rem_q = u_lo % q;
                        let (si0, co0) = (inv_m_r_tau * (ang_num as f64)).sin_cos();
                        let mut phase = (co0, si0);
                        let mut refresh = 0u32;

                        for u in u_lo..u_hi {
                            if rem_q != 0 {
                                let pu = phi[u as usize];
                                let pa = phi[a as usize];
                                let zr = pu.0 * pa.0 + pu.1 * pa.1;
                                let zi = pu.1 * pa.0 - pu.0 * pa.1;
                                local.add(phase.0 * zr - phase.1 * zi);
                            }
                            a += pow2k;
                            if a >= m_r {
                                a -= m_r;
                            }
                            rem_q += 1;
                            if rem_q == q {
                                rem_q = 0;
                            }
                            ang_num += b_k_mod;
                            if ang_num >= m_r {
                                ang_num -= m_r;
                            }
                            refresh += 1;
                            if refresh == 64 {
                                refresh = 0;
                                let (si, co) = (inv_m_r_tau * (ang_num as f64)).sin_cos();
                                phase = (co, si);
                            } else {
                                phase = cmul(phase, step_phase);
                            }
                        }
                        local
                    }));
                }
                for h in handles {
                    partials.push(h.join().expect("Neumann worker panicked"));
                }
            });
            for p in partials {
                term_sum.merge(p);
            }
        }

        // Factor 2.0 from conjugate symmetry (u, m_r - u)
        let re_sum = 2.0 * term_sum.total();
        eps_acc.add(2.0_f64.powi(-(k as i32)) * re_sum);
    }

    2.0 * eps_acc.total() / delta_l_r
}

/// H014-c row for one level `r`.
#[derive(Clone, Debug)]
pub struct H014cRow {
    pub r: u32,
    pub delta_l_r: f64,
    pub eps_spatial: Option<f64>,
    pub eps_neumann: Option<f64>,
    pub eps_parity_err: Option<f64>,
    pub parseval_err: Option<f64>,
    pub m_inf: Option<f64>,
    pub rms: Option<f64>,
    pub peak_to_rms: Option<f64>,
    pub argmax_a: Option<u64>,
}

/// H014-c single-`q` output bundle.
#[derive(Clone, Debug)]
pub struct H014cQOutput {
    pub rows: Vec<H014cRow>,
    pub peak_vec_bytes: usize,
    pub timing_ms: f64,
}

/// Execute Stage H014-c for one `q`, keeping ONLY ONE FFT buffer alive at any time.
///
/// `spatial_delta_l` provides the exact `delta_l_r` sequence for `r = 1..=max_spatial_r`
/// (already computed by H014-a/b), so levels `r > max_fft_r` do not duplicate the heaviest spine pass.
pub fn run_h014c_for_q(
    q: u64,
    max_spatial_r: u32,
    max_fft_r: u32,
    spatial_delta_l: &[f64],
    threads: usize,
) -> H014cQOutput {
    let t0 = Instant::now();
    assert_eq!(spatial_delta_l.len(), max_spatial_r as usize);
    assert!(max_fft_r <= max_spatial_r);

    let mut prev_base = BaseMeasure::level_zero();
    let mut peak_vec_bytes = prev_base.mem_bytes();
    let mut rows = Vec::with_capacity(max_spatial_r as usize);
    let mut pending_eps_neumann: Option<f64> = None;

    for r in 1..=max_spatial_r {
        let dl_r = spatial_delta_l[(r - 1) as usize];
        let eps_spatial = if r >= 2 {
            let dl_prev = spatial_delta_l[(r - 2) as usize];
            Some(dl_r / (((q as f64) / 3.0) * dl_prev) - 1.0)
        } else {
            None
        };
        let eps_neumann = pending_eps_neumann.take();
        let eps_parity_err = match (eps_spatial, eps_neumann) {
            (Some(es), Some(en)) => Some((es - en).abs()),
            _ => None,
        };

        if r <= max_fft_r {
            let curr_base = advance_base_level(q, r, &prev_base, threads);
            let spine_bytes = prev_base.mem_bytes() + curr_base.mem_bytes();
            if spine_bytes > peak_vec_bytes {
                peak_vec_bytes = spine_bytes;
            }
            // Drop prev_base BEFORE allocating the FFT buffer to minimize peak RSS!
            drop(prev_base);

            let mod_r = pow_u64(q, r) as usize;
            let mut phi = vec![(0.0_f64, 0.0_f64); mod_r];
            let fft_live_bytes =
                curr_base.mem_bytes() + phi.len() * std::mem::size_of::<(f64, f64)>();
            if fft_live_bytes > peak_vec_bytes {
                peak_vec_bytes = fft_live_bytes;
            }

            populate_fft_from_base(q, r, &curr_base, &mut phi);
            fft_radix_q_inplace(&mut phi, q as usize, r, threads);

            let stats = compute_shell_stats(&phi, q, r, dl_r, threads);
            if r < max_spatial_r {
                pending_eps_neumann = Some(compute_eps_neumann_next(&phi, q, r, dl_r, threads));
            }
            // Explicitly drop FFT buffer before next level
            drop(phi);

            rows.push(H014cRow {
                r,
                delta_l_r: dl_r,
                eps_spatial,
                eps_neumann,
                eps_parity_err,
                parseval_err: Some(stats.parseval_err),
                m_inf: Some(stats.m_inf),
                rms: Some(stats.rms),
                peak_to_rms: Some(stats.peak_to_rms),
                argmax_a: Some(stats.argmax_a),
            });

            prev_base = curr_base;
        } else {
            // Release spine buffer once past max_fft_r
            if !prev_base.is_empty() {
                prev_base = BaseMeasure::new_zeros(0);
            }
            rows.push(H014cRow {
                r,
                delta_l_r: dl_r,
                eps_spatial,
                eps_neumann,
                eps_parity_err,
                parseval_err: None,
                m_inf: None,
                rms: None,
                peak_to_rms: None,
                argmax_a: None,
            });
        }
    }

    H014cQOutput {
        rows,
        peak_vec_bytes,
        timing_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spine::{compute_delta_l_series, run_h014b_for_q};

    /// Direct O(N^2) DFT with `+2 pi i` convention for exact unit-test verification.
    fn direct_dft(input: &[(f64, f64)]) -> Vec<(f64, f64)> {
        let n = input.len();
        let n_f = n as f64;
        let mut out = vec![(0.0_f64, 0.0_f64); n];
        for (a, slot) in out.iter_mut().enumerate() {
            let mut re = 0.0_f64;
            let mut im = 0.0_f64;
            for (y, &(xr, xi)) in input.iter().enumerate() {
                let (si, co) = (TAU * (((a * y) % n) as f64) / n_f).sin_cos();
                re += xr * co - xi * si;
                im += xr * si + xi * co;
            }
            *slot = (re, im);
        }
        out
    }

    #[test]
    fn test_fft_radix_q_matches_direct_dft() {
        // Test q=3 (r=3), q=5 (r=2), q=7 (r=2), and generic q=9 (r=2) with both 1 and 4 threads
        for (q, r) in [(3usize, 3u32), (5, 2), (7, 2), (9, 2)] {
            let n = pow_u64(q as u64, r) as usize;
            let input: Vec<(f64, f64)> = (0..n)
                .map(|i| {
                    let x = ((i * 37 + 11) % 97) as f64 / 97.0;
                    let y = ((i * 53 + 7) % 89) as f64 / 89.0 - 0.5;
                    (x, y)
                })
                .collect();
            let oracle = direct_dft(&input);

            for threads in [1usize, 4usize] {
                let mut buf = input.clone();
                fft_radix_q_inplace(&mut buf, q, r, threads);
                let max_err = buf
                    .iter()
                    .zip(oracle.iter())
                    .map(|(a, b)| ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt())
                    .fold(0.0_f64, f64::max);
                assert!(
                    max_err < 1e-13,
                    "FFT mismatch for q={q}, r={r}, threads={threads}: max_err={max_err:.3e}"
                );
            }
        }
    }

    #[test]
    fn test_fft_multithreaded_large_matches_single_threaded() {
        // q=3, r=8 (N=6561) exercises both block-parallel and branch-parallel FFT paths
        let n = pow_u64(3, 8) as usize;
        let input: Vec<(f64, f64)> = (0..n)
            .map(|i| (((i * 17 + 3) % 101) as f64 / 101.0, 0.0))
            .collect();
        let mut seq = input.clone();
        let mut par = input;
        fft_radix_q_inplace(&mut seq, 3, 8, 1);
        fft_radix_q_inplace(&mut par, 3, 8, 8);
        let max_err = seq
            .iter()
            .zip(par.iter())
            .map(|(a, b)| ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt())
            .fold(0.0_f64, f64::max);
        assert!(max_err < 1e-13, "FFT parallel drift: {max_err:.3e}");
    }

    #[test]
    fn test_h014c_parseval_and_neumann_parity_across_q3_q5_q7() {
        let a_out = compute_delta_l_series(3, 7, 4);
        let c_q3 = run_h014c_for_q(3, 7, 6, &a_out.delta_l_r, 4);
        for row in &c_q3.rows {
            if let Some(pe) = row.parseval_err {
                assert!(pe < 1e-12, "q=3 r={} parseval_err={pe:.3e}", row.r);
            }
            if let Some(ep) = row.eps_parity_err {
                assert!(ep < 1e-12, "q=3 r={} eps_parity_err={ep:.3e}", row.r);
            }
        }
        assert!(c_q3.rows[6].eps_neumann.is_some()); // r=7 Neumann from r=6 FFT!
        assert!(c_q3.rows[6].m_inf.is_none());

        for (q, max_r) in [(5u64, 5u32), (7u64, 4u32)] {
            let b_out = run_h014b_for_q(q, max_r, 4);
            let dl_q: Vec<f64> = b_out.rows.iter().map(|r| r.delta_l_r).collect();
            let c_q = run_h014c_for_q(q, max_r, max_r - 1, &dl_q, 4);
            for row in &c_q.rows {
                if let Some(pe) = row.parseval_err {
                    assert!(pe < 1e-12, "q={q} r={} parseval_err={pe:.3e}", row.r);
                }
                if let Some(ep) = row.eps_parity_err {
                    assert!(ep < 1e-12, "q={q} r={} eps_parity_err={ep:.3e}", row.r);
                }
            }
        }
    }

    #[test]
    fn test_neumann_u_substitution_matches_direct_inv2k_formula() {
        // Direct cross-check against the exact Lemma A3.3 un-substituted sum over all S_r
        for (q, r) in [(3u64, 4u32), (5, 3), (7, 2)] {
            let d_q = ord_mod(2, q);
            let m_r = pow_u64(q, r);
            let m_next = pow_u128(q as u128, r + 1);
            let mut base = BaseMeasure::level_zero();
            for lvl in 1..=r {
                base = advance_base_level(q, lvl, &base, 2);
            }
            let mut phi = vec![(0.0_f64, 0.0_f64); m_r as usize];
            populate_fft_from_base(q, r, &base, &mut phi);
            fft_radix_q_inplace(&mut phi, q as usize, r, 2);
            let dl_r: f64 = (0..m_r as usize)
                .filter(|&a| a % (q as usize) != 0)
                .map(|a| phi[a].0 * phi[a].0 + phi[a].1 * phi[a].1)
                .sum();

            let fast_eps = compute_eps_neumann_next(&phi, q, r, dl_r, 4);

            // Direct un-substituted formula from Lemma A3.3
            let inv2_r = crate::math::inv_pow2_mod_odd(1, m_r as u128);
            let m_terms = 56u64.div_ceil(d_q).max(1);
            let mut acc = 0.0_f64;
            for m_idx in 1..=m_terms {
                let k = m_idx * d_q;
                let rem_next = pow_mod_u128(2, k, m_next);
                let b_k_mod = ((rem_next - 1) / (q as u128)) % (m_r as u128);
                let inv2k = pow_mod_u128(inv2_r, k, m_r as u128);
                let coeff = mul_mod_u128(inv2k, b_k_mod, m_r as u128);
                let mut re_sum = 0.0_f64;
                for a in 1..m_r {
                    if a % q == 0 {
                        continue;
                    }
                    let a_shift = mul_mod_u128(inv2k, a as u128, m_r as u128) as usize;
                    let ang = mul_mod_u128(coeff, a as u128, m_r as u128) as f64;
                    let (si, co) = (-TAU * ang / (m_r as f64)).sin_cos();
                    let p_shift = phi[a_shift];
                    let p_a = phi[a as usize];
                    let zr = p_shift.0 * p_a.0 + p_shift.1 * p_a.1;
                    let zi = p_shift.1 * p_a.0 - p_shift.0 * p_a.1;
                    re_sum += co * zr - si * zi;
                }
                acc += 2.0_f64.powi(-(k as i32)) * re_sum;
            }
            let direct_eps = 2.0 * acc / dl_r;
            assert!(
                (fast_eps - direct_eps).abs() < 1e-14,
                "Neumann mismatch q={q} r={r}: fast={fast_eps:.17e} direct={direct_eps:.17e}"
            );
        }
    }
}
