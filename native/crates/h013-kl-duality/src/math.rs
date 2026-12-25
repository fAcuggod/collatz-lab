//! Exact math utilities, Neumaier summation, correlation, OLS decay fits, and RSS reader.

use std::fs;

/// Exact `log2(3)`.
pub const ALPHA_3: f64 = 1.584_962_500_721_156_3;

/// Exact balance function `Phi_q(lam) = q * (lam - 1) / lam^(log2 q)`.
#[inline]
pub fn phi_balance(q: u64, lam: f64) -> f64 {
    let alpha_q = (q as f64).log2();
    (q as f64) * (lam - 1.0) / lam.powf(alpha_q)
}

/// Critical ceiling `lambda_crit(q) in (1, 2]` solving `q * (lam - 1) = lam^(log2 q)`.
pub fn critical_lambda_q(q: u64) -> f64 {
    if q <= 4 {
        return 2.0;
    }
    let alpha_q = (q as f64).log2();
    let lam_peak = alpha_q / (alpha_q - 1.0);
    assert!(
        phi_balance(q, lam_peak) > 1.0,
        "Expected Phi_q(lam_peak) > 1 for supercritical q={q}"
    );
    let mut lo = 1.0 + 1e-12;
    let mut hi = lam_peak;
    for _ in 0..100 {
        let mid = 0.5 * (lo + hi);
        if phi_balance(q, mid) < 1.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Multiplicative order `d_q = ord_q(2)` for odd `q >= 3`.
pub fn ord_2_mod(q: u64) -> u32 {
    assert!(q >= 3 && q % 2 == 1, "q must be odd >= 3");
    let mut d = 1u32;
    let mut p = 2 % q;
    while p != 1 {
        p = (p * 2) % q;
        d += 1;
    }
    d
}

/// Checked integer power `base^exp` in `u128`.
pub fn checked_pow_u128(base: u128, exp: u32) -> u128 {
    let mut acc = 1u128;
    for _ in 0..exp {
        acc = acc
            .checked_mul(base)
            .expect("u128 overflow in checked_pow_u128");
    }
    acc
}

/// Exact 3-adic valuation `v_3(n)` for `n > 0`.
#[inline]
pub fn v3_u64(mut n: u64) -> u32 {
    assert!(n > 0, "v3_u64 requires positive input");
    let mut v = 0u32;
    while n.is_multiple_of(3) {
        n /= 3;
        v += 1;
    }
    v
}

/// Neumaier compensated summation for accurate large-array reductions.
#[derive(Clone, Copy, Debug, Default)]
pub struct NeumaierSum {
    sum: f64,
    comp: f64,
}

impl NeumaierSum {
    #[inline]
    pub fn new() -> Self {
        Self {
            sum: 0.0,
            comp: 0.0,
        }
    }

    #[inline]
    pub fn add(&mut self, x: f64) {
        let t = self.sum + x;
        if self.sum.abs() >= x.abs() {
            self.comp += (self.sum - t) + x;
        } else {
            self.comp += (x - t) + self.sum;
        }
        self.sum = t;
    }

    #[inline]
    pub fn merge(&mut self, other: Self) {
        self.add(other.sum);
        self.add(other.comp);
    }

    #[inline]
    pub fn total(self) -> f64 {
        self.sum + self.comp
    }
}

/// Pearson correlation with Neumaier-compensated means and centered products.
pub fn pearson_neumaier(xs: &[f64], ys: &[f64]) -> f64 {
    assert_eq!(xs.len(), ys.len());
    let n = xs.len();
    if n == 0 {
        return 0.0;
    }
    let mut sx = NeumaierSum::new();
    let mut sy = NeumaierSum::new();
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        sx.add(x);
        sy.add(y);
    }
    let mx = sx.total() / (n as f64);
    let my = sy.total() / (n as f64);

    let mut num = NeumaierSum::new();
    let mut vx = NeumaierSum::new();
    let mut vy = NeumaierSum::new();
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        let dx = x - mx;
        let dy = y - my;
        num.add(dx * dy);
        vx.add(dx * dx);
        vy.add(dy * dy);
    }
    let denom = vx.total().sqrt() * vy.total().sqrt();
    if denom > 0.0 {
        num.total() / denom
    } else {
        0.0
    }
}

/// Pearson correlation between `ln(xs)` and `ln(ys)` using Neumaier summation without allocating.
pub fn pearson_log_neumaier(xs: &[f64], ys: &[f64]) -> f64 {
    assert_eq!(xs.len(), ys.len());
    let n = xs.len();
    if n == 0 {
        return 0.0;
    }
    let mut sx = NeumaierSum::new();
    let mut sy = NeumaierSum::new();
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        sx.add(x.ln());
        sy.add(y.ln());
    }
    let mx = sx.total() / (n as f64);
    let my = sy.total() / (n as f64);

    let mut num = NeumaierSum::new();
    let mut vx = NeumaierSum::new();
    let mut vy = NeumaierSum::new();
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        let dx = x.ln() - mx;
        let dy = y.ln() - my;
        num.add(dx * dy);
        vx.add(dx * dx);
        vy.add(dy * dy);
    }
    let denom = vx.total().sqrt() * vy.total().sqrt();
    if denom > 0.0 {
        num.total() / denom
    } else {
        0.0
    }
}

/// Exact average ranks matching Python's tie-averaging `_ranks`.
fn average_ranks(xs: &[f64]) -> Vec<f64> {
    let n = xs.len();
    let mut order: Vec<u32> = (0..n as u32).collect();
    order.sort_unstable_by(|&a, &b| xs[a as usize].total_cmp(&xs[b as usize]));
    let mut ranks = vec![0.0_f64; n];
    let mut i = 0usize;
    while i < n {
        let mut j = i;
        let xi = xs[order[i] as usize];
        while j + 1 < n && xs[order[j + 1] as usize] == xi {
            j += 1;
        }
        let avg_rank = 0.5 * ((i + j) as f64) + 1.0;
        for &idx in &order[i..=j] {
            ranks[idx as usize] = avg_rank;
        }
        i = j + 1;
    }
    ranks
}

/// Exact Spearman rank correlation using average tie ranks and Neumaier Pearson.
pub fn spearman_exact(xs: &[f64], ys: &[f64]) -> f64 {
    assert_eq!(xs.len(), ys.len());
    let rx = average_ranks(xs);
    let ry = average_ranks(ys);
    pearson_neumaier(&rx, &ry)
}

/// Single OLS decay model parameters.
#[derive(Clone, Debug)]
pub struct DecayModelFit {
    pub param: f64,
    pub amplitude: f64,
    pub rmse: f64,
    pub r2_log: f64,
}

/// Comparison between power-law `A * k^(-beta)` and exponential `A * exp(-rate * k)`.
#[derive(Clone, Debug)]
pub struct DecayComparison {
    pub k_start: u32,
    pub k_end: u32,
    pub power_law: DecayModelFit,
    pub exponential: DecayModelFit,
    pub rmse_ratio_exp_over_pow: f64,
}

fn ols_log_fit(xs: &[f64], ys: &[f64], log_y: &[f64]) -> DecayModelFit {
    let n = xs.len() as f64;
    let mut sx = NeumaierSum::new();
    let mut sz = NeumaierSum::new();
    for (&x, &z) in xs.iter().zip(log_y.iter()) {
        sx.add(x);
        sz.add(z);
    }
    let mx = sx.total() / n;
    let mz = sz.total() / n;
    let mut sxx = NeumaierSum::new();
    let mut sxz = NeumaierSum::new();
    for (&x, &z) in xs.iter().zip(log_y.iter()) {
        let dx = x - mx;
        sxx.add(dx * dx);
        sxz.add(dx * (z - mz));
    }
    let slope = sxz.total() / sxx.total();
    let intercept = mz - slope * mx;
    let mut sq_err = NeumaierSum::new();
    let mut ss_tot = NeumaierSum::new();
    let mut ss_res = NeumaierSum::new();
    for ((&x, &y), &z) in xs.iter().zip(ys.iter()).zip(log_y.iter()) {
        let z_hat = intercept + slope * x;
        let y_hat = z_hat.exp();
        let dy = y_hat - y;
        sq_err.add(dy * dy);
        let dz_tot = z - mz;
        ss_tot.add(dz_tot * dz_tot);
        let dz_res = z - z_hat;
        ss_res.add(dz_res * dz_res);
    }
    let rmse = (sq_err.total() / n).sqrt();
    let r2_log = if ss_tot.total() > 0.0 {
        1.0 - ss_res.total() / ss_tot.total()
    } else {
        0.0
    };
    DecayModelFit {
        param: -slope,
        amplitude: intercept.exp(),
        rmse,
        r2_log,
    }
}

/// Compare power-law vs exponential decay on `(ks, ys)`.
pub fn fit_decay_models(ks: &[u32], ys: &[f64]) -> DecayComparison {
    assert_eq!(ks.len(), ys.len());
    assert!(ks.len() >= 2);
    let log_y: Vec<f64> = ys.iter().map(|&y| y.ln()).collect();
    let log_k: Vec<f64> = ks.iter().map(|&k| (k as f64).ln()).collect();
    let lin_k: Vec<f64> = ks.iter().map(|&k| k as f64).collect();
    let power_law = ols_log_fit(&log_k, ys, &log_y);
    let exponential = ols_log_fit(&lin_k, ys, &log_y);
    let rmse_ratio_exp_over_pow = if power_law.rmse > 0.0 {
        exponential.rmse / power_law.rmse
    } else {
        f64::INFINITY
    };
    DecayComparison {
        k_start: ks[0],
        k_end: *ks.last().unwrap(),
        power_law,
        exponential,
        rmse_ratio_exp_over_pow,
    }
}

/// Read peak resident set size (`VmHWM`) in KiB from `/proc/self/status` on Linux.
pub fn read_peak_rss_kib() -> Option<u64> {
    let text = fs::read_to_string("/proc/self/status").ok()?;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            let num_str = rest.split_whitespace().next()?;
            return num_str.parse::<u64>().ok();
        }
    }
    None
}
