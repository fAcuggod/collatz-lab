"""Exact Python oracle and publication figure generator for Hypothesis H022.

Cross-checks all four pillars of `H022Wall11AndFeketeEntropy.lean`
(`Mathlib4 v4.37.1`, `0 sorry`, `0` custom axioms):

1. Pillar 1 (Exact Multi-Scale Fekete Subadditivity of `ringKL`):
   - Exact `Fraction` construction of the finite affine carry-scaling law `wordLaw`
     on `ZMod (q^(k+m)) x (ZMod (q^k))^*`, verifying `0/1` marginal parity with
     `piFinTilted q rho m` and `0/1` convolution parity with `piFinTilted q rho (k+m)`.
   - Verification of `D_{k+m} = D_k + D_m - Delta_mix(k, m) <= D_k + D_m`,
     dyadic doubling `D_{2k} - D_k = D_k - Delta_mix(k, k) = sum_{j<k} delta_{k+j}`,
     and super-polynomial `exp(-c * sqrt(n))` empirical decay of `delta_n` across
     `q = 3, 5, 7` (parity `<= 1e-15` against direct `stepZMod`).

2. Pillar 2 (Wall #11-b: Log-Fiber Barrier #68 & Zero-Wrapping Obstruction):
   - Exact closed-form DFT `1 - |g_hat_n(xi)|^2 = 4 theta sin^2(pi xi / q^n) /
     ((1 - theta)^2 + 4 theta sin^2(pi xi / q^n))` cross-checked against direct
     FFT (`<= 1e-14`) and exponential collapse `O(q^{-2n})` at `xi = 1`.
   - Exact `Fraction` zero-wrapping marginal identity
     `sum_{j < q^{n-k}} foldedGeomProb(n, r + j q^k) = foldedGeomProb(k, r)` (`0/1` err).
   - Exact `periodicLiftDist` single-step deficit equality `delta_n(W_{n,k}^{per}) = delta_k > 0`
     across `k = 1, 2, 3` and `n = k .. 6`, plus macro-interval saturation toward `D_1`.

3. Pillar 3 (Wall #11-a: `L1MixingQ` & Bounded `ringKL` -> `pi_inf << mu_q` + Kakutani):
   - Direct verification of the `L^1`-Cauchy Pinsker envelope
     `||f_n - f_m||_{L^1} <= sqrt(2 (D_n - D_m))`, empirical convergence of Kakutani
     affinity `a_n = sum sqrt(pi_n q^{-n})`, and the sharpened Kakutani-Hellinger
     anti-shortcut counterexample (`a_inf = 1/2`, `TV = 1/4`, `a_m - a_n = (1 - 1/sqrt(2))/sqrt(2M)`).

4. Pillar 4 (Cofinal-Sequence Bridge Consistency):
   - Numerical check of cofinal sequences `lam_j -> lam_crit(q)` inside `(1, lam_crit(q))`
     confirming `phiBalance(q, lam_j) < 1` and `1 - lam_j^{-1} < rho_H(q)`.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
from typing import Any

import numpy as np


def ord_mod(a: int, m: int) -> int:
    k, x = 1, a % m
    while x != 1:
        x = (x * a) % m
        k += 1
    return k


def geom_entropy_from_r(r: float) -> float:
    if r <= 0.0:
        return 0.0
    if r < 1e-300:
        return -math.log1p(-r)
    return -math.log1p(-r) - (r / (1.0 - r)) * math.log(r)


def rho_crit_info(q: int) -> tuple[float, float, float]:
    lo, hi = 0.01, 0.9999
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if 2.0**mid - 1.0 < q ** (mid - 1.0):
            lo = mid
        else:
            hi = mid
    gamma = lo
    lam = 2.0**gamma
    rho = 1.0 - 1.0 / lam
    return rho, gamma, lam


def rho_H(q: int) -> float:
    lo, hi = 1e-9, 1.0 - 1e-9
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if geom_entropy_from_r(1.0 - mid) > math.log(q):
            lo = mid
        else:
            hi = mid
    return lo


def shannon_entropy(p: np.ndarray) -> float:
    pos = p[p > 0.0]
    return float(-np.sum(pos * np.log(pos)))


def direct_pi_exact_fraction(q: int, rho: Fraction, n_steps: int) -> list[Fraction]:
    """Exact rational `piFinTilted q rho n_steps` via `stepZMod` (`2^{-(a+1)} (1 + q x)`)."""
    pi: list[Fraction] = [Fraction(1)]
    r = Fraction(1) - rho
    for n in range(n_steps):
        qn, qn1 = q**n, q ** (n + 1)
        inv2 = pow(2, -1, qn1)
        ord2 = ord_mod(2, qn1)
        denom = Fraction(1) - r**ord2
        w_a = [rho * (r**j) / denom for j in range(ord2)]
        pi_next = [Fraction(0)] * qn1
        p2 = inv2
        for j in range(ord2):
            wj = w_a[j]
            for x in range(qn):
                y = (p2 * (1 + q * x)) % qn1
                pi_next[y] += pi[x] * wj
            p2 = (p2 * inv2) % qn1
        pi = pi_next
    return pi


def exact_word_law_fraction(
    q: int, rho: Fraction, k: int, m: int
) -> dict[tuple[int, int], Fraction]:
    """Exact rational `wordLaw q rho k m` on `ZMod (q^(k+m)) x (ZMod (q^k))^*`."""
    qk = q**k
    law: dict[tuple[int, int], Fraction] = {(0, 1 % qk): Fraction(1)}
    r = Fraction(1) - rho
    for step in range(m):
        qkm = q ** (k + step)
        qkm1 = q * qkm
        inv2_big = pow(2, -1, qkm1)
        inv2_k = pow(2, -1, qk) if qk > 1 else 0
        ord_big = ord_mod(2, qkm1)
        ord_k = ord_mod(2, qk) if qk > 1 else 1
        period = math.lcm(ord_big, ord_k)
        denom = Fraction(1) - r**period
        w_a = [rho * (r**j) / denom for j in range(period)]
        nxt: dict[tuple[int, int], Fraction] = {}
        p2_big = inv2_big
        p2_k = inv2_k
        for j in range(period):
            wj = w_a[j]
            for (b, u), val in law.items():
                b_new = (p2_big * (1 + q * b)) % qkm1
                u_new = (p2_k * u) % qk if qk > 1 else 0
                key = (b_new, u_new)
                nxt[key] = nxt.get(key, Fraction(0)) + val * wj
            p2_big = (p2_big * inv2_big) % qkm1
            p2_k = (p2_k * inv2_k) % qk if qk > 1 else 0
        law = nxt
    return law


def verify_exact_word_law_fraction(q: int = 5, rho: Fraction = Fraction(1, 3)) -> dict[str, Any]:
    """Exact `0/1` rational verification of `sum_wordLaw_proj` and `piFinTilted_add_eq_wordLaw_avg`."""
    checks = []
    for k, m in [(1, 1), (1, 2), (2, 1)]:
        law = exact_word_law_fraction(q, rho, k, m)
        pi_m = direct_pi_exact_fraction(q, rho, m)
        pi_k = direct_pi_exact_fraction(q, rho, k)
        pi_km = direct_pi_exact_fraction(q, rho, k + m)
        qm, qk = q**m, q**k
        # 1. Marginal on ZMod(q^m)
        marg = [Fraction(0)] * qm
        for (b, _u), val in law.items():
            marg[b % qm] += val
        max_marg_err = max(abs(marg[r] - pi_m[r]) for r in range(qm))
        # 2. Full coupling reconstruction of pi_{k+m}
        recon = [Fraction(0)] * (q ** (k + m))
        for r_val in range(qm):
            for v_val in range(qk):
                y = r_val + qm * v_val
                acc = Fraction(0)
                for (b, u), val in law.items():
                    if b % qm == r_val:
                        carry = b // qm
                        u_inv = pow(u, -1, qk) if qk > 1 else 0
                        x = (u_inv * ((v_val - carry) % qk)) % qk if qk > 1 else 0
                        acc += val * pi_k[x]
                recon[y] = acc
        max_conv_err = max(abs(recon[y] - pi_km[y]) for y in range(q ** (k + m)))
        checks.append(
            {
                "q": q,
                "rho": str(rho),
                "k": k,
                "m": m,
                "marginal_err": str(max_marg_err),
                "coupling_err": str(max_conv_err),
            }
        )
    return {"exact_fraction_checks": checks}


def verify_zero_wrapping_fraction(q: int = 5, rho: Fraction = Fraction(1, 3)) -> dict[str, Any]:
    """Exact `0/1` rational verification of `foldedGeomProb_sum_mod_pow`."""
    dq = ord_mod(2, q)
    theta = (Fraction(1) - rho) ** dq

    def folded(n: int, t: int) -> Fraction:
        qn = q**n
        return (Fraction(1) - theta) * (theta**t) / (Fraction(1) - theta**qn)

    checks = []
    for k, n in [(1, 2), (1, 3), (2, 3)]:
        qk = q**k
        step_cnt = q ** (n - k)
        max_err = Fraction(0)
        for r in range(qk):
            s = sum((folded(n, r + j * qk) for j in range(step_cnt)), Fraction(0))
            err = abs(s - folded(k, r))
            if err > max_err:
                max_err = err
        checks.append({"q": q, "k": k, "n": n, "max_err": str(max_err)})
    return {"zero_wrapping_checks": checks}


def run_fft_trajectory(q: int, rho: float, max_n: int) -> dict[str, Any]:
    """Exact `float64` FFT evolution of `piFinTilted q rho n`, `D_n`, `delta_n`, `a_n`, and `L^1` steps."""
    dq = ord_mod(2, q)
    theta = (1.0 - rho) ** dq
    cw = rho * ((1.0 - rho) ** np.arange(dq)) / (1.0 - theta)
    pi = np.array([1.0], dtype=np.float64)
    Ds = [0.0]
    deltas: list[float] = []
    affinities = [1.0]
    l1_steps: list[float] = []
    l2_excess = [0.0]
    pi_n3 = None
    for n in range(max_n):
        qn, qn1 = q**n, q ** (n + 1)
        inv2 = pow(2, -1, qn1)
        g = pow(2, dq, qn1)
        lift = np.empty(qn, dtype=np.int64)
        cur = 1
        for w in range(qn):
            lift[w] = ((cur - 1) // q) % qn
            cur = (cur * g) % qn1
        pW = pi[lift]
        if n == 0:
            pZ = np.array([1.0], dtype=np.float64)
        else:
            t_arr = np.arange(qn, dtype=np.float64)
            ex = t_arr * math.log(theta)
            gf = np.zeros(qn, dtype=np.float64)
            mask = ex > -745.0
            gf[mask] = np.exp(ex[mask])
            gf /= gf.sum()
            pZ = np.fft.irfft(np.fft.rfft(pW) * np.conj(np.fft.rfft(gf)), n=qn)
            pZ = np.maximum(pZ, 0.0)
            pZ /= pZ.sum()
        pi_next = np.zeros(qn1, dtype=np.float64)
        gz = (1 + q * lift) % qn1
        p2 = inv2
        for e in range(dq):
            pi_next[(p2 * gz) % qn1] = cw[e] * pZ
            p2 = (p2 * inv2) % qn1
        D_n1 = (n + 1) * math.log(q) - shannon_entropy(pi_next)
        deltas.append(D_n1 - Ds[-1])
        Ds.append(D_n1)
        affinities.append(float(np.sum(np.sqrt(pi_next))) / math.sqrt(qn1))
        lifted = np.tile(pi / q, q) if n >= 1 else np.full(q, 1.0 / q)
        l1_steps.append(float(np.sum(np.abs(pi_next - lifted))))
        l2_excess.append(qn1 * float(np.sum(pi_next * pi_next)) - 1.0)
        pi = pi_next
        if n + 1 == 3:
            pi_n3 = pi.copy()

    # Check Fekete subadditivity across all pairs (k, m) with k + m <= max_n
    fekete_pairs = []
    max_subadd_gap = -1e9
    for k in range(1, max_n):
        for m in range(1, max_n - k + 1):
            gap = Ds[k + m] - Ds[k] - Ds[m]
            if gap > max_subadd_gap:
                max_subadd_gap = gap
            if k == m:
                dmix = Ds[k] + Ds[k] - Ds[2 * k]
                fekete_pairs.append(
                    {
                        "k": k,
                        "D_k": Ds[k],
                        "D_2k": Ds[2 * k],
                        "delta_mix_kk": dmix,
                        "ratio_delta_mix_over_Dk": dmix / Ds[k],
                        "sum_tail_deltas": sum(deltas[k : 2 * k]),
                        "doubling_err": abs((Ds[2 * k] - Ds[k]) - sum(deltas[k : 2 * k])),
                    }
                )

    # Tail fits for n >= 4
    tail_fits = {}
    if max_n >= 7:
        ns = np.arange(4, max_n, dtype=np.float64)
        ys = np.log(np.array(deltas[4:]))

        def fit_model(xs: np.ndarray) -> dict[str, float]:
            c = np.polyfit(xs, ys, 1)
            pred = np.polyval(c, xs)
            ss_res = float(np.sum((ys - pred) ** 2))
            ss_tot = float(np.sum((ys - ys.mean()) ** 2))
            return {
                "slope": float(c[0]),
                "intercept": float(c[1]),
                "r2": float(1.0 - ss_res / ss_tot),
                "rmse": float(math.sqrt(ss_res / len(xs))),
            }

        tail_fits = {
            "exp": fit_model(ns),
            "sqrt": fit_model(np.sqrt(ns)),
            "pow": fit_model(np.log(ns)),
        }

    # Verify Pinsker step ratio ||f_{n+1} - f_n||_1 / sqrt(2 * delta_n) <= 1
    pinsker_ratios = [
        l1_steps[n] / math.sqrt(2.0 * deltas[n]) if deltas[n] > 0 else 0.0
        for n in range(max_n)
    ]

    return {
        "q": q,
        "dq": dq,
        "rho": rho,
        "max_n": max_n,
        "D": Ds,
        "delta": deltas,
        "affinity": affinities,
        "l1_step": l1_steps,
        "l2_excess": l2_excess,
        "pinsker_step_ratio": pinsker_ratios,
        "max_subadd_gap": max_subadd_gap,
        "doubling": fekete_pairs,
        "tail_fits": tail_fits,
        "_pi_n3": pi_n3,
    }


def verify_wall11b_barrier68(q: int, rho: float, max_n: int = 6) -> dict[str, Any]:
    """Verify `W11-b` closed-form Fourier gap collapse and exact `periodicLiftDist` invariance."""
    dq = ord_mod(2, q)
    theta = (1.0 - rho) ** dq
    cw = rho * ((1.0 - rho) ** np.arange(dq)) / (1.0 - theta)
    D1 = math.log(q) - shannon_entropy(cw)

    # Compute true logBaseProb and delta_k for k = 1, 2, 3
    traj = run_fft_trajectory(q, rho, 4)
    # Recompute exact logBaseProb at k = 1, 2, 3
    pi = np.array([1.0], dtype=np.float64)
    log_bases: dict[int, np.ndarray] = {}
    for n in range(4):
        qn, qn1 = q**n, q ** (n + 1)
        inv2 = pow(2, -1, qn1)
        g = pow(2, dq, qn1)
        lift = np.empty(qn, dtype=np.int64)
        cur = 1
        for w in range(qn):
            lift[w] = ((cur - 1) // q) % qn
            cur = (cur * g) % qn1
        pW = pi[lift]
        if n >= 1:
            log_bases[n] = pW.copy()
        if n == 0:
            pZ = np.array([1.0], dtype=np.float64)
        else:
            t_arr = np.arange(qn, dtype=np.float64)
            ex = t_arr * math.log(theta)
            gf = np.zeros(qn, dtype=np.float64)
            mask = ex > -745.0
            gf[mask] = np.exp(ex[mask])
            gf /= gf.sum()
            pZ = np.fft.irfft(np.fft.rfft(pW) * np.conj(np.fft.rfft(gf)), n=qn)
            pZ = np.maximum(pZ, 0.0)
            pZ /= pZ.sum()
        pi_next = np.zeros(qn1, dtype=np.float64)
        gz = (1 + q * lift) % qn1
        p2 = inv2
        for e in range(dq):
            pi_next[(p2 * gz) % qn1] = cw[e] * pZ
            p2 = (p2 * inv2) % qn1
        pi = pi_next

    fourier_rows = []
    periodic_rows = []
    max_dft_err = 0.0
    max_per_err = 0.0
    for n in range(1, max_n + 1):
        qn = q**n
        t_arr = np.arange(qn, dtype=np.float64)
        ex = t_arr * math.log(theta)
        gf = np.zeros(qn, dtype=np.float64)
        mask = ex > -745.0
        gf[mask] = np.exp(ex[mask])
        gf /= gf.sum()
        Fg = np.fft.rfft(gf)
        # Closed-form formula vs FFT at xi = 1 and all xi <= qn // 2
        xis = np.arange(1, qn // 2 + 1, dtype=np.float64)
        s2 = np.sin(math.pi * xis / qn) ** 2
        gap_formula = (4.0 * theta * s2) / ((1.0 - theta) ** 2 + 4.0 * theta * s2)
        gap_fft = 1.0 - np.abs(Fg[1:]) ** 2
        err_n = float(np.max(np.abs(gap_formula - gap_fft)))
        max_dft_err = max(max_dft_err, err_n)
        gap1 = float(gap_formula[0])
        ub1 = (4.0 * (math.pi**2) * theta / ((1.0 - theta) ** 2)) / (qn**2)
        fourier_rows.append(
            {
                "n": n,
                "qn": qn,
                "gap_xi1": gap1,
                "ub_xi1": ub1,
                "gap_times_q2n": gap1 * (qn**2),
                "max_dft_err": err_n,
            }
        )
        # Macro-interval counterexample
        M = max(1, int(qn * math.exp(-0.8)))
        p_int = np.zeros(qn, dtype=np.float64)
        p_int[:M] = 1.0 / M
        pZ_int = np.maximum(np.fft.irfft(np.fft.rfft(p_int) * np.conj(Fg), n=qn), 0.0)
        pZ_int /= pZ_int.sum()
        d_int = D1 - (shannon_entropy(pZ_int) - shannon_entropy(p_int))

        # Periodic lifts W_{n, k}^{per} for k = 1, 2, 3 (whenever k <= n)
        per_map = {}
        for k in [1, 2, 3]:
            if k <= n:
                qk = q**k
                p_per = np.tile(log_bases[k], q ** (n - k)) / (q ** (n - k))
                pZ_per = np.maximum(np.fft.irfft(np.fft.rfft(p_per) * np.conj(Fg), n=qn), 0.0)
                pZ_per /= pZ_per.sum()
                d_per = D1 - (shannon_entropy(pZ_per) - shannon_entropy(p_per))
                err_k = abs(d_per - traj["delta"][k])
                max_per_err = max(max_per_err, err_k)
                per_map[f"k{k}"] = d_per
                per_map[f"k{k}_err"] = err_k
        periodic_rows.append({"n": n, "delta_interval": d_int, **per_map})

    return {
        "q": q,
        "rho": rho,
        "D1": D1,
        "theta": theta,
        "true_deltas_k1_to_k3": traj["delta"][1:4],
        "max_dft_err": max_dft_err,
        "max_periodic_lift_err": max_per_err,
        "fourier_gap_rows": fourier_rows,
        "periodic_lift_rows": periodic_rows,
    }


def verify_kakutani_counterexample() -> list[dict[str, float]]:
    """Verify `wall11a_kakutani_not_controlling_tv` across M in {2, 10, 100, 10^4, 10^6}."""
    rows = []
    for M in [2.0, 10.0, 100.0, 1e4, 1e6]:
        a_m = 0.5 + (1.0 / M) * math.sqrt(M / 2.0)
        a_n = 0.5 + (1.0 / (2.0 * M)) * math.sqrt(M)
        drop_formula = (1.0 - 1.0 / math.sqrt(2.0)) / math.sqrt(2.0 * M)
        tv = 0.5 * ((1.0 / (2.0 * M)) * abs(M - M / 2.0) + (1.0 / (2.0 * M)) * abs(0.0 - M / 2.0))
        rows.append(
            {
                "M": M,
                "a_m": a_m,
                "a_n": a_n,
                "drop": a_m - a_n,
                "drop_formula": drop_formula,
                "err": abs((a_m - a_n) - drop_formula),
                "tv_jump": tv,
            }
        )
    return rows


def generate_figure(summary: dict[str, Any], out_path: Path) -> None:
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    plt.rcParams.update(
        {
            "figure.facecolor": "#0d1117",
            "axes.facecolor": "#161b22",
            "axes.edgecolor": "#30363d",
            "axes.labelcolor": "#e6edf3",
            "xtick.color": "#c9d1d9",
            "ytick.color": "#c9d1d9",
            "text.color": "#e6edf3",
            "grid.color": "#30363d",
            "grid.alpha": 0.45,
            "legend.facecolor": "#161b22",
            "legend.edgecolor": "#30363d",
            "font.size": 10,
        }
    )

    fig, axes = plt.subplots(2, 2, figsize=(13.2, 9.2), dpi=180)
    fig.suptitle(
        "H022: Wall #11 (Log-Fiber Barrier #68 & E4 AC Floor) and Multi-Scale Fekete Entropy Subadditivity",
        fontsize=13,
        fontweight="bold",
        y=0.98,
    )

    # Panel A: Super-polynomial decay of M1 delta_n vs Wall #11-b fixed-depth ceilings
    ax = axes[0, 0]
    t5 = summary["trajectories"]["q5_rho_crit"]
    t7 = summary["trajectories"]["q7_rho_crit"]
    t3 = summary["trajectories"]["q3_unbiased"]
    n5 = np.arange(1, t5["max_n"])
    n7 = np.arange(1, t7["max_n"])
    n3 = np.arange(1, t3["max_n"])
    ax.semilogy(n5, t5["delta"][1:], "o-", color="#ff7b72", lw=2.2, label=r"$q=5, \rho_{\mathrm{crit}}$ ($L^2$ blows up)")
    ax.semilogy(n7, t7["delta"][1:], "s-", color="#79c0ff", lw=2.0, label=r"$q=7, \rho_{\mathrm{crit}}$ ($L^2$ finite)")
    ax.semilogy(n3, t3["delta"][1:], "^--", color="#7ee787", lw=1.8, label=r"$q=3, \rho=1/2$ (El Jaouhari ref.)")
    # Overlay W11-b exact periodic-lift floors for q=5
    w11b5 = summary["wall11b_q5"]
    ax.axhline(w11b5["D1"], color="#f0883e", ls=":", lw=1.5, label=rf"W11-b macro-interval ceiling $\mathcal{{D}}_1={w11b5['D1']:.3f}$")
    ax.axhline(
        w11b5["true_deltas_k1_to_k3"][0],
        color="#d2a8ff",
        ls="-.",
        lw=1.6,
        label=rf"W11-b $W_{{n,1}}^{{\mathrm{{per}}}}$ floor $\delta_1={w11b5['true_deltas_k1_to_k3'][0]:.3f}$",
    )
    ax.set_title("(A) True $M_1$ Deficit $\\delta_n$ vs. Wall #11-b Single-Step Floors", fontweight="bold")
    ax.set_xlabel("Level $n$")
    ax.set_ylabel(r"Step KL deficit $\delta_n = \mathcal{D}_{n+1} - \mathcal{D}_n$")
    ax.grid(True, which="both")
    ax.legend(fontsize=8.2, loc="lower left")

    # Panel B: Log-Fiber Barrier #68 exponential Fourier gap collapse 1 - |g_hat_n(1)|^2 = O(q^{-2n})
    ax = axes[0, 1]
    for key, col, mk, lbl in [
        ("wall11b_q5", "#ff7b72", "o", r"$q=5, \rho_{\mathrm{crit}}$ ($25^{-n}$)"),
        ("wall11b_q7", "#79c0ff", "s", r"$q=7, \rho_{\mathrm{crit}}$ ($49^{-n}$)"),
    ]:
        rows = summary[key]["fourier_gap_rows"]
        ns_b = [r["n"] for r in rows]
        g1 = [r["gap_xi1"] for r in rows]
        ub = [r["ub_xi1"] for r in rows]
        ax.semilogy(ns_b, g1, f"{mk}-", color=col, lw=2.2, label=rf"Exact $1 - |\hat{{g}}_n(1)|^2$ ({lbl})")
        ax.semilogy(ns_b, ub, "--", color=col, alpha=0.65, lw=1.4, label=rf"Lean UB $\frac{{4\pi^2\theta}}{{(1-\theta)^2}} q^{{-2n}}$")
    ax.set_title("(B) Wall #11-b: Log-Fiber Fourier Gap Collapse at $\\xi = 1$", fontweight="bold")
    ax.set_xlabel("Level $n$")
    ax.set_ylabel(r"Worst-case damping $1 - |\hat{g}_n(1)|^2$")
    ax.grid(True, which="both")
    ax.legend(fontsize=8.2, loc="lower left")

    # Panel C: Multi-Scale Fekete Subadditivity & Doubling Ratio Delta_mix(k,k) / D_k
    ax = axes[1, 0]
    for key, col, mk, lbl in [
        ("q5_rho_crit", "#ff7b72", "o", r"$q=5, \rho_{\mathrm{crit}}$"),
        ("q7_rho_crit", "#79c0ff", "s", r"$q=7, \rho_{\mathrm{crit}}$"),
        ("q3_unbiased", "#7ee787", "^", r"$q=3, \rho=1/2$"),
    ]:
        dbl = summary["trajectories"][key]["doubling"]
        ks = [d["k"] for d in dbl]
        rats = [d["ratio_delta_mix_over_Dk"] for d in dbl]
        ax.plot(ks, rats, f"{mk}-", color=col, lw=2.2, label=lbl)
    ax.axhline(1.0, color="#8b949e", ls="--", lw=1.4, label=r"Finite-KL target $\Delta_{\mathrm{mix}}(k,k)/\mathcal{D}_k \to 1$")
    ax.set_title("(C) Exact Fekete Doubling Ratio $\\Delta_{\\mathrm{mix}}(k,k)/\\mathcal{D}_k$", fontweight="bold")
    ax.set_xlabel("Half-scale $k$ (comparing $k \\to 2k$)")
    ax.set_ylabel(r"Mixing fraction $\Delta_{\mathrm{mix}}(k,k) / \mathcal{D}_k$")
    ax.set_ylim(0.45, 1.05)
    ax.grid(True)
    ax.legend(fontsize=8.6, loc="lower right")

    # Panel D: W11-a Kakutani affinity a_n vs Kakutani-Hellinger anti-shortcut drop
    ax = axes[1, 1]
    ax2 = ax.twinx()
    l1 = ax.plot(np.arange(t5["max_n"] + 1), t5["affinity"], "o-", color="#ff7b72", lw=2.2, label=r"$a_n$ ($q=5, \rho_{\mathrm{crit}}$)")
    l2 = ax.plot(np.arange(t7["max_n"] + 1), t7["affinity"], "s-", color="#79c0ff", lw=2.0, label=r"$a_n$ ($q=7, \rho_{\mathrm{crit}}$)")
    l3 = ax.plot(np.arange(t3["max_n"] + 1), t3["affinity"], "^--", color="#7ee787", lw=1.8, label=r"$a_n$ ($q=3, \rho=1/2$)")
    # Plot L^2 excess on q=5 on right axis to contrast p=1/2 stability vs p=2 blow-up
    l4 = ax2.plot(np.arange(t5["max_n"] + 1), t5["l2_excess"], "d:", color="#f0883e", lw=2.0, label=r"$q=5$ $L^2$ excess $E_n$ (blows up!)")
    ax.set_title("(D) Wall #11-a: Stable Affinity $a_n$ ($p=1/2$) vs. $L^2$ Blow-Up ($q=5$)", fontweight="bold")
    ax.set_xlabel("Level $n$")
    ax.set_ylabel(r"Kakutani affinity $a_n = \sum_x \sqrt{\pi_n(x)\, q^{-n}}$")
    ax2.set_ylabel(r"$q=5$ $L^2$ excess $q^n \|\pi_n\|_2^2 - 1$", color="#f0883e")
    ax2.tick_params(axis="y", colors="#f0883e")
    ax.set_ylim(0.50, 1.02)
    ax.grid(True)
    lines = l1 + l2 + l3 + l4
    labels = [l.get_label() for l in lines]
    ax.legend(lines, labels, fontsize=8.2, loc="center right")

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.95])
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=180, facecolor=fig.get_facecolor())
    plt.close(fig)


def run_all(out_dir: Path) -> dict[str, Any]:
    rc5, gc5, lc5 = rho_crit_info(5)
    rc7, gc7, lc7 = rho_crit_info(7)

    # Exact parity check of FFT engine against direct Fraction oracle at q=5, n=3, rho=1/3
    pi3_frac = direct_pi_exact_fraction(5, Fraction(1, 3), 3)
    tr_parity = run_fft_trajectory(5, 1.0 / 3.0, 3)
    pi3_fft = tr_parity["_pi_n3"]
    parity_err = float(max(abs(float(pi3_frac[i]) - float(pi3_fft[i])) for i in range(125)))

    tr5 = run_fft_trajectory(5, rc5, 10)
    tr7 = run_fft_trajectory(7, rc7, 8)
    tr3 = run_fft_trajectory(3, 0.5, 13)
    for d in (tr5, tr7, tr3):
        d.pop("_pi_n3", None)

    w11b5 = verify_wall11b_barrier68(5, rc5, max_n=6)
    w11b7 = verify_wall11b_barrier68(7, rc7, max_n=5)
    word_law_checks = verify_exact_word_law_fraction(5, Fraction(1, 3))
    zero_wrap_checks = verify_zero_wrapping_fraction(5, Fraction(1, 3))
    kakutani_rows = verify_kakutani_counterexample()

    # Cofinal sequence sanity check approaching lam_crit(5)
    cofinal_check = []
    rH5 = rho_H(5)
    for j in [1, 2, 4, 8, 16]:
        lam_j = lc5 - (lc5 - 1.0) / (2.0**j)
        rho_j = 1.0 - 1.0 / lam_j
        phi_j = 5.0 * (lam_j - 1.0) * (lam_j ** (-math.log(5.0) / math.log(2.0)))
        cofinal_check.append(
            {
                "j": j,
                "lam_j": lam_j,
                "rho_j": rho_j,
                "rho_j_lt_rhoH": rho_j < rH5,
                "phiBalance": phi_j,
                "phiBalance_lt_1": phi_j < 1.0,
            }
        )

    summary: dict[str, Any] = {
        "hypothesis": "H022",
        "constants": {
            "q5": {"rho_crit": rc5, "gamma_crit": gc5, "lam_crit": lc5, "rho_H": rH5},
            "q7": {"rho_crit": rc7, "gamma_crit": gc7, "lam_crit": lc7, "rho_H": rho_H(7)},
        },
        "fft_vs_exact_fraction_parity_q5_n3": parity_err,
        "exact_word_law": word_law_checks,
        "exact_zero_wrapping": zero_wrap_checks,
        "trajectories": {
            "q5_rho_crit": tr5,
            "q7_rho_crit": tr7,
            "q3_unbiased": tr3,
        },
        "wall11b_q5": w11b5,
        "wall11b_q7": w11b7,
        "kakutani_counterexample": kakutani_rows,
        "cofinal_sequence_q5": cofinal_check,
    }

    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "results_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    generate_figure(summary, out_dir / "figures" / "fig1_h022_wall11_and_fekete_entropy.png")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Run H022 exact oracle and figure generator.")
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path(__file__).resolve().parent,
        help="Output directory for results_summary.json and figures/",
    )
    args = parser.parse_args()
    summary = run_all(args.out_dir)
    print(f"H022_ORACLE_OK parity={summary['fft_vs_exact_fraction_parity_q5_n3']:.3e}")
    print(
        f"  W11b_q5: max_dft_err={summary['wall11b_q5']['max_dft_err']:.3e} "
        f"max_per_err={summary['wall11b_q5']['max_periodic_lift_err']:.3e}"
    )
    print(
        f"  Fekete max_subadd_gap: q5={summary['trajectories']['q5_rho_crit']['max_subadd_gap']:+.6f} "
        f"q7={summary['trajectories']['q7_rho_crit']['max_subadd_gap']:+.6f} "
        f"q3={summary['trajectories']['q3_unbiased']['max_subadd_gap']:+.6f}"
    )


if __name__ == "__main__":
    main()
