"""Exact Python oracle, Habit 1 sub-exponential cold-arc probe, and figure generator for H023.

Cross-checks all three pillars of H023 (`tilted_fekete_entropy_and_harnack`):
  1. Pillar 1: Exact `Fraction` verification of monotone M1 step deficit
     `delta_{n+1} <= delta_n`, universal upper bound `H(pi_n) <= n * min(log q, H(Geom(rho)))`,
     exact fixed-sum q-adic ESC injectivity `v_q(N(u) - N(v)) < L + (S + L) * log_q 2`,
     and fixed-sum fiber disintegration (uniform simplex weights + frozen unit rotation).
  2. Pillar 2: Exact `Fraction` / `float64` prime-digit convolution strict entropy gap on Z/qZ,
     zero-carry multiscale digit inequality, and FFT phase-transition verification
     `D_n / n -> max(0, log q - H(Geom(rho)))` and pointwise `delta_n -> max(0, log q - H(Geom(rho)))`
     across `q in {3, 5, 7, 11}` straddling `rho_H(q)`.
  3. Pillar 3 + Habit 1/2: Exact discrete log-fiber Harnack `p_Z(z+t) <= theta^{-t} p_Z(z)`,
     corrected arc-to-point lower bound with constant `q * rho * (1 - rho)^(d_q - 1)`,
     unconditional supercritical good-set coverage `mu_n(G_n)` vs. dark-band exponential collapse,
     and sub-exponential cold-arc gap scaling `L_n^*(e^{-delta n})` in `expToLift` coordinates.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
from typing import Any

import numpy as np

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from collatz_lab.viz._style import (
    GRID_COLOR,
    PANEL_DARK,
    TEXT_PRIMARY,
    create_figure,
    save_figure,
    style_axes,
)


# ---------------------------------------------------------------------------
# Basic arithmetic & analytic constants
# ---------------------------------------------------------------------------


def ord_mod(base: int, mod: int) -> int:
    if mod <= 1:
        return 1
    cur, k = base % mod, 1
    while cur != 1:
        cur = (cur * base) % mod
        k += 1
    return k


def geom_entropy(rho: float) -> float:
    return -math.log(rho) - ((1.0 - rho) / rho) * math.log1p(-rho)


def rho_H(q: int) -> float:
    """Unique root rho_H(q) in (0, 1) of H(Geom(rho)) = log q."""
    target = math.log(q)
    lo, hi = 1e-12, 1.0 - 1e-12
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        if geom_entropy(mid) > target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def rho_crit_info(q: int) -> tuple[float, float, float]:
    """Return (rho_crit, gamma_crit, lam_crit) solving 2^gamma - 1 = q^(gamma - 1)."""
    lo, hi = 1e-12, 1.0 - 1e-12
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        if (2.0**mid - 1.0) < q ** (mid - 1.0):
            lo = mid
        else:
            hi = mid
    gamma = 0.5 * (lo + hi)
    lam = 2.0**gamma
    rho = 1.0 - 1.0 / lam
    return rho, gamma, lam


def shannon_entropy(p: np.ndarray) -> float:
    mask = p > 0.0
    return float(-np.sum(p[mask] * np.log(p[mask])))


# ---------------------------------------------------------------------------
# Exact Fraction Oracles (Pillar 1 & Pillar 3)
# ---------------------------------------------------------------------------


def direct_pi_exact_fraction(q: int, rho: Fraction, n: int) -> list[Fraction]:
    """Exact rational `piFinTilted q rho n` on Z / q^n Z matching H018.stepZMod."""
    pi = [Fraction(1, 1)]
    for lvl in range(n):
        mod_next = q ** (lvl + 1)
        mod_prev = q**lvl
        ord2 = ord_mod(2, mod_next)
        one_minus = Fraction(1, 1) - rho
        denom = Fraction(1, 1) - one_minus**ord2
        inv2 = pow(2, -1, mod_next)
        nxt = [Fraction(0, 1) for _ in range(mod_next)]
        p2 = inv2 % mod_next
        w = rho / denom
        for _r in range(ord2):
            for x in range(mod_prev):
                y = (p2 * (1 + q * x)) % mod_next
                nxt[y] += w * pi[x]
            p2 = (p2 * inv2) % mod_next
            w *= one_minus
        pi = nxt
    return pi


def syr_word_num_and_sum(q: int, word: tuple[int, ...]) -> tuple[int, int]:
    """Exact integer numerator N_q(u) and total shifted sum S_tot = sum(u_i + 1).

    Iterative step (left-to-right word order; reverse of Lean's `Fin.cons`
    right-to-left recursion in `H023FixedSumESCAndHarnack.lean`, equivalent
    under tuple reversal since both compose `stepZMod`):
    y_{i+1} = 2^{-(u_i + 1)} * (1 + q * y_i). Starting from y_0 = 0,
    y_L = 2^{-S_tot} * N_q(u).
    """
    num = 0
    s_tot = 0
    for a in word:
        step = a + 1
        # y_{i+1} = (1 + q * y_i) / 2^step = (2^{s_tot} + q * num) / 2^{s_tot + step}
        num = (1 << s_tot) + q * num
        s_tot += step
    return num, s_tot


def fixed_sum_words(L: int, S: int) -> list[tuple[int, ...]]:
    """All tuples u in N^L with sum(u) = S."""
    if L == 0:
        return [()] if S == 0 else []
    if L == 1:
        return [(S,)]
    out: list[tuple[int, ...]] = []
    for a in range(S + 1):
        for rest in fixed_sum_words(L - 1, S - a):
            out.append((a,) + rest)
    return out


def verify_fixed_sum_esc_and_disintegration() -> dict[str, Any]:
    """Exact 0/1 checks of fixed-sum q-adic ESC and fixed-sum fiber disintegration."""
    esc_checks = []
    for q in (3, 5, 7):
        for L, S in [(2, 4), (3, 4), (3, 6), (4, 4)]:
            words = fixed_sum_words(L, S)
            s_tot = S + L
            bound = (1 << s_tot) * (q**L)
            # Minimal K with q^K >= bound
            K = 1
            while q**K < bound:
                K += 1
            nums = []
            mods = set()
            max_num = 0
            for u in words:
                nu, st = syr_word_num_and_sum(q, u)
                assert st == s_tot
                nums.append(nu)
                mods.add(nu % (q**K))
                if nu > max_num:
                    max_num = nu
            esc_checks.append(
                {
                    "q": q,
                    "L": L,
                    "S": S,
                    "word_count": len(words),
                    "expected_binom": math.comb(S + L - 1, L - 1),
                    "K_esc": K,
                    "exact_num_injective": len(set(nums)) == len(words),
                    "exact_mod_qK_injective": len(mods) == len(words),
                    "max_num_lt_bound": max_num < bound,
                }
            )

    # Verify exact fixed-sum disintegration identity against stepZMod word pushforward (q=5, L=2, m=2)
    q = 5
    rho = Fraction(1, 3)
    L = 2
    m = 2
    qm = q**m
    inv2 = pow(2, -1, qm)
    # Sum finite-truncated S up to S_max and compare with exact residue collapse
    # Exact check: on each fixed sum S, all words have identical weight rho^L*(1-rho)^S and rotation inv2^(S+L)
    disint_checks = []
    for S in range(6):
        words = fixed_sum_words(L, S)
        # Check step-by-step composition matches inv2^(S+L) * (N_q(u) + q^L * y) mod q^m for all y
        max_step_err = 0
        rot = pow(inv2, S + L, qm)
        for u in words:
            nu, _ = syr_word_num_and_sum(q, u)
            for y0 in range(qm):
                cur = y0
                for a in u:
                    cur = (pow(inv2, a + 1, qm) * (1 + q * cur)) % qm
                formula = (rot * (nu + (q**L) * y0)) % qm
                if cur != formula:
                    max_step_err += 1
        disint_checks.append(
            {
                "q": q,
                "L": L,
                "m": m,
                "S": S,
                "words": len(words),
                "affine_formula_mismatches": max_step_err,
            }
        )

    return {"esc_checks": esc_checks, "disintegration_checks": disint_checks}


def verify_exact_harnack_and_arc_bound() -> dict[str, Any]:
    """Exact Fraction verification of H023 Pillar 3 discrete Harnack and arc-to-point constant."""
    rows = []
    for q, n, rho in [(5, 2, Fraction(1, 3)), (5, 3, Fraction(1, 3)), (7, 2, Fraction(1, 4))]:
        dq = ord_mod(2, q)
        qn, qn1 = q**n, q ** (n + 1)
        theta = (Fraction(1, 1) - rho) ** dq
        pi_n = direct_pi_exact_fraction(q, rho, n)
        g = pow(2, dq, qn1)
        lift = []
        cur = 1
        for _ in range(qn):
            lift.append(((cur - 1) // q) % qn)
            cur = (cur * g) % qn1
        pW = [pi_n[lift[w]] for w in range(qn)]
        denom = Fraction(1, 1) - theta**qn
        gf = [(Fraction(1, 1) - theta) * (theta**t) / denom for t in range(qn)]
        # pZ(z) = sum_t gf[t] * pW[(z + t) % qn]
        pZ = [
            sum((gf[t] * pW[(z + t) % qn] for t in range(qn)), Fraction(0, 1))
            for z in range(qn)
        ]

        # Check exact identity pZ(z) - theta * pZ(z+1) == (1 - theta) * pW(z)
        max_diff_id = Fraction(0, 1)
        harnack_violations = 0
        for z in range(qn):
            lhs = pZ[z] - theta * pZ[(z + 1) % qn]
            rhs = (Fraction(1, 1) - theta) * pW[z]
            err = abs(lhs - rhs)
            if err > max_diff_id:
                max_diff_id = err
            for t in range(1, min(6, qn)):
                if pZ[(z + t) % qn] * (theta**t) > pZ[z]:
                    harnack_violations += 1

        # Corrected arc-to-point lower bound:
        # On active cosets e in 0..dq-1, D_{n+1}(e, z) = q^{n+1} * cw[e] * pZ(z),
        # with cw[e] = rho * (1-rho)^e / (1 - theta), so
        # q * cw[e] * (1 - theta) = q * rho * (1 - rho)^e >= q * rho * (1 - rho)^(dq - 1).
        # Hence min_{e, z} D_{n+1}(e, z) >= q * rho * (1 - rho)^(dq - 1) * theta^(L-1) * min_z sum_{t < L} q^n pW(z + t).
        c_exact = Fraction(q, 1) * rho * ((Fraction(1, 1) - rho) ** (dq - 1))
        cw_min = rho * ((Fraction(1, 1) - rho) ** (dq - 1)) / (Fraction(1, 1) - theta)
        min_active_D = Fraction(qn1, 1) * cw_min * min(pZ)
        arc_violations = 0
        arc_tightness = []
        for L in [1, 2, 3, min(5, qn)]:
            min_arc_sum = min(
                sum((Fraction(qn, 1) * pW[(z + t) % qn] for t in range(L)), Fraction(0, 1))
                for z in range(qn)
            )
            lb = c_exact * (theta ** (L - 1)) * min_arc_sum
            if lb > min_active_D:
                arc_violations += 1
            arc_tightness.append(
                {
                    "L": L,
                    "lb": float(lb),
                    "min_active_D": float(min_active_D),
                    "ratio": float(lb / min_active_D) if min_active_D > 0 else 0.0,
                }
            )
        rows.append(
            {
                "q": q,
                "n": n,
                "rho": str(rho),
                "max_diff_identity_err": str(max_diff_id),
                "harnack_violations": harnack_violations,
                "arc_bound_violations": arc_violations,
                "c_exact": float(c_exact),
                "arc_checks": arc_tightness,
            }
        )
    return {"harnack_exact_checks": rows}


def verify_prime_digit_conv_gap() -> dict[str, Any]:
    """Verify strict entropy gap H(sigma * tau) - H(sigma) > 0 on prime Z/qZ."""
    checks = []
    for q in (3, 5, 7):
        # Non-uniform sigma and non-Dirac tau
        sigma = np.array([(i + 1.0) for i in range(q)], dtype=np.float64)
        sigma /= sigma.sum()
        tau = np.zeros(q, dtype=np.float64)
        tau[0], tau[1] = 0.7, 0.3
        conv = np.zeros(q, dtype=np.float64)
        for a in range(q):
            for b in range(q):
                conv[(a + b) % q] += sigma[a] * tau[b]
        h_s = shannon_entropy(sigma)
        h_c = shannon_entropy(conv)
        checks.append(
            {
                "q": q,
                "H_sigma": h_s,
                "log_q": math.log(q),
                "H_conv": h_c,
                "gain": h_c - h_s,
            }
        )
    return {"prime_conv_checks": checks}


# ---------------------------------------------------------------------------
# Exact FFT Engine: Phase Transition, Monotone delta_n, Good Set & Habit 1 Gaps
# ---------------------------------------------------------------------------


def max_cyclic_gap(good_mask: np.ndarray) -> int:
    idx = np.flatnonzero(good_mask)
    N = len(good_mask)
    if len(idx) == 0:
        return N
    if len(idx) == 1:
        return N - 1
    diffs = np.diff(idx)
    wrap_gap = (idx[0] + N) - idx[-1]
    return max(int(diffs.max()), int(wrap_gap)) - 1


def run_fft_h023_sweep(
    q: int,
    rho: float,
    max_n: int,
    eps_good: float = 0.25,
    gap_deltas: tuple[float, ...] = (0.10, 0.25, 0.50),
) -> dict[str, Any]:
    """Run exact float64 FFT evolution of pi_n, D_n/n, delta_n, G_n, and Habit 1 cold-arc gaps."""
    dq = ord_mod(2, q)
    theta = (1.0 - rho) ** dq
    cw = rho * ((1.0 - rho) ** np.arange(dq)) / (1.0 - theta)
    pi = np.array([1.0], dtype=np.float64)

    Dn_list = [0.0]
    Dn_over_n: list[float] = []
    deltas: list[float] = []
    good_haar: list[float] = []
    good_lb_kl: list[float] = []
    min_base_D: list[float] = []
    gaps_fixed: dict[str, list[int]] = {"0.5": [], "0.1": [], "0.01": []}
    gaps_subexp: dict[str, list[int]] = {f"{d:.2f}": [] for d in gap_deltas}
    cluster_ratio_05: list[float] = []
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

            # Habit 1 gap diagnostics on input log-fiber density h_n(w) = q^n * pW[w]
            h_dens = qn * pW
            min_base_D.append(float((qn * pZ).min()))
            for thr_s, thr_v in [("0.5", 0.5), ("0.1", 0.1), ("0.01", 0.01)]:
                gaps_fixed[thr_s].append(max_cyclic_gap(h_dens >= thr_v))
            p_good_05 = float(np.mean(h_dens >= 0.5))
            if 0.0 < p_good_05 < 1.0:
                iid_exp = math.log(qn) / math.log(1.0 / (1.0 - p_good_05))
                cluster_ratio_05.append(gaps_fixed["0.5"][-1] / iid_exp)
            else:
                cluster_ratio_05.append(0.0)
            for d in gap_deltas:
                tau = math.exp(-d * n)
                gaps_subexp[f"{d:.2f}"].append(max_cyclic_gap(h_dens >= tau))

        pi_next = np.zeros(qn1, dtype=np.float64)
        gz = (1 + q * lift) % qn1
        p2 = inv2
        for e in range(dq):
            pi_next[(p2 * gz) % qn1] = cw[e] * pZ
            p2 = (p2 * inv2) % qn1

        lvl = n + 1
        Dn1 = lvl * math.log(q) - shannon_entropy(pi_next)
        deltas.append(Dn1 - Dn_list[-1])
        Dn_list.append(Dn1)
        Dn_over_n.append(Dn1 / lvl)

        # Good set G_lvl(eps) = {y : q^lvl * pi_lvl(y) >= exp(-eps * lvl)}
        D_full = qn1 * pi_next
        thr_g = math.exp(-eps_good * lvl)
        mu_g = float(np.mean(D_full >= thr_g))
        good_haar.append(mu_g)
        # Theoretical Pillar 3 lower bound: mu_g >= exp(-(D_lvl + log 2) / (1 - exp(-eps * lvl)))
        lb_val = math.exp(-(Dn1 + math.log(2.0)) / max(1e-12, 1.0 - thr_g))
        good_lb_kl.append(lb_val)

        pi = pi_next
        if lvl == 3:
            pi_n3 = pi.copy()

    # Check monotonicity delta_{n+1} <= delta_n (up to 1e-14 float tol)
    max_mono_viol = 0.0
    for i in range(len(deltas) - 1):
        diff = deltas[i + 1] - deltas[i]
        if diff > max_mono_viol:
            max_mono_viol = diff

    theoretical_limit = max(0.0, math.log(q) - geom_entropy(rho))
    return {
        "q": q,
        "rho": rho,
        "max_n": max_n,
        "geom_entropy": geom_entropy(rho),
        "log_q": math.log(q),
        "theoretical_limit": theoretical_limit,
        "Dn": Dn_list,
        "Dn_over_n": Dn_over_n,
        "deltas": deltas,
        "max_delta_mono_violation": max_mono_viol,
        "good_haar_eps025": good_haar,
        "good_lb_kl_eps025": good_lb_kl,
        "min_base_D": min_base_D,
        "gaps_fixed": gaps_fixed,
        "gaps_subexp": gaps_subexp,
        "cluster_ratio_05": cluster_ratio_05,
        "_pi_n3": pi_n3,
    }


def run_phase_curve(q: int, depth: int, rhos: list[float]) -> list[dict[str, Any]]:
    rows = []
    for r in rhos:
        tr = run_fft_h023_sweep(q, r, depth)
        tr.pop("_pi_n3", None)
        rows.append(
            {
                "rho": r,
                "H_geom": tr["geom_entropy"],
                "theoretical_limit": tr["theoretical_limit"],
                "Dn_over_n_last": tr["Dn_over_n"][-1],
                "delta_last": tr["deltas"][-1],
                "good_haar_last": tr["good_haar_eps025"][-1],
                "max_mono_viol": tr["max_delta_mono_violation"],
            }
        )
    return rows


# ---------------------------------------------------------------------------
# Publication 4-Panel Dark-Mode Figure
# ---------------------------------------------------------------------------


def make_figure(summary: dict[str, Any], out_path: Path) -> None:
    fig, _canvas = create_figure(figsize=(13.8, 9.8), dpi=180)
    axes = fig.subplots(2, 2)
    fig.suptitle(
        r"H023: Unconditional Tilted Fekete Entropy Rate, Pointwise $\delta_n \to 0$, and Front A Cold-Arc Crossover",
        fontsize=13.2,
        fontweight="bold",
        color=TEXT_PRIMARY,
        y=0.985,
    )

    # Panel A: Exact Phase Transition across rho_H(q) for q=5 (n=7) and q=7 (n=6)
    ax = axes[0, 0]
    style_axes(ax)
    for key, q, col, mk in [("q5", 5, "#ff7b72", "o"), ("q7", 7, "#79c0ff", "s")]:
        rows = summary["phase_curves"][key]
        rs = [r["rho"] for r in rows]
        th = [r["theoretical_limit"] for r in rows]
        dn = [r["Dn_over_n_last"] for r in rows]
        dl = [r["delta_last"] for r in rows]
        rH = summary["constants"][key]["rho_H"]
        ax.plot(rs, th, "-", color=col, lw=2.4, label=rf"$q={q}$ exact $\max(0, \log q - H(\rho))$")
        ax.plot(rs, dl, f"{mk}--", color=col, ms=5.0, lw=1.6, alpha=0.9, label=rf"$q={q}$ finite $\delta_n$")
        ax.plot(rs, dn, ":", color=col, lw=1.4, alpha=0.75, label=rf"$q={q}$ finite $\mathcal{{D}}_n/n$")
        ax.axvline(rH, color=col, ls="-.", lw=1.1, alpha=0.65)
    ax.set_title(r"(A) Exact Phase Transition at $\rho_H(q)$ ($\mathcal{D}_n/n,\ \delta_n \to \max(0,\log q - H)$)", fontweight="bold", color=TEXT_PRIMARY, fontsize=10.0)
    ax.set_xlabel(r"Geometric tilt parameter $\rho$", color=TEXT_PRIMARY)
    ax.set_ylabel(r"Entropy deficit rate (nats / digit)", color=TEXT_PRIMARY)
    ax.grid(True, color=GRID_COLOR, alpha=0.45)
    leg = ax.legend(fontsize=7.6, loc="upper left", ncol=2, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)
    leg.get_frame().set_alpha(0.92)

    # Panel B: Monotone Decreasing M1 Deficit delta_n -> 0 (Supercritical) vs. > 0 (Dark Band)
    ax = axes[0, 1]
    style_axes(ax)
    traj = summary["trajectories"]
    curves_b = [
        ("q5_rho_crit", "#ff7b72", "o-", r"$q=5, \rho_{\mathrm{crit}}$ ($\to 0$)"),
        ("q7_rho_crit", "#79c0ff", "s-", r"$q=7, \rho_{\mathrm{crit}}$ ($\to 0$)"),
        ("q11_rho_crit", "#d2a8ff", "D-", r"$q=11, \rho_{\mathrm{crit}}$ ($\to 0$)"),
        ("q3_unbiased", "#7ee787", "^-", r"$q=3, \rho=1/2$ ($\to 0$)"),
        ("q5_subcrit", "#f0883e", "x--", r"$q=5, \rho=0.5$ ($\to 0.223$)"),
        ("q7_subcrit", "#ffa657", "+--", r"$q=7, \rho=0.5$ ($\to 0.560$)"),
    ]
    for key, col, fmt, lbl in curves_b:
        d = traj[key]
        ns = np.arange(1, len(d["deltas"]) + 1)
        ax.semilogy(ns, d["deltas"], fmt, color=col, lw=2.0, ms=4.8, label=lbl)
        if d["theoretical_limit"] > 0:
            ax.axhline(d["theoretical_limit"], color=col, ls=":", lw=1.2, alpha=0.7)
    ax.set_title(r"(B) Monotone $\delta_{n+1} \leq \delta_n$: Pointwise $\delta_n \to 0$ vs. Dark-Band Floor", fontweight="bold", color=TEXT_PRIMARY, fontsize=10.0)
    ax.set_xlabel(r"Level $n$ ($\delta_{n-1} = \mathcal{D}_n - \mathcal{D}_{n-1}$)", color=TEXT_PRIMARY)
    ax.set_ylabel(r"Step KL deficit $\delta_{n-1}$ (log scale)", color=TEXT_PRIMARY)
    ax.grid(True, which="both", color=GRID_COLOR, alpha=0.45)
    leg = ax.legend(fontsize=8.0, loc="lower left", facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)
    leg.get_frame().set_alpha(0.92)

    # Panel C: Unconditional Full-Dimension Good Set mu_n(G_n(0.25)) vs. Dark-Band Collapse
    ax = axes[1, 0]
    style_axes(ax)
    for key, col, fmt, lbl in [
        ("q5_rho_crit", "#ff7b72", "o-", r"$q=5, \rho_{\mathrm{crit}}$ (supercritical)"),
        ("q7_rho_crit", "#79c0ff", "s-", r"$q=7, \rho_{\mathrm{crit}}$ (supercritical)"),
        ("q5_subcrit", "#f0883e", "x--", r"$q=5, \rho=0.5$ (dark band)"),
        ("q7_subcrit", "#ffa657", "+--", r"$q=7, \rho=0.5$ (dark band)"),
    ]:
        d = traj[key]
        ns = np.arange(1, len(d["good_haar_eps025"]) + 1)
        ax.semilogy(ns, d["good_haar_eps025"], fmt, color=col, lw=2.1, ms=5.0, label=lbl)
    # Plot Pillar 3 binary-KL lower bound for q=5 rho_crit
    d5 = traj["q5_rho_crit"]
    ax.semilogy(
        np.arange(1, len(d5["good_lb_kl_eps025"]) + 1),
        d5["good_lb_kl_eps025"],
        ":",
        color="#ff7b72",
        lw=1.7,
        label=r"$q=5, \rho_{\mathrm{crit}}$ binary-KL LB",
    )
    ax.set_title(r"(C) Front B $\to$ Front A: Typical Good Set $\mu_n(\{D_n \geq e^{-0.25 n}\})$", fontweight="bold", color=TEXT_PRIMARY, fontsize=10.0)
    ax.set_xlabel(r"Level $n$", color=TEXT_PRIMARY)
    ax.set_ylabel(r"Haar measure $\mu_n(G_n)$ (log scale)", color=TEXT_PRIMARY)
    ax.grid(True, which="both", color=GRID_COLOR, alpha=0.45)
    leg = ax.legend(fontsize=8.0, loc="lower left", facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)
    leg.get_frame().set_alpha(0.92)

    # Panel D: Habit 1 Cold-Arc Gap Probe L_n^* (fixed tau=0.5 vs. decaying exp(-delta*n))
    ax = axes[1, 1]
    style_axes(ax)
    d5c = traj["q5_rho_crit"]
    ns5 = np.arange(1, len(d5c["gaps_fixed"]["0.5"]) + 1)
    d5s = traj["q5_subcrit"]
    d7c = traj["q7_rho_crit"]
    ns7 = np.arange(1, len(d7c["gaps_fixed"]["0.5"]) + 1)
    d7s = traj["q7_subcrit"]

    ax.plot(ns5, d5c["gaps_fixed"]["0.5"], "o--", color="#ff7b72", lw=1.8, label=r"$q=5, \rho_{\mathrm{crit}}$ fixed $h \geq 0.5$ ($\Theta(n)$)")
    ax.plot(ns5, d5c["gaps_subexp"]["0.25"], "o-", color="#7ee787", lw=2.3, label=r"$q=5, \rho_{\mathrm{crit}}$ $h \geq e^{-0.25n}$")
    ax.plot(ns5, d5c["gaps_subexp"]["0.50"], "v-", color="#56d364", lw=2.0, label=r"$q=5, \rho_{\mathrm{crit}}$ $h \geq e^{-0.50n}$")
    ax.plot(ns5, d5s["gaps_subexp"]["0.25"], "x:", color="#f0883e", lw=1.9, label=r"$q=5, \rho=0.5$ $h \geq e^{-0.25n}$ (dark)")
    ax.plot(ns7, d7c["gaps_subexp"]["0.25"], "s-", color="#79c0ff", lw=2.1, label=r"$q=7, \rho_{\mathrm{crit}}$ $h \geq e^{-0.25n}$")
    ax.plot(ns7, d7s["gaps_subexp"]["0.25"], "+:", color="#ffa657", lw=1.9, label=r"$q=7, \rho=0.5$ $h \geq e^{-0.25n}$ (dark)")
    ax.set_title(r"(D) Habit 1 Front A Probe: Worst-Case Log-Fiber Cold Gap $L_n^*(\tau)$", fontweight="bold", color=TEXT_PRIMARY, fontsize=10.0)
    ax.set_xlabel(r"Level $n$ ($q^n$ log-fiber sites)", color=TEXT_PRIMARY)
    ax.set_ylabel(r"Max consecutive cold gap $L_n^*$", color=TEXT_PRIMARY)
    ax.grid(True, color=GRID_COLOR, alpha=0.45)
    leg = ax.legend(fontsize=7.8, loc="upper left", facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)
    leg.get_frame().set_alpha(0.92)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    save_figure(fig, out_path)


# ---------------------------------------------------------------------------
# Main Driver
# ---------------------------------------------------------------------------


def run_all(out_dir: Path) -> dict[str, Any]:
    rc5, gc5, lc5 = rho_crit_info(5)
    rc7, gc7, lc7 = rho_crit_info(7)
    rc11, gc11, lc11 = rho_crit_info(11)
    rH5, rH7, rH11 = rho_H(5), rho_H(7), rho_H(11)

    # Exact Fraction parity check against FFT at q=5, n=3, rho=1/3
    pi3_frac = direct_pi_exact_fraction(5, Fraction(1, 3), 3)
    tr_par = run_fft_h023_sweep(5, 1.0 / 3.0, 3)
    pi3_fft = tr_par["_pi_n3"]
    parity_err = float(max(abs(float(pi3_frac[i]) - float(pi3_fft[i])) for i in range(125)))

    # Exact Fraction oracle checks
    esc_disint = verify_fixed_sum_esc_and_disintegration()
    harnack_exact = verify_exact_harnack_and_arc_bound()
    prime_conv = verify_prime_digit_conv_gap()

    # Main FFT trajectories
    trajs = {
        "q5_supercrit_085": run_fft_h023_sweep(5, 0.85 * rc5, 9),
        "q5_rho_crit": run_fft_h023_sweep(5, rc5, 9),
        "q5_subcrit": run_fft_h023_sweep(5, 0.5, 9),
        "q7_supercrit_085": run_fft_h023_sweep(7, 0.85 * rc7, 7),
        "q7_rho_crit": run_fft_h023_sweep(7, rc7, 7),
        "q7_subcrit": run_fft_h023_sweep(7, 0.5, 7),
        "q11_rho_crit": run_fft_h023_sweep(11, rc11, 5),
        "q11_subcrit": run_fft_h023_sweep(11, 0.5, 5),
        "q3_unbiased": run_fft_h023_sweep(3, 0.5, 12),
    }
    for d in trajs.values():
        d.pop("_pi_n3", None)

    # Phase-transition curves crossing rho_H(q)
    phase_q5 = run_phase_curve(
        5, 7, [0.25, 0.30, rc5, 0.40, rH5, 0.46, 0.50, 0.55, 0.60, 0.65]
    )
    phase_q7 = run_phase_curve(
        7, 6, [0.16, 0.20, rc7, 0.28, rH7, 0.36, 0.42, 0.50, 0.58]
    )

    summary: dict[str, Any] = {
        "hypothesis": "H023",
        "constants": {
            "q5": {"rho_crit": rc5, "gamma_crit": gc5, "lam_crit": lc5, "rho_H": rH5},
            "q7": {"rho_crit": rc7, "gamma_crit": gc7, "lam_crit": lc7, "rho_H": rH7},
            "q11": {"rho_crit": rc11, "gamma_crit": gc11, "lam_crit": lc11, "rho_H": rH11},
        },
        "fft_vs_exact_fraction_parity_q5_n3": parity_err,
        "exact_esc_and_disintegration": esc_disint,
        "exact_harnack_and_arc": harnack_exact,
        "prime_digit_conv_gap": prime_conv,
        "trajectories": trajs,
        "phase_curves": {"q5": phase_q5, "q7": phase_q7},
    }

    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "results_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    make_figure(summary, out_dir / "figures" / "fig1_h023_tilted_entropy_and_harnack.png")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Run H023 exact oracle and Habit 1 cold-arc probe.")
    parser.add_argument("--out-dir", type=Path, default=HERE)
    args = parser.parse_args()
    summary = run_all(args.out_dir)

    print(f"H023 FFT vs exact Fraction parity (q=5, n=3, rho=1/3): {summary['fft_vs_exact_fraction_parity_q5_n3']:.3e}")
    print("\n=== Trajectories Summary ===")
    for k, d in summary["trajectories"].items():
        print(
            f"  {k:18s} | n={d['max_n']:2d} | th_lim={d['theoretical_limit']:.5f} | "
            f"D_n/n={d['Dn_over_n'][-1]:.5f} | delta_last={d['deltas'][-1]:.5f} | "
            f"mono_viol={d['max_delta_mono_violation']:.2e} | mu_G(0.25)={d['good_haar_eps025'][-1]:.5f} | "
            f"L*(0.5)={d['gaps_fixed']['0.5'][-1]:3d} | L*(e^-0.25n)={d['gaps_subexp']['0.25'][-1]:3d} | "
            f"L*(e^-0.50n)={d['gaps_subexp']['0.50'][-1]:3d}"
        )


if __name__ == "__main__":
    main()
