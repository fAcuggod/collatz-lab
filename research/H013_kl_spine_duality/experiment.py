"""Exact Stage 3 oracle, KL-H010 operator unification verifier, diagnostics, and figure generator for H013."""

from __future__ import annotations

from dataclasses import asdict, dataclass
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from collatz_lab.viz._style import (  # noqa: E402
    ACCENT_AMBER,
    ACCENT_CORAL,
    ACCENT_CYAN,
    ACCENT_EMERALD,
    BG_DARK,
    GRID_COLOR,
    TEXT_MUTED,
    TEXT_PRIMARY,
    create_figure,
    save_figure,
    style_axes,
)

H013_DIR = Path(__file__).resolve().parent
SUMMARY_PATH = H013_DIR / "results_summary.json"
NATIVE_RESULTS_PATH = H013_DIR / "native_results.json"
FIGURES_DIR = H013_DIR / "figures"

ALPHA_3 = math.log2(3.0)

# Published Krasikov-Lagarias (2003, Table 2) reference values for cross-check
KL_TABLE2_REF: dict[int, tuple[float, float, float]] = {
    2: (0.4365880, 1.3534010, 1.8316920),
    3: (0.6112620, 1.5275960, 3.4881908),
    4: (0.6891080, 1.6122870, 5.4951954),
    5: (0.7335790, 1.6627590, 9.0756176),
    6: (0.7608180, 1.6944520, 12.8769418),
    7: (0.7825670, 1.7201900, 20.1963763),
    8: (0.8031960, 1.7449630, 29.1315157),
    9: (0.8168300, 1.7615320, 43.3394210),
    10: (0.8295450, 1.7771270, 64.9801068),
    11: (0.8417560, 1.7922310, 98.4009647),
}


# ---------------------------------------------------------------------------
# 1. Exact Fraction / Rational Oracles (T1 witness, T5a A_k vs H010 pi_k, T5c)
# ---------------------------------------------------------------------------


def phi_balance(q: int, lam: float) -> float:
    """Exact balance function Phi_q(lam) = q * (lam - 1) / lam^(log2 q)."""
    alpha_q = math.log2(float(q))
    return q * (lam - 1.0) / (lam**alpha_q)


def critical_lambda_q(q: int) -> float:
    """Return the critical ceiling lambda_crit(q) in (1, 2] solving q*(lam - 1) = lam^(log2 q)."""
    if q <= 4:
        return 2.0
    # For q >= 5, Phi_q(1) = 0, Phi_q(lam_peak) > 1, Phi_q(2) = 1; root lies in (1, lam_peak).
    alpha_q = math.log2(float(q))
    lam_peak = alpha_q / (alpha_q - 1.0)
    lo, hi = 1.0 + 1e-12, lam_peak
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if phi_balance(q, mid) < 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def solve_h010_pi_exact_fraction(r_max: int) -> dict[int, list[Fraction]]:
    """Exact H010 stationary measure pi_r on Z/3^r Z in Fraction (matches H010/experiment.py)."""
    pis: dict[int, list[Fraction]] = {0: [Fraction(1)]}
    for r in range(1, r_max + 1):
        M = 3**r
        N = 3 ** (r - 1)
        prev = pis[r - 1]
        seq: list[Fraction] = []
        cur = 1
        for _ in range(N):
            c0 = (4 * cur - 1) // 3
            seq.append(prev[c0 % N])
            cur = (4 * cur) % M
        num = sum(seq[t] * Fraction(1, 4 ** (t + 1)) for t in range(N))
        g = [Fraction(0)] * N
        g[0] = num / (1 - Fraction(1, 4**N))
        for k in range(N - 1, 0, -1):
            g[k] = (seq[k] + g[(k + 1) % N]) / 4
        pi_r = [Fraction(0)] * M
        cur = 1
        for k in range(N):
            pi_r[cur] = g[k]
            pi_r[(2 * cur) % M] = 2 * g[k]
            cur = (4 * cur) % M
        pis[r] = pi_r
    return pis


def solve_h010_pi_float(r_max: int) -> dict[int, list[float]]:
    """Fast O(3^(r-1)) float64 H010 stationary measure restricted to [3^r] (m == 2 mod 3).

    Returns normalized density rho_r[idx] = (3/2) * 3^(r-1) * pi_r(3*idx + 2) so mean(rho_r) = 1.
    """
    # Recall pi_r(2y) = 2 pi_r(y) for y == 1 mod 3; on [3^r], sum_{m in [3^r]} pi_r(m) = 2/3.
    # For r = 1: [3^1] = {2}, pi_1(2) = 2/3 => rho_1 = [1.0].
    rhos: dict[int, list[float]] = {1: [1.0]}
    for r in range(2, r_max + 1):
        M = 3**r
        N = 3 ** (r - 1)
        M_prev = 3 ** (r - 1)
        prev_rho = rhos[r - 1]
        # Build cycle on [3^r]: m -> 4m mod 3^r
        # Recurrence from A_r v = v:
        # v[m] = (1/4) v[4m] + (1/4) prev_v[(4m-2)/3]  if m == 2 mod 9
        #      = (1/4) v[4m]                           if m == 5 mod 9
        #      = (1/4) v[4m] + (1/2) prev_v[(2m-1)/3]  if m == 8 mod 9
        # Note: if prev_rho has mean 1 (so prev_v = prev_rho / N_prev), then
        # sum_{j=0}^2 rho_r(r + j*3^(r-1)) / 3 = prev_rho(r) identically!
        # Let's verify exact factor:
        # (A_r rho_r)_m = (1/4) rho_r(4m) + (3/4) * prev_rho((4m-2)/3) [m==2 mod 9]
        #               = (1/4) rho_r(4m)                              [m==5 mod 9]
        #               = (1/4) rho_r(4m) + (3/2) * prev_rho((2m-1)/3) [m==8 mod 9].
        cycle = [0] * N
        cur = 2
        for i in range(N):
            cycle[i] = (cur - 2) // 3
            cur = (4 * cur) % M
        f = [0.0] * N
        for idx in range(N):
            m = 3 * idx + 2
            r9 = m % 9
            if r9 == 2:
                tgt = (((4 * m - 2) // 3) % M_prev - 2) // 3
                f[idx] = 0.75 * prev_rho[tgt]
            elif r9 == 8:
                tgt = (((2 * m - 1) // 3) % M_prev - 2) // 3
                f[idx] = 1.5 * prev_rho[tgt]
        y = [0.0] * N
        acc = 0.0
        for i in range(N - 1, -1, -1):
            idx = cycle[i]
            acc = f[idx] + 0.25 * acc
            y[idx] = acc
        if N < 400:
            denom = 1.0 - (0.25**N)
            acc = y[cycle[0]] / denom
        else:
            acc = y[cycle[0]]
        for i in range(N - 1, -1, -1):
            idx = cycle[i]
            acc = f[idx] + 0.25 * acc
            y[idx] = acc
        rhos[r] = y
    return rhos


def build_A_k_exact_fraction(k: int) -> list[list[Fraction]]:
    """Build the exact averaged linear operator A_k on [3^k] (size 3^(k-1)) over Fraction."""
    if k < 2:
        raise ValueError(f"Expected k >= 2, got {k}.")
    M = 3**k
    N = 3 ** (k - 1)
    M_prev = 3 ** (k - 1)
    A = [[Fraction(0)] * N for _ in range(N)]
    for i in range(N):
        m = 3 * i + 2
        i4 = ((4 * m) % M - 2) // 3
        A[i][i4] += Fraction(1, 4)
        r9 = m % 9
        if r9 == 2:
            r0 = ((4 * m - 2) // 3) % M_prev
            for j in range(3):
                idx = (r0 + j * M_prev - 2) // 3
                A[i][idx] += Fraction(1, 4)
        elif r9 == 8:
            r0 = ((2 * m - 1) // 3) % M_prev
            for j in range(3):
                idx = (r0 + j * M_prev - 2) // 3
                A[i][idx] += Fraction(1, 2)
    return A


def verify_exact_oracles(k_max: int = 5) -> dict[str, Any]:
    """Verify exact Fraction identities: A_k col sums = 1, A_k v_k = v_k (H010), tau bijectivity, L2(4/3)."""
    pis = solve_h010_pi_exact_fraction(k_max)
    checks: list[dict[str, Any]] = []
    for k in range(2, k_max + 1):
        M = 3**k
        N = 3 ** (k - 1)
        M_prev = 3 ** (k - 1)
        N_prev = 3 ** (k - 2)
        A = build_A_k_exact_fraction(k)
        col_sums_ok = all(sum(A[i][j] for i in range(N)) == Fraction(1) for j in range(N))
        # Check tau2 and tau8 bijectivity onto [3^(k-1)]
        tau2_img = [(((4 * (3 * i + 2) - 2) // 3) % M_prev - 2) // 3 for i in range(N) if (3 * i + 2) % 9 == 2]
        tau8_img = [(((2 * (3 * i + 2) - 1) // 3) % M_prev - 2) // 3 for i in range(N) if (3 * i + 2) % 9 == 8]
        tau2_bij = len(tau2_img) == N_prev and sorted(tau2_img) == list(range(N_prev))
        tau8_bij = len(tau8_img) == N_prev and sorted(tau8_img) == list(range(N_prev))
        # Check H010 v_k(m) = (3/2) pi_k(m) on [3^k]
        v_k = [Fraction(3, 2) * pis[k][3 * i + 2] for i in range(N)]
        sum_vk_one = sum(v_k) == Fraction(1)
        Av = [sum(A[i][j] * v_k[j] for j in range(N)) for i in range(N)]
        eigen_exact = all(Av[i] == v_k[i] for i in range(N))
        # Check cross-level marginal consistency on [3^k]
        v_prev = [Fraction(3, 2) * pis[k - 1][3 * r + 2] for r in range(N_prev)]
        marginal_exact = all(
            v_k[r] + v_k[r + N_prev] + v_k[r + 2 * N_prev] == v_prev[r] for r in range(N_prev)
        )
        checks.append(
            {
                "k": k,
                "N": N,
                "col_sums_all_one": col_sums_ok,
                "tau2_bijective": tau2_bij,
                "tau8_bijective": tau8_bij,
                "sum_vk_one": sum_vk_one,
                "Av_eq_v_exact": eigen_exact,
                "marginal_exact": marginal_exact,
            }
        )

    # Verify independent exact Fraction k = 2 witness at lambda = 4/3 (c = (16/9, 1, 5/3), alpha > 19/12;
    # note H013KLOperator.lean proves the simpler Lean witness c = (16/9, 1, 191/112) using alpha > 3/2).
    # At lam = 4/3: lam^(-2) = 9/16.
    # Need strict rational lower bounds for (4/3)^(alpha-2) and (4/3)^(alpha-1):
    # alpha = log2(3) > 1.5849625 => alpha - 2 > -0.4150375, alpha - 1 > 0.5849625.
    # (4/3)^(-0.4150375) = 0.887439..., (4/3)^(0.5849625) = 1.183252...
    # Rational lower bounds: sigma2_lo = 88/100 = 22/25, sigma8_lo = 118/100 = 59/50.
    # Check inequalities (1 <= c2, c5, c8) with c = (16/9, 1, 5/3):
    # m=2 (4m=8): c2 <= (9/16)*c8 + (22/25)*1 = 15/16 + 22/25 = 727/400 = 1.8175 >= 16/9 = 1.777...
    # m=5 (4m=2): c5 <= (9/16)*c2 = (9/16)*(16/9) = 1 >= 1
    # m=8 (4m=5): c8 <= (9/16)*c5 + (59/50)*1 = 9/16 + 59/50 = 697/400 = 1.7425 >= 5/3 = 1.666...
    c2, c5, c8 = Fraction(16, 9), Fraction(1, 1), Fraction(5, 3)
    lam_f = Fraction(4, 3)
    lm2_f = Fraction(1, 1) / (lam_f * lam_f)
    s2_lo = Fraction(22, 25)
    s8_lo = Fraction(59, 50)
    # Verify rational lower bounds on powers rigorously:
    # (4/3)^(alpha - 2) >= 22/25  <=>  (4/3)^alpha >= (22/25)*(16/9) = 352/225
    # Verify exact float margins (> 1e-3) and integer power inequality:
    # Note alpha > 19/12 (since 2^19 = 524288 < 531441 = 3^12)!
    # With alpha > 19/12: (4/3)^(19/12 - 1) = (4/3)^(7/12) > 59/50 <=> 4^7 * 50^12 > 3^7 * 59^12?
    # Let's check exact integer inequalities with alpha > 19/12 (2^19 < 3^12) and alpha > 158/100 (or 5/3? no 19/12 = 1.58333)!
    alpha_lb_ok = (2**19) < (3**12)  # 19/12 < log2(3)
    s8_cert_ok = (4**7) * (50**12) > (3**7) * (59**12)  # (4/3)^(7/12) > 59/50
    s2_cert_ok = (3**5) * (22**12) < (4**5) * (25**12)  # (4/3)^(-5/12) > 22/25 <=> (3/4)^(5/12) > 22/25? Wait: (4/3)^(-5/12) = (3/4)^(5/12) > 22/25 <=> 3^5 * 25^12 > 4^5 * 22^12!
    s2_cert_ok = (3**5) * (25**12) > (4**5) * (22**12)
    witness_ok = (
        c2 >= 1
        and c5 >= 1
        and c8 >= 1
        and c2 <= lm2_f * c8 + s2_lo * min(c2, c5, c8)
        and c5 <= lm2_f * c2
        and c8 <= lm2_f * c5 + s8_lo * min(c2, c5, c8)
        and alpha_lb_ok
        and s2_cert_ok
        and s8_cert_ok
    )

    return {
        "k_checks": checks,
        "witness_k2_four_thirds": {
            "c": [str(c2), str(c5), str(c8)],
            "alpha_gt_19_12": alpha_lb_ok,
            "s2_gt_22_25": s2_cert_ok,
            "s8_gt_59_50": s8_cert_ok,
            "all_valid": witness_ok,
        },
    }


# ---------------------------------------------------------------------------
# 2. Spine-Folded Nonlinear Perron-Frobenius Solver (q = 3 and general q)
# ---------------------------------------------------------------------------


@dataclass
class Q3LevelResult:
    k: int
    n_classes: int
    lam_k: float
    gamma_k: float
    c_max: float
    mean_c: float
    mean_cbar: float
    osc_ratio_lhs: float
    one_minus_phi_rhs: float
    t5b_residual: float
    eig_gap: float
    argmax_m: int
    argmin_m: int
    argmax_mod9: int
    argmin_mod9: int
    argmax_is_minus_one: bool
    argmax_spine_dist_from_minus_one: int
    cmax_ratio_prev: float | None
    lam_alpha_minus_1: float
    pearson_log_c_rho: float
    spearman_c_rho: float
    lam_h010_direct: float
    gamma_h010_direct: float
    osc_share_mod9_2: float
    osc_share_mod9_5: float
    osc_share_mod9_8: float
    elapsed_s: float


def _pearson(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    return num / (dx * dy) if dx > 0 and dy > 0 else 0.0


def _ranks(xs: list[float]) -> list[float]:
    n = len(xs)
    order = sorted(range(n), key=lambda i: xs[i])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and xs[order[j + 1]] == xs[order[i]]:
            j += 1
        avg_rank = 0.5 * (i + j) + 1.0
        for t in range(i, j + 1):
            ranks[order[t]] = avg_rank
        i = j + 1
    return ranks


def solve_q3_eigen(k: int, tol: float = 1e-13) -> tuple[float, list[float], float]:
    """Compute (lam_k, normalized c_k*, eig_gap) for L_k^NT via spine-folded nonlinear PF + bisection."""
    M = 3**k
    N = 3 ** (k - 1)
    M_prev = 3 ** (k - 1)
    N_prev = N // 3

    cycle = [0] * N
    cur = 2
    for i in range(N):
        cycle[i] = (cur - 2) // 3
        cur = (4 * cur) % M

    btype = [0] * N
    btgt = [0] * N
    for idx in range(N):
        m = 3 * idx + 2
        r9 = m % 9
        if r9 == 2:
            btype[idx] = 1
            btgt[idx] = (((4 * m - 2) // 3) % M_prev - 2) // 3
        elif r9 == 8:
            btype[idx] = 2
            btgt[idx] = (((2 * m - 1) // 3) % M_prev - 2) // 3

    def spectral_radius(lam: float, c_init: list[float], max_it: int = 400, stop_gap: float = 1e-13):
        lm2 = lam ** (-2.0)
        la2 = lam ** (ALPHA_3 - 2.0)
        la1 = lam ** (ALPHA_3 - 1.0)
        denom = 1.0 - (lm2**N) if N < 400 else 1.0
        c = c_init[:]
        rmin, rmax = 0.0, 0.0
        for _ in range(max_it):
            cbar = [min(c[j], c[j + N_prev], c[j + 2 * N_prev]) for j in range(N_prev)]
            y = [0.0] * N
            acc = 0.0
            for i in range(N - 1, -1, -1):
                idx = cycle[i]
                bt = btype[idx]
                fv = 0.0 if bt == 0 else (la2 * cbar[btgt[idx]] if bt == 1 else la1 * cbar[btgt[idx]])
                acc = fv + lm2 * acc
                y[idx] = acc
            acc = y[cycle[0]] / denom
            for i in range(N - 1, -1, -1):
                idx = cycle[i]
                bt = btype[idx]
                fv = 0.0 if bt == 0 else (la2 * cbar[btgt[idx]] if bt == 1 else la1 * cbar[btgt[idx]])
                acc = fv + lm2 * acc
                y[idx] = acc
            rmin = min(y[i] / c[i] for i in range(N))
            rmax = max(y[i] / c[i] for i in range(N))
            mn = min(y)
            c = [v / mn for v in y]
            if rmax - rmin <= stop_gap:
                break
        return rmin, rmax, c

    lo, hi = 1.30, 1.98
    c_warm = [1.0] * N
    for step in range(52):
        mid = 0.5 * (lo + hi)
        it_budget = 60 if step < 25 else (140 if step < 40 else 300)
        rmin, rmax, c_warm = spectral_radius(mid, c_warm, max_it=it_budget, stop_gap=1e-12 if step < 40 else tol)
        if 0.5 * (rmin + rmax) >= 1.0:
            lo = mid
        else:
            hi = mid
        if hi - lo < 1e-13:
            break
    lam_k = 0.5 * (lo + hi)
    rmin, rmax, c_star = spectral_radius(lam_k, c_warm, max_it=600, stop_gap=tol)
    return lam_k, c_star, abs(rmax - rmin)


def direct_h010_certified_lambda(k: int, rho_k: list[float]) -> float:
    """Compute sup {lam in (1, 2) : min_m (G_{k,lam} rho_k)(m) / rho_k(m) >= 1}."""
    M = 3**k
    N = 3 ** (k - 1)
    M_prev = 3 ** (k - 1)
    N_prev = N // 3
    rbar = [min(rho_k[j], rho_k[j + N_prev], rho_k[j + 2 * N_prev]) for j in range(N_prev)]

    def min_ratio(lam: float) -> float:
        lm2 = lam ** (-2.0)
        la2 = lam ** (ALPHA_3 - 2.0)
        la1 = lam ** (ALPHA_3 - 1.0)
        best = float("inf")
        for idx in range(N):
            m = 3 * idx + 2
            i4 = ((4 * m) % M - 2) // 3
            rhs = lm2 * rho_k[i4]
            r9 = m % 9
            if r9 == 2:
                tgt = (((4 * m - 2) // 3) % M_prev - 2) // 3
                rhs += la2 * rbar[tgt]
            elif r9 == 8:
                tgt = (((2 * m - 1) // 3) % M_prev - 2) // 3
                rhs += la1 * rbar[tgt]
            ratio = rhs / rho_k[idx]
            if ratio < best:
                best = ratio
        return best

    # Note: at lam = 1, rho_k may already fail or pass; scan grid to check feasibility bracket.
    if min_ratio(1.0 + 1e-9) < 1.0:
        # Check whether ANY lam in (1, 2) works (since lam^(alpha-1) increases with lam!)
        best_lam, best_val = 1.0, min_ratio(1.0)
        for s in range(1, 200):
            lam = 1.0 + s / 200.0
            v = min_ratio(lam)
            if v > best_val:
                best_val = v
                best_lam = lam
        if best_val < 1.0:
            return 1.0
        lo = best_lam
    else:
        lo = 1.0 + 1e-9
    hi = 2.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if min_ratio(mid) >= 1.0:
            lo = mid
        else:
            hi = mid
    return lo


def run_q3_diagnostics(k_max: int = 10) -> list[Q3LevelResult]:
    """Run full H013-a and H013-b diagnostics for q = 3, k = 2..k_max."""
    rhos = solve_h010_pi_float(k_max)
    results: list[Q3LevelResult] = []
    prev_cmax: float | None = None
    for k in range(2, k_max + 1):
        t0 = time.perf_counter()
        M = 3**k
        N = 3 ** (k - 1)
        N_prev = N // 3
        lam_k, c_star, eig_gap = solve_q3_eigen(k)
        gamma_k = math.log2(lam_k)
        c_max = max(c_star)
        mean_c = sum(c_star) / N
        cbar = [min(c_star[j], c_star[j + N_prev], c_star[j + 2 * N_prev]) for j in range(N_prev)]
        mean_cbar = sum(cbar) / N_prev
        osc_per_fiber = [
            (c_star[j] + c_star[j + N_prev] + c_star[j + 2 * N_prev]) / 3.0 - cbar[j] for j in range(N_prev)
        ]
        osc_sum = sum(osc_per_fiber)
        osc_ratio_lhs = osc_sum / (sum(c_star) / 3.0)
        one_minus_phi_rhs = 1.0 - phi_balance(3, lam_k)
        t5b_res = abs(osc_ratio_lhs - one_minus_phi_rhs)

        argmax_idx = max(range(N), key=lambda i: c_star[i])
        argmin_idx = min(range(N), key=lambda i: c_star[i])
        argmax_m = 3 * argmax_idx + 2
        argmin_m = 3 * argmin_idx + 2

        # Compute forward spine distance from -1 (= M - 1) to argmax_m along m -> 4m mod M
        cur = M - 1
        dist_from_m1 = -1
        for step in range(N):
            if cur == argmax_m:
                dist_from_m1 = step
                break
            cur = (4 * cur) % M

        rho_k = rhos[k]
        log_c = [math.log(v) for v in c_star]
        log_rho = [math.log(v) for v in rho_k]
        pearson_r = _pearson(log_c, log_rho)
        spearman_r = _pearson(_ranks(c_star), _ranks(rho_k))

        lam_h010 = direct_h010_certified_lambda(k, rho_k)
        gamma_h010 = math.log2(lam_h010) if lam_h010 > 1.0 else 0.0

        # Spatial breakdown of fiber oscillation by r mod 9 (for k >= 3; for k=2 r=2 mod 3)
        if k >= 3 and osc_sum > 0:
            s2 = sum(osc_per_fiber[j] for j in range(N_prev) if (3 * j + 2) % 9 == 2) / osc_sum
            s5 = sum(osc_per_fiber[j] for j in range(N_prev) if (3 * j + 2) % 9 == 5) / osc_sum
            s8 = sum(osc_per_fiber[j] for j in range(N_prev) if (3 * j + 2) % 9 == 8) / osc_sum
        else:
            s2, s5, s8 = 1.0, 0.0, 0.0

        dt = time.perf_counter() - t0
        results.append(
            Q3LevelResult(
                k=k,
                n_classes=N,
                lam_k=lam_k,
                gamma_k=gamma_k,
                c_max=c_max,
                mean_c=mean_c,
                mean_cbar=mean_cbar,
                osc_ratio_lhs=osc_ratio_lhs,
                one_minus_phi_rhs=one_minus_phi_rhs,
                t5b_residual=t5b_res,
                eig_gap=eig_gap,
                argmax_m=argmax_m,
                argmin_m=argmin_m,
                argmax_mod9=argmax_m % 9,
                argmin_mod9=argmin_m % 9,
                argmax_is_minus_one=(argmax_m == M - 1),
                argmax_spine_dist_from_minus_one=dist_from_m1,
                cmax_ratio_prev=(c_max / prev_cmax) if prev_cmax is not None else None,
                lam_alpha_minus_1=lam_k ** (ALPHA_3 - 1.0),
                pearson_log_c_rho=pearson_r,
                spearman_c_rho=spearman_r,
                lam_h010_direct=lam_h010,
                gamma_h010_direct=gamma_h010,
                osc_share_mod9_2=s2,
                osc_share_mod9_5=s5,
                osc_share_mod9_8=s8,
                elapsed_s=dt,
            )
        )
        prev_cmax = c_max
    return results


# ---------------------------------------------------------------------------
# 3. Generalized (q, c) Operator & Multi-Cycle / Active-Coset Solver (H013-c)
# ---------------------------------------------------------------------------


def analyze_unit_cycles_q(q: int, k: int) -> dict[str, Any]:
    """Analyze the unreduced unit-group cycle structure under 2^(d_q) mod q^k (T5c verification)."""
    M = q**k
    # Multiplicative order d_q = ord_q(2)
    d_q = 1
    p = 2 % q
    while p != 1:
        p = (p * 2) % q
        d_q += 1
    step_mul = pow(2, d_q, M)
    units = [x for x in range(1, M) if x % q != 0]
    visited: set[int] = set()
    cycles: list[list[int]] = []
    for u in units:
        if u in visited:
            continue
        cyc = []
        cur = u
        while cur not in visited:
            visited.add(cur)
            cyc.append(cur)
            cur = (cur * step_mul) % M
        cycles.append(cyc)
    # Active <2> coset mod q (hitting 1 mod q via 2^v * y == 1 mod q)
    active_mod_q = {pow(2, v, q) for v in range(d_q)}
    dead_unit_mod_q = sorted(set(range(1, q)) - active_mod_q)
    return {
        "q": q,
        "k": k,
        "d_q": d_q,
        "step_mul_mod_q": step_mul % q,
        "num_unit_cycles": len(cycles),
        "cycle_lengths": sorted({len(c) for c in cycles}),
        "active_unit_mod_q": sorted(active_mod_q),
        "dead_unit_mod_q": dead_unit_mod_q,
        "dead_lift_fraction_mod_q2": (1 + len(dead_unit_mod_q)) / q,
    }


def solve_general_q_eigen(q: int, k: int, c_offset: int = 1, tol: float = 1e-12) -> dict[str, Any]:
    """Solve the reduced active-coset Krasikov-Lagarias nonlinear eigenproblem for qn + c (q in {3, 5, 7}).

    Active branching coset: [q^k] = {m mod q^k : 2m == c (mod q)}, size q^(k-1).
    """
    t0 = time.perf_counter()
    M = q**k
    N = q ** (k - 1)
    M_prev = q ** (k - 1)
    N_prev = q ** (k - 2)
    alpha_q = math.log2(float(q))

    # Order d_q = ord_q(2) and active residue m0 mod q solving 2*m0 == c (mod q)
    d_q = 1
    p = 2 % q
    while p != 1:
        p = (p * 2) % q
        d_q += 1
    inv2_q = (q + 1) // 2
    m0 = (c_offset * inv2_q) % q

    # Map each active residue r mod q to number of even steps s(r) in 0..d_q-1 to reach m0 via r * 2^s == m0 mod q
    steps_to_m0: dict[int, int] = {}
    cur_r = m0
    for s in range(d_q):
        steps_to_m0[cur_r] = s
        cur_r = (cur_r * inv2_q) % q

    # Build spine cycle on [q^k]: m = q*idx + m0 -> (2^d_q * m) mod q^k
    step_mul = pow(2, d_q, M)
    cycle = [0] * N
    cur = m0
    for i in range(N):
        assert cur % q == m0
        cycle[i] = (cur - m0) // q
        cur = (cur * step_mul) % M
    assert len(set(cycle)) == N, f"Expected single spine cycle on active coset for q={q}, k={k}"

    # Precompute branch target and shift s_exp in {1..d_q} (or -1 for dead leaf)
    b_shift = [-1] * N
    b_tgt = [0] * N
    for idx in range(N):
        m = q * idx + m0
        # 2*m - c_offset is divisible by q
        assert (2 * m - c_offset) % q == 0
        r_raw = ((2 * m - c_offset) // q) % M_prev
        r_mod_q = r_raw % q
        if r_mod_q in steps_to_m0:
            s_even = steps_to_m0[r_mod_q]
            r_active = (r_raw * pow(2, s_even, M_prev)) % M_prev
            assert r_active % q == m0
            b_shift[idx] = 1 + s_even  # exponent is alpha_q - (1 + s_even)
            b_tgt[idx] = (r_active - m0) // q

    # Verify exact column sum = 1 at lam = 2 on reduced active coset (for small N <= 1000)
    col_sum_max_err = 0.0
    if N <= 1000:
        col_sums = [2.0 ** (-d_q)] * N
        for idx in range(N):
            sh = b_shift[idx]
            if sh > 0:
                w = (2.0 ** (alpha_q - sh)) / q
                t0_idx = b_tgt[idx]
                for j in range(q):
                    col_sums[t0_idx + j * N_prev] += w
        col_sum_max_err = max(abs(x - 1.0) for x in col_sums)

    def spectral_radius(lam: float, c_init: list[float], max_it: int = 350, stop_gap: float = 1e-12):
        lmd = lam ** (-float(d_q))
        weights = [0.0] + [lam ** (alpha_q - float(s)) for s in range(1, d_q + 1)]
        denom = 1.0 - (lmd**N) if N < 400 else 1.0
        c = c_init[:]
        rmin, rmax = 0.0, 0.0
        for _ in range(max_it):
            cbar = [min(c[r + j * N_prev] for j in range(q)) for r in range(N_prev)]
            y = [0.0] * N
            acc = 0.0
            for i in range(N - 1, -1, -1):
                idx = cycle[i]
                sh = b_shift[idx]
                fv = weights[sh] * cbar[b_tgt[idx]] if sh > 0 else 0.0
                acc = fv + lmd * acc
                y[idx] = acc
            acc = y[cycle[0]] / denom
            for i in range(N - 1, -1, -1):
                idx = cycle[i]
                sh = b_shift[idx]
                fv = weights[sh] * cbar[b_tgt[idx]] if sh > 0 else 0.0
                acc = fv + lmd * acc
                y[idx] = acc
            rmin = min(y[i] / c[i] for i in range(N))
            rmax = max(y[i] / c[i] for i in range(N))
            mn = min(y)
            c = [v / mn for v in y]
            if rmax - rmin <= stop_gap:
                break
        return rmin, rmax, c

    lam_crit = critical_lambda_q(q)
    lo, hi = 1.0 + 1e-6, lam_crit
    c_warm = [1.0] * N
    for step in range(48):
        mid = 0.5 * (lo + hi)
        it_budget = 60 if step < 24 else 200
        rmin, rmax, c_warm = spectral_radius(mid, c_warm, max_it=it_budget, stop_gap=1e-11 if step < 36 else tol)
        if 0.5 * (rmin + rmax) >= 1.0:
            lo = mid
        else:
            hi = mid
        if hi - lo < 1e-12:
            break
    lam_k = 0.5 * (lo + hi)
    rmin, rmax, c_star = spectral_radius(lam_k, c_warm, max_it=500, stop_gap=tol)

    cbar = [min(c_star[r + j * N_prev] for j in range(q)) for r in range(N_prev)]
    osc_sum = sum(sum(c_star[r + j * N_prev] for j in range(q)) / q - cbar[r] for r in range(N_prev))
    osc_lhs = osc_sum / (sum(c_star) / q)
    one_minus_phi = 1.0 - phi_balance(q, lam_k)

    return {
        "q": q,
        "c_offset": c_offset,
        "k": k,
        "n_active_classes": N,
        "d_q": d_q,
        "lam_crit": lam_crit,
        "gamma_crit": math.log2(lam_crit),
        "lam_k": lam_k,
        "gamma_k": math.log2(lam_k),
        "c_max": max(c_star),
        "osc_lhs": osc_lhs,
        "one_minus_phi": one_minus_phi,
        "t5b_residual": abs(osc_lhs - one_minus_phi),
        "eig_gap": abs(rmax - rmin),
        "col_sum_max_err": col_sum_max_err,
        "elapsed_s": time.perf_counter() - t0,
    }


# ---------------------------------------------------------------------------
# 4. Scaling Fit Diagnostics (H013-b)
# ---------------------------------------------------------------------------


def fit_decay_models(ks: list[int], ys: list[float]) -> dict[str, Any]:
    """Compare power-law A * k^(-beta) vs exponential A * exp(-c * k) fits on (ks, ys)."""
    log_y = [math.log(y) for y in ys]
    log_k = [math.log(float(k)) for k in ks]
    n = len(ks)

    def ols(xs: list[float], zs: list[float]) -> tuple[float, float, float, float]:
        mx = sum(xs) / n
        mz = sum(zs) / n
        sxx = sum((x - mx) ** 2 for x in xs)
        sxz = sum((x - mx) * (z - mz) for x, z in zip(xs, zs))
        slope = sxz / sxx
        intercept = mz - slope * mx
        preds = [math.exp(intercept + slope * x) for x in xs]
        rmse = math.sqrt(sum((p - y) ** 2 for p, y in zip(preds, ys)) / n)
        ss_tot = sum((z - mz) ** 2 for z in zs)
        ss_res = sum((z - (intercept + slope * x)) ** 2 for x, z in zip(xs, zs))
        r2_log = 1.0 - ss_res / ss_tot if ss_tot > 0 else 0.0
        return slope, intercept, rmse, r2_log

    p_slope, p_int, p_rmse, p_r2 = ols(log_k, log_y)
    e_slope, e_int, e_rmse, e_r2 = ols([float(k) for k in ks], log_y)
    ratio = (e_rmse / p_rmse) if p_rmse > 0 else float("inf")
    return {
        "k_range": [ks[0], ks[-1]],
        "power_law": {"beta": -p_slope, "A": math.exp(p_int), "rmse": p_rmse, "r2_log": p_r2},
        "exponential": {"rate": -e_slope, "A": math.exp(e_int), "rmse": e_rmse, "r2_log": e_r2},
        "rmse_ratio_exp_over_pow": ratio,
    }


# ---------------------------------------------------------------------------
# 5. Dark-Mode Figures
# ---------------------------------------------------------------------------


def generate_figures(
    q3_results: list[Q3LevelResult],
    q_comp: dict[str, list[dict[str, Any]]],
    native_data: dict[str, Any] | None = None,
) -> list[str]:
    """Generate the 3 dark-mode diagnostic figures for H013 (using Rust native_results.json when available)."""
    saved: list[str] = []

    # Use extended Rust trajectories if available, otherwise fall back to Python results
    if native_data is not None:
        q3_rows = native_data["q3_levels"]
        q_plot = {
            "3n+1": [{"k": r["k"], "gamma_k": r["gamma_k"], "gamma_crit": 1.0} for r in q3_rows],
            "5n+1": native_data["generalized_q"]["5n+1"],
            "7n+1": native_data["generalized_q"]["7n+1"],
        }
    else:
        q3_rows = [asdict(r) for r in q3_results]
        q_plot = {
            "3n+1": q_comp["3n+1"],
            "5n+1": q_comp["5n+1"],
            "7n+1": q_comp["7n+1"],
        }

    # Figure 1: KL-H010 bridge (k = 9 scatter + extended C_k^max & r_log)
    k_scatter = min(9, q3_results[-1].k)
    _, c_sc, _ = solve_q3_eigen(k_scatter)
    rho_sc = solve_h010_pi_float(k_scatter)[k_scatter]
    fig1, _ = create_figure((11.5, 4.6))
    ax1, ax2 = fig1.subplots(1, 2)
    style_axes(ax1)
    style_axes(ax2)

    colors_mod9 = {2: ACCENT_CYAN, 5: ACCENT_CORAL, 8: ACCENT_EMERALD}
    for r9, label in [(2, "m ≡ 2 (mod 9)"), (5, "m ≡ 5 (mod 9, dead)"), (8, "m ≡ 8 (mod 9)")]:
        xs = [math.log10(rho_sc[i]) for i in range(len(c_sc)) if (3 * i + 2) % 9 == r9]
        ys = [math.log10(c_sc[i]) for i in range(len(c_sc)) if (3 * i + 2) % 9 == r9]
        ax1.scatter(xs, ys, s=8, alpha=0.55, color=colors_mod9[r9], label=label, edgecolors="none")
    ax1.set_xlabel(r"$\log_{10} \rho_k(m)$  (H010 stationary density)", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_ylabel(r"$\log_{10} c_k^*(m)$  (KL optimal eigenvector)", color=TEXT_PRIMARY, fontsize=9.5)
    r9_entry = [r for r in q3_results if r.k == k_scatter][0]
    ax1.set_title(
        f"(a) KL vs. H010 Eigenvectors (k={k_scatter}, r={r9_entry.pearson_log_c_rho:.4f})",
        color=TEXT_PRIMARY,
        fontsize=10.5,
    )
    ax1.grid(color=GRID_COLOR, alpha=0.45, linestyle="--")
    ax1.legend(facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8)

    ks = [r["k"] for r in q3_rows]
    cmaxs = [r["c_max"] for r in q3_rows]
    ref_32 = [cmaxs[0] * (1.5 ** (k - ks[0])) for k in ks]
    ax2.semilogy(ks, cmaxs, "o-", color=ACCENT_AMBER, lw=2.0, ms=5, label=r"$\tilde{C}_k^{\max}$ (KL spread)")
    ax2.semilogy(ks, ref_32, "--", color=ACCENT_CYAN, lw=1.4, label=r"$\propto (3/2)^k$ (H010 $-1$ slope)")
    ax2.set_xlabel("Level k", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_ylabel(r"Spread $\tilde{C}_k^{\max}$ (log scale)", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_title(
        rf"(b) Minimal Spread Growth ($k=2..{ks[-1]}$, $v_3(\arg\max+1)=k-4$)",
        color=TEXT_PRIMARY,
        fontsize=10.2,
    )
    ax2.grid(color=GRID_COLOR, alpha=0.45, linestyle="--")
    ax2.legend(facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8)
    fig1.tight_layout()
    saved.append(str(save_figure(fig1, FIGURES_DIR / "h013_fig1_kl_h010_bridge.png")))

    # Figure 2: Fiber-oscillation decay & mod-9 spatial breakdown
    fig2, _ = create_figure((11.5, 4.6))
    ax1, ax2 = fig2.subplots(1, 2)
    style_axes(ax1)
    style_axes(ax2)

    osc_vals = [r["one_minus_phi_rhs"] for r in q3_rows]
    gam_gaps = [1.0 - r["gamma_k"] for r in q3_rows]
    ax1.semilogy(ks, osc_vals, "o-", color=ACCENT_CYAN, lw=2.0, ms=5, label=r"$1 - \Phi(\lambda_k)$ (exact osc ratio)")
    ax1.semilogy(ks, gam_gaps, "s--", color=ACCENT_AMBER, lw=1.8, ms=5, label=r"$1 - \gamma_k$ (exponent gap)")
    ax1.set_xlabel("Level k", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_ylabel("Gap (log scale)", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_title(rf"(a) Power-Law Decay of Oscillation Gap ($k=2..{ks[-1]}$)", color=TEXT_PRIMARY, fontsize=10.5)
    ax1.grid(color=GRID_COLOR, alpha=0.45, linestyle="--")
    ax1.legend(facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8)

    ks3 = [r["k"] for r in q3_rows if r["k"] >= 3]
    s2 = [r["osc_share_mod9_2"] for r in q3_rows if r["k"] >= 3]
    s5 = [r["osc_share_mod9_5"] for r in q3_rows if r["k"] >= 3]
    s8 = [r["osc_share_mod9_8"] for r in q3_rows if r["k"] >= 3]
    ax2.plot(ks3, s2, "o-", color=ACCENT_CYAN, lw=1.8, label="r ≡ 2 (mod 9)")
    ax2.plot(ks3, s5, "s-", color=ACCENT_CORAL, lw=1.8, label="r ≡ 5 (mod 9, dead leaf)")
    ax2.plot(ks3, s8, "^-", color=ACCENT_EMERALD, lw=1.8, label="r ≡ 8 (mod 9)")
    ax2.axhline(1.0 / 3.0, color=TEXT_MUTED, linestyle=":", lw=1.1, label="Uniform 1/3")
    ax2.set_xlabel("Level k", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_ylabel(r"Share of $\sum_r \mathrm{osc}_k(c_k^*; r)$", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_title("(b) Spatial Localization of Fiber Oscillation", color=TEXT_PRIMARY, fontsize=10.5)
    ax2.grid(color=GRID_COLOR, alpha=0.45, linestyle="--")
    ax2.legend(facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8)
    fig2.tight_layout()
    saved.append(str(save_figure(fig2, FIGURES_DIR / "h013_fig2_oscillation_decay.png")))

    # Figure 3: Generalized q = 3, 5, 7 phase transition & critical ceiling
    fig3, _ = create_figure((11.5, 4.6))
    ax1, ax2 = fig3.subplots(1, 2)
    style_axes(ax1)
    style_axes(ax2)

    palette = {"3n+1": ACCENT_CYAN, "5n+1": ACCENT_AMBER, "7n+1": ACCENT_CORAL}
    for label in ("3n+1", "5n+1", "7n+1"):
        entries = q_plot[label]
        qk = [e["k"] for e in entries]
        qg = [e["gamma_k"] for e in entries]
        g_crit = entries[0]["gamma_crit"]
        ax1.plot(qk, qg, "o-", color=palette[label], lw=2.0, ms=5, label=f"{label} (ceiling {g_crit:.3f})")
        ax1.axhline(g_crit, color=palette[label], linestyle="--", alpha=0.65, lw=1.2)
    ax1.set_xlabel("Level k", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_ylabel(r"Optimal exponent $\gamma_k(q) = \log_2 \lambda_k(q)$", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_title(r"(a) Transcritical Bifurcation at $q=4$: $\gamma_k(q) < \gamma_{\mathrm{crit}}(q)$", color=TEXT_PRIMARY, fontsize=10.2)
    ax1.grid(color=GRID_COLOR, alpha=0.45, linestyle="--")
    ax1.legend(facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8, loc="lower right")

    # Panel (b): Balance function Phi_q(lam) on [1, 2] showing why q >= 5 crosses 1 below 2!
    lams = [1.0 + 1.0 * i / 200.0 for i in range(201)]
    for q_val, label, col in [
        (3, "q = 3 (subcritical)", ACCENT_CYAN),
        (5, "q = 5 (supercritical)", ACCENT_AMBER),
        (7, "q = 7 (supercritical)", ACCENT_CORAL),
    ]:
        phis = [phi_balance(q_val, x) for x in lams]
        ax2.plot(lams, phis, color=col, lw=2.0, label=label)
    ax2.axhline(1.0, color=TEXT_PRIMARY, linestyle="--", lw=1.2, label=r"$\Phi_q(\lambda) = 1$ (infeasibility wall)")
    ax2.set_xlabel(r"$\lambda \in [1, 2]$", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_ylabel(r"Balance function $\Phi_q(\lambda) = q(\lambda - 1)\lambda^{-\log_2 q}$", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_title(r"(b) Exact Infeasibility Wall $\Phi_q(\lambda) > 1$ for $q > 4$", color=TEXT_PRIMARY, fontsize=10.2)
    ax2.set_ylim(0.0, 1.35)
    ax2.grid(color=GRID_COLOR, alpha=0.45, linestyle="--")
    ax2.legend(facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8, loc="lower right")
    fig3.tight_layout()
    saved.append(str(save_figure(fig3, FIGURES_DIR / "h013_fig3_q_phase_dichotomy.png")))

    return saved


def verify_rust_parity(summary: dict[str, Any], native_data: dict[str, Any]) -> dict[str, Any]:
    """Cross-check Rust native_results.json against Python exact/float summary across all overlaps."""
    py_q3 = {r["k"]: r for r in summary["q3_levels"]}
    rs_q3 = {r["k"]: r for r in native_data["q3_levels"]}
    max_lam_diff = 0.0
    max_cmax_rel = 0.0
    for k, py_r in py_q3.items():
        rs_r = rs_q3[k]
        max_lam_diff = max(max_lam_diff, abs(py_r["lam_k"] - rs_r["lam_k"]))
        max_cmax_rel = max(max_cmax_rel, abs(py_r["c_max"] - rs_r["c_max"]) / py_r["c_max"])
        assert py_r["argmax_m"] == rs_r["argmax_m"], f"argmax_m mismatch at k={k}"
        assert py_r["argmin_m"] == rs_r["argmin_m"], f"argmin_m mismatch at k={k}"
    max_gen_lam_diff = 0.0
    for fam in ("3n+1", "3n-1", "5n+1", "7n+1"):
        py_f = {r["k"]: r for r in summary["generalized_q"][fam]}
        rs_f = {r["k"]: r for r in native_data["generalized_q"][fam]}
        for k, py_r in py_f.items():
            rs_r = rs_f[k]
            max_gen_lam_diff = max(max_gen_lam_diff, abs(py_r["lam_k"] - rs_r["lam_k"]))
    assert max_lam_diff < 1e-10 and max_cmax_rel < 1e-9 and max_gen_lam_diff < 1e-10
    return {
        "q3_overlap_k": sorted(py_q3.keys()),
        "max_q3_lam_abs_diff": max_lam_diff,
        "max_q3_cmax_rel_diff": max_cmax_rel,
        "max_gen_lam_abs_diff": max_gen_lam_diff,
        "parity_ok": True,
    }


def main() -> None:
    if "--refresh-native-plots" in sys.argv:
        summary = json.loads(SUMMARY_PATH.read_text(encoding="utf-8"))
        native_data = json.loads(NATIVE_RESULTS_PATH.read_text(encoding="utf-8"))
        parity = verify_rust_parity(summary, native_data)
        q3_objs = [Q3LevelResult(**r) for r in summary["q3_levels"]]
        figs = generate_figures(q3_objs, summary["generalized_q"], native_data=native_data)
        ks_rs = [r["k"] for r in native_data["q3_levels"] if r["k"] >= 4]
        osc_rs = fit_decay_models(ks_rs, [r["one_minus_phi_rhs"] for r in native_data["q3_levels"] if r["k"] >= 4])
        gam_rs = fit_decay_models(ks_rs, [1.0 - r["gamma_k"] for r in native_data["q3_levels"] if r["k"] >= 4])
        # Also fit q = 5 (k = 3..9) and q = 7 (k = 3..8) gap to gamma_crit
        q5_rows = [r for r in native_data["generalized_q"]["5n+1"] if r["k"] >= 3]
        q7_rows = [r for r in native_data["generalized_q"]["7n+1"] if r["k"] >= 3]
        q5_fit = fit_decay_models([r["k"] for r in q5_rows], [r["one_minus_phi"] for r in q5_rows])
        q7_fit = fit_decay_models([r["k"] for r in q7_rows], [r["one_minus_phi"] for r in q7_rows])
        summary["rust_parity"] = parity
        summary["decay_fits_k4_14_native"] = {
            "q3_one_minus_phi": osc_rs,
            "q3_one_minus_gamma": gam_rs,
            "q5_one_minus_phi": q5_fit,
            "q7_one_minus_phi": q7_fit,
        }
        summary["figures"] = figs
        SUMMARY_PATH.write_text(json.dumps(summary, indent=2), encoding="utf-8")
        print("Rust parity:", parity)
        print("q3 k=4..14 1-Phi fit:", osc_rs)
        print("q3 k=4..14 1-gam fit:", gam_rs)
        print("q5 k=3..9  1-Phi fit:", q5_fit)
        print("q7 k=3..8  1-Phi fit:", q7_fit)
        print("Refreshed figures:", len(figs))
        return

    t_start = time.perf_counter()
    oracles = verify_exact_oracles(k_max=5)
    q3_results = run_q3_diagnostics(k_max=10)

    # Fit decay laws on k = 4..10
    ks_fit = [r.k for r in q3_results if r.k >= 4]
    osc_fit = fit_decay_models(ks_fit, [r.one_minus_phi_rhs for r in q3_results if r.k >= 4])
    gam_fit = fit_decay_models(ks_fit, [1.0 - r.gamma_k for r in q3_results if r.k >= 4])

    # Unit-group cycle structure T5c checks
    unit_cycles = {
        "q3_k3": analyze_unit_cycles_q(3, 3),
        "q5_k3": analyze_unit_cycles_q(5, 3),
        "q7_k3": analyze_unit_cycles_q(7, 3),
    }

    # Generalized q = 3, 5, 7 active-coset eigenproblems
    q_comp: dict[str, list[dict[str, Any]]] = {
        "3n+1": [solve_general_q_eigen(3, k, 1) for k in range(2, 8)],
        "3n-1": [solve_general_q_eigen(3, k, -1) for k in range(2, 7)],
        "5n+1": [solve_general_q_eigen(5, k, 1) for k in range(2, 7)],
        "7n+1": [solve_general_q_eigen(7, k, 1) for k in range(2, 6)],
    }

    figures = generate_figures(q3_results, q_comp)

    summary = {
        "exact_oracles": oracles,
        "q3_levels": [asdict(r) for r in q3_results],
        "decay_fits_k4_10": {"one_minus_phi": osc_fit, "one_minus_gamma": gam_fit},
        "unit_cycles_t5c": unit_cycles,
        "generalized_q": q_comp,
        "figures": figures,
        "total_elapsed_s": time.perf_counter() - t_start,
    }
    SUMMARY_PATH.write_text(json.dumps(summary, indent=2), encoding="utf-8")

    # Concise summary report to stdout
    print("=== H013 Exact Oracles (k=2..5) ===")
    print("witness_k2_four_thirds:", oracles["witness_k2_four_thirds"]["all_valid"])
    for chk in oracles["k_checks"]:
        print(f"  k={chk['k']}: col1={chk['col_sums_all_one']} tau_bij={chk['tau2_bijective'] and chk['tau8_bijective']} Av=v={chk['Av_eq_v_exact']} marg={chk['marginal_exact']}")

    print("\n=== H013-a/b: q=3 KL-H010 Bridge (k=2..10) ===")
    for r in q3_results:
        rat_s = f"{r.cmax_ratio_prev:.4f}" if r.cmax_ratio_prev is not None else "  -   "
        print(
            f"k={r.k:2d} N={r.n_classes:5d} lam={r.lam_k:.7f} gam={r.gamma_k:.7f} "
            f"Cmax={r.c_max:8.4f} (x{rat_s}) 1-Phi={r.one_minus_phi_rhs:.6f} "
            f"t5b_err={r.t5b_residual:.1e} r_log={r.pearson_log_c_rho:.4f} "
            f"gam_H010={r.gamma_h010_direct:.4f} argmax_m={r.argmax_m} (d_m1={r.argmax_spine_dist_from_minus_one})"
        )

    print("\n=== H013-b Decay Fits (k=4..10) ===")
    print("1 - Phi(lam_k):", osc_fit)
    print("1 - gamma_k:  ", gam_fit)

    print("\n=== H013-c Generalized (q, c) ===")
    for name, rows in q_comp.items():
        print(f"  {name} (gamma_crit={rows[0]['gamma_crit']:.6f}):")
        for e in rows:
            print(
                f"    k={e['k']} N={e['n_active_classes']:5d} lam={e['lam_k']:.7f} "
                f"gam={e['gamma_k']:.7f} Cmax={e['c_max']:8.4f} 1-Phi={e['one_minus_phi']:.6f} "
                f"t5b_err={e['t5b_residual']:.1e} gap={e['eig_gap']:.1e}"
            )
    print(f"\nDone in {summary['total_elapsed_s']:.2f}s. Figures: {len(figures)}")


if __name__ == "__main__":
    main()
