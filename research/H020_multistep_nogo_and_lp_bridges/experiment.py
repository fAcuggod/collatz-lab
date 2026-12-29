"""Exact Python oracle and figure generator for Hypothesis H020.

Verifies all three formal pillars of `H020MultistepNoGoAndLpBridges.lean`:
1. Pillar W7 (Unconditional): Multi-step intra-shell L^p no-go theorem on Z/q^n Z
   — exact Fraction stationarity, intra-shell invariance, finite-level L^2 SVD
   operator norms converging to ||pi_m||_{L^2} >= ||pi_1||_{L^2} >= (q/d_q)^{1/2} > 1,
   and constructive BS(1,2) Folner wave lower-bound saturation.
2. Pillar T2-Lp: Critical L^p moment convergence boundaries p*(q) for alpha_p(q, rho_crit),
   showing how p in (1, p*(5) = 1.5363) removes E1 (alpha_2(5) = 1.1092 > 1) from the
   Fourier-to-L^1 bridge with coupling slack c_tail < 2 (p - 1) c_F.
3. Pillar S3-Lp: Holder-interpolated L^p_z kernel weakening (SparseWordKernelLpQ +
   DensityLpQ with 1/p_ker + 1/s_den < 1) feasible regions across odd primes q >= 5,
   plus an exact quantitative check of why naive L^infty-free truncation (S3-Trunc) fails.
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

DEFAULT_SUMMARY_JSON = HERE / "results_summary.json"
FIGURES_DIR = HERE / "figures"

LN_2 = math.log(2.0)


# ---------------------------------------------------------------------------
# Exact modular arithmetic & Krasikov-Lagarias critical parameters
# ---------------------------------------------------------------------------


def mult_order(base: int, mod: int) -> int:
    """Exact multiplicative order of `base` in (Z/mod Z)^x."""
    if mod <= 1:
        return 1
    if math.gcd(base, mod) != 1:
        raise ValueError(f"gcd({base}, {mod}) != 1")
    cur = base % mod
    order = 1
    while cur != 1:
        cur = (cur * base) % mod
        order += 1
    return order


def geom_entropy(rho: float) -> float:
    return -math.log(rho) - ((1.0 - rho) / rho) * math.log1p(-rho)


def gamma_crit(q: float) -> float:
    """Unique root gamma_crit(q) in (0, 1) of H015 `phiBalance q (2^gamma) = 1`."""
    assert q > 4.0
    alpha_q = math.log2(q)
    lam_peak = alpha_q / (alpha_q - 1.0)
    g_peak = math.log2(lam_peak)
    log_q = math.log(q)
    lo, hi = 0.0, g_peak
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        if mid == lo or mid == hi:
            break
        if math.expm1(mid * LN_2) - math.exp((mid - 1.0) * log_q) < 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def lam_crit(q: float) -> float:
    return math.exp(gamma_crit(q) * LN_2)


def rho_crit(q: float) -> float:
    return -math.expm1(-gamma_crit(q) * LN_2)


def rho_H(q: float) -> float:
    """Entropic threshold solving H(Geom(rho)) = log(q)."""
    log_q = math.log(q)
    lo = rho_crit(q)
    hi = min(LN_2 / log_q, 0.5)
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        if mid == lo or mid == hi:
            break
        if geom_entropy(mid) > log_q:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def alpha_p(q: float, rho: float, p: float) -> float:
    """Exact 1-step affine L^p moment factor q^(p-1) * sum_{a>=0} (rho (1-rho)^a)^p."""
    if p <= 0.0:
        raise ValueError("p must be positive")
    denom = -math.expm1(p * math.log1p(-rho))
    return (q ** (p - 1.0)) * (rho**p) / denom


def p_star(q: float, rho: float) -> float:
    """Maximal p > 1 with alpha_p(q, rho) < 1 (unique root of alpha_p = 1 for p > 1)."""
    lo = 1.0 + 1e-12
    hi = 2.0
    while alpha_p(q, rho, hi) < 1.0:
        hi *= 2.0
        if hi > 1e6:
            break
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        if mid == lo or mid == hi:
            break
        if alpha_p(q, rho, mid) < 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# ---------------------------------------------------------------------------
# Pillar 1 (W7): Exact Fraction & Float64 transfer operators and intra-shell norms
# ---------------------------------------------------------------------------


def exact_one_step_matrix_fraction(q: int, rho: Fraction, n: int) -> list[list[Fraction]]:
    """Exact 1-step Syracuse density transfer matrix P_1: R^{Z/q^n Z} -> R^{Z/q^{n+1} Z}.

    Matches Lean `H018.stepZMod` (`2^(a+1) * y ≡ 1 mod q`, gap `a + 1 >= 1`, `a >= 0`)
    and collapses the infinite geometric series over `a >= 0` using exact periodicity
    `d = ord_{q^{n+1}}(2)`, with zero truncation error.
    """
    assert q >= 3 and q % 2 == 1
    qn = q**n
    qn1 = q * qn
    d = mult_order(2, qn1)
    one_minus_rho = Fraction(1, 1) - rho
    denom = Fraction(1, 1) - one_minus_rho**d
    mat = [[Fraction(0, 1) for _ in range(qn)] for _ in range(qn1)]
    pow2 = 2 % qn1  # a = 0 corresponds to 2^(a+1) = 2 (matching H018 stepZMod)
    w_r = Fraction(q, 1) * rho / denom
    for _a in range(d):
        for y in range(qn1):
            u = (pow2 * y) % qn1
            if u % q == 1:
                z = (u - 1) // q
                mat[y][z] += w_r
        pow2 = (2 * pow2) % qn1
        w_r *= one_minus_rho
    return mat


def matmul_fraction(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    rows = len(a)
    inner = len(b)
    cols = len(b[0])
    out = [[Fraction(0, 1) for _ in range(cols)] for _ in range(rows)]
    for i in range(rows):
        ai = a[i]
        oi = out[i]
        for k in range(inner):
            aik = ai[k]
            if aik:
                bk = b[k]
                for j in range(cols):
                    if bk[j]:
                        oi[j] += aik * bk[j]
    return out


def matvec_fraction(a: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum(row[j] * v[j] for j in range(len(v))) for row in a]


def exact_m_step_matrix_fraction(q: int, rho: Fraction, m: int, n: int) -> list[list[Fraction]]:
    """Exact m-step transfer matrix P_m: R^{Z/q^n Z} -> R^{Z/q^{n+m} Z} over Fraction."""
    if m == 0:
        qn = q**n
        return [[Fraction(1 if i == j else 0, 1) for j in range(qn)] for i in range(qn)]
    cur = exact_one_step_matrix_fraction(q, rho, n)
    for step in range(1, m):
        nxt = exact_one_step_matrix_fraction(q, rho, n + step)
        cur = matmul_fraction(nxt, cur)
    return cur


def exact_ring_density_fraction(q: int, rho: Fraction, m: int) -> list[Fraction]:
    """Exact stationary density pi_m = P_m(1) on Z/q^m Z over Fraction."""
    pm = exact_m_step_matrix_fraction(q, rho, m, 0)
    return [row[0] for row in pm]


def exact_one_step_matrix_numpy(q: int, rho: float, n: int) -> np.ndarray:
    """Exact periodic-collapsed 1-step transfer matrix P_1 in float64 (matching H018 stepZMod)."""
    qn = q**n
    qn1 = q * qn
    d = mult_order(2, qn1)
    log1m = math.log1p(-rho)
    denom = -math.expm1(d * log1m)
    mat = np.zeros((qn1, qn), dtype=np.float64)
    ys = np.arange(qn1, dtype=np.int64)
    pow2 = 2 % qn1  # a = 0 corresponds to 2^(a+1) = 2
    for a in range(d):
        w_a = (q * rho * math.exp(a * log1m)) / denom
        us = (pow2 * ys) % qn1
        mask = (us % q) == 1
        zs = (us[mask] - 1) // q
        mat[ys[mask], zs] += w_a
        pow2 = (2 * pow2) % qn1
    return mat


def exact_m_step_matrix_numpy(q: int, rho: float, m: int, n: int) -> np.ndarray:
    """Exact m-step transfer matrix P_m: R^{Z/q^n Z} -> R^{Z/q^{n+m} Z} in float64."""
    if m == 0:
        return np.eye(q**n, dtype=np.float64)
    cur = exact_one_step_matrix_numpy(q, rho, n)
    for step in range(1, m):
        nxt = exact_one_step_matrix_numpy(q, rho, n + step)
        cur = nxt @ cur
    return cur


def exact_ring_density_numpy(q: int, rho: float, m: int) -> np.ndarray:
    """Exact stationary density pi_m on Z/q^m Z computed via 1-step iteration."""
    vec = np.ones(1, dtype=np.float64)
    for k in range(m):
        p1 = exact_one_step_matrix_numpy(q, rho, k)
        vec = p1 @ vec
    return vec


def ring_lp_norm(vec: np.ndarray, p: float) -> float:
    """Normalized discrete L^p(Z/q^k Z) norm: (q^{-k} sum |vec|^p)^{1/p}."""
    return float((np.mean(np.abs(vec) ** p)) ** (1.0 / p))


def helmert_shell_basis(q: int, n: int) -> np.ndarray:
    """Exact orthonormal basis Q_n in R^{q^n x (q^n - q^{n-1})} for the top shell V_n.

    V_n = { g on Z/q^n Z : E[g | Z/q^{n-1} Z] = 0 }. Each fiber y_0 + q^{n-1} t
    (t = 0, ..., q-1) carries a (q-1)-column Helmert orthogonal basis summing to 0.
    """
    assert n >= 1
    qn_prev = q ** (n - 1)
    qn = q * qn_prev
    # (q x (q-1)) Helmert orthonormal matrix orthogonal to the all-ones vector
    h_blk = np.zeros((q, q - 1), dtype=np.float64)
    for j in range(q - 1):
        scale = 1.0 / math.sqrt((j + 1) * (j + 2))
        h_blk[: j + 1, j] = scale
        h_blk[j + 1, j] = -(j + 1) * scale
    basis = np.zeros((qn, qn_prev * (q - 1)), dtype=np.float64)
    for r in range(qn_prev):
        rows = r + qn_prev * np.arange(q)
        col0 = r * (q - 1)
        basis[rows, col0 : col0 + (q - 1)] = h_blk
    return basis


def intrashell_l2_opnorm(q: int, rho: float, m: int, n: int) -> dict[str, float]:
    """Exact finite-level intra-shell operator norm ||P_m||_{V_n^{(2)} -> V_{n+m}^{(2)}}.

    Also verifies intra-shell invariance ||(I - Q_{n+m} Q_{n+m}^T) P_m Q_n||_F = 0.
    """
    pm = exact_m_step_matrix_numpy(q, rho, m, n)
    qn_basis = helmert_shell_basis(q, n)
    qnm_basis = helmert_shell_basis(q, n + m)
    img = pm @ qn_basis
    proj = qnm_basis.T @ img
    leak = float(np.linalg.norm(img - qnm_basis @ proj))
    # L^2(unif) norm scaling: sqrt(q^n / q^{n+m}) = q^{-m/2}
    scaled = (q ** (-0.5 * m)) * proj
    opnorm = float(np.linalg.svd(scaled, compute_uv=False)[0])
    pi_m = exact_ring_density_numpy(q, rho, m)
    pi_m_l2 = ring_lp_norm(pi_m, 2.0)
    dq = mult_order(2, q)
    floor_l2 = math.sqrt(q / dq)
    return {
        "q": q,
        "m": m,
        "n": n,
        "opnorm_l2": opnorm,
        "pi_m_l2": pi_m_l2,
        "ratio_to_limit": opnorm / pi_m_l2,
        "floor_l2": floor_l2,
        "intrashell_leak_fro": leak,
    }


def folner_wave_vector(q: int, n: int, K: int, L: int) -> np.ndarray:
    """Exact transcription of Lean `folnerWave q n K L` (`H020:1428-1434, 1527`).

    Uses `folnerNum(K, L, j, a) = 2^(K - j) * (2^(K + L + 2) - a)` and
    `folnerLift(q, k, K, L, j, a) = inv2Mod(q, k)^(2K) * folnerNum(K, L, j, a) mod q^k`
    summed over `(j, a) in range(K) x range(2^(K + L))`.
    """
    assert n >= 1 and K >= 1
    qn_prev = q ** (n - 1)
    qn = q * qn_prev
    inv2_2K = pow(pow(2, -1, qn), 2 * K, qn)
    g = np.zeros(qn, dtype=np.float64)
    base_top = 1 << (K + L + 2)
    n_a = 1 << (K + L)
    t_offsets = qn_prev * np.arange(q, dtype=np.int64)
    a_vals = np.arange(n_a, dtype=np.int64)
    for j in range(K):
        shift = 1 << (K - j)
        for a in a_vals:
            num = shift * (base_top - int(a))
            lift_n = (inv2_2K * (num % qn)) % qn
            lift_prev = lift_n % qn_prev
            g[lift_prev + t_offsets] -= 1.0
            g[lift_n] += float(q)
    return g


def folner_analytic_lower_bound(
    q: int, rho: float, m: int, M: int, K: int, L: int, p: float
) -> dict[str, float]:
    """Exact evaluation of Lean's constructive BS(1,2) Folner lower bound.

    Matches `ringLpPow_syracuseTransferRestrict_folnerWave_ge` (`H020:1970-1980`) and
    `exists_intraShell_syracuseTransferZMod_ge` (`H020:2361`):
    with `B = m * (M + 1)`, `K >= 2 * B + 1`, and `L >= 2 * K + B + 1`, at any depth `n`
    satisfying `2^(2K + L + 2) < q^(n - 1)` the explicit wave `folnerWave q n K L` obeys
      ||P_m g||_{L^p} / ||g||_{L^p}
        >= (((K - 2B) / K) * (1 - 2^(K + B + 1 - L)))^(1/p) * ||pi_box||_{L^p}
           - ||pi_full - pi_box||_{L^p},
    where `pi_box = piRestrict(boxWords m M)` uses `H018.stepZMod` (`2^(a+1) y ≡ 1 mod q`).
    """
    B = m * (M + 1)
    assert K >= 2 * B + 1, f"Lean requires K >= 2B + 1 (got K={K}, B={B})"
    assert L >= 2 * K + B + 1, f"Lean requires L >= 2K + B + 1 (got L={L}, K={K}, B={B})"
    # Compute exact box-restricted density pi_box on Z/q^m Z over a_i in {0, ..., M}
    vec = np.ones(1, dtype=np.float64)
    for step in range(m):
        qk = q**step
        qk1 = q * qk
        nxt = np.zeros(qk1, dtype=np.float64)
        ys = np.arange(qk1, dtype=np.int64)
        pow2 = 2 % qk1  # a = 0 corresponds to 2^(a+1) = 2 (H018 stepZMod)
        for a in range(M + 1):
            w_a = q * rho * ((1.0 - rho) ** a)
            us = (pow2 * ys) % qk1
            mask = (us % q) == 1
            zs = (us[mask] - 1) // q
            nxt[ys[mask]] += w_a * vec[zs]
            pow2 = (2 * pow2) % qk1
        vec = nxt
    pi_box_lp = ring_lp_norm(vec, p)
    pi_full = exact_ring_density_numpy(q, rho, m)
    pi_full_lp = ring_lp_norm(pi_full, p)
    pi_compl = np.maximum(pi_full - vec, 0.0)
    pi_compl_lp = ring_lp_norm(pi_compl, p)
    folner_frac = ((K - 2 * B) / K) * (1.0 - (2.0 ** (K + B + 1 - L)))
    lower_bound = (folner_frac ** (1.0 / p)) * pi_box_lp - pi_compl_lp
    return {
        "q": q,
        "m": m,
        "p": p,
        "M": M,
        "B": B,
        "K": K,
        "L": L,
        "pi_full_lp": pi_full_lp,
        "pi_box_lp": pi_box_lp,
        "pi_compl_lp": pi_compl_lp,
        "folner_frac": folner_frac,
        "constructive_lb": lower_bound,
        "saturation_ratio": lower_bound / pi_full_lp,
    }


# ---------------------------------------------------------------------------
# Pillars 2 & 3 (T2-Lp & S3-Lp): Phase maps & naive S3-Trunc negative check
# ---------------------------------------------------------------------------


def build_prime_lp_table(primes: tuple[int, ...] = (5, 7, 11, 13, 17, 19)) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for q in primes:
        rc = rho_crit(float(q))
        lc = lam_crit(float(q))
        rh = rho_H(float(q))
        hq_val = geom_entropy(rc)
        dq = mult_order(2, q)
        a2 = alpha_p(float(q), rc, 2.0)
        ps = p_star(float(q), rc)
        # Representative T2-Lp exponent inside (1, min(2, p*(q)))
        p_tail = 1.45 if q == 5 else 2.0
        coupling_max_ratio = 2.0 * (p_tail - 1.0)  # c_tail / c_F < 2(p - 1)
        # Representative S3-Lp Holder pair (s_den < p*(q), 1/p_ker + 1/s_den < 1)
        s_den = 1.45 if q == 5 else 2.0
        p_ker_min = s_den / (s_den - 1.0)
        p_ker = 4.0 if q == 5 else 2.5
        theta_int = (1.0 / p_ker) / (1.0 - 1.0 / s_den)
        rows.append(
            {
                "q": q,
                "d_q": dq,
                "lam_crit": lc,
                "rho_crit": rc,
                "rho_H": rh,
                "s_tilt": 1.0 / rc,
                "H_over_logq": hq_val / math.log(float(q)),
                "floor_l2": math.sqrt(q / dq),
                "alpha_2": a2,
                "p_star": ps,
                "t2_p_tail_example": p_tail,
                "t2_coupling_ratio_cap": coupling_max_ratio,
                "t2_alpha_p_tail": alpha_p(float(q), rc, p_tail),
                "s3_s_den_example": s_den,
                "s3_p_ker_min_strict": p_ker_min,
                "s3_p_ker_example": p_ker,
                "s3_theta_interp": theta_int,
                "s3_mixing_multiplier": 1.0 / (1.0 - theta_int),
            }
        )
    return rows


def verify_naive_s3_trunc_failure(q: int = 5) -> dict[str, Any]:
    """Quantitative witness of why naive L^infty-free S3-Trunc fails.

    For fixed truncation level L, the tail mean E[(D_m - L)_+] stays bounded away
    from 0 because D_m(fixedSpike_q) grows exponentially by W3 (lambda_crit > q/(q-1)).
    For growing L_j bounded only by polynomial L1MixingQ (mix(k) = k^{-A}) and
    trivial L^infty cap D_k <= q^k, requiring q^{k} <= L forces k <= log_q(L),
    so L^{1/p} * k^{-A(1 - 1/p)} = L^{1/p} * (log_q L)^{-A(1-1/p)} -> +infty.
    """
    rc = rho_crit(float(q))
    lc = lam_crit(float(q))
    # By H017SpineSpreadingAndCoreWitness.lean:1107-1109, 1257, the e = 0 projective
    # fixed spike `fixedSpikeZMod = (2 * (q - 2))⁻¹ * (1 - q)` (solving 2*(q-2)*x = 1 - q)
    # grows by the exact per-level factor `q * rho = q * (1 - 1/lam_crit) > 1`
    # whenever `lam_crit > lam_infty(q) = q / (q - 1)` (Wall W3).
    spike_factor = q * rc
    a_exp = 10.0
    p_ker = 4.0
    growth_samples = []
    for k in (4, 20, 60, 120, 160):
        L_val = float(q**k)
        naive_step = (L_val ** (1.0 / p_ker)) * (float(k) ** (-a_exp * (1.0 - 1.0 / p_ker)))
        growth_samples.append({"k": k, "L_q_pow_k": L_val, "naive_step_bound": naive_step})
    return {
        "q": q,
        "lam_crit": lc,
        "lam_infty": q / (q - 1.0),
        "fixedSpike_multiplier_q_rho": spike_factor,
        "diverges_since_gt_1": spike_factor > 1.0,
        "naive_growing_L_samples_A10_p4": growth_samples,
    }


# ---------------------------------------------------------------------------
# Dark-mode Matplotlib figures (collatz_lab.viz._style)
# ---------------------------------------------------------------------------


def generate_figures(summary: dict[str, Any], out_dir: Path) -> list[str]:
    from collatz_lab.viz._style import (
        ACCENT_AMBER,
        ACCENT_CORAL,
        ACCENT_CYAN,
        ACCENT_EMERALD,
        GRID_COLOR,
        PANEL_DARK,
        TEXT_MUTED,
        TEXT_PRIMARY,
        create_figure,
        save_figure,
        style_axes,
    )

    out_dir.mkdir(parents=True, exist_ok=True)
    saved: list[str] = []

    # ---- Figure 1: Wall 7 Multi-Step Intra-Shell L^p No-Go ----
    fig1, _ = create_figure((13.2, 5.4), dpi=180)
    ax1, ax2 = fig1.subplots(1, 2)
    style_axes(ax1)
    style_axes(ax2)

    # Panel A: Finite-level intra-shell L^2 operator norm ||P_m||_{V_n -> V_{n+m}} vs n
    svd_rows = summary["wall7_intrashell_svd"]
    series_specs = [
        (3, 1, ACCENT_CYAN, "o", "q=3, m=1"),
        (3, 2, ACCENT_CYAN, "s", "q=3, m=2"),
        (5, 1, ACCENT_AMBER, "o", "q=5, m=1"),
        (5, 2, ACCENT_AMBER, "s", "q=5, m=2"),
        (7, 1, ACCENT_CORAL, "o", "q=7, m=1"),
        (7, 2, ACCENT_CORAL, "s", "q=7, m=2"),
    ]
    for q_val, m_val, color, marker, label in series_specs:
        pts = [r for r in svd_rows if r["q"] == q_val and r["m"] == m_val]
        if not pts:
            continue
        ns = [r["n"] for r in pts]
        ops = [r["opnorm_l2"] for r in pts]
        lim = pts[0]["pi_m_l2"]
        ls = "-" if m_val == 1 else "--"
        ax1.plot(ns, ops, color=color, marker=marker, linestyle=ls, linewidth=1.8, markersize=6, label=label)
        ax1.axhline(lim, color=color, linestyle=":" if m_val == 1 else "-.", linewidth=1.1, alpha=0.65)

    ax1.axhline(1.0, color=ACCENT_EMERALD, linestyle="--", linewidth=1.5, label="Contraction threshold = 1")
    ax1.set_title("Wall 7: Finite-Level Intra-Shell $L^2$ Norm vs. Limit $\\|\\pi_m\\|_{L^2}$", color=TEXT_PRIMARY, fontsize=10.5, pad=10)
    ax1.set_xlabel("Input depth $n$ (domain $V_n \\subset L^2(\\mathbb{Z}/q^n\\mathbb{Z})$)", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_ylabel("$\\|P_m\\|_{V_n^{(2)} \\to V_{n+m}^{(2)}}$", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_xticks([1, 2, 3, 4])
    ax1.grid(True, color=GRID_COLOR, alpha=0.5, linestyle="--")
    ax1.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8, loc="lower right", ncol=2)

    # Panel B: Monotone growth of ||pi_m||_{L^p} across m = 1..4 vs universal floor (q/d_q)^{1-1/p}
    growth_rows = summary["wall7_multistep_growth"]
    curves = [
        (5, 1.5, ACCENT_CYAN, "o-", "q=5, p=1.5 (p < p*(5))"),
        (5, 2.0, ACCENT_AMBER, "s-", "q=5, p=2.0"),
        (7, 2.0, ACCENT_CORAL, "^-", "q=7, p=2.0"),
    ]
    for q_val, p_val, color, fmt, label in curves:
        pts = [r for r in growth_rows if r["q"] == q_val and abs(r["p"] - p_val) < 1e-9]
        ms = [r["m"] for r in pts]
        vals = [r["pi_m_lp"] for r in pts]
        fl = pts[0]["floor_lp"]
        ax2.plot(ms, vals, fmt, color=color, linewidth=2.0, markersize=6.5, label=label)
        ax2.axhline(fl, color=color, linestyle=":", linewidth=1.3, alpha=0.8)

    ax2.axhline(1.0, color=ACCENT_EMERALD, linestyle="--", linewidth=1.5, label="Contraction threshold = 1")
    ax2.set_title("Multi-Step Limit $\\|\\pi_m\\|_{L^p}$ & Universal Floor $(q/d_q)^{1-1/p} > 1$", color=TEXT_PRIMARY, fontsize=10.5, pad=10)
    ax2.set_xlabel("Step count $m$ (dotted lines: exact floor $(q/d_q)^{1-1/p}$)", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_ylabel("Asymptotic intra-shell norm $\\|\\pi_m\\|_{L^p}$", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_xticks([1, 2, 3, 4])
    ax2.grid(True, color=GRID_COLOR, alpha=0.5, linestyle="--")
    ax2.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8.2, loc="upper left")

    fig1.tight_layout(pad=1.6)
    p1 = save_figure(fig1, out_dir / "fig1_h020_wall7_intrashell_nogo.png")
    saved.append(str(p1))

    # ---- Figure 2: T2-Lp Moment Convergence Window & S3-Lp Holder Feasible Region ----
    fig2, _ = create_figure((13.2, 5.4), dpi=180)
    bx1, bx2 = fig2.subplots(1, 2)
    style_axes(bx1)
    style_axes(bx2)

    # Panel A: alpha_p(q, rho_crit) vs p for q in {5, 7, 11, 13}
    ps_grid = np.linspace(1.01, 3.2, 260)
    q_colors = [(5, ACCENT_CORAL), (7, ACCENT_AMBER), (11, ACCENT_CYAN), (13, ACCENT_EMERALD)]
    for q_val, color in q_colors:
        rc = rho_crit(float(q_val))
        vals = [alpha_p(float(q_val), rc, float(p)) for p in ps_grid]
        p_root = p_star(float(q_val), rc)
        bx1.plot(ps_grid, vals, color=color, linewidth=2.0, label=f"q={q_val} (p*={p_root:.3f})")
        if p_root <= 3.2:
            bx1.scatter([p_root], [1.0], color=color, s=42, zorder=5)

    p5_star = p_star(5.0, rho_crit(5.0))
    bx1.axvspan(1.0, p5_star, color=ACCENT_EMERALD, alpha=0.14, label="T2-Lp window for q=5 (1 < p < 1.536)")
    bx1.axhline(1.0, color=TEXT_PRIMARY, linestyle="--", linewidth=1.2, alpha=0.8)
    bx1.axvline(2.0, color=TEXT_MUTED, linestyle=":", linewidth=1.3, label="H019 $L^2$ barrier ($p=2$)")
    bx1.set_xlim(1.0, 3.2)
    bx1.set_ylim(0.55, 1.55)
    bx1.set_title("Pillar T2-Lp: Affine Moment Factor $\\alpha_p(q, \\rho_{\\mathrm{crit}})$", color=TEXT_PRIMARY, fontsize=10.5, pad=10)
    bx1.set_xlabel("Exponent $p$", color=TEXT_PRIMARY, fontsize=9.5)
    bx1.set_ylabel("$\\alpha_p(q, \\rho_{\\mathrm{crit}}) = q^{p-1} \\rho^p / (1 - (1-\\rho)^p)$", color=TEXT_PRIMARY, fontsize=9.5)
    bx1.grid(True, color=GRID_COLOR, alpha=0.5, linestyle="--")
    bx1.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8.0, loc="upper left")

    # Panel B: S3-Lp Holder feasible region in (s_den, p_ker) plane
    s_grid = np.linspace(1.12, 3.2, 260)
    p_hyp = s_grid / (s_grid - 1.0)
    bx2.plot(s_grid, p_hyp, color=TEXT_PRIMARY, linewidth=2.0, label="Holder boundary $p_{\\mathrm{ker}} = s/(s-1)$")
    # Fill feasible region for q=5 (1 < s < p*(5)) and q=7 (1 < s < p*(7))
    s5_mask = s_grid <= p5_star
    p7_star = p_star(7.0, rho_crit(7.0))
    s7_mask = s_grid <= p7_star
    bx2.fill_between(s_grid[s7_mask], p_hyp[s7_mask], 10.0, color=ACCENT_AMBER, alpha=0.14, label="Feasible for $q \\geq 7$ ($s < 2.677$)")
    bx2.fill_between(s_grid[s5_mask], p_hyp[s5_mask], 10.0, color=ACCENT_CYAN, alpha=0.24, label="Feasible for $q = 5$ ($s < 1.536$)")
    bx2.axvline(p5_star, color=ACCENT_CORAL, linestyle="--", linewidth=1.4, label="$p^*(5) \\approx 1.536$")
    bx2.axvline(p7_star, color=ACCENT_AMBER, linestyle=":", linewidth=1.4, label="$p^*(7) \\approx 2.677$")
    # Mark explicit working points
    bx2.scatter([1.45], [4.0], color=ACCENT_CYAN, edgecolor=TEXT_PRIMARY, s=75, zorder=6)
    bx2.annotate("q=5 witness\n(s=1.45, p=4.0)", (1.45, 4.0), xytext=(1.62, 5.1),
                 color=TEXT_PRIMARY, fontsize=8.3,
                 arrowprops={"arrowstyle": "->", "color": ACCENT_CYAN, "lw": 1.2})
    bx2.scatter([2.0], [2.5], color=ACCENT_EMERALD, edgecolor=TEXT_PRIMARY, s=75, zorder=6)
    bx2.annotate("q>=7 witness\n(s=2.0, p=2.5)", (2.0, 2.5), xytext=(2.25, 3.6),
                 color=TEXT_PRIMARY, fontsize=8.3,
                 arrowprops={"arrowstyle": "->", "color": ACCENT_EMERALD, "lw": 1.2})

    bx2.set_xlim(1.1, 3.2)
    bx2.set_ylim(1.0, 10.0)
    bx2.set_title("Pillar S3-Lp: Feasible $(s_{\\mathrm{den}}, p_{\\mathrm{ker}})$ Region ($p_{\\mathrm{ker}}^{-1} + s_{\\mathrm{den}}^{-1} < 1$)", color=TEXT_PRIMARY, fontsize=10.5, pad=10)
    bx2.set_xlabel("Density moment exponent $s_{\\mathrm{den}}$ ($\\mathrm{DensityLpQ}$)", color=TEXT_PRIMARY, fontsize=9.5)
    bx2.set_ylabel("Kernel fiber exponent $p_{\\mathrm{ker}}$ ($\\mathrm{SparseWordKernelLpQ}$)", color=TEXT_PRIMARY, fontsize=9.5)
    bx2.grid(True, color=GRID_COLOR, alpha=0.5, linestyle="--")
    bx2.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.8, loc="upper right")

    fig2.tight_layout(pad=1.6)
    p2 = save_figure(fig2, out_dir / "fig2_h020_lp_bridges_phase_diagram.png")
    saved.append(str(p2))
    return saved


# ---------------------------------------------------------------------------
# Full H020 reproducible oracle driver
# ---------------------------------------------------------------------------


def run_all_experiments(write_figures: bool = True) -> dict[str, Any]:
    # 1. Exact Fraction cross-checks (stationarity, intra-shell invariance, float64 parity)
    fraction_checks: list[dict[str, Any]] = []
    for q, rho_f, m, n in (
        (3, Fraction(1, 3), 1, 1),
        (3, Fraction(1, 3), 2, 1),
        (5, Fraction(36, 100), 1, 1),
        (5, Fraction(36, 100), 2, 1),
        (7, Fraction(23, 100), 1, 1),
    ):
        pm_f = exact_m_step_matrix_fraction(q, rho_f, m, n)
        pi_n_f = exact_ring_density_fraction(q, rho_f, n)
        pi_nm_f = exact_ring_density_fraction(q, rho_f, n + m)
        img_pi = matvec_fraction(pm_f, pi_n_f)
        stationarity_exact_ok = all(img_pi[i] == pi_nm_f[i] for i in range(len(pi_nm_f)))

        # Test exact intra-shell invariance on the basis vector g(r + t*q^{n-1}) = (q-1 if t=0 else -1) for r=0
        qn_prev = q ** (n - 1)
        g_test = [Fraction(0, 1) for _ in range(q**n)]
        for t in range(q):
            g_test[t * qn_prev] = Fraction(q - 1 if t == 0 else -1, 1)
        pg_test = matvec_fraction(pm_f, g_test)
        qnm_prev = q ** (n + m - 1)
        intrashell_exact_ok = all(
            sum(pg_test[r + t * qnm_prev] for t in range(q)) == Fraction(0, 1)
            for r in range(qnm_prev)
        )

        # Float64 parity against exact Fraction matrix
        pm_np = exact_m_step_matrix_numpy(q, float(rho_f), m, n)
        max_abs_err = max(
            abs(pm_np[i, j] - float(pm_f[i][j]))
            for i in range(len(pm_f))
            for j in range(len(pm_f[0]))
        )
        fraction_checks.append(
            {
                "q": q,
                "rho_fraction": str(rho_f),
                "m": m,
                "n": n,
                "stationarity_exact_ok": stationarity_exact_ok,
                "intrashell_exact_ok": intrashell_exact_ok,
                "float64_max_abs_err": max_abs_err,
            }
        )

    # 2. Exact finite-level SVD intra-shell L^2 operator norms across q in {3, 5, 7}
    svd_rows: list[dict[str, float]] = []
    svd_grid = [
        (3, 1.0 / 3.0, 1, [1, 2, 3, 4]),
        (3, 1.0 / 3.0, 2, [1, 2, 3, 4]),
        (3, 1.0 / 3.0, 3, [1, 2, 3]),
        (5, rho_crit(5.0), 1, [1, 2, 3]),
        (5, rho_crit(5.0), 2, [1, 2, 3]),
        (7, rho_crit(7.0), 1, [1, 2]),
        (7, rho_crit(7.0), 2, [1, 2]),
    ]
    for q, rho, m, n_list in svd_grid:
        for n in n_list:
            svd_rows.append(intrashell_l2_opnorm(q, rho, m, n))

    # 3. Multi-step stationary norm growth ||pi_m||_{L^p} vs universal floor (q/d_q)^{1 - 1/p}
    growth_rows: list[dict[str, float]] = []
    growth_specs = [
        (3, 1.0 / 3.0, [1, 2, 3, 4], [1.5, 2.0, 3.0]),
        (5, rho_crit(5.0), [1, 2, 3, 4], [1.45, 1.5, 2.0, 3.0]),
        (7, rho_crit(7.0), [1, 2, 3], [1.5, 2.0, 3.0]),
        (11, rho_crit(11.0), [1, 2], [1.5, 2.0]),
    ]
    for q, rho, m_list, p_list in growth_specs:
        dq = mult_order(2, q)
        for m in m_list:
            pi_m = exact_ring_density_numpy(q, rho, m)
            for p_val in p_list:
                growth_rows.append(
                    {
                        "q": q,
                        "rho": rho,
                        "m": m,
                        "p": p_val,
                        "d_q": dq,
                        "pi_m_lp": ring_lp_norm(pi_m, p_val),
                        "floor_lp": (q / dq) ** (1.0 - 1.0 / p_val),
                    }
                )

    # 4. Constructive BS(1,2) Folner wave lower-bound saturation checks (exact Lean bounds)
    folner_rows: list[dict[str, float]] = []
    for q, rho, m, p_val, M, K, L in (
        (5, rho_crit(5.0), 1, 2.0, 24, 5000, 10100),
        (5, rho_crit(5.0), 2, 2.0, 24, 10000, 20100),
        (5, rho_crit(5.0), 2, 1.5, 24, 10000, 20100),
        (7, rho_crit(7.0), 1, 2.0, 40, 8000, 16100),
        (7, rho_crit(7.0), 2, 2.0, 40, 16000, 32100),
    ):
        folner_rows.append(folner_analytic_lower_bound(q, rho, m, M, K, L, p_val))

    # 5. Pillars T2-Lp & S3-Lp quantitative prime tables + naive S3-Trunc check
    prime_table = build_prime_lp_table()
    naive_s3_check = verify_naive_s3_trunc_failure(q=5)

    summary: dict[str, Any] = {
        "hypothesis": "H020",
        "fraction_exact_checks": fraction_checks,
        "wall7_intrashell_svd": svd_rows,
        "wall7_multistep_growth": growth_rows,
        "wall7_folner_saturation": folner_rows,
        "prime_lp_bridges_table": prime_table,
        "naive_s3_trunc_negative_check": naive_s3_check,
    }

    DEFAULT_SUMMARY_JSON.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    if write_figures:
        summary["figures"] = generate_figures(summary, FIGURES_DIR)
        DEFAULT_SUMMARY_JSON.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Hypothesis H020 exact Python oracle and figures.")
    parser.add_argument("--no-figures", action="store_true", help="Skip Matplotlib figure rendering.")
    args = parser.parse_args()
    summary = run_all_experiments(write_figures=not args.no_figures)
    n_frac = len(summary["fraction_exact_checks"])
    max_err = max(r["float64_max_abs_err"] for r in summary["fraction_exact_checks"])
    print(f"H020 oracle complete: {n_frac} exact Fraction checks (max float64 err = {max_err:.3e})")
    for row in summary["prime_lp_bridges_table"]:
        print(
            f"  q={row['q']:2d}: rho_crit={row['rho_crit']:.6f} alpha_2={row['alpha_2']:.4f} "
            f"p*={row['p_star']:.4f} floor_L2={row['floor_l2']:.4f}"
        )


if __name__ == "__main__":
    main()
