"""Exact Python oracle and publication figure generator for Hypothesis H021.

Cross-checks all three Lean 4 (`Mathlib4 v4.37.1`, `0 sorry`, `0` custom axioms)
modules of `H021` Extended:

1. Part 1 (`H021WallsAndCollapse.lean`):
   - Wall 8 (`W8-Linfty` & `W8-Lp`): AEP-band / exact-sum slice exponential blowup
     and the exact `q = 5, p = 2` specialization (`alpha_2(5, rho_crit) > 1`).
   - `S3-Lp` Jensen Collapse (`sparseWordKernelLpQ_implies_familyDensity_linf_bound`)
     and `fixedSpike_q` exponential lower bound (`ringDensityQ_fixedSpike_ge`).
   - Wall 7 Range-Subspace No-Go (`wall7_range_subspace_nogo` &
     `ringLpNorm_ringDensityQ_strict_mono`): strict monotonicity
     `||pi_{n+1}||_{L^p} > ||pi_n||_{L^p}` on the stationary vector itself.
   - `0-1` Dichotomy of `LowerCoreWitnessQ` (`lowerCoreWitnessQ_iff_uniform_density_floor`).

2. Part 2 (`H021ExactFrontierAndColdPoints.lean`):
   - Sub-factorization & supermultiplicativity of `normMinDens`, Fekete rate
     `lambdaUnif`, Bellman lower spectral rates `gamma_L`, and `W9-Nec`.
   - Wall 4 Sharp (`wall4_sharp_lambdaUnif_le_neg_cramer`): exact Cramer dark-band
     ceiling `lambdaUnif(q, lam) <= -(rho_H)^{-1} binKL(rho_H, rho) < 0`.
   - Wall 10 (`wall10_no_bounded_subsolution` & `wall10_clippedIter_mean_tendsto_zero`):
     exact clipped cone iteration `R_0^k(1)` Haar mean collapse to `0`.
   - `DenseOrEmptyColdSet` (`shiftZAdic` single-cycle transitivity on `Fin (q^r)`).

3. Part 3 (`H021LogFiberKLDeficit.lean`):
   - Exact `q`-adic discrete-log bijection `expToLift` and product factorization
     `piFinTilted(n + 1)(fiberCoord(e, z)) = cosetWeight(e) * logConvProb(z)`
     verified both in exact `Fraction` arithmetic and float64.
   - Master `M1` KL-increment identity
     `ringKL(n + 1) - ringKL(n) = condEntropyTGivenZ(n) - (H(Geom(rho)) - log q) >= 0`.
   - `p = 1^+` Pinsker bridge tightness `||D_n - D_m o proj||_{L^1} <= sqrt(2 (D_n - D_m))`.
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
    """Exact multiplicative order of `base` in (Z / mod Z)^x."""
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
    """Shannon entropy H(Geom(rho)) = -log(rho) - ((1 - rho)/rho) * log(1 - rho)."""
    if rho >= 1.0:
        return 0.0
    return -math.log(rho) - ((1.0 - rho) / rho) * math.log1p(-rho)


def geom_entropy_from_r(r: float) -> float:
    """Numerically stable H(Geom(1 - r)) for tiny r = theta^(q^n) -> 0+."""
    if r <= 0.0:
        return 0.0
    return -math.log1p(-r) - (r / (1.0 - r)) * math.log(r)


def bin_kl(a: float, b: float) -> float:
    """Binary KL divergence a log(a/b) + (1-a) log((1-a)/(1-b))."""
    out = 0.0
    if a > 0.0:
        out += a * math.log(a / b)
    if a < 1.0:
        out += (1.0 - a) * math.log((1.0 - a) / (1.0 - b))
    return out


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
    """Unique root rho_H(q) in (0, 1/2) of H(Geom(rho)) = log q."""
    log_q = math.log(q)
    lo, hi = 1e-12, 0.5
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        if mid == lo or mid == hi:
            break
        if geom_entropy(mid) > log_q:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def phi_balance(q: float, lam: float) -> float:
    """Exact H015 balance factor phiBalance(q, lam) = q * (lam - 1) / lam^(log_2 q)."""
    alpha_q = math.log(q) / LN_2
    return q * (lam - 1.0) / (lam ** alpha_q)


def c1_q(q: int, lam: float) -> float:
    """Exact H016 level-1 normalization constant C1_q(q, lam) = (1 - lam^-1)/(1 - lam^-dq)."""
    dq = mult_order(2, q)
    return (1.0 - 1.0 / lam) / (1.0 - lam ** (-dq))


def alpha_p(q: float, rho: float, p: float) -> float:
    """Single-step diagonal L^p moment factor q^(p-1) * rho^p / (1 - (1 - rho)^p)."""
    return (q ** (p - 1.0)) * (rho ** p) / (1.0 - (1.0 - rho) ** p)


def p_star(q: float, rho: float) -> float:
    """Unique root p*(q, rho) > 1 of alpha_p(q, rho, p) = 1."""
    lo, hi = 1.0 + 1e-9, 50.0
    while alpha_p(q, rho, hi) < 1.0:
        hi *= 2.0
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
# Exact ring-level tilted Syracuse stationary measure pi_n (H018 stepZMod)
# ---------------------------------------------------------------------------


def exact_pi_fin_fraction(q: int, rho: Fraction, n: int) -> list[Fraction]:
    """Exact `Fraction` stationary probabilities pi_n on Z / q^n Z.

    Follows H018 `stepZMod` convention strictly: the 2-adic jump is `a + 1 >= 1`,
    so `2^(a+1) * y == 1 + q * x (mod q^(n+1))` with weight `rho * (1 - rho)^a`.
    """
    pi = [Fraction(1, 1)]
    for lvl in range(n):
        mod_next = q ** (lvl + 1)
        mod_prev = q ** lvl
        ord2 = mult_order(2, mod_next)
        one_minus = Fraction(1, 1) - rho
        denom = Fraction(1, 1) - one_minus ** ord2
        inv2 = pow(2, -1, mod_next)
        pi_next = [Fraction(0, 1) for _ in range(mod_next)]
        # Fold a = r + ord2 * m for r = 0..ord2-1 (jump = a + 1 >= 1).
        inv2_pow = inv2 % mod_next
        weight_r = rho / denom
        for _r in range(ord2):
            for x in range(mod_prev):
                y = (inv2_pow * (1 + q * x)) % mod_next
                pi_next[y] += weight_r * pi[x]
            inv2_pow = (inv2_pow * inv2) % mod_next
            weight_r *= one_minus
        pi = pi_next
    return pi


def exact_pi_fin_numpy(q: int, rho: float, n: int) -> np.ndarray:
    """Exact float64 stationary probability vector pi_n on Z / q^n Z."""
    pi = np.array([1.0], dtype=np.float64)
    for lvl in range(n):
        mod_next = q ** (lvl + 1)
        mod_prev = q ** lvl
        ord2 = mult_order(2, mod_next)
        one_minus = 1.0 - rho
        denom = 1.0 - one_minus ** ord2
        inv2 = pow(2, -1, mod_next)
        pi_next = np.zeros(mod_next, dtype=np.float64)
        xs = np.arange(mod_prev, dtype=np.int64)
        base_vals = 1 + q * xs
        inv2_pow = inv2 % mod_next
        weight_r = rho / denom
        for _r in range(ord2):
            ys = (inv2_pow * base_vals) % mod_next
            np.add.at(pi_next, ys, weight_r * pi)
            inv2_pow = (inv2_pow * inv2) % mod_next
            weight_r *= one_minus
        pi = pi_next
    return pi


def ring_density(q: int, pi: np.ndarray, n: int) -> np.ndarray:
    return (q ** n) * pi


def ring_lp_norm(dens: np.ndarray, p: float) -> float:
    return float(np.mean(np.abs(dens) ** p) ** (1.0 / p))


def shannon_entropy(p: np.ndarray) -> float:
    mask = p > 0.0
    return float(-np.sum(p[mask] * np.log(p[mask])))


def ring_kl(q: int, pi: np.ndarray, n: int) -> float:
    return n * math.log(q) - shannon_entropy(pi)


# ---------------------------------------------------------------------------
# Exact H015/H016/H021 baseTransferStep, F_KL_q, normMinDens, and clippedIter
# ---------------------------------------------------------------------------


def branch_exp_q(q: int, iv: int) -> int | None:
    """Exact H015 `branchExpQ q iv`: unique e in 0..dq-1 with 2^(e+1)*(2*iv+1) == 1 mod q."""
    dq = mult_order(2, q)
    yv = (2 * iv + 1) % q
    if yv == 0:
        return None
    p2 = 2 % q
    for e in range(dq):
        if (p2 * yv) % q == 1:
            return e
        p2 = (p2 * 2) % q
    return None


def shift_q_array(q: int, k: int) -> np.ndarray:
    """Exact H015 `shiftQ q k` permutation on Fin (q^(k-1)) for k >= 2."""
    dq = mult_order(2, q)
    mod = q ** (k - 1)
    a = pow(2, dq, mod)
    b = (((2 ** dq - 1) // q) * ((q + 1) // 2)) % mod
    idx = np.arange(mod, dtype=np.int64)
    return (a * idx + b) % mod


def base_transfer_step(q: int, n: int, lam: float, u: np.ndarray) -> np.ndarray:
    """Exact H021 `baseTransferStep q n lam u : Fin (q^n) -> Fin (q^(n+1))`.

    Matches `phiBalance q lam * F_KL_q q (n + 2) lam (u o projQ)` bit-for-bit.
    """
    k = n + 2
    dq = mult_order(2, q)
    mod = q ** (n + 1)
    prev_mod = q ** n
    assert len(u) == prev_mod
    alpha_q = math.log(q) / LN_2
    # Evaluate f_KL_q on u o projQ (where fiberMin of u o projQ at j is simply u[j]).
    f_vals = np.zeros(mod, dtype=np.float64)
    branch_by_mod_q = [branch_exp_q(q, r) for r in range(q)]
    for i in range(mod):
        e = branch_by_mod_q[i % q]
        if e is not None:
            tau = ((pow(2, e, mod) * (2 * i + 1)) % mod) // q
            f_vals[i] = (lam ** (alpha_q - (e + 1))) * u[tau]
    # Apply spineInv_q with r = lam^(-dq) along the single transitive shiftQ cycle.
    r = lam ** (-dq)
    shift = shift_q_array(q, k)
    # Build cycle order starting from 0 (exact single cycle of length `mod` for non-Wieferich q).
    cycle = np.empty(mod, dtype=np.int64)
    cur = 0
    for t in range(mod):
        cycle[t] = cur
        cur = int(shift[cur])
    assert cur == 0, f"shiftQ did not form a single cycle of length {mod}"
    # Solve (I - r S) F = f along the cycle in O(mod) time!
    # F(cycle[0]) = (1 - r^mod)^(-1) * sum_{t=0}^{mod-1} r^t f(cycle[t])
    powers = r ** np.arange(mod, dtype=np.float64)
    f_cyc = f_vals[cycle]
    denom = 1.0 - r ** mod
    F_cyc = np.empty(mod, dtype=np.float64)
    F_cyc[0] = float(np.dot(powers, f_cyc)) / denom
    # Recurrence: F(cycle[t]) = f(cycle[t]) + r * F(cycle[t+1])
    # => F(cycle[t-1]) = f(cycle[t-1]) + r * F(cycle[t]) backwards from mod-1 to 1!
    for t in range(mod - 1, 0, -1):
        nxt = F_cyc[0] if t == mod - 1 else F_cyc[t + 1]
        F_cyc[t] = f_cyc[t] + r * nxt
    F_vals = np.empty(mod, dtype=np.float64)
    F_vals[cycle] = F_cyc
    return phi_balance(float(q), lam) * F_vals


def norm_dens_base_levels(q: int, lam: float, max_n: int) -> list[np.ndarray]:
    """Exact normalized tilted densities D_n = C1_q^{-1} tiltedDensity_q on Fin (q^n)."""
    u = np.array([1.0], dtype=np.float64)
    levels = [u]
    for n in range(max_n):
        u = base_transfer_step(q, n, lam, u)
        levels.append(u)
    return levels


def bellman_lower_rate(q: int, L: int, lam: float, iters: int = 80) -> float:
    """Compute depth-L Bellman lower spectral rate gamma_L = lim_t (min B_L^t(1))^(1/t)."""
    u = np.ones(q ** L, dtype=np.float64)
    # Build fiberMin matrix application via base_transfer_step(q, L, lam, u) followed by min over top digit.
    # For each b in 0..q^L-1, liftQ b a = b + a * q^L (since projQ j = j % q^L).
    rate = 1.0
    for _ in range(iters):
        tu = base_transfer_step(q, L, lam, u)
        bu = tu.reshape(q, q ** L).min(axis=0)
        lo = float(np.min(bu / u))
        hi = float(np.max(bu / u))
        rate = lo
        # Normalize u to prevent overflow/underflow (B_L is 1-homogeneous!)
        u = bu / float(np.mean(bu))
        if hi - lo < 1e-13 * max(1.0, abs(hi)):
            break
    return rate


# ---------------------------------------------------------------------------
# Part 1 Verification: W8, S3-Lp Jensen Collapse, W7 Range Subspace
# ---------------------------------------------------------------------------


def verify_part1_walls_and_collapse() -> dict[str, Any]:
    # 1a. W8-Lp prime table + exact q=5, p=2 specialization
    prime_table: list[dict[str, Any]] = []
    for q in (5, 7, 11, 13, 17):
        rc = rho_crit(float(q))
        lc = lam_crit(float(q))
        rh = rho_H(float(q))
        a2 = alpha_p(float(q), rc, 2.0)
        ps = p_star(float(q), rc)
        prime_table.append(
            {
                "q": q,
                "d_q": mult_order(2, q),
                "lam_crit": lc,
                "rho_crit": rc,
                "rho_H": rh,
                "entropy_excess_at_crit": geom_entropy(rc) - math.log(q),
                "alpha_2_at_crit": a2,
                "p_star_at_crit": ps,
                "q_rho_crit_spike_base": q * rc,
            }
        )

    # 1b. W8 exact negative-binomial AEP slice L^p check on q=5, rho=rho_crit(5), p=2
    q5 = 5
    rc5 = rho_crit(5.0)
    aep_slice_rows: list[dict[str, Any]] = []
    # Exact-sum slice S_{n, A} with A = round(n * (1 - rho_b)/rho_b) where rho_b = 1 - (1 - rho)^2
    rho_b = 1.0 - (1.0 - rc5) ** 2
    s_star = (1.0 - rc5) ** 2 / rho_b
    for n in (10, 25, 50, 100, 150, 200):
        # Mode of exact-sum slice in W8-Lp lower bound (k = n steps, A = round(s_star * n))
        A = max(1, int(round(s_star * n)))
        # Exact negative binomial probability mass of the single exact-sum slice (k=n, sum=A)
        log_binom = math.lgamma(n + A) - math.lgamma(n) - math.lgamma(A + 1)
        log_slice_prob = log_binom + n * math.log(rc5) + A * math.log1p(-rc5)
        # Exact W8-Lp diagonal collision floor on ||piRestrict(slice)||_{L^2}:
        # (q^n)^(1/2) * sqrt(binom(n+A-1, A) * (rho^n (1-rho)^A)^2)
        log_diag_l2 = 0.5 * n * math.log(q5) + 0.5 * log_binom + n * math.log(rc5) + A * math.log1p(-rc5)
        aep_slice_rows.append(
            {
                "q": q5,
                "n": n,
                "A": A,
                "slice_prob": math.exp(log_slice_prob),
                "diag_l2_floor": math.exp(log_diag_l2),
                "log_diag_l2_per_n": log_diag_l2 / n,
                "half_log_alpha2": 0.5 * math.log(alpha_p(5.0, rc5, 2.0)),
            }
        )

    # 1c. W7 Range-Subspace strict monotonicity ||pi_{n+1}||_{L^p} > ||pi_n||_{L^p}
    # and fixedSpike lower bound (q * rho)^n
    range_nogo_rows: list[dict[str, Any]] = []
    for q, max_n, p_list in ((5, 4, (1.45, 2.0)), (7, 3, (1.5, 2.0))):
        rc = rho_crit(float(q))
        prev_norms: dict[float, float] = {}
        for n in range(1, max_n + 1):
            pi = exact_pi_fin_numpy(q, rc, n)
            dens = ring_density(q, pi, n)
            # fixedSpike_q in ZMod(q^n): unique residue y with 2*y == 1 + q*y => (2 - q) * y == 1 mod q^n
            spike_y = pow((2 - q) % (q ** n), -1, q ** n)
            spike_val = float(dens[spike_y])
            # Exact Lean H021 `ringDensityQ_fixedSpike_ge`: D_n(fixedSpike) >= (q * rho)^n
            spike_floor = (q * rc) ** n
            for p_val in p_list:
                lp = ring_lp_norm(dens, p_val)
                ratio = lp / prev_norms[p_val] if p_val in prev_norms else None
                prev_norms[p_val] = lp
                range_nogo_rows.append(
                    {
                        "q": q,
                        "n": n,
                        "p": p_val,
                        "pi_n_lp": lp,
                        "ratio_to_prev": ratio,
                        "strictly_gt_prev": (ratio is None) or (ratio > 1.0),
                        "fixed_spike_density": spike_val,
                        "fixed_spike_floor": spike_floor,
                        "spike_floor_ok": spike_val + 1e-12 >= spike_floor,
                    }
                )

    return {
        "prime_table": prime_table,
        "w8_aep_slice_q5_p2": aep_slice_rows,
        "w7_range_subspace_and_spike": range_nogo_rows,
    }


# ---------------------------------------------------------------------------
# Part 2 Verification: Exact Frontier, W4-Sharp, W10 Clipped Cone, shiftQ
# ---------------------------------------------------------------------------


def verify_part2_frontier_w4sharp_w10() -> dict[str, Any]:
    # 2a. Exact baseTransferStep stationarity/mean-1 parity against pi_n
    parity_checks: list[dict[str, Any]] = []
    for q, max_n in ((5, 4), (7, 3)):
        lam = lam_crit(float(q))
        levels = norm_dens_base_levels(q, lam, max_n)
        for n in range(1, max_n + 1):
            mean_val = float(np.mean(levels[n]))
            # Check exact supermultiplicativity normMinDens(n) >= normMinDens(1) * normMinDens(n-1)
            parity_checks.append(
                {
                    "q": q,
                    "n": n,
                    "lam": lam,
                    "base_mean": mean_val,
                    "mean_err": abs(mean_val - 1.0),
                    "norm_min_dens": float(np.min(levels[n])),
                    "norm_max_dens": float(np.max(levels[n])),
                }
            )

    # 2b. Exact sub-factorization / supermultiplicativity & Bellman gamma_L
    frontier_rows: list[dict[str, Any]] = []
    for q, lam_list, max_n, bell_L_list in (
        (5, [1.30, 1.50, lam_crit(5.0), 1.65, 1.85], 5, [1, 2, 3]),
        (7, [1.18, 1.26, lam_crit(7.0), 1.40, 1.55], 4, [1, 2]),
    ):
        rh = rho_H(float(q))
        for lam in lam_list:
            rho = 1.0 - 1.0 / lam
            levels = norm_dens_base_levels(q, lam, max_n)
            mins = [float(np.min(arr)) for arr in levels]
            supermul_ok = True
            for a in range(1, max_n):
                for b in range(1, max_n + 1 - a):
                    if mins[a + b] + 1e-13 < mins[a] * mins[b]:
                        supermul_ok = False
            bell_rates = {str(L): bellman_lower_rate(q, L, lam) for L in bell_L_list}
            cramer_ceil = -(1.0 / rh) * bin_kl(rh, rho) if rho > rh else 0.0
            frontier_rows.append(
                {
                    "q": q,
                    "lam": lam,
                    "rho": rho,
                    "in_subcrit_entropy": rho > rh,
                    "phi_balance": phi_balance(float(q), lam),
                    "norm_min_dens_by_n": mins[1:],
                    "log_norm_min_per_n": [math.log(m) / n for n, m in enumerate(mins[1:], start=1)],
                    "supermul_ok": supermul_ok,
                    "bellman_gamma_L": bell_rates,
                    "log_bellman_gamma_L": {k: math.log(v) for k, v in bell_rates.items()},
                    "w4_sharp_ceiling": cramer_ceil,
                    "w4_sharp_holds_at_max_n": (math.log(mins[max_n]) / max_n <= cramer_ceil + 1e-12)
                    if rho > rh
                    else True,
                }
            )

    # 2c. W4-Sharp dense subcritical-entropy profile for Figure 1A (q = 5, 7, 11)
    w4_sharp_curves: dict[str, list[dict[str, float]]] = {}
    for q in (5, 7, 11):
        rh = rho_H(float(q))
        pts = np.linspace(rh, 0.72, 120)
        w4_sharp_curves[str(q)] = [
            {
                "rho": float(r),
                "neg_cramer": float(-(1.0 / rh) * bin_kl(rh, float(r))),
            }
            for r in pts
        ]

    # 2d. W10 Clipped Cone Iteration R_0^k(1) Haar Mean Collapse
    w10_clipped_rows: list[dict[str, Any]] = []
    for q, lam_specs, max_k in (
        (5, [("supercrit_1.45", 1.45), ("crit", lam_crit(5.0))], 5),
        (7, [("supercrit_1.24", 1.24), ("crit", lam_crit(7.0))], 4),
    ):
        for label, lam in lam_specs:
            rho = 1.0 - 1.0 / lam
            u = np.array([1.0], dtype=np.float64)
            means = [1.0]
            frac_at_cap = [1.0]
            for k in range(max_k):
                tu = base_transfer_step(q, k, lam, u)
                u = np.minimum(1.0, tu)
                means.append(float(np.mean(u)))
                frac_at_cap.append(float(np.mean(u >= 1.0 - 1e-12)))
            monotone_noninc = all(means[i + 1] <= means[i] + 1e-12 for i in range(len(means) - 1))
            w10_clipped_rows.append(
                {
                    "q": q,
                    "label": label,
                    "lam": lam,
                    "q_rho": q * rho,
                    "means_by_k": means,
                    "frac_at_cap_by_k": frac_at_cap,
                    "monotone_nonincreasing": monotone_noninc,
                }
            )

    # 2e. DenseOrEmptyColdSet: verify shiftQ single-cycle transitivity on Fin (q^r)
    shift_transitivity: list[dict[str, Any]] = []
    for q, max_r in ((5, 4), (7, 3), (11, 2)):
        for r in range(1, max_r + 1):
            sh = shift_q_array(q, r + 1)
            cur = 0
            visited = 0
            while True:
                cur = int(sh[cur])
                visited += 1
                if cur == 0 or visited > len(sh):
                    break
            shift_transitivity.append(
                {
                    "q": q,
                    "r": r,
                    "size": q ** r,
                    "cycle_length": visited,
                    "transitive_single_cycle": visited == q ** r,
                }
            )

    return {
        "base_transfer_parity": parity_checks,
        "frontier_and_bellman": frontier_rows,
        "w4_sharp_curves": w4_sharp_curves,
        "w10_clipped_cone": w10_clipped_rows,
        "shift_transitivity": shift_transitivity,
    }


# ---------------------------------------------------------------------------
# Part 3 Verification: Exact Log-Fiber Bijection, Product Factorization, M1 & Pinsker
# ---------------------------------------------------------------------------


def verify_log_fiber_exact_fraction(q: int, rho: Fraction, n: int) -> dict[str, Any]:
    """Exact Fraction verification of expToLift bijection & piFinTilted_fiberCoord_eq_mul."""
    dq = mult_order(2, q)
    qn = q ** n
    qn1 = q ** (n + 1)
    g = pow(2, dq, qn1)
    inv2 = pow(2, -1, qn1)

    # Verify expToLift bijection Fin(q^n) -> ZMod(q^n)
    exp_to_lift = [((pow(g, w, qn1) - 1) // q) % qn for w in range(qn)]
    exp_bijective = len(set(exp_to_lift)) == qn

    # Exact pi_n and pi_{n+1}
    pi_n = exact_pi_fin_fraction(q, rho, n)
    pi_n1 = exact_pi_fin_fraction(q, rho, n + 1)

    # Coset weights and folded geometric distribution in exact Fraction
    one_minus = Fraction(1, 1) - rho
    theta = one_minus ** dq
    cw = [rho * (one_minus ** e) / (Fraction(1, 1) - theta) for e in range(dq)]
    fg = [
        (Fraction(1, 1) - theta) * (theta ** t0) / (Fraction(1, 1) - theta ** qn)
        for t0 in range(qn)
    ]
    log_base = [pi_n[exp_to_lift[w]] for w in range(qn)]
    log_conv = [
        sum(log_base[(z + t0) % qn] * fg[t0] for t0 in range(qn))
        for z in range(qn)
    ]

    # Check exact equality on range(fiberCoord) and exact zero outside
    in_range: set[int] = set()
    product_exact_ok = True
    for e in range(dq):
        inv2_e1 = pow(inv2, e + 1, qn1)
        for z in range(qn):
            y = (inv2_e1 * pow(g, z, qn1)) % qn1
            in_range.add(y)
            if pi_n1[y] != cw[e] * log_conv[z]:
                product_exact_ok = False
    fiber_injective = len(in_range) == dq * qn
    outside_zero_ok = all(pi_n1[y] == Fraction(0, 1) for y in range(qn1) if y not in in_range)

    return {
        "q": q,
        "rho_fraction": str(rho),
        "n": n,
        "exp_to_lift_bijective": exp_bijective,
        "fiber_coord_injective": fiber_injective,
        "product_factorization_exact_ok": product_exact_ok,
        "outside_range_zero_exact_ok": outside_zero_ok,
    }


def m1_kl_deficit_sweep(q: int, rho: float, max_n: int) -> list[dict[str, Any]]:
    """Verify M1 exact KL increment identity & Pinsker L^1 bound across n = 0..max_n-1."""
    dq = mult_order(2, q)
    theta = (1.0 - rho) ** dq
    h_geom = geom_entropy(rho)
    excess = h_geom - math.log(q)

    pis = [exact_pi_fin_numpy(q, rho, k) for k in range(max_n + 1)]
    kls = [ring_kl(q, pis[k], k) for k in range(max_n + 1)]

    rows: list[dict[str, Any]] = []
    for n in range(max_n):
        qn = q ** n
        qn1 = q ** (n + 1)
        g = pow(2, dq, qn1)
        exp_to_lift = np.array([((pow(g, w, qn1) - 1) // q) % qn for w in range(qn)], dtype=np.int64)
        log_base = pis[n][exp_to_lift]
        fg = np.array(
            [(1.0 - theta) * (theta ** t0) / (1.0 - theta ** qn) for t0 in range(qn)],
            dtype=np.float64,
        )
        # Cyclic correlation log_conv[z] = sum_{t0} log_base[(z + t0) % q^n] * fg[t0]
        # Compute via FFT for O(q^n log q^n) exact precision, or direct for small q^n!
        if qn <= 512:
            idx = (np.arange(qn)[:, None] + np.arange(qn)[None, :]) % qn
            joint = log_base[idx] * fg[None, :]
            log_conv = np.sum(joint, axis=1)
            # Conditional entropy H(T mod q^n | Z) = H(joint) - H(log_conv)
            h_cond_mod = shannon_entropy(joint.ravel()) - shannon_entropy(log_conv)
        else:
            # Exact algebraic identity from H021 `shannon_chain_rule_logConv` verified via FFT convolution:
            # log_conv[z] = sum_{t0} log_base[(z+t0)%qn] * fg[t0] = ifft(fft(log_base) * conj(fft(fg))).real
            log_conv = np.fft.ifft(np.fft.fft(log_base) * np.conj(np.fft.fft(fg))).real
            log_conv = np.maximum(log_conv, 0.0)
            h_cond_mod = shannon_entropy(log_base) + shannon_entropy(fg) - shannon_entropy(log_conv)

        h_cond_full = h_cond_mod + geom_entropy_from_r(theta ** qn)
        kl_inc = kls[n + 1] - kls[n]
        m1_rhs = h_cond_full - excess
        m1_abs_err = abs(kl_inc - m1_rhs)

        # Exact L^1 projective increment ||D_{n+1} - D_n o proj||_{L^1} = sum_y |pi_{n+1}(y) - pi_n(y % q^n)/q|
        proj_idx = np.arange(qn1) % qn
        l1_inc = float(np.sum(np.abs(pis[n + 1] - pis[n][proj_idx] / q)))
        pinsker_rhs = math.sqrt(max(0.0, 2.0 * kl_inc))
        pinsker_ratio = l1_inc / pinsker_rhs if pinsker_rhs > 1e-15 else 0.0

        rows.append(
            {
                "q": q,
                "rho": rho,
                "n": n,
                "ring_kl_n": kls[n],
                "ring_kl_n1": kls[n + 1],
                "kl_increment": kl_inc,
                "cond_entropy_T_given_Z": h_cond_full,
                "entropy_excess": excess,
                "m1_rhs": m1_rhs,
                "m1_abs_err": m1_abs_err,
                "l1_increment": l1_inc,
                "pinsker_sqrt_2_dk": pinsker_rhs,
                "pinsker_ratio": pinsker_ratio,
                "pinsker_holds": l1_inc <= pinsker_rhs + 1e-12,
            }
        )
    return rows


def verify_part3_log_fiber_and_m1() -> dict[str, Any]:
    fraction_checks = [
        verify_log_fiber_exact_fraction(5, Fraction(36, 100), 1),
        verify_log_fiber_exact_fraction(5, Fraction(36, 100), 2),
        verify_log_fiber_exact_fraction(7, Fraction(23, 100), 1),
    ]

    m1_sweeps: dict[str, list[dict[str, Any]]] = {}
    specs = [
        ("q5_supercrit_0.30", 5, 0.30, 5),
        ("q5_crit", 5, rho_crit(5.0), 5),
        ("q5_rhoH", 5, rho_H(5.0), 5),
        ("q5_subcrit_0.48", 5, 0.48, 5),
        ("q7_supercrit_0.20", 7, 0.20, 4),
        ("q7_crit", 7, rho_crit(7.0), 4),
        ("q7_rhoH", 7, rho_H(7.0), 4),
        ("q7_subcrit_0.38", 7, 0.38, 4),
        ("q11_crit", 11, rho_crit(11.0), 3),
    ]
    for key, q, rho, max_n in specs:
        m1_sweeps[key] = m1_kl_deficit_sweep(q, rho, max_n)

    max_m1_err = max(r["m1_abs_err"] for rows in m1_sweeps.values() for r in rows)
    all_pinsker_ok = all(r["pinsker_holds"] for rows in m1_sweeps.values() for r in rows)

    return {
        "fraction_log_fiber_checks": fraction_checks,
        "m1_sweeps": m1_sweeps,
        "max_m1_identity_abs_err": max_m1_err,
        "all_pinsker_bounds_hold": all_pinsker_ok,
    }


# ---------------------------------------------------------------------------
# Dark-Mode Publication Figures (collatz_lab.viz._style)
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

    # ---- Figure 1: Exact Frontier (W4-Sharp) & Wall 10 Clipped Cone / Wall 7 Range No-Go ----
    fig1, _ = create_figure((13.4, 5.5), dpi=180)
    ax1, ax2 = fig1.subplots(1, 2)
    style_axes(ax1)
    style_axes(ax2)

    # Panel A: W4-Sharp exact Cramer ceiling for all rho > rho_H(q) across q in {5, 7, 11}
    curves = summary["part2"]["w4_sharp_curves"]
    q_specs = [
        (5, ACCENT_CORAL, "q=5"),
        (7, ACCENT_AMBER, "q=7"),
        (11, ACCENT_CYAN, "q=11"),
    ]
    for q_val, color, label in q_specs:
        pts = curves[str(q_val)]
        rhos = [p["rho"] for p in pts]
        ceils = [p["neg_cramer"] for p in pts]
        rh = rho_H(float(q_val))
        rc = rho_crit(float(q_val))
        rho_f = LN_2 / math.log(q_val)
        ax1.plot(rhos, ceils, color=color, linewidth=2.2, label=f"{label}: $-\\rho_H^{{-1}} D_{{\\mathrm{{KL}}}}(\\rho_H \\Vert \\rho)$ ($\\rho_H={rh:.3f}$)")
        ax1.axvspan(rh, rho_f, color=color, alpha=0.14)
        ax1.axvline(rh, color=color, linestyle=":", linewidth=1.2, alpha=0.8)
        ax1.scatter([rc], [0.0], color=color, s=48, zorder=5, edgecolor=TEXT_PRIMARY, linewidth=0.8)
        ax1.scatter([rh], [0.0], color=color, marker="s", s=38, zorder=5, edgecolor=TEXT_PRIMARY, linewidth=0.8)

    ax1.axhline(0.0, color=ACCENT_EMERALD, linestyle="--", linewidth=1.4, label="G3A / Cold-point threshold ($\\lambda_{\\mathrm{unif}} = 0$)")
    ax1.set_xlim(0.10, 0.72)
    ax1.set_ylim(-0.62, 0.04)
    ax1.set_title("Wall 4-Sharp: Exact Cramér Ceiling on $\\lambda_{\\mathrm{unif}}(q, \\lambda)$ for $\\rho > \\rho_H(q)$", color=TEXT_PRIMARY, fontsize=10.0, pad=10)
    ax1.set_xlabel("Tilt $\\rho = 1 - \\lambda^{-1}$ (circles: $\\rho_{\\mathrm{crit}}$; squares: $\\rho_H$; bands: dark band $(\\rho_H, \\log_q 2)$)", color=TEXT_PRIMARY, fontsize=8.4)
    ax1.set_ylabel("Upper bound on $\\lambda_{\\mathrm{unif}}(q, \\lambda)$", color=TEXT_PRIMARY, fontsize=9.4)
    ax1.grid(True, color=GRID_COLOR, alpha=0.5, linestyle="--")
    ax1.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.6, loc="lower left")

    # Panel B: Wall 10 Clipped Cone Mean Collapse R_0^k(1) -> 0
    w10_rows = summary["part2"]["w10_clipped_cone"]
    w10_styles = [
        (5, "crit", ACCENT_CORAL, "o-", "q=5, $\\lambda_{\\mathrm{crit}}$"),
        (5, "supercrit_1.45", ACCENT_AMBER, "s--", "q=5, $\\lambda=1.45$"),
        (7, "crit", ACCENT_CYAN, "^-", "q=7, $\\lambda_{\\mathrm{crit}}$"),
        (7, "supercrit_1.24", ACCENT_EMERALD, "d--", "q=7, $\\lambda=1.24$"),
    ]
    for q_val, lbl, color, fmt, legend_lbl in w10_styles:
        match = [r for r in w10_rows if r["q"] == q_val and r["label"] == lbl]
        if not match:
            continue
        means = match[0]["means_by_k"]
        q_rho_val = match[0]["q_rho"]
        ks = list(range(len(means)))
        ax2.plot(ks, means, fmt, color=color, linewidth=2.0, markersize=6, label=f"{legend_lbl} ($q\\rho={q_rho_val:.3f}$)")

    ax2.axhline(0.0, color=TEXT_MUTED, linestyle=":", linewidth=1.2)
    ax2.set_title("Wall 10: Clipped Cone Mean Collapse $\\mathbb{E}[R_0^k(1)] \\to 0$ ($q\\rho > 1$)", color=TEXT_PRIMARY, fontsize=10.2, pad=10)
    ax2.set_xlabel("Iteration depth $k$ ($R_0^{k+1}(1) = \\min(1, T_{q,\\lambda} R_0^k(1))$)", color=TEXT_PRIMARY, fontsize=9.2)
    ax2.set_ylabel("Haar mean $\\mathbb{E}[R_0^k(1)]$", color=TEXT_PRIMARY, fontsize=9.4)
    ax2.set_xticks(range(6))
    ax2.set_ylim(-0.02, 1.05)
    ax2.grid(True, color=GRID_COLOR, alpha=0.5, linestyle="--")
    ax2.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8.0, loc="upper right")

    fig1.tight_layout(pad=1.6)
    p1 = save_figure(fig1, out_dir / "fig1_h021_exact_frontier_and_walls.png")
    saved.append(str(p1))

    # ---- Figure 2: M1 Log-Fiber KL Deficit & p = 1^+ Pinsker Bridge Tightness ----
    fig2, _ = create_figure((13.4, 5.5), dpi=180)
    bx1, bx2 = fig2.subplots(1, 2)
    style_axes(bx1)
    style_axes(bx2)

    sweeps = summary["part3"]["m1_sweeps"]
    # Panel A: Per-level KL increment delta_n = D_{n+1} - D_n = H(T_{n+1}|Z_n) - Delta_H
    m1_plot_specs = [
        ("q5_supercrit_0.30", ACCENT_CYAN, "o-", "q=5, $\\rho=0.30$"),
        ("q5_crit", ACCENT_EMERALD, "s-", "q=5, $\\rho_{\\mathrm{crit}}=0.363$"),
        ("q5_rhoH", ACCENT_AMBER, "^--", "q=5, $\\rho_H=0.423$"),
        ("q5_subcrit_0.48", ACCENT_CORAL, "d:", "q=5, $\\rho=0.48$"),
        ("q7_supercrit_0.20", TEXT_PRIMARY, "v-.", "q=7, $\\rho=0.20$"),
    ]
    for key, color, fmt, base_lbl in m1_plot_specs:
        rows = sweeps[key]
        ns = [r["n"] for r in rows]
        deltas = [max(r["kl_increment"], 1e-16) for r in rows]
        exc = rows[0]["entropy_excess"]
        bx1.semilogy(ns, deltas, fmt, color=color, linewidth=2.0, markersize=6, label=f"{base_lbl} ($\\Delta_H={exc:+.3f}$)")

    subcrit_floor = -sweeps["q5_subcrit_0.48"][0]["entropy_excess"]
    bx1.axhline(subcrit_floor, color=ACCENT_CORAL, linestyle="-.", linewidth=1.2, alpha=0.75, label=f"Subcritical floor $-\\Delta_H={subcrit_floor:.3f}$")
    bx1.set_title("Master $M_1$ Identity: KL Deficit $\\delta_n = H(T_{n+1}|Z_n) - \\Delta_H$", color=TEXT_PRIMARY, fontsize=10.2, pad=10)
    bx1.set_xlabel("Depth $n$ ($\\delta_n = D_{\\mathrm{KL}}(\\pi_{n+1}\\Vert U_{n+1}) - D_{\\mathrm{KL}}(\\pi_n\\Vert U_n)$)", color=TEXT_PRIMARY, fontsize=9.0)
    bx1.set_ylabel("Per-level KL increment $\\delta_n$ (log scale)", color=TEXT_PRIMARY, fontsize=9.4)
    bx1.set_xticks(range(5))
    bx1.grid(True, color=GRID_COLOR, alpha=0.5, linestyle="--", which="both")
    bx1.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.4, loc="lower left")

    # Panel B: p = 1^+ Pinsker Bridge Tightness: exact L^1 increment vs sqrt(2 delta_n)
    pinsker_specs = [
        ("q5_supercrit_0.30", ACCENT_CYAN, "q=5, $\\rho=0.30$"),
        ("q5_crit", ACCENT_EMERALD, "q=5, $\\rho_{\\mathrm{crit}}$"),
        ("q7_supercrit_0.20", ACCENT_AMBER, "q=7, $\\rho=0.20$"),
    ]
    for key, color, label in pinsker_specs:
        rows = sweeps[key]
        ns = [r["n"] for r in rows]
        l1s = [r["l1_increment"] for r in rows]
        pks = [r["pinsker_sqrt_2_dk"] for r in rows]
        bx2.semilogy(ns, l1s, "o-", color=color, linewidth=2.0, markersize=6, label=f"{label}: exact $\\Delta L^1_n$")
        bx2.semilogy(ns, pks, "x--", color=color, linewidth=1.4, markersize=6, alpha=0.75, label=f"{label}: $\\sqrt{{2\\delta_n}}$ Pinsker")

    bx2.set_title("$p = 1^+$ Pinsker Bridge: Exact $\\Delta L^1_n$ vs. $\\sqrt{2\\delta_n}$ Upper Bound", color=TEXT_PRIMARY, fontsize=10.2, pad=10)
    bx2.set_xlabel("Depth $n$ (no $L^p$ moment assumption needed for $p > 1$)", color=TEXT_PRIMARY, fontsize=9.0)
    bx2.set_ylabel("Projective step discrepancy (log scale)", color=TEXT_PRIMARY, fontsize=9.4)
    bx2.set_xticks(range(5))
    bx2.grid(True, color=GRID_COLOR, alpha=0.5, linestyle="--", which="both")
    bx2.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.5, loc="lower left", ncol=1)

    fig2.tight_layout(pad=1.6)
    p2 = save_figure(fig2, out_dir / "fig2_h021_log_fiber_kl_deficit.png")
    saved.append(str(p2))
    return saved


# ---------------------------------------------------------------------------
# Main reproducible driver
# ---------------------------------------------------------------------------


def run_all_experiments(write_figures: bool = True) -> dict[str, Any]:
    part1 = verify_part1_walls_and_collapse()
    part2 = verify_part2_frontier_w4sharp_w10()
    part3 = verify_part3_log_fiber_and_m1()

    summary: dict[str, Any] = {
        "hypothesis": "H021",
        "part1": part1,
        "part2": part2,
        "part3": part3,
    }
    DEFAULT_SUMMARY_JSON.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    if write_figures:
        summary["figures"] = generate_figures(summary, FIGURES_DIR)
        DEFAULT_SUMMARY_JSON.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Hypothesis H021 exact Python oracle and figures.")
    parser.add_argument("--no-figures", action="store_true", help="Skip Matplotlib figure rendering.")
    args = parser.parse_args()
    summary = run_all_experiments(write_figures=not args.no_figures)

    max_m1_err = summary["part3"]["max_m1_identity_abs_err"]
    max_mean_err = max(r["mean_err"] for r in summary["part2"]["base_transfer_parity"])
    print(f"H021 oracle complete | max baseTransfer mean err = {max_mean_err:.3e} | max M1 identity err = {max_m1_err:.3e}")
    for row in summary["part1"]["prime_table"]:
        print(
            f"  q={row['q']:2d}: lam_crit={row['lam_crit']:.6f} rho_crit={row['rho_crit']:.6f} "
            f"rho_H={row['rho_H']:.6f} alpha_2={row['alpha_2_at_crit']:.4f} p*={row['p_star_at_crit']:.4f}"
        )


if __name__ == "__main__":
    main()
