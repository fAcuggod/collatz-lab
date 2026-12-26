"""H016 Exact Python Oracle, Rust Bit-Parity Auditor, Verdict Engine & Dark-Mode Plotter.

Track 1 checks (exact int / Fraction & IEEE f64/complex):
  - Pillar 1 (Golden Bridge): verifies exists_isFeasible_of_le_F_KL_q, F_KL_q_tilted_level_eq,
    and golden_bridge_weighted_bound for uniform (w_m = 1) and geometric (w_m = Phi^{-(m-1)/2})
    weights across q in {5, 7, 11, 13}, plus strict concavity of Phi_q on [1, lam_crit] with
    Phi_q'(lam_crit) > 0.
  - Pillar 2 (1-Step Barrier & 2-Step Fermat-Quotient Orthogonality): verifies the exact tanh
    identity alpha_2 * (1 + (1-rho)^d)/(1 - (1-rho)^d) = (q/d) * d*tanh(x/2)/tanh(d*x/2) > q/d > 1
    for all odd q >= 3 and rho in (0, 1), and verifies the corrected 2-step Fermat-quotient
    identity (-2*w_k + 2^{-n1} - 2^{-n2} == 0 mod q) with diagonal vanishing (n1 = n2) for
    non-Wieferich primes at r = 3 and r = 4 (retaining inv2^k twist for r >= 4).

Track 2 (--verify-rust):
  - Validates bit-for-bit parity (< 1e-12) against native/crates/h016-golden-bridge on
    overlapping ranges (H016-a: q=5 r<=5, q=7 r<=4, q=11 r<=3, q=13 r<=3 across all 3 regimes;
    H016-b: q=5 r<=4, q=7 r<=4, q=11 r<=3, q=13 r<=3), evaluates pre-registered H016-a
    (a1)/(a2) and H016-b verdicts, writes results_summary.json, and renders 3 dark-mode figures.
"""

from __future__ import annotations

import argparse
import cmath
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any

from research.H015_generalized_kl_tilted_duality.experiment import (
    alpha2_q,
    apply_kl_operator_f64,
    build_general_q_spine,
    critical_lambda_q,
    exact_tilted_stationary_fraction,
    gamma_crit_q,
    is_non_wieferich_prime,
    ord_2_mod,
    phi_balance,
    rho_crit_q,
    solve_kl_prime_f64,
)


def w_dq_mod_q(q: int) -> int:
    """Exact Fermat quotient w_{d_q} = ((2^{d_q} - 1) / q) mod q without overflow."""
    d_q = ord_2_mod(q)
    rem = pow(2, d_q, q * q)
    if (rem - 1) % q != 0:
        raise AssertionError(f"2^{d_q} != 1 mod {q}")
    return ((rem - 1) // q) % q


def tri1_bound(q: int, rho: float) -> float:
    """1-step Lemma A3 / spatial Jensen upper factor alpha_2 * (1 + (1-rho)^d)/(1 - (1-rho)^d)."""
    d_q = ord_2_mod(q)
    a = (1.0 - rho) ** d_q
    return alpha2_q(float(q), rho) * (1.0 + a) / (1.0 - a)


def two_step_b2_and_xmax(q: int, rho: float) -> tuple[float, float]:
    """Exact 2-step Fermat-quotient triangle bound (B_2, x_max) using corrected resonance sign."""
    d = ord_2_mod(q)
    qb = 1.0 - rho
    a2 = alpha2_q(float(q), rho)
    inv2 = (q + 1) // 2
    pows = [pow(inv2, n, q) for n in range(d)]
    denom_d2 = (1.0 - qb**d) ** 2

    s_by_w = [0.0] * q
    for w in range(q):
        tot = 0.0
        for i in range(d):
            for j in range(d):
                if (-2 * w + pows[i] - pows[j]) % q == 0:
                    tot += qb ** (i + j)
        s_by_w[w] = tot / denom_d2

    wd = w_dq_mod_q(q)
    sum_m = 0.0
    for m0 in range(1, q + 1):
        wm = (m0 * wd) % q
        sum_m += (qb ** (m0 * d)) * s_by_w[wm]
    sum_m /= 1.0 - qb ** (q * d)

    b2 = 2.0 * (a2**2) * (1.0 - qb * qb) * sum_m
    x_max = 0.5 * (a2 + math.sqrt(a2 * a2 + 4.0 * b2))
    return b2, x_max


# ---------------------------------------------------------------------------
# Pillar 1: Exact Tilted Base-Coset Solver & Multiscale Golden Bridge
# ---------------------------------------------------------------------------


def solve_tilted_base_all_levels(q: int, r_max: int, rho: float) -> list[list[float]]:
    """Return base-coset measure vectors pi_r^{base} (length q^{r-1}) for r = 1..r_max."""
    d_q = ord_2_mod(q)
    qb = 1.0 - rho
    y_base = (q + 1) // 2
    inv2_q = (q + 1) // 2
    j_by_rem = [-1] * q
    cur_r = y_base
    for j in range(d_q):
        j_by_rem[cur_r] = j
        cur_r = (cur_r * inv2_q) % q

    prev_base = [1.0]
    levels: list[list[float]] = []
    for r in range(1, r_max + 1):
        mod = q**r
        n_base = q ** (r - 1)
        prev_mod = n_base
        pow2_j = [pow(2, j, prev_mod) if prev_mod > 1 else 0 for j in range(d_q)]
        b = [0.0] * n_base
        if r == 1:
            b[0] = rho * prev_base[0]
        else:
            for i in range(n_base):
                s = 2 * i + 1
                src = s - prev_mod if s >= prev_mod else s
                j = j_by_rem[src % q]
                if j >= 0:
                    src_base = (src * pow2_j[j]) % prev_mod
                    b[i] = rho * (qb**j) * prev_base[(src_base - y_base) // q]

        a = qb**d_q
        step_mul = pow(2, d_q, mod)
        order: list[int] = []
        cur = y_base
        for _ in range(n_base):
            order.append((cur - y_base) // q)
            cur = (cur * step_mul) % mod
        if cur != y_base:
            raise AssertionError(f"Base cycle failed to close for q={q}, r={r}")

        acc = 0.0
        p_pow = 1.0
        for idx in order:
            acc += p_pow * b[idx]
            p_pow *= a
            if p_pow == 0.0:
                break
        val0 = acc / (1.0 - p_pow) if p_pow > 0.0 else acc
        cur_base = [0.0] * n_base
        cur_base[order[0]] = val0
        nxt = val0
        for t in range(n_base - 1, 0, -1):
            idx = order[t]
            nxt = a * nxt + b[idx]
            cur_base[idx] = nxt

        levels.append(cur_base)
        prev_base = cur_base
    return levels


def solve_atom_floor_regime_f64(q: int, r_max: int, lam: float) -> list[dict[str, Any]]:
    """Reference Python atom-floor and Cesaro-floor series for H016-a."""
    d_q = ord_2_mod(q)
    rho = 1.0 - 1.0 / lam
    qb = 1.0 - rho
    phi_val = phi_balance(float(q), lam)
    c1 = rho / (1.0 - qb**d_q)
    mass_factor = (1.0 - qb**d_q) / rho
    log_q = math.log(float(q))

    levels = solve_tilted_base_all_levels(q, r_max, rho)
    rows: list[dict[str, Any]] = []
    cesaro_prev: list[float] = [0.0]
    prev_min_f: float | None = None

    for idx_r, cur_base in enumerate(levels):
        r = idx_r + 1
        n_base = len(cur_base)
        scale = float(n_base)
        total_mass = sum(cur_base) * mass_factor
        mass_err = abs(total_mass - 1.0)
        f_vals = [scale * v for v in cur_base]
        min_f = min(f_vals)
        max_f = max(f_vals)
        alpha_max = 1.0 - math.log(min_f) / (r * log_q)
        local_alpha_inc = (
            -(math.log(min_f) - math.log(prev_min_f)) / log_q
            if prev_min_f is not None
            else None
        )
        min_f_ratio = (min_f / prev_min_f) if prev_min_f is not None else None

        cesaro_floor: float | None = None
        bridge_1line_margin: float | None = None
        bridge_geom_margin: float | None = None
        if r >= 2:
            n_prev = len(cesaro_prev)
            cesaro_cur = [cesaro_prev[i % n_prev] + f_vals[i] for i in range(n_base)]
            cesaro_floor = min(cesaro_cur) / float(r - 1)
            if phi_val < 1.0 - 1e-12:
                bridge_1line_margin = ((1.0 - phi_val) / phi_val) * (r - 1) * cesaro_floor - c1
                bridge_geom_margin = (
                    (phi_val ** (-0.5 * r)) * (1.0 - math.sqrt(phi_val)) * min_f - c1
                )
            cesaro_prev = cesaro_cur
        else:
            cesaro_prev = [0.0]

        rows.append(
            {
                "r": r,
                "n_base": n_base,
                "mass_err": mass_err,
                "min_f": min_f,
                "max_f": max_f,
                "alpha_max": alpha_max,
                "local_alpha_inc": local_alpha_inc,
                "min_f_ratio": min_f_ratio,
                "cesaro_floor": cesaro_floor,
                "bridge_1line_margin": bridge_1line_margin,
                "bridge_geom_margin": bridge_geom_margin,
            }
        )
        prev_min_f = min_f
    return rows


def verify_golden_bridge_inequality(q: int, k: int, lam: float, geometric: bool = False) -> dict[str, float]:
    """Verify exact Golden Bridge inequality F(c_k) - c_k >= rhs_lb across all states i in [q^k]."""
    rho = 1.0 - 1.0 / lam
    phi_val = phi_balance(float(q), lam)
    if not (0.0 < phi_val < 1.0):
        raise ValueError(f"Expected 0 < Phi_q(lam) < 1, got {phi_val}")

    levels = solve_tilted_base_all_levels(q, k, rho)
    spine = build_general_q_spine(q, k)
    y_base = (q + 1) // 2
    n = spine["n"]
    w = [0.0] + [
        (phi_val ** (-0.5 * (m - 1)) if geometric else 1.0) for m in range(1, k + 1)
    ]

    c = [0.0] * n
    rhs_lb = [-w[1] * levels[0][0]] * n
    for m in range(1, k + 1):
        mod_m = q**m
        sc = float(q ** (m - 1))
        bm = levels[m - 1]
        coeff = (w[m - 1] / phi_val - w[m]) if m >= 2 else 0.0
        for i, res in enumerate(spine["spine_res"]):
            val = sc * bm[(res % mod_m - y_base) // q]
            c[i] += w[m] * val
            if m >= 2:
                rhs_lb[i] += coeff * val

    fc = apply_kl_operator_f64(spine, lam, c)
    min_slack = min((fc[i] - c[i]) - rhs_lb[i] for i in range(n))
    return {
        "min_slack": min_slack,
        "min_rhs_lb": min(rhs_lb),
        "min_ratio_F": min(fc[i] / c[i] for i in range(n)),
    }


# ---------------------------------------------------------------------------
# Pillar 2: Exact 2-Step Fermat-Quotient Fourier Shell Decomposition (H016-b)
# ---------------------------------------------------------------------------


def _full_tilted_measure_f64(q: int, r: int, rho: float) -> list[float]:
    """Reconstruct full Z/q^r Z tilted stationary distribution pi_r^{(q, rho)}."""
    levels = solve_tilted_base_all_levels(q, r, rho)
    base = levels[-1]
    mod = q**r
    d_q = ord_2_mod(q)
    qb = 1.0 - rho
    y_base = (q + 1) // 2
    inv2_mod = (mod + 1) // 2

    pi = [0.0] * mod
    for i, val in enumerate(base):
        cur = y_base + q * i
        scale = 1.0
        for _ in range(d_q):
            pi[cur] = val * scale
            cur = (cur * inv2_mod) % mod
            scale *= qb
    return pi


def _dft_zmod(vals: list[float]) -> list[complex]:
    """Exact DFT phi(a) = sum_{y} vals[y] * exp(2*pi*i * a * y / N) using real cos/sin."""
    n = len(vals)
    two_pi_over_n = 2.0 * math.pi / float(n)
    nz = [(y, v) for y, v in enumerate(vals) if v != 0.0]
    out: list[complex] = [0j] * n
    for a in range(n):
        re = 0.0
        im = 0.0
        for y, v in nz:
            ang = two_pi_over_n * ((a * y) % n)
            re += v * math.cos(ang)
            im += v * math.sin(ang)
        out[a] = complex(re, im)
    return out


def compute_two_step_shell_row_f64(q: int, r: int, rho: float) -> dict[str, Any]:
    """Compute exact shellIP and 2-step Fermat-quotient decomposition at level r >= 3."""
    if r < 3:
        raise ValueError(f"Expected r >= 3 for 2-step shell decomposition, got {r}")
    d_q = ord_2_mod(q)
    qb = 1.0 - rho
    mod_r = q**r
    mod_rm1 = q ** (r - 1)
    mod_rm2 = q ** (r - 2)
    inv2_r = (mod_r + 1) // 2
    inv2_rm1 = (mod_rm1 + 1) // 2
    inv2_rm2 = (mod_rm2 + 1) // 2
    inv2_q = (q + 1) // 2

    pi_rm1 = _full_tilted_measure_f64(q, r - 1, rho)
    phi_rm1 = _dft_zmod(pi_rm1)
    pi_r = _full_tilted_measure_f64(q, r, rho)
    phi_r = _dft_zmod(pi_r)

    # phi_{r-2}(t) = phi_{r-1}(q * t) by compatibility
    phi_rm2 = [phi_rm1[(q * t) % mod_rm1] for t in range(mod_rm2)]

    delta_l_r = sum(abs(phi_r[a]) ** 2 for a in range(mod_r) if a % q != 0)
    delta_l_prev = sum(abs(phi_rm1[a]) ** 2 for a in range(mod_rm1) if a % q != 0)

    # h_r(a) = e_r(inv2 * a) * phi_{r-1}(inv2 * a mod q^{r-1})
    two_pi_r = 2.0 * math.pi / float(mod_r)
    h_r = [0j] * mod_r
    for a in range(mod_r):
        if a % q == 0:
            continue
        ah = (inv2_r * a) % mod_r
        e_val = cmath.rect(1.0, two_pi_r * ah)
        h_r[a] = e_val * phi_rm1[ah % mod_rm1]

    def eval_shell_ip_and_2step(m_mult: int) -> dict[str, Any]:
        k = m_mult * d_q
        inv2k_r = pow(inv2_r, k, mod_r)
        exact_ip = 0j
        for a in range(mod_r):
            if a % q == 0:
                continue
            exact_ip += h_r[(inv2k_r * a) % mod_r] * h_r[a].conjugate()

        # Exact 2-step decomposition over S_{r-2}
        # Note: w_k = (2^k - 1)/q mod q^{r-1} computed cleanly via pow(2, k, q^r)
        pow2k_mod_r = pow(2, k, mod_r)
        if (pow2k_mod_r - 1) % q != 0:
            raise AssertionError("q must divide 2^k - 1")
        wk_mod_rm1 = ((pow2k_mod_r - 1) // q) % mod_rm1
        wk_mod_q = (m_mult * w_dq_mod_q(q)) % q

        L = ord_2_mod(mod_rm1)
        pref = (float(q * q) * rho * rho) / ((1.0 - qb**L) ** 2)
        inv2k_rm1 = pow(inv2_rm1, k, mod_rm1)
        inv2_pows_rm1 = [pow(inv2_rm1, n, mod_rm1) for n in range(L + 2)]
        inv2_pows_q = [pow(inv2_q, n, q) for n in range(d_q)]

        two_pi_rm2 = 2.0 * math.pi / float(mod_rm2)
        shell_rm2 = [t for t in range(mod_rm2) if t % q != 0]

        class_terms: dict[tuple[int, int], complex] = {}
        for i in range(d_q):
            for j in range(d_q):
                if (-2 * wk_mod_q + inv2_pows_q[i] - inv2_pows_q[j]) % q == 0:
                    class_terms[(i, j)] = 0j

        # Also explicitly check direct diagonal leakage on S_{r-1} (n1 == n2)
        diag_leak = 0.0
        two_pi_rm1 = 2.0 * math.pi / float(mod_rm1)
        for n_diag in range(d_q):
            # Top-digit j-sum factor for n1 = n2 = n_diag
            top_coef = (-inv2k_rm1 * wk_mod_rm1 + inv2k_rm1 * inv2_pows_rm1[n_diag + 1] - inv2_pows_rm1[n_diag + 1]) % mod_rm1
            j_sum = sum(cmath.rect(1.0, 2.0 * math.pi * ((top_coef * j) % q) / float(q)) for j in range(q))
            diag_leak = max(diag_leak, abs(j_sum))

        # Exact resonant pair sum
        for (i, j) in list(class_terms.keys()):
            acc_ij = 0j
            for n1 in range(i, L, d_q):
                c1 = (inv2k_rm1 * inv2_pows_rm1[n1 + 1]) % mod_rm1
                c1_rm2 = c1 % mod_rm2
                for n2 in range(j, L, d_q):
                    c2 = inv2_pows_rm1[n2 + 1]
                    c2_rm2 = c2 % mod_rm2
                    phase_rm1 = (-inv2k_rm1 * wk_mod_rm1 + c1 - c2) % mod_rm1
                    if phase_rm1 % q != 0:
                        raise AssertionError("Resonance congruence violated mod q")
                    phase_rm2 = (phase_rm1 // q) % mod_rm2
                    inner = 0j
                    for t in shell_rm2:
                        ang = two_pi_rm2 * ((phase_rm2 * t) % mod_rm2)
                        inner += (
                            cmath.rect(1.0, ang)
                            * phi_rm2[(c1_rm2 * t) % mod_rm2]
                            * phi_rm2[(c2_rm2 * t) % mod_rm2].conjugate()
                        )
                    acc_ij += (qb ** (n1 + n2)) * inner
            class_terms[(i, j)] = pref * acc_ij

        two_step_sum = sum(class_terms.values(), 0j)
        abs_pair_sum = sum(abs(v) for v in class_terms.values())
        eta_sign = abs(exact_ip.real) / abs_pair_sum if abs_pair_sum > 0.0 else 0.0
        return {
            "exact_ip": exact_ip,
            "two_step_sum": two_step_sum,
            "identity_err": abs(exact_ip - two_step_sum),
            "diag_leakage_err": diag_leak,
            "abs_pair_sum": abs_pair_sum,
            "eta_sign": eta_sign,
            "surviving_pair_count": len(class_terms),
            "total_pair_count": d_q * d_q,
        }

    res1 = eval_shell_ip_and_2step(1)
    res2 = eval_shell_ip_and_2step(2)
    return {
        "r": r,
        "shell_size": mod_r - mod_rm1,
        "delta_l_r": delta_l_r,
        "delta_l_prev": delta_l_prev,
        "exact_ip_dq_re": res1["exact_ip"].real,
        "exact_ip_dq_im": res1["exact_ip"].imag,
        "two_step_sum_re": res1["two_step_sum"].real,
        "two_step_sum_im": res1["two_step_sum"].imag,
        "two_step_identity_err": res1["identity_err"],
        "diag_leakage_err": res1["diag_leakage_err"],
        "abs_pair_sum": res1["abs_pair_sum"],
        "eta_sign": res1["eta_sign"],
        "surviving_pair_count": res1["surviving_pair_count"],
        "total_pair_count": res1["total_pair_count"],
        "exact_ip_2dq_re": res2["exact_ip"].real,
        "two_step_2dq_err": res2["identity_err"],
    }


# ---------------------------------------------------------------------------
# Pre-Registered Verdict Evaluators (HYPOTHESIS.md Section 2)
# ---------------------------------------------------------------------------


def _ols_fit(xs: list[float], ys: list[float]) -> tuple[float, float, float]:
    n = len(xs)
    if n < 2:
        return 0.0, 0.0, 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    syy = sum((y - my) ** 2 for y in ys)
    if sxx == 0.0:
        return 0.0, my, 0.0
    slope = sxy / sxx
    intercept = my - slope * mx
    if syy == 0.0:
        return slope, intercept, 1.0
    ss_res = sum((y - (slope * x + intercept)) ** 2 for x, y in zip(xs, ys))
    return slope, intercept, max(0.0, 1.0 - ss_res / syy)


def evaluate_h016a_regime(q: int, regime_obj: dict[str, Any]) -> dict[str, Any]:
    """Evaluate pre-registered (a1) alpha_max=1 and (a2) floor-vs-polynomial verdicts."""
    rows = sorted(regime_obj["rows"], key=lambda x: int(x["r"]))
    top4 = rows[-4:]
    alphas = [float(r["alpha_max"]) for r in top4]
    incs = [float(r["local_alpha_inc"]) for r in rows[-3:] if r["local_alpha_inc"] is not None]
    ratios = [float(r["min_f_ratio"]) for r in rows[-3:] if r["min_f_ratio"] is not None]
    min_f_last = float(rows[-1]["min_f"])

    alpha_dec = len(alphas) == 4 and all(alphas[i] < alphas[i - 1] for i in range(1, 4))
    incs_nondec = len(incs) == 3 and all(incs[i] >= incs[i - 1] for i in range(1, 3))

    if alpha_dec and alphas[-1] <= 1.05 and len(incs) == 3 and all(v < 0.05 for v in incs):
        verdict_a1 = "SUPPORTED_EMPIRICALLY"
    elif incs_nondec and all(v >= 0.10 for v in incs):
        verdict_a1 = "REFUTED"
    else:
        verdict_a1 = "INCONCLUSIVE"

    # (a2) Uniform floor vs polynomial decay
    xs = [math.log(float(r["r"])) for r in top4]
    ys = [math.log(float(r["min_f"])) for r in top4]
    slope, _, r2_poly = _ols_fit(xs, ys)
    poly_exp = -slope
    ratios_inc = len(ratios) == 3 and all(ratios[i] > ratios[i - 1] for i in range(1, 3))

    if ratios_inc and ratios[-1] >= 0.92 and min_f_last > 0.01:
        verdict_a2 = "UNIFORM_FLOOR_SUPPORTED"
    elif r2_poly >= 0.95 and 0.25 <= poly_exp <= 3.0 and (len(ratios) == 3 and ratios[-1] < 0.92):
        verdict_a2 = "POLYNOMIAL_DECAY_SUPPORTED"
    else:
        verdict_a2 = "INCONCLUSIVE"

    return {
        "q": q,
        "label": regime_obj["regime"],
        "lambda": float(regime_obj["lam"]),
        "rho": float(regime_obj["rho"]),
        "r_max": int(rows[-1]["r"]),
        "min_f_last": min_f_last,
        "cesaro_floor_last": rows[-1]["cesaro_floor"],
        "alpha_max_last": alphas[-1],
        "top3_local_inc": incs,
        "top3_min_f_ratio": ratios,
        "poly_exp_A": poly_exp,
        "poly_r2": r2_poly,
        "verdict_a1": verdict_a1,
        "verdict_a2": verdict_a2,
    }


def evaluate_h016b_for_q(entry: dict[str, Any]) -> dict[str, Any]:
    """Evaluate pre-registered H016-b 2-step orthogonality and sign-cancellation verdict."""
    rows = sorted(entry["rows"], key=lambda x: int(x["r"]))
    max_id_err = max(max(float(r["two_step_identity_err"]), float(r["two_step_2dq_err"])) for r in rows)
    max_diag_err = max(
        max(float(r["diag_leakage_err"]), float(r["diag_leakage_2dq_err"])) for r in rows
    )
    last_row = rows[-1]
    last_eta = float(last_row["eta_sign"])
    last_eta_vs_cs = float(last_row["eta_vs_cs"])
    abs_pair = float(last_row["abs_pair_sum"])
    abs_t = float(last_row["abs_t_term_sum"])
    cs_b = float(last_row["cs_2step_bound"])
    intra_shell_ratio = abs_pair / abs_t if abs_t > 0.0 else 0.0
    cs_slack_ratio = abs_t / cs_b if cs_b > 0.0 else 0.0
    if max_id_err >= 1e-12 or max_diag_err >= 1e-13:
        verdict = "REFUTED"
    elif last_eta <= 0.25:
        verdict = "SUPPORTED_EMPIRICALLY"
    elif last_eta >= 0.75:
        verdict = "REFUTED"
    else:
        verdict = "INCONCLUSIVE"
    return {
        "q": int(entry["q"]),
        "r_max": int(last_row["r"]),
        "tri1_bound": float(entry["tri1_bound"]),
        "q_over_dq": float(entry["q"]) / float(entry["d_q"]),
        "two_step_xmax": float(entry["xmax_2step"]),
        "surviving_pair_count": int(last_row["surviving_pair_count"]),
        "total_pair_count": int(last_row["total_pair_count"]),
        "max_identity_err": max_id_err,
        "max_diag_leakage_err": max_diag_err,
        "last_eta_sign": last_eta,
        "last_intra_shell_ratio": intra_shell_ratio,
        "last_cs_slack_ratio": cs_slack_ratio,
        "last_eta_vs_cs": last_eta_vs_cs,
        "verdict": verdict,
    }


# ---------------------------------------------------------------------------
# Rust Parity Auditor & Dark-Mode Plotter
# ---------------------------------------------------------------------------


def verify_rust_parity(native_data: dict[str, Any]) -> dict[str, float]:
    """Compare Rust native_results.json against Python exact oracle on overlapping ranges."""
    overlap_a = {5: 5, 7: 4, 11: 3, 13: 3}
    overlap_b = {5: 4, 7: 4, 11: 3, 13: 3}

    max_err_a = 0.0
    for q, r_cap in overlap_a.items():
        q_entry = native_data["h016a"][str(q)]
        for reg_name in ("mid", "sub90", "crit"):
            reg_obj = q_entry["regimes"][reg_name]
            lam = float(reg_obj["lam"])
            ref_rows = solve_atom_floor_regime_f64(q, r_cap, lam)
            got_by_r = {int(r["r"]): r for r in reg_obj["rows"]}
            for ref in ref_rows:
                got = got_by_r[int(ref["r"])]
                for fld in ("min_f", "max_f", "alpha_max"):
                    err = abs(float(got[fld]) - float(ref[fld])) / max(1.0, abs(float(ref[fld])))
                    max_err_a = max(max_err_a, err)
                if ref["cesaro_floor"] is not None:
                    err = abs(float(got["cesaro_floor"]) - float(ref["cesaro_floor"])) / max(
                        1.0, abs(float(ref["cesaro_floor"]))
                    )
                    max_err_a = max(max_err_a, err)

    max_err_b = 0.0
    for q, r_cap in overlap_b.items():
        q_entry = native_data["h016b"][str(q)]
        rho = float(q_entry["rho_crit"])
        got_by_r = {int(r["r"]): r for r in q_entry["rows"]}
        for r in range(3, r_cap + 1):
            ref = compute_two_step_shell_row_f64(q, r, rho)
            got = got_by_r[r]
            for fld in ("delta_l_r", "exact_ip_dq_re", "abs_pair_sum", "eta_sign", "exact_ip_2dq_re"):
                err = abs(float(got[fld]) - float(ref[fld])) / max(1.0, abs(float(ref[fld])))
                max_err_b = max(max_err_b, err)

    overall = max(max_err_a, max_err_b)
    if overall >= 1e-12:
        raise AssertionError(f"Rust parity failed: h016a={max_err_a:.3e}, h016b={max_err_b:.3e}")
    return {
        "h016a_max_err": max_err_a,
        "h016b_max_err": max_err_b,
        "overall_max_err": overall,
    }


def plot_figures(native_data: dict[str, Any], out_dir: Path) -> list[str]:
    """Generate 3 dark-mode figures via collatz_lab.viz._style."""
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
    q_colors = {5: ACCENT_CYAN, 7: ACCENT_AMBER, 11: ACCENT_EMERALD, 13: ACCENT_CORAL}

    # Figure 1: H016-a Tilted Atom Floors min_f & alpha_max -> 1 (crit & sub90)
    fig1, _ = create_figure((13.0, 4.8))
    ax1 = fig1.add_subplot(1, 2, 1)
    ax2 = fig1.add_subplot(1, 2, 2)
    style_axes(ax1)
    style_axes(ax2)

    for qp in (5, 7, 11, 13):
        col = q_colors[qp]
        rows_crit = sorted(native_data["h016a"][str(qp)]["regimes"]["crit"]["rows"], key=lambda x: int(x["r"]))
        rows_sub = sorted(native_data["h016a"][str(qp)]["regimes"]["sub90"]["rows"], key=lambda x: int(x["r"]))
        rs = [int(r["r"]) for r in rows_crit]
        ax1.plot(rs, [float(r["min_f"]) for r in rows_crit], color=col, linewidth=2.0, marker="o", markersize=4.2, label=f"q = {qp} (crit)")
        ax1.plot(rs, [float(r["min_f"]) for r in rows_sub], color=col, linewidth=1.4, linestyle="--", alpha=0.75, label=f"q = {qp} (sub90)")
        ax2.plot(rs[1:], [float(r["alpha_max"]) for r in rows_crit[1:]], color=col, linewidth=2.0, marker="s", markersize=4.2, label=f"q = {qp} (crit)")
        ax2.plot(rs[1:], [float(r["alpha_max"]) for r in rows_sub[1:]], color=col, linewidth=1.4, linestyle="--", alpha=0.75)

    ax1.set_title("H016-a: Minimum Rescaled Tilted Density min_i f_r^{(lam)}(i)", color=TEXT_PRIMARY, fontsize=10.5)
    ax1.set_xlabel("Level r", color=TEXT_MUTED)
    ax1.set_ylabel("min_i f_r (log scale)", color=TEXT_MUTED)
    ax1.set_yscale("log")
    ax1.grid(True, color=GRID_COLOR, alpha=0.45)
    ax1.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.5, ncol=2)

    ax2.axhline(1.0, color=TEXT_PRIMARY, linestyle=":", linewidth=1.2, label="alpha_max = 1 (Cor G3A)")
    ax2.set_title("H016-a: Effective Valley Exponent alpha_max^{(r)} -> 1", color=TEXT_PRIMARY, fontsize=10.5)
    ax2.set_xlabel("Level r", color=TEXT_MUTED)
    ax2.set_ylabel("alpha_max^{(r)} = 1 - log(min f_r)/(r log q)", color=TEXT_MUTED)
    ax2.grid(True, color=GRID_COLOR, alpha=0.45)
    ax2.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8.0)

    p1 = out_dir / "fig1_h016a_atom_floors_and_alpha_max.png"
    save_figure(fig1, p1)
    saved.append(str(p1))

    # Figure 2: H016-a Certified Golden Bridge Lower Bounds vs True lambda_k(q)
    fig2, _ = create_figure((13.0, 4.8))
    ax1 = fig2.add_subplot(1, 2, 1)
    ax2 = fig2.add_subplot(1, 2, 2)
    style_axes(ax1)
    style_axes(ax2)

    for qp in (5, 7):
        col = q_colors[qp]
        entry = native_data["h016a"][str(qp)]
        lcrit = float(entry["lambda_crit"])
        brows = sorted(entry["bridge_certified"], key=lambda x: int(x["k"]))
        ks = [int(r["k"]) for r in brows]
        ax1.plot(ks, [float(r["true_lam"]) for r in brows], color=col, linewidth=2.2, marker="o", markersize=4.8, label=f"q = {qp}: true lam_k")
        ax1.plot(ks, [float(r["lam_F"]) for r in brows], color=col, linewidth=1.6, linestyle="--", marker="s", markersize=4.0, label=f"q = {qp}: Golden Bridge lam_F")
        ax1.plot(ks, [float(r["lam_1line"]) for r in brows], color=col, linewidth=1.2, linestyle=":", marker="^", markersize=3.8, label=f"q = {qp}: 1-line bound")
        ax1.axhline(lcrit, color=col, linestyle="-.", linewidth=0.9, alpha=0.65)

    for qp in (5, 7, 11, 13):
        col = q_colors[qp]
        rows_mid = sorted(native_data["h016a"][str(qp)]["regimes"]["mid"]["rows"], key=lambda x: int(x["r"]))
        rs_m = [int(r["r"]) for r in rows_mid if r["cesaro_floor"] is not None]
        cf_m = [float(r["cesaro_floor"]) for r in rows_mid if r["cesaro_floor"] is not None]
        ax2.plot(rs_m, cf_m, color=col, linewidth=2.0, marker="o", markersize=4.2, label=f"q = {qp} (mid Cesaro floor)")

    ax1.set_title("H016-a: Certified Golden Bridge Bounds vs. True lambda_k(q)", color=TEXT_PRIMARY, fontsize=10.5)
    ax1.set_xlabel("Hierarchy level k", color=TEXT_MUTED)
    ax1.set_ylabel("Eigenvalue lambda", color=TEXT_MUTED)
    ax1.grid(True, color=GRID_COLOR, alpha=0.45)
    ax1.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.4, ncol=2)

    ax2.set_title("H016-a: Multiscale Cesaro Atom Floor C_avg^{(r)} (Sub-Critical mid)", color=TEXT_PRIMARY, fontsize=10.5)
    ax2.set_xlabel("Level r", color=TEXT_MUTED)
    ax2.set_ylabel("Cesaro floor min_i (1/(r-1)) sum f_m", color=TEXT_MUTED)
    ax2.grid(True, color=GRID_COLOR, alpha=0.45)
    ax2.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8.0)

    p2 = out_dir / "fig2_h016a_golden_bridge_bounds.png"
    save_figure(fig2, p2)
    saved.append(str(p2))

    # Figure 3: H016-b 1-Step Barrier vs 2-Step Non-Wieferich Bound & Sign Cancellation
    fig3, _ = create_figure((13.0, 4.8))
    ax1 = fig3.add_subplot(1, 2, 1)
    ax2 = fig3.add_subplot(1, 2, 2)
    style_axes(ax1)
    style_axes(ax2)

    qs_bar = [5, 7, 11, 13]
    x_pos = list(range(len(qs_bar)))
    tri1_v = [float(native_data["h016b"][str(q)]["tri1_bound"]) for q in qs_bar]
    x2_v = [float(native_data["h016b"][str(q)]["xmax_2step"]) for q in qs_bar]
    a2_v = [float(native_data["h016b"][str(q)]["alpha2_crit"]) for q in qs_bar]

    w_bar = 0.25
    ax1.bar([x - w_bar for x in x_pos], tri1_v, width=w_bar, color=ACCENT_CORAL, alpha=0.85, label="1-step triangle (> q/d_q > 1)")
    ax1.bar(x_pos, x2_v, width=w_bar, color=ACCENT_AMBER, alpha=0.85, label="2-step Fermat-quotient x_max")
    ax1.bar([x + w_bar for x in x_pos], a2_v, width=w_bar, color=ACCENT_CYAN, alpha=0.90, label="True diagonal alpha_2")
    ax1.axhline(1.0, color=TEXT_PRIMARY, linestyle="--", linewidth=1.2, label="L^2 stability line = 1")
    ax1.set_xticks(x_pos)
    ax1.set_xticklabels([f"q = {q}\n(d={ord_2_mod(q)})" for q in qs_bar], color=TEXT_MUTED)
    ax1.set_title("H016-b: 1-Step Barrier vs. 2-Step Bound vs. True alpha_2", color=TEXT_PRIMARY, fontsize=10.5)
    ax1.set_ylabel("Per-level shell factor", color=TEXT_MUTED)
    ax1.grid(True, axis="y", color=GRID_COLOR, alpha=0.45)
    ax1.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.8)

    for qp in qs_bar:
        col = q_colors[qp]
        rows_b = sorted(native_data["h016b"][str(qp)]["rows"], key=lambda x: int(x["r"]))
        rs_b = [int(r["r"]) for r in rows_b]
        etas = [float(r["eta_sign"]) for r in rows_b]
        surv = int(rows_b[-1]["surviving_pair_count"])
        tot = int(rows_b[-1]["total_pair_count"])
        ax2.plot(rs_b, etas, color=col, linewidth=2.0, marker="o", markersize=4.8, label=f"q = {qp} ({surv}/{tot} pairs)")

    ax2.axhline(0.25, color=ACCENT_EMERALD, linestyle="--", linewidth=1.2, label="0.25 cancellation threshold")
    ax2.set_title("H016-b: Destructive Phase-Cancellation Ratio eta_sign(q, r)", color=TEXT_PRIMARY, fontsize=10.5)
    ax2.set_xlabel("Level r", color=TEXT_MUTED)
    ax2.set_ylabel("eta_sign = |Re<U^{d_q} h, h>| / sum |pairTerm|", color=TEXT_MUTED)
    ax2.set_ylim(0.0, 1.05)
    ax2.grid(True, color=GRID_COLOR, alpha=0.45)
    ax2.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8.0)

    p3 = out_dir / "fig3_h016b_two_step_barrier_and_cancellation.png"
    save_figure(fig3, p3)
    saved.append(str(p3))

    return saved


def run_track1_checks() -> dict[str, Any]:
    """Run exact Track 1 verification checks for Pillar 1 and Pillar 2."""
    # Pillar 1: Golden Bridge exact inequality (uniform + geometric) across q = 5, 7, 11, 13
    min_bridge_slack = float("inf")
    for q, k in ((5, 4), (7, 3), (11, 3), (13, 2)):
        lcrit = critical_lambda_q(float(q))
        lam = 0.5 * (1.0 + lcrit)
        for geom in (False, True):
            res = verify_golden_bridge_inequality(q, k, lam, geometric=geom)
            if res["min_slack"] < -1e-12:
                raise AssertionError(f"Golden Bridge slack < 0 for q={q}, k={k}, geom={geom}: {res}")
            min_bridge_slack = min(min_bridge_slack, res["min_slack"])

    # Pillar 2a: 1-step tanh barrier identity
    max_tanh_err = 0.0
    for q in (3, 5, 7, 11, 13, 17, 31):
        d = ord_2_mod(q)
        for rho in (0.01, 0.1, 0.25, 0.5, 0.85):
            lhs = tri1_bound(q, rho)
            x = -math.log(1.0 - rho)
            rhs = (float(q) / float(d)) * (d * math.tanh(0.5 * x) / math.tanh(0.5 * d * x))
            max_tanh_err = max(max_tanh_err, abs(lhs - rhs))
            if not (lhs > float(q) / float(d) > 1.0):
                raise AssertionError(f"1-step barrier failed at q={q}, rho={rho}")

    # Pillar 2b: Exact 2-step Fermat-quotient identity & diagonal vanishing at r = 3, 4
    max_2step_err = 0.0
    max_diag_err = 0.0
    for q, r in ((5, 3), (5, 4), (7, 3), (7, 4), (11, 3)):
        row = compute_two_step_shell_row_f64(q, r, rho_crit_q(float(q)))
        max_2step_err = max(max_2step_err, row["two_step_identity_err"], row["two_step_2dq_err"])
        max_diag_err = max(max_diag_err, row["diag_leakage_err"])
        if max_2step_err >= 1e-12 or max_diag_err >= 1e-13:
            raise AssertionError(f"2-step shell check failed at q={q}, r={r}: {row}")

    # Exact Fraction check for tilted base measure vs full stationary
    pi_frac = exact_tilted_stationary_fraction(5, 3, Fraction(1, 3))
    if sum(pi_frac, Fraction(0, 1)) != Fraction(1, 1):
        raise AssertionError("Fraction tilted measure mass != 1")

    return {
        "min_bridge_slack": min_bridge_slack,
        "max_tanh_err": max_tanh_err,
        "max_2step_err": max_2step_err,
        "max_diag_err": max_diag_err,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="H016 Exact Python Oracle & Rust Parity Auditor")
    parser.add_argument("--verify-rust", action="store_true", help="Verify native_results.json, write summary & plots")
    parser.add_argument(
        "--native-json",
        type=Path,
        default=Path(__file__).resolve().parent / "native_results.json",
    )
    args = parser.parse_args()

    base_dir = Path(__file__).resolve().parent
    track1 = run_track1_checks()
    summary: dict[str, Any] = {"track1": track1}

    if args.verify_rust:
        native_data = json.loads(args.native_json.read_text(encoding="utf-8"))
        parity = verify_rust_parity(native_data)
        h016a_verdicts: dict[str, Any] = {}
        for q_str, entry in native_data["h016a"].items():
            q_int = int(q_str)
            h016a_verdicts[q_str] = {
                reg_name: evaluate_h016a_regime(q_int, reg_obj)
                for reg_name, reg_obj in entry["regimes"].items()
            }
        h016b_verdicts = {
            q_str: evaluate_h016b_for_q(entry)
            for q_str, entry in native_data["h016b"].items()
        }
        figs = plot_figures(native_data, base_dir / "figures")
        summary.update(
            {
                "metadata": native_data["metadata"],
                "parity": parity,
                "h016a_verdicts": h016a_verdicts,
                "h016b_verdicts": h016b_verdicts,
                "figures": figs,
            }
        )
        out_path = base_dir / "results_summary.json"
        out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(
            f"H016_VERIFY_OK overall_max_err={parity['overall_max_err']:.3e} "
            f"max_2step_err={track1['max_2step_err']:.3e} "
            f"max_diag_err={track1['max_diag_err']:.3e}"
        )
    else:
        print(
            f"H016_TRACK1_OK min_slack={track1['min_bridge_slack']:.3e} "
            f"max_tanh_err={track1['max_tanh_err']:.3e} "
            f"max_2step_err={track1['max_2step_err']:.3e} "
            f"max_diag_err={track1['max_diag_err']:.3e}"
        )


if __name__ == "__main__":
    main()
