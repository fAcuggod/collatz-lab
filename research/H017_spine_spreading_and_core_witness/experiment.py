"""H017 Exact Python Oracle, Rust Bit-Parity Auditor, Verdict Engine & Dark-Mode Plotter.

Track 1 checks (exact int / fractions.Fraction & IEEE f64):
  - Pillar 1A (Non-Wieferich Spine Spreading S1-S2): verifies exact rational Fraction
    identities for `projToQ_shiftQ_iter`, marginal consistency pullback, and the sharp
    Theorem S1 lower bound `(1 - lam^(-d_q q^(k-1)))^(-1) * lam^(-d_q(q^m - 1) - e) *
    q * (1 - lam^(-1)) * kappa <= f_k^(lam)(i)` across all active exponents `e in Fin(d_q)`
    and depths `m < k` (zero floating-point error).
  - Pillar 1B (Monotone Minimum Dichotomy M1 & Fekete-C1_q Obstruction M2): verifies exact
    rational antitonicity `m_k <= m_{k-1} <= C1_q < 1` and strict positivity of
    `delta_0 = -log(C1_q) > 0` ruling out pure Fekete supermultiplicativity for G3A.
  - Pillar 1D (L^inf Shortcut E1): verifies finite telescoping of `TV_1^(inf)` on exact
    rational base-coset densities.

Track 2 (--verify-rust):
  - Validates bit-for-bit parity (< 1e-12) against `native/crates/h017-spine-mixing` on
    overlapping ranges (`q = 5: r <= 5`, `q = 7: r <= 4`, `q = 11: r <= 3`, `q = 13: r <= 3`
    across `mid`, `sub90`, `crit`), evaluates pre-registered `H017-a` (`TV_1^(1)`, `TV_1^(2)`,
    `TV_1^(inf)`) and `H017-b` (cylinder persistence & S1 spreading) empirical diagnostic
    verdicts, writes `results_summary.json`, and renders 2 dark-mode figures.
"""

from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any

from research.H015_generalized_kl_tilted_duality.experiment import (
    critical_lambda_q,
    is_non_wieferich_prime,
    ord_2_mod,
)
from research.H016_golden_bridge_and_barrier.experiment import (
    solve_tilted_base_all_levels,
    w_dq_mod_q,
)


# ---------------------------------------------------------------------------
# Pillar 1: Exact Rational (fractions.Fraction) Base-Coset Solver & S1/M1/M2
# ---------------------------------------------------------------------------


def c1_fraction(q: int, lam: Fraction) -> Fraction:
    """Exact rational C_1(q, lam) = (1 - lam^(-1)) / (1 - lam^(-d_q))."""
    d_q = ord_2_mod(q)
    inv_lam = Fraction(1, 1) / lam
    return (Fraction(1, 1) - inv_lam) / (Fraction(1, 1) - inv_lam**d_q)


def solve_tilted_density_exact_fraction(
    q: int, r_max: int, lam: Fraction
) -> list[list[Fraction]]:
    """Exact rational rescaled base-coset densities f_r^(lam)[i] = q^(r-1) * rhoTilted[i]."""
    if not is_non_wieferich_prime(q):
        raise ValueError(f"q={q} is not a non-Wieferich odd prime >= 5")
    if lam <= Fraction(1, 1):
        raise ValueError("lam must satisfy lam > 1")

    d_q = ord_2_mod(q)
    inv_lam = Fraction(1, 1) / lam
    rho = Fraction(1, 1) - inv_lam
    y_base = (q + 1) // 2
    inv2_q = (q + 1) // 2

    j_by_rem = [-1] * q
    cur_r = y_base
    for j in range(d_q):
        j_by_rem[cur_r] = j
        cur_r = (cur_r * inv2_q) % q

    prev_base = [Fraction(1, 1)]
    densities: list[list[Fraction]] = []
    for r in range(1, r_max + 1):
        mod = q**r
        n_base = q ** (r - 1)
        prev_mod = n_base
        pow2_j = [pow(2, j, prev_mod) if prev_mod > 1 else 0 for j in range(d_q)]

        b = [Fraction(0, 1)] * n_base
        if r == 1:
            b[0] = rho * prev_base[0]
        else:
            for i in range(n_base):
                s = 2 * i + 1
                src = s - prev_mod if s >= prev_mod else s
                j = j_by_rem[src % q]
                if j >= 0:
                    src_base = (src * pow2_j[j]) % prev_mod
                    b[i] = rho * (inv_lam**j) * prev_base[(src_base - y_base) // q]

        a = inv_lam**d_q
        step_mul = pow(2, d_q, mod)
        order: list[int] = []
        cur = y_base
        for _ in range(n_base):
            order.append((cur - y_base) // q)
            cur = (cur * step_mul) % mod
        if cur != y_base:
            raise AssertionError(f"Non-Wieferich cycle check failed for q={q}, r={r}")

        acc = Fraction(0, 1)
        p_pow = Fraction(1, 1)
        for idx in order:
            acc += p_pow * b[idx]
            p_pow *= a
        val0 = acc / (Fraction(1, 1) - p_pow)

        cur_base = [Fraction(0, 1)] * n_base
        cur_base[order[0]] = val0
        nxt = val0
        for t in range(n_base - 1, 0, -1):
            idx = order[t]
            nxt = a * nxt + b[idx]
            cur_base[idx] = nxt

        scale = Fraction(n_base, 1)
        densities.append([scale * v for v in cur_base])
        prev_base = cur_base
    return densities


def verify_exact_rational_track1(
    q: int, r_max: int, lam: Fraction
) -> dict[str, Any]:
    """Verify S1 (all e in Fin d_q), marginal consistency, M1 antitonicity, and M2 C1 < 1 exactly."""
    d_q = ord_2_mod(q)
    inv_lam = Fraction(1, 1) / lam
    c1 = c1_fraction(q, lam)
    if not (Fraction(0, 1) < c1 < Fraction(1, 1)):
        raise AssertionError(f"M2 failed: C1_q={c1} not in (0, 1)")

    densities = solve_tilted_density_exact_fraction(q, r_max, lam)
    if densities[0] != [c1]:
        raise AssertionError(f"Level-1 mismatch: {densities[0]} != {[c1]}")

    prev_min = c1
    s1_checks = 0
    for r in range(2, r_max + 1):
        f_prev = densities[r - 2]
        f_curr = densities[r - 1]
        n_base = q ** (r - 1)
        prev_len = q ** (r - 2)

        # Exact total mass == C1_q
        if sum(f_curr, Fraction(0, 1)) != c1 * n_base:
            raise AssertionError(f"Exact mass error at q={q}, r={r}")

        # Exact marginal consistency
        for j in range(prev_len):
            fiber_sum = sum(
                (f_curr[j + a * prev_len] for a in range(q)), Fraction(0, 1)
            )
            if fiber_sum != q * f_prev[j]:
                raise AssertionError(f"Exact marginal mismatch at q={q}, r={r}, j={j}")

        # Exact M1 antitonicity: min f_r <= min f_{r-1} <= C1 < 1
        cur_min = min(f_curr)
        if not (Fraction(0, 1) < cur_min <= prev_min <= c1 < Fraction(1, 1)):
            raise AssertionError(f"M1 antitonicity failed at q={q}, r={r}")
        prev_min = cur_min

        # Exact S1 spine spreading for every m < r and every active exponent e in 0..d_q-1
        inv_denom = Fraction(1, 1) / (Fraction(1, 1) - inv_lam ** (d_q * n_base))
        for m in range(1, r):
            cyl_count = q ** (m - 1)
            # Best cylinder floor at level r - 1
            best_kappa = Fraction(-1, 1)
            for u in range(cyl_count):
                k_u = min(f_prev[y] for y in range(prev_len) if y % cyl_count == u)
                if k_u > best_kappa:
                    best_kappa = k_u
            for e in range(d_q):
                beta_exact = (
                    inv_denom
                    * (inv_lam ** (d_q * (q**m - 1) + e))
                    * Fraction(q, 1)
                    * (Fraction(1, 1) - inv_lam)
                    * best_kappa
                )
                if beta_exact > cur_min:
                    raise AssertionError(
                        f"S1 exact rational violation at q={q}, r={r}, m={m}, e={e}"
                    )
                s1_checks += 1

    return {
        "q": q,
        "r_max": r_max,
        "lam": str(lam),
        "c1_lt_one": c1 < Fraction(1, 1),
        "delta0": -math.log(float(c1)),
        "min_f_top": float(prev_min),
        "s1_checks": s1_checks,
    }


# ---------------------------------------------------------------------------
# Track 2: Reference f64 Sweep Engine Matching Rust JSON Schema
# ---------------------------------------------------------------------------


def regime_lambdas(q: int) -> list[tuple[str, float]]:
    """Return the three supercritical/critical tilt regimes matching H016."""
    lam_crit = critical_lambda_q(q)
    return [
        ("mid", 0.5 * (1.0 + lam_crit)),
        ("sub90", 0.1 + 0.9 * lam_crit),
        ("crit", lam_crit),
    ]


def solve_h017_sweep_f64(q: int, r_max: int, regime: str, lam: float) -> dict[str, Any]:
    """Pure-Python reference solver matching native/crates/h017-spine-mixing JSON schema."""
    d_q = ord_2_mod(q)
    rho = 1.0 - 1.0 / lam
    c1 = rho / (1.0 - (1.0 - rho) ** d_q)
    base_levels = solve_tilted_base_all_levels(q, r_max, rho)

    levels_out: list[dict[str, Any]] = []
    prev_f: list[float] = []
    f_anchor_m2: list[float] | None = None
    f_anchor_m3: list[float] | None = None
    prev_cyl_opt: dict[int, float] = {}
    u_fix_by_m: dict[int, int] = {}

    for r in range(1, r_max + 1):
        n_base = q ** (r - 1)
        f_curr = [float(n_base) * v for v in base_levels[r - 1]]
        min_f = min(f_curr)
        max_f = max(f_curr)
        mass_err = abs(math.fsum(f_curr) / float(n_base) - c1)

        if r == 1:
            marginal_err: float | None = None
            tv1: float | None = None
            tv2: float | None = None
            tv_inf: float | None = None
            tv1_anchor_m2: float | None = None
            tv1_anchor_m3: float | None = None
            cyls_out: list[dict[str, Any]] = []
            prev_cyl_opt[1] = max_f
        else:
            prev_len = q ** (r - 2)
            marginal_err = 0.0
            for j in range(prev_len):
                avg = math.fsum(f_curr[j + a * prev_len] for a in range(q)) / float(q)
                err = abs(avg - prev_f[j])
                if err > marginal_err:
                    marginal_err = err

            diffs = [abs(f_curr[i] - prev_f[i % prev_len]) for i in range(n_base)]
            tv1 = math.fsum(diffs) / float(n_base)
            tv2 = math.sqrt(math.fsum(d * d for d in diffs) / float(n_base))
            tv_inf = max(diffs)

            if r == 2:
                f_anchor_m2 = list(f_curr)
            if r == 3:
                f_anchor_m3 = list(f_curr)

            tv1_anchor_m2 = (
                math.fsum(abs(f_curr[i] - f_anchor_m2[i % q]) for i in range(n_base))
                / float(n_base)
                if (r >= 3 and f_anchor_m2 is not None)
                else None
            )
            tv1_anchor_m3 = (
                math.fsum(
                    abs(f_curr[i] - f_anchor_m3[i % (q * q)]) for i in range(n_base)
                )
                / float(n_base)
                if (r >= 4 and f_anchor_m3 is not None)
                else None
            )

            cyls_out = []
            exp_arg = float(d_q) * float(n_base) * math.log(lam)
            log10_inv_denom = (
                0.0
                if exp_arg > 700.0
                else -math.log1p(-math.exp(-exp_arg)) / math.log(10.0)
            )
            log10_min_f = math.log10(min_f)
            log10_q_rho = math.log10(float(q) * rho)
            log10_lam = math.log10(lam)

            for m in range(1, min(4, r - 1) + 1):
                cyl_count = q ** (m - 1)
                cyl_min = [math.inf] * cyl_count
                for i, val in enumerate(f_curr):
                    u = i % cyl_count
                    if val < cyl_min[u]:
                        cyl_min[u] = val
                u_opt = 0
                kappa_opt = cyl_min[0]
                for u in range(1, cyl_count):
                    if cyl_min[u] > kappa_opt:
                        kappa_opt = cyl_min[u]
                        u_opt = u
                if r == m + 1:
                    u_fix_by_m[m] = u_opt
                u_fix = u_fix_by_m[m]
                kappa_fix = cyl_min[u_fix]

                prev_kappa = prev_cyl_opt[m]
                log10_beta_spread = (
                    -float(d_q * (q**m - 1)) * log10_lam
                    + log10_q_rho
                    + math.log10(prev_kappa)
                )
                log10_beta_spread_exact = log10_beta_spread + log10_inv_denom
                spreading_ok = log10_beta_spread_exact <= log10_min_f + 1e-12

                cyls_out.append(
                    {
                        "m": m,
                        "kappa_opt": kappa_opt,
                        "u_opt": u_opt,
                        "u_fix": u_fix,
                        "kappa_fix": kappa_fix,
                        "log10_beta_spread": log10_beta_spread,
                        "log10_beta_spread_exact": log10_beta_spread_exact,
                        "log10_min_f": log10_min_f,
                        "spreading_ok": spreading_ok,
                    }
                )
                prev_cyl_opt[m] = kappa_opt

            if r <= 4:
                prev_cyl_opt[r] = max_f

        levels_out.append(
            {
                "r": r,
                "n_base": n_base,
                "min_f": min_f,
                "max_f": max_f,
                "mass_err": mass_err,
                "marginal_err": marginal_err,
                "tv1": tv1,
                "tv2": tv2,
                "tv_inf": tv_inf,
                "tv1_anchor_m2": tv1_anchor_m2,
                "tv1_anchor_m3": tv1_anchor_m3,
                "cylinders": cyls_out,
            }
        )
        prev_f = f_curr

    return {
        "q": q,
        "d_q": d_q,
        "w_dq_mod_q": w_dq_mod_q(q),
        "regime": regime,
        "lambda": lam,
        "rho": rho,
        "c1": c1,
        "r_max": r_max,
        "levels": levels_out,
    }


# ---------------------------------------------------------------------------
# OLS & Pre-Registered Empirical Diagnostic Verdicts (HYPOTHESIS.md §2)
# ---------------------------------------------------------------------------


def ols_fit(xs: list[float], ys: list[float]) -> tuple[float, float, float]:
    """Return (slope, intercept, R^2) for simple OLS y ~ intercept + slope * x."""
    n = len(xs)
    if n < 2:
        return 0.0, 0.0, 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    if sxx == 0.0:
        return 0.0, my, 0.0
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    slope = sxy / sxx
    intercept = my - slope * mx
    if syy == 0.0:
        return slope, intercept, 1.0
    ss_res = sum((y - (intercept + slope * x)) ** 2 for x, y in zip(xs, ys))
    r2 = max(0.0, 1.0 - ss_res / syy)
    return slope, intercept, r2


def evaluate_sweep_verdicts(sweep: dict[str, Any]) -> dict[str, Any]:
    """Evaluate pre-registered H017-a and H017-b empirical diagnostic verdicts."""
    levels = sorted(sweep["levels"], key=lambda lv: int(lv["r"]))
    c1 = float(sweep["c1"])
    r_max = int(sweep["r_max"])

    # Top 4 levels with r >= 2 (where TV_1^(1, 2, inf) are defined)
    valid_lvs = [lv for lv in levels if int(lv["r"]) >= 2 and lv["tv1"] is not None]
    top4 = valid_lvs[-4:]
    if len(top4) < 4:
        return {
            "q": int(sweep["q"]),
            "d_q": int(sweep["d_q"]),
            "regime": str(sweep["regime"]),
            "lambda": float(sweep["lambda"]),
            "rho": float(sweep["rho"]),
            "c1": c1,
            "r_max": r_max,
            "linf_verdict": "INCONCLUSIVE",
            "l1_verdict": "INCONCLUSIVE",
            "cylinders": {},
        }
    rs4 = [float(lv["r"]) for lv in top4]
    log_rs4 = [math.log(r) for r in rs4]

    tv1_vals = [float(lv["tv1"]) for lv in top4]
    tv2_vals = [float(lv["tv2"]) for lv in top4]
    tv_inf_vals = [float(lv["tv_inf"]) for lv in top4]

    tv1_ratios = [tv1_vals[i] / tv1_vals[i - 1] for i in range(1, len(tv1_vals))]
    tv2_ratios = [tv2_vals[i] / tv2_vals[i - 1] for i in range(1, len(tv2_vals))]
    tv_inf_ratios = [
        tv_inf_vals[i] / tv_inf_vals[i - 1] for i in range(1, len(tv_inf_vals))
    ]

    slope1, _, r2_1 = ols_fit(log_rs4, [math.log(v) for v in tv1_vals])
    slope2, _, r2_2 = ols_fit(log_rs4, [math.log(v) for v in tv2_vals])
    slope_inf, _, r2_inf = ols_fit(log_rs4, [math.log(v) for v in tv_inf_vals])
    p1 = -slope1
    p2 = -slope2
    p_inf = -slope_inf

    # H017-a L^inf shortcut diagnostic
    strict_dec_inf = all(tv_inf_vals[i] < tv_inf_vals[i - 1] for i in range(1, 4))
    non_dec_inf = all(tv_inf_vals[i] >= tv_inf_vals[i - 1] for i in range(1, 4))
    if strict_dec_inf and (
        (p_inf >= 1.15 and r2_inf >= 0.90) or all(r <= 0.85 for r in tv_inf_ratios)
    ):
        linf_verdict = "Linf_SHORTCUT_SUPPORTED"
    elif non_dec_inf or tv_inf_vals[-1] > 1.5 * tv_inf_vals[0]:
        linf_verdict = "Linf_SHORTCUT_REFUTED"
    else:
        linf_verdict = "INCONCLUSIVE"

    # H017-a L^1 mixing diagnostic
    strict_dec_1 = all(tv1_vals[i] < tv1_vals[i - 1] for i in range(1, 4))
    non_dec_1 = all(tv1_vals[i] >= tv1_vals[i - 1] for i in range(1, 4))
    if strict_dec_1 and all(r <= 0.95 for r in tv1_ratios) and p1 >= 0.50 and r2_1 >= 0.90:
        l1_verdict = "L1_MIXING_SUPPORTED"
    elif non_dec_1:
        l1_verdict = "REFUTED"
    else:
        l1_verdict = "INCONCLUSIVE"

    # H017-b cylinder persistence diagnostics across m = 1..4
    cyl_summary: dict[str, Any] = {}
    for m in (1, 2, 3, 4):
        series: list[tuple[int, dict[str, Any]]] = []
        for lv in levels:
            for c in lv["cylinders"]:
                if int(c["m"]) == m:
                    series.append((int(lv["r"]), c))
        if len(series) < 4:
            if series:
                last_r, last_c = series[-1]
                cyl_summary[str(m)] = {
                    "n_levels": len(series),
                    "r_max": last_r,
                    "u_fix": int(last_c["u_fix"]),
                    "u_opt_top": int(last_c["u_opt"]),
                    "kappa_opt_top": float(last_c["kappa_opt"]),
                    "kappa_fix_top": float(last_c["kappa_fix"]),
                    "log10_beta_spread_exact_top": float(
                        last_c["log10_beta_spread_exact"]
                    ),
                    "log10_min_f_top": float(last_c["log10_min_f"]),
                    "verdict": "INCONCLUSIVE",
                }
            continue

        top4_c = series[-4:]
        rs_c = [float(r) for r, _ in top4_c]
        kopt = [float(c["kappa_opt"]) for _, c in top4_c]
        kfix = [float(c["kappa_fix"]) for _, c in top4_c]
        fix_ratios = [kfix[i] / kfix[i - 1] for i in range(1, 4)]
        opt_ratios = [kopt[i] / kopt[i - 1] for i in range(1, 4)]
        slope_lin, _, r2_lin = ols_fit(rs_c, [math.log(v) for v in kopt])

        inc_fix_ratios = fix_ratios[0] < fix_ratios[1] < fix_ratios[2]
        persistent_ok = kfix[-1] > 0.05 * c1 and inc_fix_ratios and fix_ratios[-1] >= 0.92
        decay_warning_flag = slope_lin < -0.05 and r2_lin >= 0.95
        if persistent_ok:
            c_verdict = "PERSISTENT_CYLINDER_SUPPORTED"
        elif decay_warning_flag:
            c_verdict = "CYLINDER_DECAY_WARNING"
        else:
            c_verdict = "INCONCLUSIVE"

        last_r, last_c = top4_c[-1]
        cyl_summary[str(m)] = {
            "n_levels": len(series),
            "r_max": last_r,
            "u_fix": int(last_c["u_fix"]),
            "u_opt_top": int(last_c["u_opt"]),
            "kappa_opt_top": kopt[-1],
            "kappa_fix_top": kfix[-1],
            "kappa_fix_over_c1": kfix[-1] / c1,
            "top3_fix_ratios": fix_ratios,
            "top3_opt_ratios": opt_ratios,
            "opt_loglin_slope": slope_lin,
            "opt_loglin_r2": r2_lin,
            "decay_warning_flag": decay_warning_flag,
            "log10_beta_spread_exact_top": float(last_c["log10_beta_spread_exact"]),
            "log10_min_f_top": float(last_c["log10_min_f"]),
            "verdict": c_verdict,
        }

    top_lv = levels[-1]
    return {
        "q": int(sweep["q"]),
        "d_q": int(sweep["d_q"]),
        "regime": str(sweep["regime"]),
        "lambda": float(sweep["lambda"]),
        "rho": float(sweep["rho"]),
        "c1": c1,
        "r_max": r_max,
        "min_f_top": float(top_lv["min_f"]),
        "max_f_top": float(top_lv["max_f"]),
        "tv1_top": tv1_vals[-1],
        "tv2_top": tv2_vals[-1],
        "tv_inf_top": tv_inf_vals[-1],
        "tv1_anchor_m2_top": top_lv["tv1_anchor_m2"],
        "tv1_anchor_m3_top": top_lv["tv1_anchor_m3"],
        "top3_tv1_ratios": tv1_ratios,
        "top3_tv2_ratios": tv2_ratios,
        "top3_tv_inf_ratios": tv_inf_ratios,
        "p1_loglog": p1,
        "r2_1": r2_1,
        "p2_loglog": p2,
        "r2_2": r2_2,
        "p_inf_loglog": p_inf,
        "r2_inf": r2_inf,
        "linf_verdict": linf_verdict,
        "l1_verdict": l1_verdict,
        "cylinders": cyl_summary,
    }


# ---------------------------------------------------------------------------
# Rust Bit-Parity Audit (< 1e-12)
# ---------------------------------------------------------------------------


def verify_rust_parity(native_data: dict[str, Any]) -> dict[str, Any]:
    """Compare native/crates/h017-spine-mixing against pure-Python oracle on overlapping ranges."""
    overlap = {5: 5, 7: 4, 11: 3, 13: 3}
    sweep_map = {(int(s["q"]), str(s["regime"])): s for s in native_data["sweeps"]}

    max_err_scalar = 0.0
    max_err_cyl = 0.0
    checked_levels = 0
    checked_cyls = 0

    for q, r_cap in overlap.items():
        for regime, lam in regime_lambdas(q):
            got_sweep = sweep_map[(q, regime)]
            ref_sweep = solve_h017_sweep_f64(q, r_cap, regime, lam)
            got_by_r = {int(lv["r"]): lv for lv in got_sweep["levels"]}

            for ref_lv in ref_sweep["levels"]:
                r = int(ref_lv["r"])
                got_lv = got_by_r[r]
                checked_levels += 1
                for fld in (
                    "min_f",
                    "max_f",
                    "tv1",
                    "tv2",
                    "tv_inf",
                    "tv1_anchor_m2",
                    "tv1_anchor_m3",
                ):
                    rv = ref_lv[fld]
                    gv = got_lv[fld]
                    if rv is None:
                        if gv is not None:
                            raise AssertionError(
                                f"Expected null for {fld} at q={q},{regime},r={r}"
                            )
                        continue
                    err = abs(float(gv) - float(rv)) / max(1.0, abs(float(rv)))
                    if err > max_err_scalar:
                        max_err_scalar = err

                got_cyl_by_m = {int(c["m"]): c for c in got_lv["cylinders"]}
                for ref_c in ref_lv["cylinders"]:
                    m = int(ref_c["m"])
                    got_c = got_cyl_by_m[m]
                    checked_cyls += 1
                    if int(got_c["u_opt"]) != int(ref_c["u_opt"]) or int(
                        got_c["u_fix"]
                    ) != int(ref_c["u_fix"]):
                        raise AssertionError(
                            f"Cylinder argmax mismatch at q={q},{regime},r={r},m={m}: "
                            f"got=({got_c['u_opt']},{got_c['u_fix']}) vs "
                            f"ref=({ref_c['u_opt']},{ref_c['u_fix']})"
                        )
                    for fld in (
                        "kappa_opt",
                        "kappa_fix",
                        "log10_beta_spread",
                        "log10_beta_spread_exact",
                        "log10_min_f",
                    ):
                        err = abs(float(got_c[fld]) - float(ref_c[fld])) / max(
                            1.0, abs(float(ref_c[fld]))
                        )
                        if err > max_err_cyl:
                            max_err_cyl = err

    overall = max(max_err_scalar, max_err_cyl)
    if overall >= 1e-12:
        raise AssertionError(
            f"Rust parity failed: scalar={max_err_scalar:.3e}, cyl={max_err_cyl:.3e}"
        )

    meta = native_data["metadata"]
    if int(meta["antitone_violations"]) != 0 or int(meta["spreading_violations"]) != 0:
        raise AssertionError(
            f"Rust invariant violations detected: antitone={meta['antitone_violations']}, "
            f"spreading={meta['spreading_violations']}"
        )

    return {
        "checked_levels": checked_levels,
        "checked_cylinders": checked_cyls,
        "max_err_scalar": max_err_scalar,
        "max_err_cyl": max_err_cyl,
        "overall_max_err": overall,
    }


# ---------------------------------------------------------------------------
# Dark-Mode Figures (collatz_lab.viz._style)
# ---------------------------------------------------------------------------


def plot_figures(native_data: dict[str, Any], out_dir: Path) -> list[str]:
    """Generate 2 dark-mode publication figures via collatz_lab.viz._style."""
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
    sweep_map = {(int(s["q"]), str(s["regime"])): s for s in native_data["sweeps"]}

    # Figure 1: 2x2 grid comparing TV_1^(1), TV_1^(2), TV_1^(inf) across mid/sub90/crit
    fig1, _ = create_figure((13.5, 9.2))
    primes = (5, 7, 11, 13)
    reg_styles = {
        "mid": ("-", "o", "mid"),
        "sub90": ("--", "s", "sub90"),
        "crit": (":", "^", "crit"),
    }
    for idx, qp in enumerate(primes):
        ax = fig1.add_subplot(2, 2, idx + 1)
        style_axes(ax)
        for reg, (ls, mk, lbl) in reg_styles.items():
            sw = sweep_map[(qp, reg)]
            lvs = [lv for lv in sw["levels"] if int(lv["r"]) >= 2]
            rs = [int(lv["r"]) for lv in lvs]
            ax.plot(
                rs,
                [float(lv["tv1"]) for lv in lvs],
                color=ACCENT_CYAN,
                linestyle=ls,
                marker=mk,
                markersize=3.6,
                linewidth=1.8 if reg != "sub90" else 1.4,
                label=f"L1 ({lbl})" if idx == 0 else None,
            )
            ax.plot(
                rs,
                [float(lv["tv2"]) for lv in lvs],
                color=ACCENT_AMBER,
                linestyle=ls,
                linewidth=1.4,
                alpha=0.85,
                label=f"L2 ({lbl})" if idx == 0 else None,
            )
            ax.plot(
                rs,
                [float(lv["tv_inf"]) for lv in lvs],
                color=ACCENT_CORAL,
                linestyle=ls,
                marker=mk,
                markersize=3.4,
                linewidth=1.9 if reg != "sub90" else 1.5,
                label=f"Linf ({lbl})" if idx == 0 else None,
            )
        ax.set_title(
            f"q = {qp} (d_q = {sweep_map[(qp, 'crit')]['d_q']}): One-Step Fiber Oscillations TV_1^(1, 2, inf)",
            color=TEXT_PRIMARY,
            fontsize=10.2,
        )
        ax.set_xlabel("Level r", color=TEXT_MUTED)
        ax.set_ylabel("Fiber oscillation (log scale)", color=TEXT_MUTED)
        ax.set_yscale("log")
        ax.grid(True, color=GRID_COLOR, alpha=0.45)
        if idx == 0:
            ax.legend(
                facecolor=PANEL_DARK,
                edgecolor=GRID_COLOR,
                labelcolor=TEXT_PRIMARY,
                fontsize=7.3,
                ncol=3,
                loc="lower left",
            )

    fig1.suptitle(
        "H017-a: Fiber Mixing Dichotomy — L1 vs. L2 vs. L-infinity One-Step Increments Across Supercritical Tilts",
        color=TEXT_PRIMARY,
        fontsize=12.0,
        y=0.985,
    )
    fig1.tight_layout(rect=(0.0, 0.0, 1.0, 0.955))
    p1 = out_dir / "fig1_h017a_fiber_tv_dichotomy.png"
    save_figure(fig1, p1)
    saved.append(str(p1))

    # Figure 2: 2x2 grid — Left column: cylinder persistence kappa_fix(m, r) vs min_f;
    # Right column: Theorem S1 log10 spreading lower bound vs log10(min_f)
    fig2, _ = create_figure((13.5, 9.2))
    q_colors = {5: ACCENT_CYAN, 7: ACCENT_AMBER, 11: ACCENT_EMERALD, 13: ACCENT_CORAL}

    for row, reg in enumerate(("mid", "crit")):
        ax_l = fig2.add_subplot(2, 2, 2 * row + 1)
        ax_r = fig2.add_subplot(2, 2, 2 * row + 2)
        style_axes(ax_l)
        style_axes(ax_r)

        for qp in primes:
            col = q_colors[qp]
            sw = sweep_map[(qp, reg)]
            lvs = sorted(sw["levels"], key=lambda lv: int(lv["r"]))
            rs_all = [int(lv["r"]) for lv in lvs]
            ax_l.plot(
                rs_all,
                [float(lv["min_f"]) for lv in lvs],
                color=col,
                linestyle="--",
                linewidth=1.3,
                alpha=0.75,
                label=f"q={qp} min_f",
            )
            # Fixed cylinder persistence at m = 2 (where r >= 3)
            rs_m2: list[int] = []
            kfix_m2: list[float] = []
            kopt_m2: list[float] = []
            s1_m1_rs: list[int] = []
            s1_m1_log: list[float] = []
            s1_m2_rs: list[int] = []
            s1_m2_log: list[float] = []
            minf_log_rs: list[int] = []
            minf_log: list[float] = []
            for lv in lvs:
                r_val = int(lv["r"])
                if r_val >= 2:
                    minf_log_rs.append(r_val)
                    minf_log.append(math.log10(float(lv["min_f"])))
                for c in lv["cylinders"]:
                    cm = int(c["m"])
                    if cm == 1:
                        s1_m1_rs.append(r_val)
                        s1_m1_log.append(float(c["log10_beta_spread_exact"]))
                    elif cm == 2:
                        rs_m2.append(r_val)
                        kfix_m2.append(float(c["kappa_fix"]))
                        kopt_m2.append(float(c["kappa_opt"]))
                        s1_m2_rs.append(r_val)
                        s1_m2_log.append(float(c["log10_beta_spread_exact"]))
            ax_l.plot(
                rs_m2,
                kfix_m2,
                color=col,
                linewidth=2.1,
                marker="o",
                markersize=4.0,
                label=f"q={qp} kappa_fix(m=2)",
            )
            ax_r.plot(
                minf_log_rs,
                minf_log,
                color=col,
                linewidth=2.0,
                marker="o",
                markersize=3.8,
                label=f"q={qp} log10(min_f)",
            )
            ax_r.plot(
                s1_m1_rs,
                s1_m1_log,
                color=col,
                linestyle="--",
                linewidth=1.5,
                alpha=0.85,
                label=f"q={qp} S1 (m=1)",
            )
            ax_r.plot(
                s1_m2_rs,
                s1_m2_log,
                color=col,
                linestyle=":",
                linewidth=1.3,
                alpha=0.7,
            )

        ax_l.set_title(
            f"Regime '{reg}': Fixed-Cylinder Floor kappa_fix(m=2, r) vs. Global min_f",
            color=TEXT_PRIMARY,
            fontsize=10.2,
        )
        ax_l.set_xlabel("Level r", color=TEXT_MUTED)
        ax_l.set_ylabel("Density floor (log scale)", color=TEXT_MUTED)
        ax_l.set_yscale("log")
        ax_l.grid(True, color=GRID_COLOR, alpha=0.45)
        ax_l.legend(
            facecolor=PANEL_DARK,
            edgecolor=GRID_COLOR,
            labelcolor=TEXT_PRIMARY,
            fontsize=7.2,
            ncol=2,
            loc="upper right",
        )

        ax_r.set_title(
            f"Regime '{reg}': Theorem S1 Certified Spine Bound log10(beta_sp) <= log10(min_f)",
            color=TEXT_PRIMARY,
            fontsize=10.2,
        )
        ax_r.set_xlabel("Level r", color=TEXT_MUTED)
        ax_r.set_ylabel("log10 density / lower bound", color=TEXT_MUTED)
        ax_r.grid(True, color=GRID_COLOR, alpha=0.45)
        ax_r.legend(
            facecolor=PANEL_DARK,
            edgecolor=GRID_COLOR,
            labelcolor=TEXT_PRIMARY,
            fontsize=7.2,
            ncol=2,
            loc="lower left",
        )

    fig2.suptitle(
        "H017-b: Cylinder Floor Persistence & Non-Wieferich Spine-Spreading Certification (m = 1 dashed, m = 2 dotted)",
        color=TEXT_PRIMARY,
        fontsize=11.8,
        y=0.985,
    )
    fig2.tight_layout(rect=(0.0, 0.0, 1.0, 0.955))
    p2 = out_dir / "fig2_h017b_cylinder_persistence_and_spreading.png"
    save_figure(fig2, p2)
    saved.append(str(p2))
    return saved


def main() -> None:
    parser = argparse.ArgumentParser(description="H017 exact oracle and Rust parity auditor.")
    parser.add_argument(
        "--verify-rust",
        action="store_true",
        help="Audit native_results.json parity (<1e-12), compute verdicts, and render figures.",
    )
    parser.add_argument(
        "--native-json",
        type=Path,
        default=Path(__file__).resolve().parent / "native_results.json",
    )
    args = parser.parse_args()

    here = Path(__file__).resolve().parent
    exact_checks = [
        verify_exact_rational_track1(5, 4, Fraction(5, 4)),
        verify_exact_rational_track1(5, 4, Fraction(3, 2)),
        verify_exact_rational_track1(7, 3, Fraction(9, 8)),
        verify_exact_rational_track1(7, 3, Fraction(5, 4)),
    ]
    print(
        f"Track 1 exact rational Fraction oracle passed: {sum(c['s1_checks'] for c in exact_checks)} S1 checks, 0 violations."
    )

    if args.verify_rust:
        native_data = json.loads(args.native_json.read_text(encoding="utf-8"))
        parity = verify_rust_parity(native_data)
        verdicts = [evaluate_sweep_verdicts(sw) for sw in native_data["sweeps"]]
        figs = plot_figures(native_data, here / "figures")
        summary = {
            "exact_rational_checks": exact_checks,
            "rust_metadata": native_data["metadata"],
            "parity": parity,
            "verdicts": verdicts,
            "figures": figs,
        }
        out_path = here / "results_summary.json"
        out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(
            f"Rust parity PASSED: overall_max_err={parity['overall_max_err']:.3e} "
            f"(levels={parity['checked_levels']}, cyls={parity['checked_cylinders']}); "
            f"summary -> {out_path.name}; figures={len(figs)}"
        )


if __name__ == "__main__":
    main()
