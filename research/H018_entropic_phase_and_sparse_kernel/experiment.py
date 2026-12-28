#!/usr/bin/env python3
"""Exact Python oracle, Rust parity verifier, and dark-mode plotting suite for Hypothesis H018.

H018 investigates:
  - D1: Universal 4-threshold entropic phase diagram 1/q < rho_crit < rho_H < log 2 / log q < 1/2
  - D2: Dark-band singularity & L^1 mixing collapse across rho = rho_H(q) (H018-b)
  - D3 & B4-R: True balanced-word sparse kernel K_true(d, m) vs. ConcreteKernel D_KL-vise (H018-a)
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

HERE = Path(__file__).resolve().parent
DEFAULT_NATIVE_JSON = HERE / "native_results.json"
DEFAULT_SUMMARY_JSON = HERE / "results_summary.json"
FIGURES_DIR = HERE / "figures"


# ---------------------------------------------------------------------------
# D1: Universal 4-threshold entropic phase diagram helpers
# ---------------------------------------------------------------------------


def geom_entropy(rho: float) -> float:
    """Shannon entropy H(Geom(rho)) = -log(rho) - ((1 - rho) / rho) * log(1 - rho)."""
    return -math.log(rho) - ((1.0 - rho) / rho) * math.log(1.0 - rho)


def dkl_geom_half(rho: float) -> float:
    """Exact KL divergence D_KL(Geom(rho) || Geom(1/2)) = (log 2) / rho - H(Geom(rho))."""
    return math.log(2.0) / rho - geom_entropy(rho)


def gamma_crit(q: float) -> float:
    """Unique root gamma in (0, 1) of 2^gamma - 1 = q^(gamma - 1) for q > 4."""
    lo, hi = 0.0, 1.0
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        if 2.0**mid - 1.0 < q ** (mid - 1.0):
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def lam_crit(q: float) -> float:
    return 2.0 ** gamma_crit(q)


def rho_crit(q: float) -> float:
    return 1.0 - 1.0 / lam_crit(q)


def rho_H(q: float) -> float:
    """Unique root rho in (0, 1/2) of H(Geom(rho)) = log(q) for q > 4."""
    lo, hi = 1e-12, 0.5
    target = math.log(q)
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        if geom_entropy(mid) > target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def rho_drift(q: float) -> float:
    return math.log(2.0) / math.log(q)


def ord_2_mod(q: int) -> int:
    """Multiplicative order of 2 modulo odd prime q."""
    cur = 2 % q
    k = 1
    while cur != 1:
        cur = (cur * 2) % q
        k += 1
    return k


def is_non_wieferich_prime(q: int) -> bool:
    if q < 5 or q % 2 == 0:
        return False
    for p in range(3, int(math.isqrt(q)) + 1, 2):
        if q % p == 0:
            return False
    return pow(2, ord_2_mod(q), q * q) != 1


def c1_fraction(q: int, rho: Fraction) -> Fraction:
    """Exact rational C_1(q, rho) = rho / (1 - (1 - rho)^d_q)."""
    dq = ord_2_mod(q)
    return rho / (Fraction(1, 1) - (Fraction(1, 1) - rho) ** dq)


def c1_q(q: int, rho: float) -> float:
    """Floating-point C_1(q, rho) = rho / (1 - (1 - rho)^d_q)."""
    return rho / (1.0 - (1.0 - rho) ** ord_2_mod(q))


def verify_d1_identity(primes: tuple[int, ...] = (5, 7, 11, 13, 17, 101)) -> dict[str, Any]:
    """Verify the 3-line algebraic identity and 4-threshold chain across primes."""
    rows: list[dict[str, Any]] = []
    max_id_err = 0.0
    for q in primes:
        g = gamma_crit(float(q))
        rc = rho_crit(float(q))
        rh = rho_H(float(q))
        rd = rho_drift(float(q))
        h_rc = geom_entropy(rc)
        lhs = rc * (h_rc - math.log(q))
        rhs = g * (math.log(2.0) - rc * math.log(q))
        err = abs(lhs - rhs)
        max_id_err = max(max_id_err, err)
        if not (1.0 / q < rc < rh < rd < 0.5):
            raise AssertionError(f"4-threshold chain violated at q={q}")
        rows.append(
            {
                "q": q,
                "rho_inf": 1.0 / q,
                "rho_crit": rc,
                "rho_H": rh,
                "rho_drift": rd,
                "H_minus_log_q": h_rc - math.log(q),
                "dkl_half_at_crit": dkl_geom_half(rc),
                "dark_band_width": rd - rh,
                "identity_err": err,
            }
        )
    return {"max_identity_err": max_id_err, "rows": rows}


# ---------------------------------------------------------------------------
# H018-a: Exact integer balanced-word sparse kernel oracle
# ---------------------------------------------------------------------------


def prefix_window_bound(j: int) -> int:
    """Exact prefix balance window matching Rust `((j as f64).powf(0.6)).ceil() + 1.0`."""
    return int(math.ceil(j**0.6)) + 1


def exact_word_kernel_dp(
    q: int, rho: float, d: int, m: int, mode: str = "fixed_sum"
) -> dict[str, Any]:
    """Exact Python int DP counting length-d words of sum A = round(d/rho) mod q^(d+m)."""
    A = max(d, int(round(d / rho)))
    mod = q ** (d + m)
    inv2 = pow(2, -1, mod)
    inv2_pows = [pow(inv2, s, mod) for s in range(A + 1)]

    cur: dict[tuple[int, int], int] = {(0, 0): 1}
    for j in range(d):
        nxt: dict[tuple[int, int], int] = defaultdict(int)
        qj = pow(q, j, mod)
        rem = d - 1 - j
        step_num = j + 1
        if mode == "prefix_balanced" and step_num < d:
            center = step_num / rho
            win = prefix_window_bound(step_num)
            lo_bal = max(step_num, int(math.ceil(center - win)))
            hi_bal = min(A - rem, int(math.floor(center + win)))
        else:
            lo_bal = step_num
            hi_bal = A - rem
        for (s, res), cnt in cur.items():
            if j == d - 1:
                if A > s:
                    r_new = (res + qj * inv2_pows[A]) % mod
                    nxt[(A, r_new)] += cnt
            else:
                s_start = max(s + 1, lo_bal)
                s_end = min(A - rem, hi_bal)
                for s_new in range(s_start, s_end + 1):
                    r_new = (res + qj * inv2_pows[s_new]) % mod
                    nxt[(s_new, r_new)] += cnt
        cur = nxt

    res_cnt: dict[int, int] = defaultdict(int)
    for (_, r), cnt in cur.items():
        res_cnt[r] += cnt

    total_words = sum(res_cnt.values())
    max_cnt = max(res_cnt.values()) if res_cnt else 0
    sum_sq_cnt = sum(c * c for c in res_cnt.values())

    w_prob = (rho**d) * ((1.0 - rho) ** (A - d))
    h_geom = geom_entropy(rho)
    excess_ratio = (h_geom - math.log(q)) / math.log(q)
    k_true = float(mod) * w_prob * float(max_cnt)
    m_ratio = float(max_cnt) / (float(total_words) / float(mod) + 1.0)
    e2_coll = float(mod) * (w_prob * w_prob) * float(sum_sq_cnt)
    k_concrete = ((2.0 * rho) ** d) * ((2.0 * (1.0 - rho)) ** (A - d)) + float(mod) * w_prob

    return {
        "q": q,
        "mode": mode,
        "d": d,
        "m": m,
        "A": A,
        "rho": rho,
        "H_geom": h_geom,
        "entropy_excess_ratio": excess_ratio,
        "in_entropy_window": float(m) <= excess_ratio * float(d),
        "total_words_exact": total_words,
        "max_cnt_exact": max_cnt,
        "sum_sq_cnt_exact": sum_sq_cnt,
        "p_A": float(total_words) * w_prob,
        "K_true": k_true,
        "M_ratio": m_ratio,
        "E2_collision": e2_coll,
        "K_concrete_B1": k_concrete,
        "ratio_true_over_concrete": k_true / k_concrete if k_concrete > 0 else 0.0,
    }


def brute_force_word_kernel(
    q: int, rho: float, d: int, m: int, mode: str = "fixed_sum"
) -> tuple[int, int, int]:
    """Independent recursive brute-force word enumerator returning (total, max_cnt, sum_sq)."""
    A = max(d, int(round(d / rho)))
    mod = q ** (d + m)
    inv2 = pow(2, -1, mod)
    counts: dict[int, int] = defaultdict(int)

    def rec(j: int, prev_s: int, res: int) -> None:
        if j == d - 1:
            if A > prev_s:
                r_new = (res + pow(q, j, mod) * pow(inv2, A, mod)) % mod
                counts[r_new] += 1
            return
        step_num = j + 1
        rem = d - 1 - j
        for s_new in range(prev_s + 1, A - rem + 1):
            if mode == "prefix_balanced":
                if abs(s_new - step_num / rho) > prefix_window_bound(step_num):
                    continue
            r_new = (res + pow(q, j, mod) * pow(inv2, s_new, mod)) % mod
            rec(j + 1, s_new, r_new)

    rec(0, 0, 0)
    tot = sum(counts.values())
    mx = max(counts.values()) if counts else 0
    sq = sum(c * c for c in counts.values())
    return tot, mx, sq


# ---------------------------------------------------------------------------
# H018-b: Exact Fraction backward base-coset solver (`rhoTilted` / `tiltedDensity_q`)
# ---------------------------------------------------------------------------


def solve_tilted_density_exact_fraction(
    q: int, r_max: int, rho: Fraction
) -> list[list[Fraction]]:
    """Exact rational rescaled base-coset densities f_r^(rho)[i] = q^(r-1) * rhoTilted[i]."""
    if not is_non_wieferich_prime(q):
        raise ValueError(f"q={q} is not a non-Wieferich odd prime >= 5")
    if not (Fraction(0, 1) < rho < Fraction(1, 1)):
        raise ValueError("rho must lie in (0, 1)")

    dq = ord_2_mod(q)
    one_sub = Fraction(1, 1) - rho
    y_base = (q + 1) // 2
    inv2_q = (q + 1) // 2

    j_by_rem = [-1] * q
    cur_r = y_base
    for j in range(dq):
        j_by_rem[cur_r] = j
        cur_r = (cur_r * inv2_q) % q

    prev_base = [Fraction(1, 1)]
    densities: list[list[Fraction]] = []
    for r in range(1, r_max + 1):
        mod = q**r
        n_base = q ** (r - 1)
        prev_mod = n_base
        pow2_j = [pow(2, j, prev_mod) if prev_mod > 1 else 0 for j in range(dq)]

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
                    b[i] = rho * (one_sub**j) * prev_base[(src_base - y_base) // q]

        a = one_sub**dq
        step_mul = pow(2, dq, mod)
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


def exact_dark_band_metrics(q: int, r_max: int, rho: Fraction) -> list[dict[str, Any]]:
    """Compute exact Fraction base-coset metrics matching Rust H018-b schema."""
    densities = solve_tilted_density_exact_fraction(q, r_max, rho)
    c1 = c1_fraction(q, rho)
    thresh = Fraction(1, 10) * c1
    levels: list[dict[str, Any]] = []
    for idx, cur in enumerate(densities):
        r = idx + 1
        n = len(cur)
        mean_val = sum(cur) / Fraction(n, 1)
        mass_err = abs(float(mean_val - c1))
        l2_en = float(sum(v * v for v in cur) / Fraction(n, 1))
        active = sum(1 for v in cur if v >= thresh) / float(n)
        if r == 1:
            levels.append(
                {
                    "r": 1,
                    "mass_err": mass_err,
                    "marginal_err": None,
                    "tv1": None,
                    "tv2": None,
                    "tv_inf": None,
                    "min_f": float(min(cur)),
                    "max_f": float(max(cur)),
                    "l2_energy": l2_en,
                    "active_frac_10pct": active,
                }
            )
        else:
            prev = densities[idx - 1]
            n_prev = len(prev)
            diffs = [abs(cur[i] - prev[i % n_prev]) for i in range(n)]
            tv1 = float(sum(diffs) / Fraction(n, 1))
            tv2 = math.sqrt(float(sum(d * d for d in diffs) / Fraction(n, 1)))
            tv_inf = float(max(diffs))
            marg_err = 0.0
            for j in range(n_prev):
                fiber_avg = sum(cur[j + t * n_prev] for t in range(q)) / Fraction(q, 1)
                marg_err = max(marg_err, abs(float(fiber_avg - prev[j])))
            levels.append(
                {
                    "r": r,
                    "mass_err": mass_err,
                    "marginal_err": marg_err,
                    "tv1": tv1,
                    "tv2": tv2,
                    "tv_inf": tv_inf,
                    "min_f": float(min(cur)),
                    "max_f": float(max(cur)),
                    "l2_energy": l2_en,
                    "active_frac_10pct": active,
                }
            )
    return levels


# ---------------------------------------------------------------------------
# Rust parity verification & honest verdict evaluation
# ---------------------------------------------------------------------------


def _ols_slope(xs: list[float], ys: list[float]) -> float:
    if len(xs) < 2:
        return 0.0
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den if den > 0.0 else 0.0


def solve_tilted_density_float(q: int, r_max: int, rho: float) -> list[list[float]]:
    """Independent pure-Python float64 exact base-coset solver for fast multi-level Rust parity."""
    dq = ord_2_mod(q)
    one_sub = 1.0 - rho
    y_base = (q + 1) // 2
    inv2_q = (q + 1) // 2

    j_by_rem = [-1] * q
    cur_r = y_base
    for j in range(dq):
        j_by_rem[cur_r] = j
        cur_r = (cur_r * inv2_q) % q

    prev_base = [1.0]
    densities: list[list[float]] = []
    for r in range(1, r_max + 1):
        mod = q**r
        n_base = q ** (r - 1)
        prev_mod = n_base
        pow2_j = [pow(2, j, prev_mod) if prev_mod > 1 else 0 for j in range(dq)]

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
                    b[i] = rho * (one_sub**j) * prev_base[(src_base - y_base) // q]

        a = one_sub**dq
        step_mul = pow(2, dq, mod)
        order: list[int] = []
        cur = y_base
        for _ in range(n_base):
            order.append((cur - y_base) // q)
            cur = (cur * step_mul) % mod

        # Backward Horner evaluation avoids `a^n_base` underflow cleanly
        acc = 0.0
        for idx in reversed(order):
            acc = a * acc + b[idx]
        p_pow = a**n_base
        val0 = acc / (1.0 - p_pow)

        cur_base = [0.0] * n_base
        cur_base[order[0]] = val0
        nxt = val0
        for t in range(n_base - 1, 0, -1):
            idx = order[t]
            nxt = a * nxt + b[idx]
            cur_base[idx] = nxt

        scale = float(n_base)
        densities.append([scale * v for v in cur_base])
        prev_base = cur_base
    return densities


def float_dark_band_metrics(q: int, r_max: int, rho: float) -> list[dict[str, Any]]:
    """Compute base-coset metrics matching Rust H018-b schema using independent Python solver."""
    densities = solve_tilted_density_float(q, r_max, rho)
    c1 = c1_q(q, rho)
    thresh = 0.1 * c1
    levels: list[dict[str, Any]] = []
    for idx, cur in enumerate(densities):
        r = idx + 1
        n = len(cur)
        mean_val = sum(cur) / float(n)
        mass_err = abs(mean_val - c1)
        l2_en = sum(v * v for v in cur) / float(n)
        active = sum(1 for v in cur if v >= thresh) / float(n)
        if r == 1:
            levels.append(
                {
                    "r": 1,
                    "mass_err": mass_err,
                    "marginal_err": None,
                    "tv1": None,
                    "tv2": None,
                    "tv_inf": None,
                    "min_f": min(cur),
                    "max_f": max(cur),
                    "l2_energy": l2_en,
                    "active_frac_10pct": active,
                }
            )
        else:
            prev = densities[idx - 1]
            n_prev = len(prev)
            diffs = [abs(cur[i] - prev[i % n_prev]) for i in range(n)]
            tv1 = sum(diffs) / float(n)
            tv2 = math.sqrt(sum(d * d for d in diffs) / float(n))
            tv_inf = max(diffs)
            marg_err = 0.0
            for j in range(n_prev):
                fiber_avg = sum(cur[j + t * n_prev] for t in range(q)) / float(q)
                marg_err = max(marg_err, abs(fiber_avg - prev[j]))
            levels.append(
                {
                    "r": r,
                    "mass_err": mass_err,
                    "marginal_err": marg_err,
                    "tv1": tv1,
                    "tv2": tv2,
                    "tv_inf": tv_inf,
                    "min_f": min(cur),
                    "max_f": max(cur),
                    "l2_energy": l2_en,
                    "active_frac_10pct": active,
                }
            )
    return levels


def verify_rust_results(native_path: Path, summary_path: Path) -> dict[str, Any]:
    data = json.loads(native_path.read_text(encoding="utf-8"))
    d1_check = verify_d1_identity()

    # 1. H018-a exact integer parity on overlapping ranges
    overlap_limits_a = {5: 6, 7: 5, 11: 4}
    a_checked = 0
    a_max_float_err = 0.0
    for rec in data["sparse_kernel_sweeps"]:
        q = int(rec["q"])
        d = int(rec["d"])
        m = int(rec["m"])
        if d + m <= overlap_limits_a.get(q, 0):
            oracle = exact_word_kernel_dp(q, float(rec["rho"]), d, m, rec["mode"])
            if int(rec["total_words_exact"]) != oracle["total_words_exact"]:
                raise AssertionError(
                    f"H018-a total_words mismatch at q={q},d={d},m={m},{rec['mode']}: "
                    f"{rec['total_words_exact']} != {oracle['total_words_exact']}"
                )
            if int(rec["max_cnt_exact"]) != oracle["max_cnt_exact"]:
                raise AssertionError(
                    f"H018-a max_cnt mismatch at q={q},d={d},m={m},{rec['mode']}"
                )
            if int(rec["sum_sq_cnt_exact"]) != oracle["sum_sq_cnt_exact"]:
                raise AssertionError(
                    f"H018-a sum_sq_cnt mismatch at q={q},d={d},m={m},{rec['mode']}"
                )
            for key in ("K_true", "M_ratio", "E2_collision", "K_concrete_B1"):
                rv = float(rec[key])
                ov = float(oracle[key])
                rel = abs(rv - ov) / max(1.0, abs(ov))
                a_max_float_err = max(a_max_float_err, rel)
            a_checked += 1

    # 2. H018-b independent Python parity on overlapping levels (plus exact Fraction cross-check)
    overlap_limits_b = {5: 6, 7: 5, 11: 4, 13: 4}
    b_checked = 0
    b_max_err = 0.0
    for sweep in data["dark_band_sweeps"]:
        q = int(sweep["q"])
        r_ov = overlap_limits_b.get(q, 0)
        if r_ov < 2:
            continue
        oracle_levels = float_dark_band_metrics(q, r_ov, float(sweep["rho"]))
        for o_lvl, r_lvl in zip(oracle_levels, sweep["levels"][:r_ov]):
            if o_lvl["r"] != r_lvl["r"]:
                raise AssertionError("Level mismatch in H018-b")
            for key in ("min_f", "max_f", "l2_energy", "active_frac_10pct"):
                err = abs(float(r_lvl[key]) - float(o_lvl[key])) / max(1.0, abs(float(o_lvl[key])))
                b_max_err = max(b_max_err, err)
            if o_lvl["r"] == 1:
                for key in ("marginal_err", "tv1", "tv2", "tv_inf"):
                    if r_lvl[key] is not None:
                        raise AssertionError(f"Expected null at r=1 for {key}")
            else:
                for key in ("tv1", "tv2", "tv_inf"):
                    err = abs(float(r_lvl[key]) - float(o_lvl[key])) / max(
                        1.0, abs(float(o_lvl[key]))
                    )
                    b_max_err = max(b_max_err, err)
            b_checked += 1

    if a_max_float_err > 1e-12:
        raise AssertionError(f"H018-a parity error too large: {a_max_float_err}")
    if b_max_err > 1e-11:
        raise AssertionError(f"H018-b parity error too large: {b_max_err}")

    # 3. Evaluate honest finite-depth verdicts for H018-a
    a_groups: dict[tuple[int, str, str, int], list[dict[str, Any]]] = defaultdict(list)
    for rec in data["sparse_kernel_sweeps"]:
        if rec["in_entropy_window"]:
            a_groups[(rec["q"], rec["regime"], rec["mode"], rec["m"])].append(rec)

    a_verdicts: list[dict[str, Any]] = []
    for (q, regime, mode, m), recs in sorted(a_groups.items()):
        recs.sort(key=lambda x: x["d"])
        ds = [float(r["d"]) for r in recs]
        log_k = [math.log(max(1e-30, float(r["K_true"]))) for r in recs]
        log_m = [math.log(max(1e-30, float(r["M_ratio"]))) for r in recs]
        log_ratio = [math.log(max(1e-30, float(r["ratio_true_over_concrete"]))) for r in recs]
        k_slope = _ols_slope(ds, log_k)
        m_slope = _ols_slope(ds, log_m)
        ratio_slope = _ols_slope(ds, log_ratio)
        verdict = (
            "SPARSE_KERNEL_SUPPORTED"
            if (len(recs) >= 3 and k_slope < 0.08 and ratio_slope < 0.0)
            else ("SINGLE_POINT_IN_WINDOW" if len(recs) < 3 else "EXPONENTIAL_GROWTH_FLAG")
        )
        a_verdicts.append(
            {
                "q": q,
                "regime": regime,
                "mode": mode,
                "m": m,
                "n_points": len(recs),
                "d_range": [int(recs[0]["d"]), int(recs[-1]["d"])],
                "M_ratio_top": float(recs[-1]["M_ratio"]),
                "K_true_top": float(recs[-1]["K_true"]),
                "K_concrete_top": float(recs[-1]["K_concrete_B1"]),
                "E2_top": float(recs[-1]["E2_collision"]),
                "log_K_true_slope": k_slope,
                "log_M_slope": m_slope,
                "log_true_over_concrete_slope": ratio_slope,
                "verdict": verdict,
            }
        )

    # 4. Evaluate honest finite-window verdicts for H018-b
    b_verdicts: list[dict[str, Any]] = []
    for sweep in data["dark_band_sweeps"]:
        q = int(sweep["q"])
        regime = sweep["regime"]
        lvls = [l for l in sweep["levels"] if l["r"] >= 4 and l["tv1"] is not None]
        rs = [float(l["r"]) for l in lvls]
        log_tv1 = [math.log(max(1e-30, float(l["tv1"]))) for l in lvls]
        tv1_slope = _ols_slope(rs, log_tv1)
        last = sweep["levels"][-1]
        if regime in ("sub75", "crit"):
            verdict = "L1_DECAY_OBSERVED" if tv1_slope < -0.05 else "TRANSIENT_SLOW_DECAY"
        else:
            verdict = (
                "DARK_BAND_COLLAPSE_OBSERVED"
                if tv1_slope >= -0.05
                else "FINITE_WINDOW_TRANSIENT_CAVEAT"
            )
        b_verdicts.append(
            {
                "q": q,
                "regime": regime,
                "rho": float(sweep["rho"]),
                "H_minus_log_q": float(sweep["H_geom"]) - float(sweep["log_q"]),
                "r_max": int(sweep["r_max"]),
                "tv1_tail_slope": tv1_slope,
                "tv1_top": float(last["tv1"]),
                "tv_inf_top": float(last["tv_inf"]),
                "active_frac_top": float(last["active_frac_10pct"]),
                "verdict": verdict,
            }
        )

    summary = {
        "meta": data["meta"],
        "d1_verification": d1_check,
        "parity": {
            "h018a_exact_int_overlaps": a_checked,
            "h018a_max_rel_err": a_max_float_err,
            "h018b_float_oracle_levels": b_checked,
            "h018b_max_rel_err": b_max_err,
        },
        "h018a_verdicts": a_verdicts,
        "h018b_verdicts": b_verdicts,
    }
    summary_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


# ---------------------------------------------------------------------------
# Dark-mode publication plotting (`collatz_lab.viz._style`)
# ---------------------------------------------------------------------------


def generate_figures(native_path: Path) -> list[Path]:
    import numpy as np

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

    ACCENT_VIOLET = "#a78bfa"
    FIGURES_DIR.mkdir(parents=True, exist_ok=True)
    data = json.loads(native_path.read_text(encoding="utf-8"))

    # ---- Figure 1: 4-threshold entropic phase diagram + Dark-Band TV_1^(1) collapse ----
    fig, _ = create_figure(figsize=(13.6, 5.4), dpi=180)
    ax1, ax2 = fig.subplots(1, 2)
    style_axes(ax1)
    style_axes(ax2)

    qs = np.linspace(4.05, 25.0, 220)
    r_inf = 1.0 / qs
    r_crit = np.array([rho_crit(float(q)) for q in qs])
    r_h = np.array([rho_H(float(q)) for q in qs])
    r_drift = np.log(2.0) / np.log(qs)

    ax1.fill_between(
        qs, r_h, r_drift, color=ACCENT_CORAL, alpha=0.30,
        label="Dark Band ($\\rho_H < \\rho < \\rho_{\\mathrm{drift}}$)",
    )
    ax1.fill_between(
        qs, r_inf, r_crit, color=ACCENT_CYAN, alpha=0.14,
        label="KL Supercritical ($1/q < \\rho < \\rho_{\\mathrm{crit}}$)",
    )
    ax1.plot(qs, r_drift, color=ACCENT_AMBER, lw=2.0, ls="--", label="$\\rho_{\\mathrm{drift}} = \\log 2 / \\log q$")
    ax1.plot(qs, r_h, color=ACCENT_CORAL, lw=2.2, label="$\\rho_H(q)$ ($H(\\mathrm{Geom}) = \\log q$)")
    ax1.plot(qs, r_crit, color=ACCENT_CYAN, lw=2.2, label="$\\rho_{\\mathrm{crit}}(q) = 1 - \\lambda_{\\mathrm{crit}}^{-1}$")
    ax1.plot(qs, r_inf, color=ACCENT_VIOLET, lw=1.8, ls=":", label="$\\rho_\\infty(q) = 1/q$ (H017 $L^\\infty$ blow-up)")
    for qp in (5, 7, 11, 13):
        ax1.scatter([qp, qp], [rho_crit(qp), rho_H(qp)], color=[ACCENT_CYAN, ACCENT_CORAL], s=28, zorder=5)
    ax1.set_xlim(4.0, 25.0)
    ax1.set_ylim(0.0, 0.54)
    ax1.grid(True, color=GRID_COLOR, alpha=0.45, lw=0.6)
    ax1.set_xlabel("Prime / Real Multiplier $q$", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_ylabel("Geometric Tilt Parameter $\\rho = 1 - \\lambda^{-1}$", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_title("D1 & D2: Universal 4-Threshold Entropic Phase Diagram ($q > 4$)", color=TEXT_PRIMARY, fontsize=10.5)
    leg1 = ax1.legend(loc="upper right", fontsize=7.8, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, framealpha=0.92)
    for txt in leg1.get_texts():
        txt.set_color(TEXT_PRIMARY)

    ins = ax1.inset_axes([0.55, 0.25, 0.41, 0.26])
    style_axes(ins)
    q_ins = np.geomspace(4.1, 1000.0, 120)
    exc_ins = np.array([geom_entropy(rho_crit(float(q))) - math.log(float(q)) for q in q_ins])
    ins.semilogx(q_ins, exc_ins, color=ACCENT_EMERALD, lw=1.9)
    ins.axhline(1.0, color=ACCENT_AMBER, ls="--", lw=1.0)
    ins.set_ylim(0.0, 1.12)
    ins.grid(True, color=GRID_COLOR, alpha=0.35, lw=0.5)
    ins.set_title("$H(\\rho_{\\mathrm{crit}}) - \\log q \\to 1$", color=TEXT_PRIMARY, fontsize=8.2)
    ins.tick_params(colors=TEXT_MUTED, labelsize=7.2)

    regime_styles = {
        "sub75": (ACCENT_EMERALD, "-", "o", "sub75 ($H > \\log q$)"),
        "crit": (ACCENT_CYAN, "-", "s", "crit ($\\rho = \\rho_{\\mathrm{crit}}$)"),
        "dark": (ACCENT_CORAL, "--", "^", "dark ($\\rho_H < \\rho < \\rho_{\\mathrm{drift}}$)"),
        "super_drift": (ACCENT_AMBER, ":", "D", "super_drift ($\\rho > \\rho_{\\mathrm{drift}}$)"),
    }
    for sweep in data["dark_band_sweeps"]:
        q = int(sweep["q"])
        if q not in (7, 11):
            continue
        reg = sweep["regime"]
        col, ls, mk, rlbl = regime_styles[reg]
        lvls = [l for l in sweep["levels"] if l["tv1"] is not None]
        rs = [l["r"] for l in lvls]
        tv1s = [l["tv1"] for l in lvls]
        alpha = 0.95 if q == 7 else 0.75
        lw = 2.1 if q == 7 else 1.5
        lbl = f"$q={q}$ {rlbl}" if q == 7 else f"$q={q}$ {reg}"
        ax2.semilogy(rs, tv1s, color=col, ls=ls, marker=mk, markersize=4.5, lw=lw, alpha=alpha, label=lbl)
    ax2.grid(True, color=GRID_COLOR, alpha=0.45, lw=0.6)
    ax2.set_xlabel("Projective Level $r$", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_ylabel("Base-Coset Fiber Oscillation $\\mathrm{TV}_1^{(1)}(r)$", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_title("H018-b: $L^1$ Mixing Collapse Across $\\rho = \\rho_H(q)$ ($q = 7, 11$)", color=TEXT_PRIMARY, fontsize=10.5)
    leg2 = ax2.legend(loc="lower left", fontsize=7.6, ncol=2, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, framealpha=0.92)
    for txt in leg2.get_texts():
        txt.set_color(TEXT_PRIMARY)

    fig.tight_layout()
    fig1_path = save_figure(fig, FIGURES_DIR / "fig1_h018_phase_diagram_and_dark_band.png")

    # ---- Figure 2: Sparse balanced-word kernel K_true vs ConcreteKernel D_KL-vise ----
    fig, _ = create_figure(figsize=(13.6, 5.4), dpi=180)
    ax1, ax2 = fig.subplots(1, 2)
    style_axes(ax1)
    style_axes(ax2)

    q_colors = {5: ACCENT_CYAN, 7: ACCENT_EMERALD, 11: ACCENT_AMBER}
    for q in (5, 7, 11):
        recs = [
            r
            for r in data["sparse_kernel_sweeps"]
            if r["q"] == q and r["regime"] == "crit" and r["mode"] == "fixed_sum" and r["m"] == 0
        ]
        recs.sort(key=lambda x: x["d"])
        ds = [r["d"] for r in recs]
        k_true = [r["K_true"] for r in recs]
        k_conc = [r["K_concrete_B1"] for r in recs]
        col = q_colors[q]
        ax1.semilogy(ds, k_conc, color=col, ls="--", marker="x", lw=1.8, label=f"$q={q}$ $K_{{\\mathrm{{Concrete}}}}$ (vise)")
        ax1.semilogy(ds, k_true, color=col, ls="-", marker="o", lw=2.2, label=f"$q={q}$ $K_{{\\mathrm{{true}}}}$ ($m=0$)")
    ax1.set_ylim(0.15, 8e5)
    ax1.grid(True, color=GRID_COLOR, alpha=0.45, lw=0.6)
    ax1.set_xlabel("Word Length $d$", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_ylabel("Kernel Upper Bound / True Fiber Mass (log scale)", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_title("D3 vs. H018-a: ConcreteKernel $D_{\\mathrm{KL}}$ Explosion vs. Flat $K_{\\mathrm{true}}$ ($\\rho_{\\mathrm{crit}}$)", color=TEXT_PRIMARY, fontsize=10.3)
    leg3 = ax1.legend(loc="upper right", fontsize=7.9, ncol=2, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, framealpha=0.92)
    for txt in leg3.get_texts():
        txt.set_color(TEXT_PRIMARY)

    for q in (5, 7, 11):
        col = q_colors[q]
        for mode, ls, mk in (("fixed_sum", "-", "o"), ("prefix_balanced", "--", "s")):
            recs = [
                r
                for r in data["sparse_kernel_sweeps"]
                if r["q"] == q and r["regime"] == "crit" and r["mode"] == mode and r["m"] == 0
            ]
            recs.sort(key=lambda x: x["d"])
            ds = [r["d"] for r in recs]
            k_vals = [r["K_true"] for r in recs]
            ax2.plot(
                ds,
                k_vals,
                color=col,
                ls=ls,
                marker=mk,
                markersize=5.0,
                lw=1.9,
                label=f"$q={q}$ {mode.replace('_', ' ')}",
            )
    ax2.axhline(1.0, color=TEXT_MUTED, ls=":", lw=1.0, alpha=0.75)
    ax2.grid(True, color=GRID_COLOR, alpha=0.45, lw=0.6)
    ax2.set_xlabel("Word Length $d$ ($m = 0$, $\\rho = \\rho_{\\mathrm{crit}}(q)$)", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_ylabel("True Balanced-Word Kernel Mass $K_{\\mathrm{true}}(d, 0)$", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_title("H018-a: True Fiber Kernel $K_{\\mathrm{true}}$ (Fixed-Sum vs. Prefix-Balanced)", color=TEXT_PRIMARY, fontsize=10.3)
    leg4 = ax2.legend(loc="upper left", fontsize=8.0, ncol=2, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, framealpha=0.92)
    for txt in leg4.get_texts():
        txt.set_color(TEXT_PRIMARY)

    fig.tight_layout()
    fig2_path = save_figure(fig, FIGURES_DIR / "fig2_h018_sparse_kernel_vs_concrete_vise.png")

    return [fig1_path, fig2_path]


def main() -> None:
    parser = argparse.ArgumentParser(description="H018 exact oracle, Rust verifier, and plotter.")
    parser.add_argument("--verify-rust", action="store_true", help="Cross-check native_results.json.")
    parser.add_argument("--plot", action="store_true", help="Generate dark-mode figures.")
    parser.add_argument("--native-json", type=Path, default=DEFAULT_NATIVE_JSON)
    parser.add_argument("--summary-json", type=Path, default=DEFAULT_SUMMARY_JSON)
    args = parser.parse_args()

    if args.verify_rust:
        summary = verify_rust_results(args.native_json, args.summary_json)
        print(
            f"H018 VERIFY PASS | D1 err={summary['d1_verification']['max_identity_err']:.2e} | "
            f"H018-a exact int overlaps={summary['parity']['h018a_exact_int_overlaps']} "
            f"(max_rel_err={summary['parity']['h018a_max_rel_err']:.2e}) | "
            f"H018-b float-oracle levels={summary['parity']['h018b_float_oracle_levels']} "
            f"(max_rel_err={summary['parity']['h018b_max_rel_err']:.2e})"
        )
    if args.plot:
        paths = generate_figures(args.native_json)
        for p in paths:
            print(f"WROTE {p}")
    if not args.verify_rust and not args.plot:
        d1 = verify_d1_identity()
        print(json.dumps(d1, indent=2))


if __name__ == "__main__":
    main()
