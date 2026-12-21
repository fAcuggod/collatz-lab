"""Exact Stage 3 Python oracle, Rust parity checker, and dark-mode plotter for H012.

Comparative generalized affine families T_{q,c}(n) = (qn + c) / 2^{v_2(qn + c)}
for odd q >= 3, odd c with gcd(c, q) = 1, and lifting exponent e_q = v_q(2^{d_q} - 1) = 1
(specifically 3n + 1, 3n - 1, 3n + 5, 3n + 7, 5n + 1, and 7n + 1).
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
import time
from typing import Any, Sequence

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from collatz_lab.core.maps import v2  # noqa: E402
from collatz_lab.viz._style import (  # noqa: E402
    ACCENT_AMBER,
    ACCENT_CORAL,
    ACCENT_CYAN,
    ACCENT_EMERALD,
    GRID_COLOR,
    TEXT_MUTED,
    TEXT_PRIMARY,
    create_figure,
    save_figure,
    style_axes,
)

H012_DIR = Path(__file__).resolve().parent
FIGURES_DIR = H012_DIR / "figures"

# Verified scale-primitive and trivial-scaled odd cycle anchors (L, W)
CYCLE_ANCHORS_Q3: list[dict[str, Any]] = [
    {"label": "3n+1 a=1 (triv)", "q": 3, "c": 1, "root": 1, "cycle": {1}, "L": 1, "W": 2, "scaled_control": False},
    {"label": "3n+1 a=-1 (fp)", "q": 3, "c": 1, "root": -1, "cycle": {-1}, "L": 1, "W": 1, "scaled_control": False},
    {"label": "3n-1 a=1 (fp)", "q": 3, "c": -1, "root": 1, "cycle": {1}, "L": 1, "W": 1, "scaled_control": False},
    {"label": "3n-1 a=5 (L=2)", "q": 3, "c": -1, "root": 5, "cycle": {5, 7}, "L": 2, "W": 3, "scaled_control": False},
    {
        "label": "3n-1 a=17 (L=7)",
        "q": 3,
        "c": -1,
        "root": 17,
        "cycle": {17, 25, 37, 55, 41, 61, 91},
        "L": 7,
        "W": 11,
        "scaled_control": False,
    },
    {"label": "3n+5 a=1 (L=1)", "q": 3, "c": 5, "root": 1, "cycle": {1}, "L": 1, "W": 3, "scaled_control": False},
    {"label": "3n+5 a=5 (scaled)", "q": 3, "c": 5, "root": 5, "cycle": {5}, "L": 1, "W": 2, "scaled_control": True},
    {
        "label": "3n+5 a=19 (L=3)",
        "q": 3,
        "c": 5,
        "root": 19,
        "cycle": {19, 31, 49},
        "L": 3,
        "W": 5,
        "scaled_control": False,
    },
    {
        "label": "3n+5 a=23 (L=3)",
        "q": 3,
        "c": 5,
        "root": 23,
        "cycle": {23, 37, 29},
        "L": 3,
        "W": 5,
        "scaled_control": False,
    },
    {"label": "3n+5 a=-5 (fp)", "q": 3, "c": 5, "root": -5, "cycle": {-5}, "L": 1, "W": 1, "scaled_control": False},
    {"label": "3n+7 a=5 (L=2)", "q": 3, "c": 7, "root": 5, "cycle": {5, 11}, "L": 2, "W": 4, "scaled_control": False},
    {"label": "3n+7 a=7 (scaled)", "q": 3, "c": 7, "root": 7, "cycle": {7}, "L": 1, "W": 2, "scaled_control": True},
    {"label": "3n+7 a=-7 (fp)", "q": 3, "c": 7, "root": -7, "cycle": {-7}, "L": 1, "W": 1, "scaled_control": False},
]

CYCLE_ANCHORS_Q5: list[dict[str, Any]] = [
    {"label": "5n+1 a=1 (L=2)", "q": 5, "c": 1, "root": 1, "cycle": {1, 3}, "L": 2, "W": 5},
    {"label": "5n+1 a=13 (L=3)", "q": 5, "c": 1, "root": 13, "cycle": {13, 33, 83}, "L": 3, "W": 7},
    {"label": "5n+1 a=17 (L=3)", "q": 5, "c": 1, "root": 17, "cycle": {17, 43, 27}, "L": 3, "W": 7},
]

CYCLE_ANCHORS_Q7: list[dict[str, Any]] = [
    {"label": "7n+1 a=1 (L=1)", "q": 7, "c": 1, "root": 1, "cycle": {1}, "L": 1, "W": 3},
]


# ---------------------------------------------------------------------------
# Shared Generalized Affine Primitives
# ---------------------------------------------------------------------------


def ord_mod(a: int, m: int) -> int:
    """Return the multiplicative order ord_m(a) for gcd(a, m) = 1."""
    if m <= 1:
        return 1
    if math.gcd(a, m) != 1:
        raise ValueError(f"Expected gcd({a}, {m}) = 1.")
    x = a % m
    k = 1
    while x != 1:
        x = (x * a) % m
        k += 1
    return k


def lifting_val(q: int, d_q: int) -> int:
    """Return the q-adic valuation v_q(2^{d_q} - 1)."""
    val = (1 << d_q) - 1
    if val <= 0 or val % q != 0:
        raise ValueError(f"q={q} does not divide 2^{d_q} - 1.")
    e = 0
    while val % q == 0:
        val //= q
        e += 1
    return e


def syracuse_gen(n: int, q: int, c: int) -> tuple[int, int]:
    """Apply one odd-to-odd generalized Syracuse step T_{q,c}(n) = (qn + c) / 2^{v_2}."""
    if (n & 1) == 0:
        raise ValueError(f"Generalized Syracuse step requires odd n, got {n}.")
    raised = q * n + c
    val = v2(raised)
    return raised >> val, val


def v0_table(q: int, c: int) -> dict[int, int]:
    """Map active residues y mod q to unique v_0(y) in {1..d_q} with 2^{v_0} y == c (mod q)."""
    d_q = ord_mod(2, q)
    return {(c * pow(2, -v, q)) % q: v for v in range(1, d_q + 1)}


def m_star_mod(q: int, c: int, mod: int) -> int:
    """Return the universal v = 1 fixed point m_* = c / (2 - q) mod `mod`."""
    return (c * pow(2 - q, -1, mod)) % mod


def matched_alpha(q: int) -> int:
    """Return the integer matched density slope alpha_q = (q + 1) / 2."""
    if q < 3 or (q & 1) == 0:
        raise ValueError(f"Expected odd q >= 3, got {q}.")
    return (q + 1) // 2


def inv_word_d_gen(u: Sequence[int], q: int) -> int:
    """Compute exact generalized inverse polynomial D_u^{(q)} = sum q^{k-1} 2^{V - U_k}."""
    d_val = 0
    pow_q = 1
    for uk in u:
        if uk < 1:
            raise ValueError(f"Inverse word parts must be >= 1, got {uk}.")
        d_val = (d_val << uk) + pow_q
        pow_q *= q
    return d_val


def inv_word_root_mod(u: Sequence[int], q: int, c: int) -> int:
    """Return unique active residue a_u^{(q,c)} mod q^s solving 2^V a == c D_u^{(q)} (mod q^s)."""
    s = len(u)
    if s == 0:
        return 0
    mod_q = q**s
    v_total = sum(u)
    return ((c % mod_q) * inv_word_d_gen(u, q) * pow(2, -v_total, mod_q)) % mod_q


def inv_word_leaf_mod2k(u: Sequence[int], q: int, c: int, k_bits: int) -> int:
    """Return unique odd residue m_u(K) mod 2^K solving q^s m == 2^V - c D_u^{(q)} (mod 2^K)."""
    s = len(u)
    v_total = sum(u)
    if k_bits < 1 or k_bits > v_total + 1:
        raise ValueError(f"Expected 1 <= K <= V + 1, got K={k_bits}, V={v_total}.")
    mod2k = 1 << k_bits
    rhs = (1 << v_total) - c * inv_word_d_gen(u, q)
    return (rhs * pow(q**s, -1, mod2k)) % mod2k


def chi2_odd_mod32(bins: Sequence[int]) -> float | None:
    """Pearson chi^2_{32} statistic against the uniform null over 16 odd classes mod 32."""
    total = sum(bins)
    if total == 0:
        return None
    exp = total / 16.0
    return sum((count - exp) ** 2 / exp for count in bins)


def v2_profile_mod32(bins: Sequence[int], c: int) -> dict[str, Any]:
    """Partition 16 odd mod-32 histogram bins by v_2(3m + c) in {1, 2, 3, 4, >=5}."""
    if len(bins) != 16:
        raise ValueError(f"Expected 16 odd mod-32 bins, got {len(bins)}.")
    if c % 2 == 0:
        raise ValueError(f"Expected odd c, got {c}.")
    total = sum(bins)
    buckets: dict[int, int] = {1: 0, 2: 0, 3: 0, 4: 0, 5: 0}
    residues_ge5: list[int] = []
    for idx, cnt in enumerate(bins):
        m = 2 * idx + 1
        val = (3 * m + c) % 32
        if val == 0:
            v = 5
            residues_ge5.append(m)
        else:
            v = 0
            while (val & 1) == 0:
                val >>= 1
                v += 1
            if v > 5:
                v = 5
        buckets[v] += cnt

    probs = {1: 0.5, 2: 0.25, 3: 0.125, 4: 0.0625, 5: 0.0625}
    z95 = 1.959963984540054
    z2 = z95 * z95
    profile: dict[str, dict[str, float | int]] = {}
    for v in (1, 2, 3, 4, 5):
        key = f"v{v}" if v < 5 else "v>=5"
        cnt = buckets[v]
        p0 = probs[v]
        if total == 0:
            profile[key] = {
                "count": 0,
                "emp_prob": 0.0,
                "expected_prob": p0,
                "ratio": 0.0,
                "z_score": 0.0,
                "ci95_low_ratio": 0.0,
                "ci95_high_ratio": 0.0,
            }
            continue
        p_hat = cnt / total
        sd = math.sqrt(total * p0 * (1.0 - p0))
        z_score = (cnt - total * p0) / sd
        denom = 1.0 + z2 / total
        center = (p_hat + z2 / (2.0 * total)) / denom
        half = z95 * math.sqrt((p_hat * (1.0 - p_hat) + z2 / (4.0 * total)) / total) / denom
        ci_low = max(0.0, center - half)
        ci_high = min(1.0, center + half)
        profile[key] = {
            "count": cnt,
            "emp_prob": p_hat,
            "expected_prob": p0,
            "ratio": p_hat / p0,
            "z_score": z_score,
            "ci95_low_ratio": ci_low / p0,
            "ci95_high_ratio": ci_high / p0,
        }

    if total == 0:
        tv = 0.0
        min_res = None
        min_delta = None
    else:
        tv = 0.5 * sum(abs(cnt / total - 1.0 / 16.0) for cnt in bins)
        min_idx = min(range(16), key=lambda i: bins[i])
        min_res = 2 * min_idx + 1
        min_delta = bins[min_idx] / total - 1.0 / 16.0

    return {
        "total": total,
        "tv": tv,
        "chi2": chi2_odd_mod32(bins),
        "min_residue_mod32": min_res,
        "min_delta": min_delta,
        "residues_v_ge5": residues_ge5,
        "profile": profile,
    }


def ols_log_log_slope(xs: Sequence[float], ys: Sequence[float]) -> float:
    """Compute exact pure-stdlib OLS slope of log(y) against log(x)."""
    if len(xs) != len(ys) or len(xs) < 2:
        raise ValueError("Need at least two paired positive observations for OLS.")
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    if den == 0.0:
        raise ValueError("Degenerate x-values in OLS.")
    return num / den


# ---------------------------------------------------------------------------
# Module A (H012-a): Single-Coset Spine Transfer & Mod-q^2 Dead Shadows
# ---------------------------------------------------------------------------


def exact_transfer_matrix_fraction(q: int, c: int, r: int) -> list[list[Fraction]]:
    """Construct the exact Fraction transition matrix T_r^{(q,c)} on Z/q^r Z."""
    if r < 1:
        raise ValueError(f"Expected r >= 1, got {r}.")
    d_q = ord_mod(2, q)
    if lifting_val(q, d_q) != 1:
        raise ValueError(f"Exact single-orbit transfer assumes e_q = 1 for q={q}.")
    mod = q**r
    p_r = d_q * (q ** (r - 1))
    d_r = (1 << p_r) - 1
    denom = Fraction(1, d_r)
    mat = [[Fraction(0) for _ in range(mod)] for _ in range(mod)]
    for m in range(mod):
        rhs = (q * m + c) % mod
        for v in range(1, p_r + 1):
            y = (rhs * pow(2, -v, mod)) % mod
            mat[m][y] += Fraction(1 << (p_r - v), 1) * denom
    return mat


def exact_stationary_fraction(q: int, c: int, r: int) -> list[Fraction]:
    """Compute exact Fraction stationary law pi_r^{(q,c)} via r-step nilpotency mu_0 T_r^r."""
    if r == 0:
        return [Fraction(1)]
    mat = exact_transfer_matrix_fraction(q, c, r)
    mod = len(mat)
    mu = [Fraction(0) for _ in range(mod)]
    mu[0] = Fraction(1)
    for _ in range(r):
        nxt = [Fraction(0) for _ in range(mod)]
        for m in range(mod):
            pm = mu[m]
            if pm == 0:
                continue
            row = mat[m]
            for y in range(mod):
                if row[y] != 0:
                    nxt[y] += pm * row[y]
        mu = nxt
    return mu


def solve_single_coset_transfer(q: int, c: int, max_r: int) -> list[dict[str, Any]]:
    """Solve pi_r^{(q,c)} on the single base coset y == c (mod q) in O(q^{r-1}) time and 1/q RAM."""
    if q < 3 or (q & 1) == 0 or math.gcd(c, q) != 1:
        raise ValueError(f"Expected odd q >= 3 with gcd(c, q) = 1, got (q={q}, c={c}).")
    d_q = ord_mod(2, q)
    if lifting_val(q, d_q) != 1:
        raise ValueError(f"Single-coset solver requires e_q = 1, violated for q={q}.")

    c_mod_q = c % q
    v0_map = v0_table(q, c)
    step_mul = 1 << d_q
    factor = 2.0 ** (-d_q)
    log2_q = math.log2(q)
    kl_floor = 1.0 - 2.0 / log2_q
    double_sq_sum = (4**d_q - 1) / 3.0
    double_lin_sum = float((1 << d_q) - 1)
    double_ent_shift = sum(j * (1 << j) for j in range(d_q)) / log2_q

    # Base r = 0 state
    prev_coset = [1.0]
    prev_l = 1.0
    prev_d_kl = 0.0
    rows: list[dict[str, Any]] = []

    for r in range(1, max_r + 1):
        mod = q**r
        prev_mod = q ** (r - 1)
        n = prev_mod
        inv_denom = 1.0 / (1.0 - factor**n) if n * d_q < 700 else 1.0

        # Precompute residue-class (m % q) doubling lookup for pi_{r-1}(m)
        if r == 1:
            j_by_rem: list[int] = []
            inv2j_by_rem: list[int] = []
            scale_by_rem: list[float] = []
        else:
            j_by_rem = [-1] * q
            inv2j_by_rem = [0] * q
            scale_by_rem = [0.0] * q
            for ym, v0 in v0_map.items():
                j = (d_q - v0) % d_q
                j_by_rem[ym] = j
                inv2j_by_rem[ym] = pow(2, -j, prev_mod)
                scale_by_rem[ym] = float(1 << j)

        # Build cycle y_k = c * (2^{d_q})^k mod q^r
        ys = [0] * n
        y = c_mod_q
        for k in range(n):
            ys[k] = y
            y = (y * step_mul) % mod
        if y != c_mod_q:
            raise RuntimeError(f"Spine cycle failed to close at N={n} for q={q}, r={r}.")

        # Evaluate a_k = 2^{-d_q} * pi_{r-1}(c_0(y_k)) and run backward cyclic pass
        a = [0.0] * n
        g_acc = 0.0
        for k in range(n - 1, -1, -1):
            yk = ys[k]
            c0 = (((yk << d_q) - c) // q) % prev_mod
            if r == 1:
                p_prev = prev_coset[0]
            else:
                rem = c0 % q
                j = j_by_rem[rem]
                if j < 0:
                    p_prev = 0.0
                else:
                    base = (c0 * inv2j_by_rem[rem]) % prev_mod
                    p_prev = scale_by_rem[rem] * prev_coset[(base - c_mod_q) // q]
            ak = factor * p_prev
            a[k] = ak
            g_acc = ak + factor * g_acc

        g0 = g_acc * inv_denom
        curr_coset = [0.0] * n
        curr_coset[(ys[0] - c_mod_q) // q] = g0

        g_next = g0
        g_sq_sum = g0 * g0
        g_sum = g0
        g_min = g0
        g_max = g0
        ent_term = g0 * math.log(g0, q) if g0 > 0.0 else 0.0
        cross_sum = 0.0

        for k in range(n - 1, 0, -1):
            gk = a[k] + factor * g_next
            curr_coset[(ys[k] - c_mod_q) // q] = gk
            cross_sum += (a[k] / factor) * g_next
            g_sq_sum += gk * gk
            g_sum += gk
            if gk < g_min:
                g_min = gk
            if gk > g_max:
                g_max = gk
            if gk > 0.0:
                ent_term += gk * math.log(gk, q)
            g_next = gk
        cross_sum += (a[0] / factor) * g_next

        total_mass = double_lin_sum * g_sum
        l_r = mod * double_sq_sum * g_sq_sum
        l_ratio = l_r / prev_l
        l_cross_rhs = (2.0 * mod / 3.0) * cross_sum
        l_cross_diff = (l_r - (q / 3.0) * prev_l) - l_cross_rhs
        h_q = -(double_lin_sum * ent_term + g_sum * double_ent_shift)
        d_kl_q = r - h_q
        delta_d_kl_q = d_kl_q - prev_d_kl
        m_r = mod * g_min
        big_m_r = mod * float(1 << (d_q - 1)) * g_max
        alpha_eff = -math.log(m_r, q) / r

        m_star = m_star_mod(q, c, mod)
        j_star = d_q - 1
        base_star = (m_star * pow(2, -j_star, mod)) % mod
        f_m_star = mod * float(1 << j_star) * curr_coset[(base_star - c_mod_q) // q]

        rows.append(
            {
                "q": q,
                "c": c,
                "r": r,
                "d_q": d_q,
                "mass_err": abs(total_mass - 1.0),
                "L_r": l_r,
                "delta_L_r": l_r - prev_l,
                "L_ratio": l_ratio,
                "L_cross_diff": abs(l_cross_diff),
                "D_KL_q": d_kl_q,
                "delta_D_KL_q": delta_d_kl_q,
                "kl_floor": kl_floor,
                "kl_strict_ok": delta_d_kl_q > kl_floor,
                "m_r": m_r,
                "M_r": big_m_r,
                "alpha_eff": alpha_eff,
                "m_star_mod": m_star,
                "f_m_star": f_m_star,
            }
        )
        prev_coset = curr_coset
        prev_l = l_r
        prev_d_kl = d_kl_q

    return rows


def classify_mod_q2_shadows(q: int, c: int = 1) -> dict[str, Any]:
    """Compute unified depth-0, depth-1, and depth-<=2 dead-shadow sets mod q^2."""
    d_q = ord_mod(2, q)
    v0_map = v0_table(q, c)
    valid_q = set(v0_map.keys())
    d0 = sorted(y for y in range(q) if y not in valid_q)
    q2 = q * q
    step_mul = 1 << d_q
    step_add = c * (step_mul - 1) // q

    d1: list[int] = []
    for y in range(q2):
        ym = y % q
        if ym not in valid_q:
            continue
        v0 = v0_map[ym]
        c0 = ((y << v0) - c) // q
        if (c0 % q) in d0:
            d1.append(y)
    d1_set = set(d1)
    b2_set = {z for z in range(q2) if (z % q) in d0 or z in d1_set}

    d1_d1_pairs: list[tuple[int, int, int]] = []
    c1_in_d0: list[tuple[int, int]] = []
    b2_b2_pairs: list[tuple[int, int, int]] = []
    triple_dead_chains: list[tuple[int, int, int, int]] = []

    for y in d1:
        v0 = v0_map[y % q]
        c0 = ((y << v0) - c) // q
        c1 = (step_mul * c0 + step_add) % q2
        c2 = (step_mul * c1 + step_add) % q2
        c3 = (step_mul * c2 + step_add) % q2
        if (c1 % q) in d0:
            c1_in_d0.append((y, c1))
        if c1 in d1_set and c2 in d1_set:
            d1_d1_pairs.append((y, c1, c2))
        if c1 in b2_set and c2 in b2_set:
            b2_b2_pairs.append((y, c1, c2))
            if c3 in b2_set:
                triple_dead_chains.append((y, c1, c2, c3))

    return {
        "q": q,
        "c": c,
        "d_q": d_q,
        "D0": d0,
        "D1": d1,
        "B2_size": len(b2_set),
        "d1_count": len(d1),
        "d1_d1_pairs": d1_d1_pairs,
        "c1_in_d0": c1_in_d0,
        "b2_b2_pairs": b2_b2_pairs,
        "triple_dead_chains": triple_dead_chains,
    }


# ---------------------------------------------------------------------------
# Module B (H012-b): Matched-Slope Shell Horner DP & 2D Coupling
# ---------------------------------------------------------------------------


def horner_1d_counts_gen(q: int, c: int, s: int, v_total: int) -> dict[int, int]:
    """Exact int Horner DP counting compositions u in C(s, V) grouped by D_u^{(q)} mod q^s."""
    if s < 1 or v_total < s:
        raise ValueError(f"Expected s >= 1 and V >= s, got s={s}, V={v_total}.")
    if math.gcd(c, q) != 1:
        raise ValueError(f"Expected gcd(c, q) = 1, got c={c}, q={q}.")
    mod = q**s
    dp: dict[int, dict[int, int]] = {0: {0: 1}}
    for k in range(1, s + 1):
        qk1 = q ** (k - 1)
        rem_steps = s - k
        nxt: dict[int, dict[int, int]] = {}
        for w, dist in dp.items():
            max_u = v_total - rem_steps - w
            for u in range(1, max_u + 1):
                nw = w + u
                target = nxt.setdefault(nw, {})
                p2 = pow(2, u, mod)
                for d_val, cnt in dist.items():
                    nd = (p2 * d_val + qk1) % mod
                    target[nd] = target.get(nd, 0) + cnt
        dp = nxt
    return dp.get(v_total, {})


def shell_metrics_gen(
    q: int,
    c: int,
    s: int,
    v_total: int,
    d_counts: dict[int, int],
    stat_delta_l: Sequence[float],
) -> dict[str, Any]:
    """Compute exact shell energies E_1..E_s, shot noise, rebound, and cutoff ratio."""
    total = math.comb(v_total - 1, s - 1)
    if sum(d_counts.values()) != total:
        raise ValueError("Count dictionary does not sum to binom(V - 1, s - 1).")
    cum_l = [1.0]
    for r in range(1, s + 1):
        mr = q**r
        cm = c % mr
        inv2v = pow(2, -v_total, mr)
        hist: dict[int, int] = {}
        for d_val, cnt in d_counts.items():
            ar = (cm * (d_val % mr) * inv2v) % mr
            hist[ar] = hist.get(ar, 0) + cnt
        lr = mr * sum((cnt / total) ** 2 for cnt in hist.values())
        cum_l.append(lr)

    energies = [cum_l[r] - cum_l[r - 1] for r in range(1, s + 1)]
    shot_sm1 = (q - 1) * (q ** (s - 2)) / total if s >= 2 else (q / ord_mod(2, q)) / total
    shot_s = (q - 1) * (q ** (s - 1)) / total if s >= 2 else shot_sm1
    rebound = energies[-1] / energies[-2] if s >= 2 and energies[-2] > 0 else float("nan")
    cutoff = energies[-2] / stat_delta_l[s - 2] if s >= 2 and stat_delta_l[s - 2] > 0 else float("nan")
    shot_ratio_sm1 = shot_sm1 / energies[-2] if s >= 2 and energies[-2] > 0 else float("nan")
    return {
        "q": q,
        "c": c,
        "s": s,
        "V": v_total,
        "total": total,
        "E": energies,
        "shot_sm1": shot_sm1,
        "shot_s": shot_s,
        "rebound_top": rebound,
        "cutoff_sm1": cutoff,
        "shot_ratio_sm1": shot_ratio_sm1,
    }


def _joint_metrics_from_counts(
    joint: dict[tuple[int, int], int],
    pa: dict[int, int],
    pm: dict[int, int],
    total: int,
    mod_q: int,
    mod_2: int,
) -> tuple[float, float]:
    tv = 0.0
    l2 = 0.0
    inv_t = 1.0 / total
    for a, ca in pa.items():
        pa_f = ca * inv_t
        for m, cm in pm.items():
            diff = joint.get((a, m), 0) * inv_t - pa_f * (cm * inv_t)
            tv += 0.5 * abs(diff)
            l2 += diff * diff
    return tv, l2 * mod_q * (mod_2 // 2)


def exact_2d_disjoint_dp_gen(q: int, c: int, r: int, k_bits: int, s: int, v_total: int) -> dict[str, Any]:
    """Exact int 2D joint distribution via prefix/suffix convolution for disjoint r + K - 1 <= s."""
    t_len = k_bits - 1
    if r < 1 or k_bits < 1 or r + t_len > s or k_bits > v_total:
        raise ValueError(f"Disjoint precondition failed for r={r}, K={k_bits}, s={s}, V={v_total}.")
    mod_q = q**r
    mod_2 = 1 << k_bits
    c_mod_q = c % mod_q
    c_mod_2 = c % mod_2
    inv2_q = (mod_q + 1) // 2
    inv_qs_2 = pow(q**s, -1, mod_2)
    mask_2 = mod_2 - 1

    # Prefix DP: a_u mod q^r = c * sum_{k=1}^r q^{k-1} 2^{-U_k} mod q^r
    pref: dict[int, dict[int, int]] = {0: {0: 1}}
    for k in range(1, r + 1):
        qk1 = q ** (k - 1)
        npref: dict[int, dict[int, int]] = {}
        for w, dist in pref.items():
            max_u = v_total - (s - k) - w
            for u in range(1, max_u + 1):
                nw = w + u
                term = (qk1 * pow(inv2_q, nw, mod_q)) % mod_q
                target = npref.setdefault(nw, {})
                for val, cnt in dist.items():
                    nv = (val + term) % mod_q
                    target[nv] = target.get(nv, 0) + cnt
        pref = npref

    # Suffix DP: D_tail mod 2^K over last t = K - 1 steps (2^V == 0 mod 2^K since K <= V)
    suff: dict[int, dict[int, int]] = {0: {pow(q, s - 1, mod_2): 1}}
    for step in range(1, t_len + 1):
        qm = pow(q, s - 1 - step, mod_2)
        nsuff: dict[int, dict[int, int]] = {}
        for w, dist in suff.items():
            max_u = v_total - (s - step) - w
            for u in range(1, max_u + 1):
                nw = w + u
                add = (qm << nw) & mask_2 if nw < k_bits else 0
                target = nsuff.setdefault(nw, {})
                for val, cnt in dist.items():
                    nv = (val + add) & mask_2
                    target[nv] = target.get(nv, 0) + cnt
        suff = nsuff

    mid_s = s - r - t_len
    total = math.comb(v_total - 1, s - 1)
    joint: dict[tuple[int, int], int] = {}
    pa: dict[int, int] = {}
    pm: dict[int, int] = {}

    for wl, dl in pref.items():
        for wr, dr in suff.items():
            rem_v = v_total - wl - wr
            if mid_s == 0:
                ways = 1 if rem_v == 0 else 0
            else:
                ways = math.comb(rem_v - 1, mid_s - 1) if rem_v >= mid_s else 0
            if ways == 0:
                continue
            for p_val, ca in dl.items():
                a_res = (c_mod_q * p_val) % mod_q
                for d_val, cm in dr.items():
                    m_res = ((-c_mod_2 * d_val) * inv_qs_2) & mask_2
                    wgt = ca * cm * ways
                    key = (a_res, m_res)
                    joint[key] = joint.get(key, 0) + wgt
                    pa[a_res] = pa.get(a_res, 0) + wgt
                    pm[m_res] = pm.get(m_res, 0) + wgt

    if sum(joint.values()) != total:
        raise RuntimeError("2D disjoint DP mass mismatch.")
    tv, c_l2 = _joint_metrics_from_counts(joint, pa, pm, total, mod_q, mod_2)
    return {
        "q": q,
        "c": c,
        "r": r,
        "K": k_bits,
        "s": s,
        "V": v_total,
        "mode": "disjoint",
        "TV_indep": tv,
        "C_L2": c_l2,
        "s_TV": s * tv,
        "s2_C_L2": (s**2) * c_l2,
    }


def exact_2d_overlap_dp_gen(q: int, c: int, r: int, k_bits: int, s: int, v_total: int) -> dict[str, Any]:
    """Exact int joint DP over (w, p_r mod q^r, d_2k mod 2^K) for arbitrary (including overlap) s."""
    if s < 1 or v_total < s or k_bits > v_total + 1:
        raise ValueError(f"Invalid overlap parameters r={r}, K={k_bits}, s={s}, V={v_total}.")
    mod_q = q**r
    mod_2 = 1 << k_bits
    mask_2 = mod_2 - 1
    inv2_q = (mod_q + 1) // 2
    c_mod_q = c % mod_q
    c_mod_2 = c % mod_2
    inv_qs_2 = pow(q**s, -1, mod_2)
    two_v_2 = (1 << v_total) & mask_2

    dp: dict[int, dict[tuple[int, int], int]] = {0: {(0, 0): 1}}
    for k in range(1, s + 1):
        qk1_q = (q ** (k - 1)) % mod_q if k <= r else 0
        qk1_2 = pow(q, k - 1, mod_2)
        rem_steps = s - k
        nxt: dict[int, dict[tuple[int, int], int]] = {}
        for w, dist in dp.items():
            max_u = v_total - rem_steps - w
            for u in range(1, max_u + 1):
                nw = w + u
                add_q = (qk1_q * pow(inv2_q, nw, mod_q)) % mod_q if k <= r else 0
                shift_2 = u if u < k_bits else k_bits
                target = nxt.setdefault(nw, {})
                for (p_val, d_val), cnt in dist.items():
                    np_val = (p_val + add_q) % mod_q if k <= r else p_val
                    nd_val = (((d_val << shift_2) if shift_2 < k_bits else 0) + qk1_2) & mask_2
                    key = (np_val, nd_val)
                    target[key] = target.get(key, 0) + cnt
        dp = nxt

    total = math.comb(v_total - 1, s - 1)
    joint: dict[tuple[int, int], int] = {}
    pa: dict[int, int] = {}
    pm: dict[int, int] = {}
    for (p_val, d_val), cnt in dp[v_total].items():
        a_res = (c_mod_q * p_val) % mod_q
        m_res = ((two_v_2 - c_mod_2 * d_val) * inv_qs_2) & mask_2
        key = (a_res, m_res)
        joint[key] = joint.get(key, 0) + cnt
        pa[a_res] = pa.get(a_res, 0) + cnt
        pm[m_res] = pm.get(m_res, 0) + cnt

    if sum(joint.values()) != total:
        raise RuntimeError("2D overlap DP mass mismatch.")
    tv, c_l2 = _joint_metrics_from_counts(joint, pa, pm, total, mod_q, mod_2)
    return {
        "q": q,
        "c": c,
        "r": r,
        "K": k_bits,
        "s": s,
        "V": v_total,
        "mode": "overlap",
        "TV_indep": tv,
        "C_L2": c_l2,
        "s_TV": s * tv,
        "s2_C_L2": (s**2) * c_l2,
    }


# ---------------------------------------------------------------------------
# Module C (H012-c): Cycle-Root Inverse DFS, Leakage & Mod-32 De Bruijn
# ---------------------------------------------------------------------------


def enum_integer_root_dfs(
    q: int,
    c: int,
    root: int,
    s: int,
    v_total: int,
    cycle_set: set[int],
) -> dict[str, Any]:
    """Exact integer inverse DFS enumerating all u in C(s, V) reaching `root`."""
    d_q = ord_mod(2, q)
    v0_map = v0_table(q, c)
    n_mod = 0
    n_pos = 0
    n_prim = 0
    mod32_all = [0] * 16
    mod32_prim = [0] * 16

    def dfs(y: int, depth: int, rem_v: int, all_pos: bool, is_prim: bool) -> None:
        nonlocal n_mod, n_pos, n_prim
        if depth == s:
            if rem_v == 0:
                n_mod += 1
                idx = (y & 31) >> 1
                mod32_all[idx] += 1
                if all_pos:
                    n_pos += 1
                    if is_prim:
                        n_prim += 1
                        mod32_prim[idx] += 1
            return
        v0 = v0_map.get(y % q)
        if v0 is None:
            return
        max_u = rem_v - (s - depth - 1)
        u = v0
        while u <= max_u:
            ny = ((y << u) - c) // q
            dfs(ny, depth + 1, rem_v - u, all_pos and (ny > 0), is_prim and (ny not in cycle_set))
            u += d_q

    dfs(root, 0, v_total, root > 0, True)
    active_exp = math.comb(v_total - 1, s - 1) / (d_q * (q ** (s - 1)))
    leak_frac = (1.0 - n_pos / n_mod) if n_mod > 0 else 0.0
    return {
        "q": q,
        "c": c,
        "root": root,
        "s": s,
        "V": v_total,
        "active_exp": active_exp,
        "N_mod": n_mod,
        "N_pos": n_pos,
        "N_prim": n_prim,
        "ratio": n_mod / active_exp,
        "leak_frac": leak_frac,
        "mod32_all": mod32_all,
        "mod32_prim": mod32_prim,
        "chi2_all": chi2_odd_mod32(mod32_all),
        "chi2_prim": chi2_odd_mod32(mod32_prim),
    }


def enum_modular_root_dfs(q: int, c: int, root_mod_qs: int, s: int, v_total: int) -> int:
    """Exact modular inverse count N_mod(s, V; a) for arbitrary residue a mod q^s."""
    d_q = ord_mod(2, q)
    v0_map = v0_table(q, c)
    pows_q = [q**k for k in range(s + 1)]
    c_mods = [c % pows_q[k] for k in range(s + 1)]
    memo: dict[tuple[int, int, int], int] = {}

    def dfs(y_mod: int, depth: int, rem_v: int) -> int:
        if depth == s:
            return 1 if rem_v == 0 else 0
        rem_steps = s - depth
        y_red = y_mod % pows_q[rem_steps]
        key = (y_red, depth, rem_v)
        cached = memo.get(key)
        if cached is not None:
            return cached
        v0 = v0_map.get(y_red % q)
        if v0 is None:
            memo[key] = 0
            return 0
        max_u = rem_v - (rem_steps - 1)
        total = 0
        u = v0
        c_cur = c_mods[rem_steps]
        mod_next = pows_q[rem_steps - 1]
        while u <= max_u:
            num = (y_red << u) - c_cur
            ny = (num // q) % mod_next
            total += dfs(ny, depth + 1, rem_v - u)
            u += d_q
        memo[key] = total
        return total

    return dfs(root_mod_qs % pows_q[s], 0, v_total)


def verify_c_conjugacy_exact() -> dict[str, Any]:
    """Verify exact phi_c conjugacy across (3,1), (3,-1), (3,5), (3,7)."""
    cs = (1, -1, 5, 7)
    frac_max_diff = Fraction(0)
    for r in (1, 2, 3):
        base = exact_stationary_fraction(3, 1, r)
        mod = 3**r
        for c in cs[1:]:
            other = exact_stationary_fraction(3, c, r)
            for y in range(mod):
                diff = abs(base[y] - other[(c * y) % mod])
                if diff > frac_max_diff:
                    frac_max_diff = diff

    float_max_diff = 0.0
    base_rows = solve_single_coset_transfer(3, 1, 8)
    for c in cs[1:]:
        other_rows = solve_single_coset_transfer(3, c, 8)
        for rb, ro in zip(base_rows, other_rows):
            for key in ("L_r", "D_KL_q", "m_r", "M_r"):
                float_max_diff = max(float_max_diff, abs(rb[key] - ro[key]))

    stat_dl = [row["delta_L_r"] for row in base_rows]
    base_sh = shell_metrics_gen(3, 1, 6, 12, horner_1d_counts_gen(3, 1, 6, 12), stat_dl)["E"]
    shell_max_diff = 0.0
    for c in cs[1:]:
        other_sh = shell_metrics_gen(3, c, 6, 12, horner_1d_counts_gen(3, c, 6, 12), stat_dl)["E"]
        for a, b in zip(base_sh, other_sh):
            shell_max_diff = max(shell_max_diff, abs(a - b))

    base_2d = exact_2d_disjoint_dp_gen(3, 1, 2, 4, 12, 24)
    dp2d_max_diff = 0.0
    for c in cs[1:]:
        other_2d = exact_2d_disjoint_dp_gen(3, c, 2, 4, 12, 24)
        dp2d_max_diff = max(
            dp2d_max_diff,
            abs(base_2d["TV_indep"] - other_2d["TV_indep"]),
            abs(base_2d["C_L2"] - other_2d["C_L2"]),
        )

    return {
        "fraction_exact_diff": float(frac_max_diff),
        "transfer_float_max_diff": float_max_diff,
        "shell_max_diff": shell_max_diff,
        "dp2d_max_diff": dp2d_max_diff,
        "overall_max_diff": max(float(frac_max_diff), float_max_diff, shell_max_diff, dp2d_max_diff),
    }


# ---------------------------------------------------------------------------
# Stage 3 Runner, Rust Parity Hook & Dark-Mode Plotter
# ---------------------------------------------------------------------------


def run_stage3_oracle() -> dict[str, Any]:
    """Execute the Stage 2 approved Python exact oracle sweeps for H012."""
    t0 = time.perf_counter()

    # H012-a: single-coset transfer + mod-q^2 shadows
    transfer: dict[str, list[dict[str, Any]]] = {
        "q3": solve_single_coset_transfer(3, 1, 10),
        "q5": solve_single_coset_transfer(5, 1, 8),
        "q7": solve_single_coset_transfer(7, 1, 7),
    }
    shadows: dict[str, dict[str, Any]] = {
        "q3": classify_mod_q2_shadows(3, 1),
        "q5": classify_mod_q2_shadows(5, 1),
        "q7": classify_mod_q2_shadows(7, 1),
    }

    # H012-b: 2D decoupling universality (disjoint tail s in [r+K+6, 30] + overlap s = r+K-3)
    decoupling_2d: list[dict[str, Any]] = []
    for q in (3, 5, 7):
        alphas = [2] if q == 3 else [2, matched_alpha(q)]
        for alpha in alphas:
            for r, k_bits in ((2, 4), (3, 4)):
                tail_start = r + k_bits + 6
                tail_rows = [
                    exact_2d_disjoint_dp_gen(q, 1, r, k_bits, s, alpha * s)
                    for s in range(tail_start, 31)
                ]
                s_ov = r + k_bits - 3
                ov_row = exact_2d_overlap_dp_gen(q, 1, r, k_bits, s_ov, alpha * s_ov)
                ss = [row["s"] for row in tail_rows]
                tvs = [row["TV_indep"] for row in tail_rows]
                cl2s = [row["C_L2"] for row in tail_rows]
                stvs = [row["s_TV"] for row in tail_rows]
                stv_var = (max(stvs) - min(stvs)) / (sum(stvs) / len(stvs))
                ov_jump = ov_row["s2_C_L2"] / tail_rows[-1]["s2_C_L2"]
                decoupling_2d.append(
                    {
                        "q": q,
                        "alpha": alpha,
                        "r": r,
                        "K": k_bits,
                        "slope_TV": ols_log_log_slope(ss, tvs),
                        "slope_C_L2": ols_log_log_slope(ss, cl2s),
                        "s_TV_variation": stv_var,
                        "overlap_s": s_ov,
                        "overlap_jump": ov_jump,
                        "overlap_row": ov_row,
                        "tail_rows": tail_rows,
                    }
                )

    # H012-b: matched-slope shell energies
    shells: dict[str, list[dict[str, Any]]] = {}
    for q, s_range in ((3, range(4, 8)), (5, range(3, 7)), (7, range(3, 5))):
        alpha = matched_alpha(q)
        stat_dl = [row["delta_L_r"] for row in transfer[f"q{q}"]]
        q_rows = []
        for s in s_range:
            v_total = alpha * s
            d_cnt = horner_1d_counts_gen(q, 1, s, v_total)
            q_rows.append(shell_metrics_gen(q, 1, s, v_total, d_cnt, stat_dl))
        shells[f"q{q}"] = q_rows

    # H012-c: c-conjugacy + q=3 cycle roots + supercritical matched-slope roots
    conjugacy = verify_c_conjugacy_exact()
    roots_q3: dict[str, list[dict[str, Any]]] = {}
    for anchor in CYCLE_ANCHORS_Q3:
        lbl = anchor["label"]
        rows_lbl = [
            enum_integer_root_dfs(3, anchor["c"], anchor["root"], s, 2 * s, anchor["cycle"])
            for s in range(12, 33, 2)
        ]
        roots_q3[lbl] = rows_lbl

    roots_q5: dict[str, list[dict[str, Any]]] = {}
    for anchor in CYCLE_ANCHORS_Q5:
        lbl = anchor["label"]
        roots_q5[lbl] = [
            enum_integer_root_dfs(5, 1, anchor["root"], s, 3 * s, anchor["cycle"])
            for s in range(10, 21, 2)
        ]
    mstar_q5 = []
    for s in range(10, 21, 2):
        v_total = 3 * s
        ms = m_star_mod(5, 1, 5**s)
        cnt = enum_modular_root_dfs(5, 1, ms, s, v_total)
        exp = math.comb(v_total - 1, s - 1) / (4 * (5 ** (s - 1)))
        mstar_q5.append({"q": 5, "s": s, "V": v_total, "N_mod": cnt, "active_exp": exp, "ratio": cnt / exp})
    roots_q5["5n+1 m_*=-1/3"] = mstar_q5

    roots_q7: dict[str, list[dict[str, Any]]] = {}
    for anchor in CYCLE_ANCHORS_Q7:
        lbl = anchor["label"]
        roots_q7[lbl] = [
            enum_integer_root_dfs(7, 1, anchor["root"], s, 4 * s, anchor["cycle"])
            for s in range(8, 17, 2)
        ]
    mstar_q7 = []
    for s in range(8, 17, 2):
        v_total = 4 * s
        ms = m_star_mod(7, 1, 7**s)
        cnt = enum_modular_root_dfs(7, 1, ms, s, v_total)
        exp = math.comb(v_total - 1, s - 1) / (3 * (7 ** (s - 1)))
        mstar_q7.append({"q": 7, "s": s, "V": v_total, "N_mod": cnt, "active_exp": exp, "ratio": cnt / exp})
    roots_q7["7n+1 m_*=-1/5"] = mstar_q7

    elapsed = time.perf_counter() - t0
    return {
        "elapsed_sec": elapsed,
        "h012a": {"transfer": transfer, "shadows": shadows},
        "h012b": {
            "decoupling_2d": decoupling_2d,
            "shells": shells,
            "stationary_delta_L": {
                f"q{q}": [row["delta_L_r"] for row in transfer[f"q{q}"]] for q in (3, 5, 7)
            },
        },
        "h012c": {
            "conjugacy": conjugacy,
            "roots_q3": roots_q3,
            "roots_q5": roots_q5,
            "roots_q7": roots_q7,
        },
    }


def verify_rust_parity(rust_data: dict[str, Any]) -> list[str]:
    """Validate Track B `h012-affine` JSON output bit-for-bit on overlapping Python ranges."""
    checks: list[str] = []
    if "h012a" in rust_data and "transfer" in rust_data["h012a"]:
        for q in (3, 5, 7):
            key = f"q{q}"
            if key not in rust_data["h012a"]["transfer"]:
                continue
            max_r_py = 10 if q == 3 else (8 if q == 5 else 7)
            py_rows = solve_single_coset_transfer(q, 1, max_r_py)
            rs_by_r = {row["r"]: row for row in rust_data["h012a"]["transfer"][key]}
            max_err = 0.0
            for pr in py_rows:
                rr = rs_by_r.get(pr["r"])
                if rr is None:
                    continue
                for fld in ("L_r", "D_KL_q", "m_r"):
                    max_err = max(max_err, abs(pr[fld] - rr[fld]))
            if max_err > 1e-11:
                raise AssertionError(f"H012-a transfer parity failure for {key}: max_err={max_err}")
            checks.append(f"H012-a transfer {key} max_err={max_err:.2e}")
        if "conjugacy_err" in rust_data["h012a"]:
            ce = rust_data["h012a"]["conjugacy_err"]
            if ce["overall_max_diff"] >= 1e-12:
                raise AssertionError(f"H012-a conjugacy parity failure: {ce}")
            checks.append(f"H012-a conjugacy_err overall={ce['overall_max_diff']:.2e}")
        if "shadows" in rust_data["h012a"]:
            for q in (3, 5, 7):
                key = f"q{q}"
                if key not in rust_data["h012a"]["shadows"]:
                    continue
                py_sh = classify_mod_q2_shadows(q, 1)
                rs_sh = rust_data["h012a"]["shadows"][key]
                for fld in ("D0", "d1_count"):
                    if py_sh[fld] != rs_sh[fld]:
                        raise AssertionError(f"H012-a shadow mismatch {key} {fld}: py={py_sh[fld]} rs={rs_sh[fld]}")
                for fld in ("d1_d1_pairs", "c1_in_d0", "b2_b2_pairs", "triple_dead_chains"):
                    if len(py_sh[fld]) != len(rs_sh[fld]):
                        raise AssertionError(f"H012-a shadow count mismatch {key} {fld}")
            checks.append("H012-a mod-q^2 shadows exact parity verified (q=3,5,7)")

    if "h012b" in rust_data:
        if "shells" in rust_data["h012b"]:
            max_sh_err = 0.0
            for q, max_s_py in ((3, 7), (5, 6), (7, 4)):
                key = f"q{q}"
                if key not in rust_data["h012b"]["shells"]:
                    continue
                alpha = matched_alpha(q)
                stat_dl = [row["delta_L_r"] for row in solve_single_coset_transfer(q, 1, max_s_py)]
                for rr in rust_data["h012b"]["shells"][key]:
                    if rr["s"] > max_s_py:
                        continue
                    pr = shell_metrics_gen(q, 1, rr["s"], alpha * rr["s"], horner_1d_counts_gen(q, 1, rr["s"], alpha * rr["s"]), stat_dl)
                    if pr["total"] != rr["total"]:
                        raise AssertionError(f"H012-b shell total mismatch {key} s={rr['s']}")
                    for a, b in zip(pr["E"], rr["E"]):
                        max_sh_err = max(max_sh_err, abs(a - b))
                    max_sh_err = max(max_sh_err, abs(pr["rebound_top"] - rr["rebound_top"]), abs(pr["cutoff_sm1"] - rr["cutoff_sm1"]))
            if max_sh_err > 1e-11:
                raise AssertionError(f"H012-b shell parity failure: max_err={max_sh_err}")
            checks.append(f"H012-b matched-slope shells exact parity max_err={max_sh_err:.2e}")

        if "decoupling_2d" in rust_data["h012b"]:
            max_2d_err = 0.0
            for blk in rust_data["h012b"]["decoupling_2d"]:
                q, alpha, r, k_bits = blk["q"], blk["alpha"], blk["r"], blk["K"]
                s_ov = blk["overlap_s"]
                py_ov = exact_2d_overlap_dp_gen(q, 1, r, k_bits, s_ov, alpha * s_ov)
                max_2d_err = max(max_2d_err, abs(py_ov["TV_indep"] - blk["overlap_row"]["TV_indep"]), abs(py_ov["C_L2"] - blk["overlap_row"]["C_L2"]))
                py_last = exact_2d_disjoint_dp_gen(q, 1, r, k_bits, 30, alpha * 30)
                rs_last = blk["tail_rows"][-1]
                max_2d_err = max(max_2d_err, abs(py_last["TV_indep"] - rs_last["TV_indep"]), abs(py_last["C_L2"] - rs_last["C_L2"]))
            if max_2d_err > 1e-11:
                raise AssertionError(f"H012-b 2D parity failure: max_err={max_2d_err}")
            checks.append(f"H012-b 2D overlap+tail (10/10 blocks) max_err={max_2d_err:.2e}")

    if "h012c" in rust_data and "roots_q3" in rust_data["h012c"]:
        anchor_map = {a["label"]: a for a in CYCLE_ANCHORS_Q3}
        for lbl, rs_rows in rust_data["h012c"]["roots_q3"].items():
            anchor = anchor_map.get(lbl)
            if anchor is None:
                continue
            for rr in rs_rows:
                if rr["s"] > 26:
                    continue
                pr = enum_integer_root_dfs(3, anchor["c"], anchor["root"], rr["s"], rr["V"], anchor["cycle"])
                for fld in ("N_mod", "N_pos", "N_prim", "mod32_all", "mod32_prim"):
                    if pr[fld] != rr[fld]:
                        raise AssertionError(
                            f"H012-c parity mismatch {lbl} s={rr['s']} field={fld}: py={pr[fld]} rs={rr[fld]}"
                        )
                if pr["chi2_prim"] is not None:
                    if abs(pr["chi2_prim"] - rr["chi2_prim"]) > 1e-10:
                        raise AssertionError(f"H012-c chi2_prim mismatch {lbl} s={rr['s']}")
        checks.append("H012-c q=3 exact integer, mod-32, and chi2_prim parity verified (s <= 26)")

    if "h012c" in rust_data and "roots_q5" in rust_data["h012c"]:
        a5_map = {a["label"]: a for a in CYCLE_ANCHORS_Q5}
        for lbl, rs_rows in rust_data["h012c"]["roots_q5"].items():
            for rr in rs_rows:
                if rr["s"] > 18:
                    continue
                if lbl in a5_map:
                    anc = a5_map[lbl]
                    pr = enum_integer_root_dfs(5, 1, anc["root"], rr["s"], rr["V"], anc["cycle"])
                    for fld in ("N_mod", "N_pos", "N_prim", "mod32_all", "mod32_prim"):
                        if pr[fld] != rr[fld]:
                            raise AssertionError(f"H012-c q=5 mismatch {lbl} s={rr['s']} {fld}")
                elif lbl.startswith("5n+1 m_*"):
                    cnt = enum_modular_root_dfs(5, 1, m_star_mod(5, 1, 5 ** rr["s"]), rr["s"], rr["V"])
                    if cnt != rr["N_mod"]:
                        raise AssertionError(f"H012-c q=5 m_* mismatch s={rr['s']}: py={cnt} rs={rr['N_mod']}")
        checks.append("H012-c q=5 exact parity verified (s <= 18, incl. m_*)")

    if "h012c" in rust_data and "roots_q7" in rust_data["h012c"]:
        a7_map = {a["label"]: a for a in CYCLE_ANCHORS_Q7}
        for lbl, rs_rows in rust_data["h012c"]["roots_q7"].items():
            for rr in rs_rows:
                if rr["s"] > 14:
                    continue
                if lbl in a7_map:
                    anc = a7_map[lbl]
                    pr = enum_integer_root_dfs(7, 1, anc["root"], rr["s"], rr["V"], anc["cycle"])
                    for fld in ("N_mod", "N_pos", "N_prim", "mod32_all", "mod32_prim"):
                        if pr[fld] != rr[fld]:
                            raise AssertionError(f"H012-c q=7 mismatch {lbl} s={rr['s']} {fld}")
                elif lbl.startswith("7n+1 m_*"):
                    cnt = enum_modular_root_dfs(7, 1, m_star_mod(7, 1, 7 ** rr["s"]), rr["s"], rr["V"])
                    if cnt != rr["N_mod"]:
                        raise AssertionError(f"H012-c q=7 m_* mismatch s={rr['s']}: py={cnt} rs={rr['N_mod']}")
        checks.append("H012-c q=7 exact parity verified (s <= 14, incl. m_*)")

    if "h012c_a1_tail" in rust_data and "rows" in rust_data["h012c_a1_tail"]:
        checked = 0
        for rr in rust_data["h012c_a1_tail"]["rows"]:
            if rr["s"] > 32:
                continue
            pr = enum_integer_root_dfs(3, 1, 1, rr["s"], rr["V"], {1})
            for fld in ("N_mod", "N_pos", "N_prim", "mod32_all", "mod32_prim"):
                if pr[fld] != rr[fld]:
                    raise AssertionError(
                        f"h012c_a1_tail mismatch s={rr['s']} field={fld}: py={pr[fld]} rs={rr[fld]}"
                    )
            for fld in ("chi2_all", "chi2_prim"):
                if pr[fld] is None:
                    if rr[fld] is not None:
                        raise AssertionError(f"h012c_a1_tail {fld} None mismatch s={rr['s']}")
                elif rr[fld] is None or abs(pr[fld] - rr[fld]) > 1e-10:
                    raise AssertionError(
                        f"h012c_a1_tail {fld} mismatch s={rr['s']}: py={pr[fld]} rs={rr[fld]}"
                    )
            checked += 1
        checks.append(f"h012c_a1_tail exact integer, mod-32, and chi2 parity verified ({checked} rows, s <= 32)")
    return checks


def generate_figures(data: dict[str, Any], out_dir: Path = FIGURES_DIR) -> list[Path]:
    """Generate all 4 dark-mode Stage 3 figures using collatz_lab.viz._style."""
    out_dir.mkdir(parents=True, exist_ok=True)
    saved: list[Path] = []
    q_colors = {3: ACCENT_CYAN, 5: ACCENT_AMBER, 7: ACCENT_CORAL}

    # Figure 1: H012-a q-Phase Transition (L_r ratio, delta D_KL_q, alpha_eff)
    fig, _ = create_figure((14.2, 4.5))
    ax1 = fig.add_subplot(1, 3, 1)
    ax2 = fig.add_subplot(1, 3, 2)
    ax3 = fig.add_subplot(1, 3, 3)

    for q in (3, 5, 7):
        rows = data["h012a"]["transfer"][f"q{q}"]
        rs = [row["r"] for row in rows]
        col = q_colors[q]
        ax1.plot(rs, [row["L_ratio"] for row in rows], marker="o", lw=1.9, color=col, label=f"$q = {q}$")
        ax1.axhline(q / 3.0, color=col, ls="--", lw=1.0, alpha=0.65)
        ax2.plot(rs, [row["delta_D_KL_q"] for row in rows], marker="o", lw=1.9, color=col, label=f"$q = {q}$")
        if q >= 5:
            fl = 1.0 - 2.0 / math.log2(q)
            ax2.axhline(fl, color=col, ls="--", lw=1.0, alpha=0.7, label=f"floor $q={q}$ ({fl:.3f})")
        ax3.plot(rs, [row["alpha_eff"] for row in rows], marker="o", lw=1.9, color=col, label=f"$q = {q}$")

    ax1.set_title(r"$L^2$ Growth Ratio $L_r / L_{r-1}$ vs. $q/3$", color=TEXT_PRIMARY, fontsize=10.2, pad=8)
    ax1.set_xlabel("Level $r$", color=TEXT_PRIMARY, fontsize=9)
    ax1.set_ylabel(r"$L_r / L_{r-1}$", color=TEXT_PRIMARY, fontsize=9)
    ax1.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.8)

    ax2.set_title(r"KL Increment $\Delta D_{\mathrm{KL}, q}(r)$ vs. Floor", color=TEXT_PRIMARY, fontsize=10.2, pad=8)
    ax2.set_xlabel("Level $r$", color=TEXT_PRIMARY, fontsize=9)
    ax2.set_ylabel(r"$\Delta D_{\mathrm{KL}, q}(r)$ (base $q$)", color=TEXT_PRIMARY, fontsize=9)
    ax2.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.0, loc="upper right")

    ax3.set_title(r"Lower-Tail Exponent $\alpha_{\mathrm{eff}}(r)$", color=TEXT_PRIMARY, fontsize=10.2, pad=8)
    ax3.set_xlabel("Level $r$", color=TEXT_PRIMARY, fontsize=9)
    ax3.set_ylabel(r"$-r^{-1}\log_q m_r$", color=TEXT_PRIMARY, fontsize=9)
    ax3.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.8)

    for ax in (ax1, ax2, ax3):
        style_axes(ax)
        ax.grid(True, color=GRID_COLOR, alpha=0.45, ls="--")
    max_r3 = data["h012a"]["transfer"]["q3"][-1]["r"]
    max_r5 = data["h012a"]["transfer"]["q5"][-1]["r"]
    max_r7 = data["h012a"]["transfer"]["q7"][-1]["r"]
    src_lbl = "Track B Rust + Python Parity" if max_r3 >= 15 else "Exact Single-Coset Python Oracle"
    fig.suptitle(
        f"H012-a: Generalized q-Adic Phase Transition ({src_lbl}: q=3 r<={max_r3}, q=5 r<={max_r5}, q=7 r<={max_r7})",
        color=TEXT_PRIMARY,
        fontsize=11.3,
        y=1.01,
    )
    fig.tight_layout()
    saved.append(save_figure(fig, out_dir / "fig1_q_phase_transition.png"))

    # Figure 2: H012-b Universal 2D Disjoint Decoupling vs. Overlap Jump for (r, K) = (3, 4)
    fig, _ = create_figure((12.0, 4.7))
    ax1 = fig.add_subplot(1, 2, 1)
    ax2 = fig.add_subplot(1, 2, 2)

    styles = {
        (3, 2): (ACCENT_CYAN, "-", "o", r"$q=3, V=2s$"),
        (5, 2): (ACCENT_AMBER, "--", "s", r"$q=5, V=2s$"),
        (5, 3): (ACCENT_AMBER, "-", "^", r"$q=5, V=3s$"),
        (7, 2): (ACCENT_CORAL, "--", "s", r"$q=7, V=2s$"),
        (7, 4): (ACCENT_CORAL, "-", "D", r"$q=7, V=4s$"),
    }
    for blk in data["h012b"]["decoupling_2d"]:
        if (blk["r"], blk["K"]) != (3, 4):
            continue
        col, ls, mk, lbl = styles[(blk["q"], blk["alpha"])]
        ss = [row["s"] for row in blk["tail_rows"]]
        tvs = [row["TV_indep"] for row in blk["tail_rows"]]
        cl2s = [row["C_L2"] for row in blk["tail_rows"]]
        ov = blk["overlap_row"]
        ax1.loglog([ov["s"]] + ss, [ov["TV_indep"]] + tvs, color=col, ls=ls, marker=mk, ms=4.5, lw=1.6, label=f"{lbl} (slope {blk['slope_TV']:.2f})")
        ax2.loglog([ov["s"]] + ss, [ov["C_L2"]] + cl2s, color=col, ls=ls, marker=mk, ms=4.5, lw=1.6, label=f"{lbl} (slope {blk['slope_C_L2']:.2f})")

    ref_s = [13.0, 30.0]
    ax1.loglog(ref_s, [0.55 * (13.0 / x) for x in ref_s], color=ACCENT_EMERALD, ls=":", lw=1.5, label=r"$O(1/s)$ reference")
    ax2.loglog(ref_s, [0.06 * (13.0 / x) ** 2 for x in ref_s], color=ACCENT_EMERALD, ls=":", lw=1.5, label=r"$O(1/s^2)$ reference")
    ax1.axvline(6.0, color=TEXT_MUTED, ls=":", lw=1.0, alpha=0.7)
    ax2.axvline(6.0, color=TEXT_MUTED, ls=":", lw=1.0, alpha=0.7)
    ax1.text(6.25, 0.55, "overlap\n$s=4$", color=TEXT_MUTED, fontsize=7.5, va="top", ha="left")
    ax2.text(6.25, 45.0, "overlap\n$s=4$", color=TEXT_MUTED, fontsize=7.5, va="top", ha="left")

    ax1.set_title(r"$\mathrm{TV}_{\mathrm{indep}}(3, 4; s, \alpha s)$ across $q \in \{3, 5, 7\}$", color=TEXT_PRIMARY, fontsize=10.3, pad=8)
    ax1.set_xlabel("Word Length $s$", color=TEXT_PRIMARY, fontsize=9.2)
    ax1.set_ylabel(r"$\mathrm{TV}_{\mathrm{indep}}$", color=TEXT_PRIMARY, fontsize=9.2)
    ax2.set_title(r"$C_{L^2}(3, 4; s, \alpha s)$ across $q \in \{3, 5, 7\}$", color=TEXT_PRIMARY, fontsize=10.3, pad=8)
    ax2.set_xlabel("Word Length $s$", color=TEXT_PRIMARY, fontsize=9.2)
    ax2.set_ylabel(r"$C_{L^2}$", color=TEXT_PRIMARY, fontsize=9.2)
    for ax in (ax1, ax2):
        style_axes(ax)
        ax.grid(True, which="both", color=GRID_COLOR, alpha=0.4, ls="--")
        ax.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.4, loc="lower left")
    fig.suptitle("H012-b: Universal 2D Disjoint Decoupling vs. Overlap Jump", color=TEXT_PRIMARY, fontsize=11.5, y=1.01)
    fig.tight_layout()
    saved.append(save_figure(fig, out_dir / "fig2_2d_decoupling_universality.png"))

    # Figure 3: H012-b Matched-Slope Shell Spectrum & Top-Shell Rebound
    fig, _ = create_figure((12.0, 4.6))
    ax1 = fig.add_subplot(1, 2, 1)
    ax2 = fig.add_subplot(1, 2, 2)

    for q in (3, 5, 7):
        col = q_colors[q]
        top_row = data["h012b"]["shells"][f"q{q}"][-1]
        stat_dl = data["h012b"]["stationary_delta_L"][f"q{q}"]
        s_top = top_row["s"]
        rs = list(range(1, s_top + 1))
        ax1.semilogy(rs, top_row["E"], marker="o", lw=2.0, color=col, label=f"$q={q}, s={s_top}, V={top_row['V']}$")
        ax1.semilogy(rs, stat_dl[:s_top], ls="--", lw=1.3, color=col, alpha=0.65, label=f"stat. $\\Delta L_r(\\pi_{q})$")

        s_vals = [row["s"] for row in data["h012b"]["shells"][f"q{q}"]]
        rebounds = [row["rebound_top"] for row in data["h012b"]["shells"][f"q{q}"]]
        ax2.plot(s_vals, rebounds, marker="s", lw=2.0, color=col, label=f"$q={q}$ ($V={matched_alpha(q)}s$)")

    ax2.axhline(2.5, color=ACCENT_EMERALD, ls="--", lw=1.3, label="Rebound threshold (2.5x)")
    ax1.set_title(r"Matched-Slope Shell Energies $E_r(s, \alpha_q s)$", color=TEXT_PRIMARY, fontsize=10.3, pad=8)
    ax1.set_xlabel("Fourier Shell $r$", color=TEXT_PRIMARY, fontsize=9.2)
    ax1.set_ylabel(r"Shell Energy $E_r$ / $\Delta L_r$", color=TEXT_PRIMARY, fontsize=9.2)
    ax2.set_title(r"Top-Shell Rebound $E_s / E_{s-1}$", color=TEXT_PRIMARY, fontsize=10.3, pad=8)
    ax2.set_xlabel("Word Length $s$", color=TEXT_PRIMARY, fontsize=9.2)
    ax2.set_ylabel(r"$E_s / E_{s-1}$", color=TEXT_PRIMARY, fontsize=9.2)
    for ax in (ax1, ax2):
        style_axes(ax)
        ax.grid(True, which="both", color=GRID_COLOR, alpha=0.45, ls="--")
        ax.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.6)
    fig.suptitle(r"H012-b: Matched-Slope ($\alpha_q = (q+1)/2$) Shell Cutoff & Rebound", color=TEXT_PRIMARY, fontsize=11.5, y=1.01)
    fig.tight_layout()
    saved.append(save_figure(fig, out_dir / "fig3_matched_slope_shells.png"))

    # Figure 4: H012-c Cycle Roots, Sign-Crossing Leakage & Mod-32 De Bruijn chi^2
    fig, _ = create_figure((14.4, 4.6))
    ax1 = fig.add_subplot(1, 3, 1)
    ax2 = fig.add_subplot(1, 3, 2)
    ax3 = fig.add_subplot(1, 3, 3)

    q3_roots = data["h012c"]["roots_q3"]
    plot_roots = [
        ("3n+1 a=1 (triv)", ACCENT_CYAN, "-", "o"),
        ("3n+5 a=19 (L=3)", ACCENT_EMERALD, "-", "^"),
        ("3n+5 a=23 (L=3)", ACCENT_EMERALD, "--", "v"),
        ("3n+7 a=5 (L=2)", ACCENT_AMBER, "-", "s"),
        ("3n-1 a=1 (fp)", ACCENT_CORAL, "-", "D"),
        ("3n-1 a=5 (L=2)", ACCENT_CORAL, "--", "o"),
        ("3n-1 a=17 (L=7)", ACCENT_CORAL, ":", "^"),
    ]
    for lbl, col, ls, mk in plot_roots:
        rows = q3_roots[lbl]
        ax1.semilogy([r["s"] for r in rows], [max(r["ratio"], 1e-2) for r in rows], color=col, ls=ls, marker=mk, ms=3.8, lw=1.6, label=lbl)
    ax1.axhline(1.0, color=TEXT_MUTED, ls=":", lw=1.1)
    ax1.set_title(r"$q=3$ Root Density ($V = 2s$)", color=TEXT_PRIMARY, fontsize=10.2, pad=8)
    ax1.set_xlabel("Word Length $s$", color=TEXT_PRIMARY, fontsize=9)
    ax1.set_ylabel(r"$N_{\mathrm{mod}} / \mathrm{unit\_exp}$", color=TEXT_PRIMARY, fontsize=9)
    ax1.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=6.7, loc="upper left")

    for lbl, col, mk in [
        ("3n+5 a=1 (L=1)", ACCENT_CORAL, "D"),
        ("3n+7 a=5 (L=2)", ACCENT_AMBER, "s"),
        ("3n+1 a=1 (triv)", ACCENT_CYAN, "o"),
        ("3n+5 a=19 (L=3)", ACCENT_EMERALD, "^"),
    ]:
        rows = q3_roots[lbl]
        ax2.plot([r["s"] for r in rows], [100.0 * r["leak_frac"] for r in rows], color=col, marker=mk, ms=4.2, lw=1.8, label=lbl)
    ax2.axhline(50.0, color=TEXT_MUTED, ls="--", lw=1.0, label="50% leak ref.")
    ax2.set_ylim(-5, 106)
    ax2.set_title("Sign-Crossing Leakage to Negatives", color=TEXT_PRIMARY, fontsize=10.2, pad=8)
    ax2.set_xlabel("Word Length $s$", color=TEXT_PRIMARY, fontsize=9)
    ax2.set_ylabel(r"$1 - N_{\mathrm{pos}} / N_{\mathrm{mod}}$ (%)", color=TEXT_PRIMARY, fontsize=9)
    ax2.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.2, loc="center right", bbox_to_anchor=(0.98, 0.30))

    for lbl, col in [
        ("3n-1 a=5 (L=2)", ACCENT_CORAL),
        ("3n+5 a=19 (L=3)", ACCENT_EMERALD),
        ("3n+5 a=23 (L=3)", ACCENT_AMBER),
    ]:
        rows = [r for r in q3_roots[lbl] if r["chi2_prim"] is not None and r["s"] >= 20]
        ax3.semilogy([r["s"] for r in rows], [r["chi2_all"] for r in rows], color=col, ls="--", marker="x", ms=3.8, lw=1.2, alpha=0.72, label=f"{lbl} pad")
        ax3.semilogy([r["s"] for r in rows], [r["chi2_prim"] for r in rows], color=col, ls="-", marker="o", ms=3.8, lw=1.7, label=f"{lbl} prim")
    ax3.axhline(15.0, color=ACCENT_CYAN, ls=":", lw=1.2, label="Unif. mean (df=15)")
    ax3.axhline(30.0, color=TEXT_MUTED, ls="--", lw=1.0, label="Refutation cut (30)")
    ax3.set_title(r"Mod-32 $\chi^2$ (Padded vs. Primitive)", color=TEXT_PRIMARY, fontsize=10.2, pad=8)
    ax3.set_xlabel("Word Length $s$", color=TEXT_PRIMARY, fontsize=9)
    ax3.set_ylabel(r"$\chi^2_{32}$ (16 odd classes)", color=TEXT_PRIMARY, fontsize=9)
    ax3.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=6.8, loc="upper left")

    for ax in (ax1, ax2, ax3):
        style_axes(ax)
        ax.grid(True, which="both", color=GRID_COLOR, alpha=0.45, ls="--")
    fig.suptitle("H012-c: Cycle-Root Sign Dichotomy, Sign Leakage & Mod-32 De Bruijn Uniformity", color=TEXT_PRIMARY, fontsize=11.5, y=1.01)
    fig.tight_layout()
    saved.append(save_figure(fig, out_dir / "fig4_cycle_roots_leakage_debruijn.png"))

    return saved


def main() -> None:
    parser = argparse.ArgumentParser(description="H012 exact Stage 3 Python oracle, parity check, and plotter.")
    parser.add_argument("--run", action="store_true", help="Run full Stage 3 Python oracle.")
    parser.add_argument("--json-out", type=Path, help="Optional path to save JSON output.")
    parser.add_argument("--plot", action="store_true", help="Generate all 4 dark-mode figures.")
    parser.add_argument("--verify-rust", type=Path, help="Path to Track B Rust JSON output for parity verification.")
    args = parser.parse_args()

    if args.verify_rust is not None:
        rust_data = json.loads(args.verify_rust.read_text(encoding="utf-8"))
        for line in verify_rust_parity(rust_data):
            print(f"[PARITY OK] {line}")
        if args.plot and not args.run:
            for path in generate_figures(rust_data):
                print(f"[PLOT SAVED] {path}")

    if args.run:
        data = run_stage3_oracle()
        if args.json_out is not None:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(data, indent=2), encoding="utf-8")
            print(f"[JSON SAVED] {args.json_out}")
        if args.plot:
            for path in generate_figures(data):
                print(f"[PLOT SAVED] {path}")
        print(f"[ELAPSED] {data['elapsed_sec']:.2f}s")
        print(f"[CONJUGACY] overall_max_diff={data['h012c']['conjugacy']['overall_max_diff']:.2e}")
        for q in (3, 5, 7):
            top = data["h012a"]["transfer"][f"q{q}"][-1]
            sh = data["h012a"]["shadows"][f"q{q}"]
            print(
                f"[H012-a q={q} r={top['r']}] L_r={top['L_r']:.4f} ratio={top['L_ratio']:.5f} "
                f"dD_KL={top['delta_D_KL_q']:.5f} floor={top['kl_floor']:.5f} "
                f"alpha_eff={top['alpha_eff']:.4f} D1xD1={len(sh['d1_d1_pairs'])} "
                f"c1_D0={len(sh['c1_in_d0'])} B2xB2={len(sh['b2_b2_pairs'])}"
            )
        for blk in data["h012b"]["decoupling_2d"]:
            print(
                f"[H012-b 2D q={blk['q']} a={blk['alpha']} ({blk['r']},{blk['K']})] "
                f"slope_TV={blk['slope_TV']:.4f} slope_CL2={blk['slope_C_L2']:.4f} "
                f"sTV_var={100*blk['s_TV_variation']:.2f}% jump={blk['overlap_jump']:.2f}x"
            )
        for q in (3, 5, 7):
            top = data["h012b"]["shells"][f"q{q}"][-1]
            print(
                f"[H012-b shell q={q} s={top['s']} V={top['V']}] "
                f"rebound={top['rebound_top']:.2f}x cutoff={top['cutoff_sm1']:.4f} shot_ratio={top['shot_ratio_sm1']:.2f}"
            )


if __name__ == "__main__":
    main()
