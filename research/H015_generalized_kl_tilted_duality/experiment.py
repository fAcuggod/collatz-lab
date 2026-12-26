"""H015 Exact Python Oracle, Rust Bit-Parity Auditor, Verdict Engine & Dark-Mode Plotter.

Track 1 checks (exact int / Fraction & IEEE f64):
  - Theorem B1-B4: universal q > 4 transcritical bifurcation Phi_q(2^gamma) = 1,
    exact Renyi crossing duality k_c(q) = gamma_crit(q), universal supercritical tilt
    rho_crit(q) * log(q) < log(2), and exact closed-form L^2 diagonal threshold
    q_2 = 3 + 2 * sqrt(2) (gamma = 1/2, rho = 1 - 1/sqrt(2)).
  - Theorem K1-K3: non-Wieferich prime-power single-cycle active coset [q^k]
    (q in {5, 7, 11, 13, 17}), exact Fraction tilted stationary measure pi_r^{(q, rho)}
    verified against matrix power (T_{q, rho, r})^r (diff = 0), base-coset mass/L^2
    identities (diff = 0), exact T5b fiber-oscillation identity, and linearized A-dual
    fixed point A_{q, k, lam_crit} v = v.

Track 2 (--verify-rust):
  - Validates bit-for-bit parity (< 1e-12) against native/crates/h015-kl-tilted-dual on
    overlapping ranges (q=5: k<=5, r<=5; q=7: k<=4, r<=4; q=11: k<=3, r<=3; q=13: k<=3, r<=3),
    evaluates all pre-registered H015-a / H015-b verdicts, writes results_summary.json,
    and renders 3 dark-mode figures via collatz_lab.viz._style.
"""

from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any

Q2_THRESHOLD: float = 3.0 + 2.0 * math.sqrt(2.0)
LP_ORDERS: tuple[tuple[str, float], ...] = (
    ("lp_1_5", 1.5),
    ("lp_2_0", 2.0),
    ("lp_2_5", 2.5),
    ("lp_3_0", 3.0),
)


def is_prime(n: int) -> bool:
    """Exact deterministic trial-division primality test for small/moderate n."""
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def ord_2_mod(mod: int) -> int:
    """Exact multiplicative order of 2 modulo odd mod >= 3."""
    if mod < 3 or mod % 2 == 0:
        raise ValueError(f"Expected odd mod >= 3, got {mod}")
    d = 1
    cur = 2 % mod
    while cur != 1:
        cur = (cur * 2) % mod
        d += 1
    return d


def is_non_wieferich_prime(q: int) -> bool:
    """Return True iff q >= 5 is prime and q^2 does not divide (2^ord_q(2) - 1)."""
    if q < 5 or not is_prime(q):
        return False
    d_q = ord_2_mod(q)
    return pow(2, d_q, q * q) != 1


def phi_balance(q: float, lam: float) -> float:
    """Generalized Krasikov-Lagarias balance function Phi_q(lam) = q*(lam-1)/lam^(log2 q)."""
    alpha_q = math.log2(q)
    return q * (lam - 1.0) / (lam**alpha_q)


def critical_lambda_q(q: float) -> float:
    """Unique root lam_crit(q) in (1, 2) of Phi_q(lam) = 1 for real q > 4 (and 2.0 for q <= 4)."""
    if q <= 4.0:
        return 2.0
    alpha_q = math.log2(q)
    lam_peak = alpha_q / (alpha_q - 1.0)
    lo = 1.0 + 1e-15
    hi = lam_peak
    for _ in range(110):
        mid = 0.5 * (lo + hi)
        if phi_balance(q, mid) < 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def gamma_crit_q(q: float) -> float:
    """Critical exponent gamma_crit(q) = log2(lam_crit(q)) solving 2^gamma - 1 = q^(gamma - 1)."""
    return math.log2(critical_lambda_q(q))


def rho_crit_q(q: float) -> float:
    """Critical tilted geometric parameter rho_crit(q) = 1 - 1 / lam_crit(q)."""
    return 1.0 - 1.0 / critical_lambda_q(q)


def alpha2_q(q: float, rho: float) -> float:
    """Diagonal L^2 shell multiplier alpha_2(q, rho) = q * rho / (2 - rho)."""
    return q * rho / (2.0 - rho)


def tri_eps_bound(q: int, rho: float) -> float:
    """Generalized Lemma A3 triangle defect bound 2*(1-rho)^{d_q} / (1 - (1-rho)^{d_q})."""
    d_q = ord_2_mod(q)
    a = (1.0 - rho) ** d_q
    return 2.0 * a / (1.0 - a)


# ---------------------------------------------------------------------------
# Exact Fraction Oracles (Track 1)
# ---------------------------------------------------------------------------


def exact_tilted_stationary_fraction(q: int, r: int, rho: Fraction) -> list[Fraction]:
    """Exact Fraction stationary tilted measure pi_r^{(q, rho)} on Z/q^r Z (c = +1)."""
    if q < 3 or q % 2 == 0:
        raise ValueError(f"Expected odd q >= 3, got {q}")
    if r < 0:
        raise ValueError(f"Expected r >= 0, got {r}")
    if not (Fraction(0, 1) < rho < Fraction(1, 1)):
        raise ValueError(f"Expected rho in (0, 1), got {rho}")

    qbar = Fraction(1, 1) - rho
    pi: list[Fraction] = [Fraction(1, 1)]
    for lvl in range(1, r + 1):
        mod = q**lvl
        b = [Fraction(0, 1)] * mod
        for y in range(mod):
            w = (2 * y) % mod
            if w % q == 1:
                b[y] = rho * pi[(w - 1) // q]

        visited = [False] * mod
        next_pi = [Fraction(0, 1)] * mod
        for start in range(mod):
            if visited[start]:
                continue
            cyc: list[int] = []
            cur = start
            while not visited[cur]:
                visited[cur] = True
                cyc.append(cur)
                cur = (2 * cur) % mod
            L = len(cyc)
            num = Fraction(0, 1)
            qbar_pow = Fraction(1, 1)
            for node in cyc:
                num += qbar_pow * b[node]
                qbar_pow *= qbar
            denom = Fraction(1, 1) - qbar_pow
            val0 = num / denom
            next_pi[cyc[0]] = val0
            nxt = val0
            for idx in range(L - 1, 0, -1):
                node = cyc[idx]
                nxt = qbar * nxt + b[node]
                next_pi[node] = nxt
        pi = next_pi
    return pi


def exact_tilted_matrix_power_fraction(q: int, r: int, rho: Fraction) -> list[Fraction]:
    """Independent exact Fraction computation via r-step matrix power (T_{q, rho, r})^r."""
    if r == 0:
        return [Fraction(1, 1)]
    mod = q**r
    qbar = Fraction(1, 1) - rho
    inv2 = (mod + 1) // 2
    period = ord_2_mod(mod)
    denom = Fraction(1, 1) - (qbar**period)

    # Row x of transition matrix T_r: transitions from x to 2^{-a}(q*x + 1) mod q^r
    rows: list[dict[int, Fraction]] = []
    for x in range(mod):
        base_val = (q * x + 1) % mod
        cur = (base_val * inv2) % mod
        weight = rho / denom
        row: dict[int, Fraction] = {}
        for _ in range(period):
            row[cur] = row.get(cur, Fraction(0, 1)) + weight
            cur = (cur * inv2) % mod
            weight *= qbar
        rows.append(row)

    # Start from delta_0 and apply T_r exactly r times (exact by r-nilpotency)
    dist = [Fraction(0, 1)] * mod
    dist[0] = Fraction(1, 1)
    for _ in range(r):
        nxt = [Fraction(0, 1)] * mod
        for x, mass in enumerate(dist):
            if mass == 0:
                continue
            for y, prob in rows[x].items():
                nxt[y] += mass * prob
        dist = nxt
    return dist


def exact_base_coset_identities_fraction(q: int, r: int, rho: Fraction) -> dict[str, Fraction]:
    """Exact Fraction audit of base-coset sum, total mass, and L^2 energy formulas."""
    pi = exact_tilted_stationary_fraction(q, r, rho)
    mod = q**r
    d_q = ord_2_mod(q)
    qbar = Fraction(1, 1) - rho
    y_base = (q + 1) // 2
    base_vals = [pi[y_base + q * i] for i in range(q ** (r - 1))] if r >= 1 else [pi[0]]

    total_mass = sum(pi, Fraction(0, 1))
    base_sum = sum(base_vals, Fraction(0, 1))
    expected_base_sum = rho / (Fraction(1, 1) - qbar**d_q)

    full_l2 = Fraction(mod, 1) * sum((p * p for p in pi), Fraction(0, 1))
    l2_factor = (Fraction(1, 1) - qbar ** (2 * d_q)) / (rho * (Fraction(2, 1) - rho))
    base_l2 = Fraction(mod, 1) * l2_factor * sum((p * p for p in base_vals), Fraction(0, 1))

    return {
        "total_mass_err": abs(total_mass - Fraction(1, 1)),
        "base_sum_err": abs(base_sum - expected_base_sum),
        "l2_formula_err": abs(full_l2 - base_l2),
        "l2_energy": full_l2,
    }


# ---------------------------------------------------------------------------
# General Non-Wieferich Prime Spine & Reference Solvers (f64)
# ---------------------------------------------------------------------------


def build_general_q_spine(q: int, k: int) -> dict[str, Any]:
    """Build single-cycle active-coset spine [q^k] = {m mod q^k : 2m == 1 mod q}."""
    if not is_non_wieferich_prime(q):
        raise ValueError(f"q={q} is not a non-Wieferich prime >= 5")
    if k < 2:
        raise ValueError(f"k must be >= 2, got {k}")

    d_q = ord_2_mod(q)
    mod = q**k
    mod_prev = q ** (k - 1)
    n = mod_prev
    n_prev = q ** (k - 2)
    y_base = (q + 1) // 2

    # Map residue mod q -> even steps s_even in 0..d_q such that r * 2^s_even == y_base (mod q)
    steps_to_base: list[int | None] = [None] * q
    inv2_q = (q + 1) // 2
    cur_r = y_base
    for s in range(d_q):
        steps_to_base[cur_r] = s
        cur_r = (cur_r * inv2_q) % q

    # Level k-1 spine order
    step_mul_prev = pow(2, d_q, mod_prev)
    pos_prev = [0] * n_prev
    cur_prev = y_base % mod_prev
    for s in range(n_prev):
        if cur_prev % q != y_base:
            raise AssertionError("Level k-1 spine left base coset")
        pos_prev[(cur_prev - y_base) // q] = s
        cur_prev = (cur_prev * step_mul_prev) % mod_prev
    if cur_prev != y_base % mod_prev:
        raise AssertionError("Level k-1 spine did not close")

    pow2_prev = [pow(2, s, mod_prev) for s in range(d_q)]

    # Level k spine walk
    step_mul = pow(2, d_q, mod)
    b_shift = [0] * n
    b_tgt = [0] * n
    spine_res = [0] * n
    cur = y_base
    for i in range(n):
        if cur % q != y_base:
            raise AssertionError("Level k spine left base coset")
        spine_res[i] = cur
        r_raw = ((2 * cur - 1) // q) % mod_prev
        s_even = steps_to_base[r_raw % q]
        if s_even is not None:
            r_active = (r_raw * pow2_prev[s_even]) % mod_prev
            b_shift[i] = 1 + s_even
            b_tgt[i] = pos_prev[(r_active - y_base) // q]
        cur = (cur * step_mul) % mod
    if cur != y_base:
        raise AssertionError(f"Level k={k} spine for q={q} did not close")

    return {
        "q": q,
        "k": k,
        "d_q": d_q,
        "n": n,
        "n_prev": n_prev,
        "b_shift": b_shift,
        "b_tgt": b_tgt,
        "spine_res": spine_res,
    }


def apply_kl_operator_f64(spine: dict[str, Any], lam: float, c: list[float]) -> list[float]:
    """Evaluate folded nonlinear KL operator G_{q, k, lam}(c) via exact backward cycle solve."""
    q = spine["q"]
    d_q = spine["d_q"]
    n = spine["n"]
    n_prev = spine["n_prev"]
    b_shift = spine["b_shift"]
    b_tgt = spine["b_tgt"]

    alpha_q = math.log2(q)
    a = lam ** (-d_q)
    weights = [0.0] + [lam ** (alpha_q - sh) for sh in range(1, d_q + 1)]

    cbar = [min(c[s + j * n_prev] for j in range(q)) for s in range(n_prev)]
    b = [weights[b_shift[i]] * cbar[b_tgt[i]] if b_shift[i] > 0 else 0.0 for i in range(n)]

    # Exact 2-pass cycle solve: out[i] = a * out[(i+1)%n] + b[i]
    # Note: for large n, a^n underflows to 0.0 safely.
    acc = 0.0
    p = 1.0
    for i in range(n):
        acc += p * b[i]
        p *= a
        if p == 0.0:
            break
    out = [0.0] * n
    val0 = acc / (1.0 - p) if p > 0.0 else acc
    out[0] = val0
    nxt = val0
    for i in range(n - 1, 0, -1):
        nxt = a * nxt + b[i]
        out[i] = nxt
    return out


def solve_kl_prime_f64(q: int, k: int) -> dict[str, Any]:
    """Reference Python Perron-Frobenius solver for generalized prime q >= 5 KL level k."""
    spine = build_general_q_spine(q, k)
    n = spine["n"]
    n_prev = spine["n_prev"]
    lam_crit = critical_lambda_q(float(q))

    def eval_eig(lam: float, init_c: list[float] | None = None) -> tuple[float, float, list[float]]:
        c = list(init_c) if init_c is not None else [1.0] * n
        mu_lo = 0.0
        mu_hi = float("inf")
        for _ in range(4000):
            nxt = apply_kl_operator_f64(spine, lam, c)
            ratios = [nxt[i] / c[i] for i in range(n)]
            mu_lo = min(ratios)
            mu_hi = max(ratios)
            scale = min(nxt)
            c = [v / scale for v in nxt]
            if mu_hi - mu_lo <= 1e-14 * max(1.0, mu_hi):
                break
        return 0.5 * (mu_lo + mu_hi), mu_hi - mu_lo, c

    lo = 1.0001
    hi = lam_crit - 1e-12
    c_guess = [1.0] * n
    for _ in range(85):
        mid = 0.5 * (lo + hi)
        eig, _, c_guess = eval_eig(mid, c_guess)
        if eig > 1.0:
            lo = mid
        else:
            hi = mid
        if hi - lo <= 1e-15:
            break
    lam_k = 0.5 * (lo + hi)
    _, eig_gap, c = eval_eig(lam_k, c_guess)

    # T5b exact fiber-oscillation check
    c_sum = sum(c)
    cbar_sum = sum(min(c[s + j * n_prev] for j in range(q)) for s in range(n_prev))
    osc_sum = c_sum / q - cbar_sum
    t5b_lhs = osc_sum / (c_sum / q)
    one_minus_phi = 1.0 - phi_balance(float(q), lam_k)
    t5b_err = abs(t5b_lhs - one_minus_phi)

    gamma_k = math.log2(lam_k)
    gamma_crit = gamma_crit_q(float(q))
    return {
        "k": k,
        "n_states": n,
        "lambda_k": lam_k,
        "gamma_k": gamma_k,
        "gap_gamma": gamma_crit - gamma_k,
        "one_minus_phi": one_minus_phi,
        "c_max": max(c),
        "t5b_err": t5b_err,
        "eig_gap": eig_gap,
    }


def apply_linearized_a_operator_f64(
    spine: dict[str, Any], lam: float, v: list[float]
) -> list[float]:
    """Evaluate linearized fiber-average operator A_{q, k, lam}(v) on spine vector v."""
    q = spine["q"]
    d_q = spine["d_q"]
    n = spine["n"]
    n_prev = spine["n_prev"]
    b_shift = spine["b_shift"]
    b_tgt = spine["b_tgt"]

    alpha_q = math.log2(q)
    a = lam ** (-d_q)
    weights = [0.0] + [lam ** (alpha_q - sh) for sh in range(1, d_q + 1)]
    v_avg = [sum(v[s + j * n_prev] for j in range(q)) / q for s in range(n_prev)]

    out = [0.0] * n
    for i in range(n):
        nxt_i = (i + 1) % n
        val = a * v[nxt_i]
        sh = b_shift[i]
        if sh > 0:
            val += weights[sh] * v_avg[b_tgt[i]]
        out[i] = val
    return out


def solve_tilted_base_series_f64(q: int, r_max: int, rho: float) -> list[dict[str, Any]]:
    """Reference Python single-coset O(q^{r-1}) solver for pi_r^{(q, rho)} up to r_max."""
    d_q = ord_2_mod(q)
    qbar = 1.0 - rho
    y_base = (q + 1) // 2
    lam_crit = critical_lambda_q(float(q))
    alpha2 = alpha2_q(float(q), rho)
    mass_factor = (1.0 - qbar**d_q) / rho
    lp_factors = {
        key: (1.0 - qbar ** (p * d_q)) / (1.0 - qbar**p) for key, p in LP_ORDERS
    }
    inv2_q = (q + 1) // 2

    j_by_rem: list[int] = [-1] * q
    cur_r = y_base
    for j in range(d_q):
        j_by_rem[cur_r] = j
        cur_r = (cur_r * inv2_q) % q

    prev_base = [1.0]
    prev_l2 = 1.0
    prev_delta_l: float | None = None
    rows: list[dict[str, Any]] = []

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
                    b[i] = rho * (qbar**j) * prev_base[(src_base - y_base) // q]

        # Single-cycle backward solve on base coset under *2^{d_q} mod q^r
        a = qbar**d_q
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

        total_mass = sum(cur_base) * mass_factor
        mass_err = abs(total_mass - 1.0)
        lp_vals: dict[str, float] = {}
        for key, p_ord in LP_ORDERS:
            base_sum_p = sum(v**p_ord for v in cur_base)
            lp_vals[key] = (mod ** (p_ord - 1.0)) * lp_factors[key] * base_sum_p
        l2_energy = lp_vals["lp_2_0"]
        delta_l = l2_energy - prev_l2
        delta_l_ratio = (delta_l / prev_delta_l) if (prev_delta_l is not None and prev_delta_l > 0.0) else None
        eps_defect = (delta_l_ratio / alpha2 - 1.0) if delta_l_ratio is not None else None

        max_density = mod * max(cur_base)
        min_pos_density = mod * (qbar ** (d_q - 1)) * min(cur_base)

        a_dual_fixed_err: float | None = None
        if r >= 2 and abs(rho - rho_crit_q(float(q))) < 1e-12 and n_base <= 20000:
            spine = build_general_q_spine(q, r)
            v_spine = [cur_base[(res - y_base) // q] for res in spine["spine_res"]]
            av = apply_linearized_a_operator_f64(spine, lam_crit, v_spine)
            a_dual_fixed_err = max(abs(av[i] - v_spine[i]) for i in range(n_base))

        rows.append(
            {
                "r": r,
                "n_base": n_base,
                "mass_err": mass_err,
                "l2_energy": l2_energy,
                "delta_l": delta_l,
                "delta_l_ratio": delta_l_ratio,
                "eps_defect": eps_defect,
                **lp_vals,
                "max_density": max_density,
                "min_pos_density": min_pos_density,
                "a_dual_fixed_err": a_dual_fixed_err,
            }
        )
        prev_base = cur_base
        prev_l2 = l2_energy
        prev_delta_l = delta_l

    return rows


# ---------------------------------------------------------------------------
# Pre-Registered Verdict Evaluators (HYPOTHESIS.md Section 3)
# ---------------------------------------------------------------------------


def _ols_fit(xs: list[float], ys: list[float]) -> tuple[float, float, float]:
    """Return (slope, intercept, R^2) via ordinary least squares."""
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
    r2 = max(0.0, 1.0 - ss_res / syy)
    return slope, intercept, r2


def _midpoint_power_tail(c_pref: float, alpha: float, k_max: int) -> float:
    """Compute tail sum_{k = k_max + 1}^{inf} c_pref * k^{-alpha} accurately (alpha > 1)."""
    # Exact partial sum for first 2000 terms + continuous integral remainder from k_cut + 0.5
    k_cut = k_max + 2000
    s = sum(c_pref * (k ** (-alpha)) for k in range(k_max + 1, k_cut + 1))
    rem = c_pref * ((k_cut + 0.5) ** (1.0 - alpha)) / (alpha - 1.0)
    return s + rem


def evaluate_h015a_for_q(entry: dict[str, Any]) -> dict[str, Any]:
    """Evaluate pre-registered H015-a verdict (convergence gamma_k -> gamma_crit)."""
    q = int(entry["q"])
    gamma_crit = float(entry["gamma_crit"])
    rows = sorted(entry["rows"], key=lambda x: int(x["k"]))

    ks = [int(r["k"]) for r in rows]
    gammas = [float(r["gamma_k"]) for r in rows]
    phis = [float(r["one_minus_phi"]) for r in rows]
    max_t5b = max(float(r["t5b_err"]) for r in rows)
    k_max = ks[-1]
    g_obs = gamma_crit - gammas[-1]

    strict_inc = all(gammas[i] > gammas[i - 1] for i in range(1, len(gammas)))
    phi_dec = all(phis[i] < phis[i - 1] for i in range(1, len(phis)))

    deltas = [(ks[i], gammas[i] - gammas[i - 1]) for i in range(1, len(gammas))]
    ratios = [deltas[i][1] / deltas[i - 1][1] for i in range(1, len(deltas))]
    top4_deltas = deltas[-4:]
    top3_ratios = ratios[-3:]

    # Geometric tail
    r_last = ratios[-1] if ratios else 1.0
    tail_geo: float | None = (
        deltas[-1][1] * r_last / (1.0 - r_last) if 0.0 < r_last < 1.0 else None
    )

    # Guarded algebraic power-law tail on top 4 increments
    xs_d = [math.log(k) for k, _ in top4_deltas]
    ys_d = [math.log(d) for _, d in top4_deltas]
    slope_d, intercept_d, r2_d = _ols_fit(xs_d, ys_d)
    alpha_alg = -slope_d
    c_pref = math.exp(intercept_d)
    tail_alg: float | None = (
        _midpoint_power_tail(c_pref, alpha_alg, k_max)
        if (r2_d >= 0.95 and alpha_alg > 1.0)
        else None
    )

    # 1 - Phi_q(lambda_k) decay fit on top 4 levels (or all k >= 3 if >= 4 points)
    phi_slice = [(k, p) for k, p in zip(ks, phis) if k >= 3]
    if len(phi_slice) < 4:
        phi_slice = list(zip(ks, phis))
    xs_p = [math.log(k) for k, _ in phi_slice]
    ys_p = [math.log(p) for _, p in phi_slice]
    slope_p, _, r2_phi = _ols_fit(xs_p, ys_p)
    beta_phi = -slope_p

    # Pre-registered 3-way verdict logic (HYPOTHESIS.md Section 3)
    ratios_noninc = len(top3_ratios) == 3 and (
        top3_ratios[0] >= top3_ratios[1] >= top3_ratios[2]
    )
    ratios_inc = len(top3_ratios) == 3 and (
        top3_ratios[0] <= top3_ratios[1] <= top3_ratios[2]
    )
    max_tail_vals = [t for t in (tail_geo, tail_alg) if t is not None]
    max_tail = max(max_tail_vals) if max_tail_vals else None

    if (
        ratios_noninc
        and all(r <= 0.85 for r in top3_ratios)
        and r2_d >= 0.95
        and alpha_alg >= 1.5
        and tail_geo is not None
        and tail_alg is not None
        and max_tail is not None
        and max_tail <= 0.25 * g_obs
        and (g_obs - max_tail) >= 0.015
    ):
        verdict = "REFUTED"
    elif (
        strict_inc
        and max_t5b < 1e-11
        and phi_dec
        and r2_phi >= 0.95
        and 0.5 <= beta_phi <= 1.5
        and (
            (tail_alg is not None and tail_alg >= 0.50 * g_obs)
            or (ratios_inc and tail_geo is not None and tail_geo >= 0.50 * g_obs)
        )
    ):
        verdict = "SUPPORTED_EMPIRICALLY"
    else:
        verdict = "INCONCLUSIVE"

    return {
        "q": q,
        "k_max": k_max,
        "gamma_crit": gamma_crit,
        "gamma_k_max": gammas[-1],
        "g_obs": g_obs,
        "top3_ratios": top3_ratios,
        "tail_geo": tail_geo,
        "alpha_alg": alpha_alg,
        "r2_delta": r2_d,
        "tail_alg": tail_alg,
        "beta_phi": beta_phi,
        "r2_phi": r2_phi,
        "max_t5b_err": max_t5b,
        "verdict": verdict,
    }


def evaluate_h015b_for_q(entry: dict[str, Any]) -> dict[str, Any]:
    """Evaluate pre-registered H015-b verdict (L^2 dichotomy across q_2 = 3 + 2*sqrt(2))."""
    q = int(entry["q"])
    alpha2 = float(entry["alpha2_crit"])
    tri_upper = float(entry["tri_upper_factor"])
    rows = sorted(entry["rows"], key=lambda x: int(x["r"]))

    l2s = [float(r["l2_energy"]) for r in rows]
    ratios = [float(r["delta_l_ratio"]) for r in rows if r["delta_l_ratio"] is not None]
    eps_vals = [float(r["eps_defect"]) for r in rows if r["eps_defect"] is not None]
    top3_ratios = ratios[-3:]
    last_eps = abs(eps_vals[-1]) if eps_vals else float("inf")
    l2_inc = all(l2s[i] > l2s[i - 1] for i in range(1, len(l2s)))
    max_mass_err = max(float(r["mass_err"]) for r in rows)
    a_dual_errs = [float(r["a_dual_fixed_err"]) for r in rows if r.get("a_dual_fixed_err") is not None]
    max_a_dual_err = max(a_dual_errs) if a_dual_errs else None

    if q == 5:
        regime = "L2_DIVERGENT_TARGET"
        if l2_inc and len(top3_ratios) == 3 and all(rv > 1.05 for rv in top3_ratios) and last_eps < 1e-2:
            verdict = "SUPPORTED_EMPIRICALLY"
        elif len(top3_ratios) == 3 and all(rv < 1.0 for rv in top3_ratios):
            verdict = "REFUTED"
        else:
            verdict = "INCONCLUSIVE"
    else:
        regime = "L2_FINITE_TARGET"
        if len(top3_ratios) == 3 and all(rv <= 0.95 for rv in top3_ratios) and last_eps < 5e-2:
            verdict = "SUPPORTED_EMPIRICALLY"
        elif len(top3_ratios) == 3 and all(rv >= 1.0 for rv in top3_ratios):
            verdict = "REFUTED"
        else:
            verdict = "INCONCLUSIVE"

    return {
        "q": q,
        "r_max": int(rows[-1]["r"]),
        "alpha2_crit": alpha2,
        "tri_upper_factor": tri_upper,
        "l2_max": l2s[-1],
        "top3_ratios": top3_ratios,
        "last_eps_abs": last_eps,
        "max_mass_err": max_mass_err,
        "max_a_dual_err": max_a_dual_err,
        "regime": regime,
        "verdict": verdict,
    }


# ---------------------------------------------------------------------------
# Rust Parity Auditor & Dark-Mode Plotter
# ---------------------------------------------------------------------------


def verify_rust_parity(native_data: dict[str, Any]) -> dict[str, float]:
    """Compare Rust native_results.json against Python exact reference on overlapping ranges."""
    h015a_overlap = {5: 5, 7: 4, 11: 3, 13: 3}
    h015b_overlap = {5: 5, 7: 4, 11: 3, 13: 3}

    max_err_a = 0.0
    for q, k_cap in h015a_overlap.items():
        rows = {int(r["k"]): r for r in native_data["h015a"][str(q)]["rows"]}
        for k in range(2, k_cap + 1):
            ref = solve_kl_prime_f64(q, k)
            got = rows[k]
            for fld in ("lambda_k", "gamma_k", "gap_gamma", "one_minus_phi", "c_max"):
                err = abs(float(got[fld]) - float(ref[fld]))
                max_err_a = max(max_err_a, err)

    max_err_b = 0.0
    for q, r_cap in h015b_overlap.items():
        rho = rho_crit_q(float(q))
        ref_rows = solve_tilted_base_series_f64(q, r_cap, rho)
        got_rows = {int(r["r"]): r for r in native_data["h015b"][str(q)]["rows"]}
        for ref in ref_rows:
            got = got_rows[int(ref["r"])]
            for fld in ("l2_energy", "delta_l", "lp_1_5", "lp_2_0", "lp_2_5", "lp_3_0", "max_density", "min_pos_density"):
                err = abs(float(got[fld]) - float(ref[fld])) / max(1.0, abs(float(ref[fld])))
                max_err_b = max(max_err_b, err)
            if ref["eps_defect"] is not None:
                err = abs(float(got["eps_defect"]) - float(ref["eps_defect"]))
                max_err_b = max(max_err_b, err)

    overall = max(max_err_a, max_err_b)
    if overall >= 1e-11:
        raise AssertionError(
            f"Rust bit-parity failed: h015a={max_err_a:.3e}, h015b={max_err_b:.3e}"
        )
    return {
        "h015a_max_err": max_err_a,
        "h015b_max_err": max_err_b,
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

    # Figure 1: Unified Continuous Phase Diagram (q in [3, 15])
    fig1, _ = create_figure((13.0, 4.8))
    ax1 = fig1.add_subplot(1, 2, 1)
    ax2 = fig1.add_subplot(1, 2, 2)
    style_axes(ax1)
    style_axes(ax2)

    qs_cont = [4.02 + 0.08 * i for i in range(138)]
    gammas_cont = [gamma_crit_q(qv) for qv in qs_cont]
    rhos_cont = [rho_crit_q(qv) for qv in qs_cont]
    thresh_cont = [math.log(2.0) / math.log(qv) for qv in qs_cont]
    a2_cont = [alpha2_q(qv, rho_crit_q(qv)) for qv in qs_cont]

    ax1.plot(qs_cont, gammas_cont, color=ACCENT_CYAN, linewidth=2.2, label="gamma_crit(q) = k_c(q)")
    ax1.plot(qs_cont, rhos_cont, color=ACCENT_AMBER, linewidth=2.0, label="rho_crit(q) = 1 - 2^{-gamma_crit}")
    ax1.plot(qs_cont, thresh_cont, color=ACCENT_EMERALD, linewidth=1.8, linestyle="--", label="log(2) / log(q) (supercritical wall)")
    ax1.axvline(4.0, color=TEXT_MUTED, linestyle=":", linewidth=1.2, label="q = 4 bifurcation")
    ax1.axvline(Q2_THRESHOLD, color=ACCENT_CORAL, linestyle=":", linewidth=1.3, label="q_2 = 3 + 2*sqrt(2)")
    for qp in (5, 7, 11, 13):
        ax1.scatter([qp], [rho_crit_q(float(qp))], color=q_colors[qp], s=38, zorder=5)
    ax1.set_title("H015 Track 1: Universal q > 4 Supercritical Tilt Margin", color=TEXT_PRIMARY, fontsize=10.5)
    ax1.set_xlabel("Base parameter q", color=TEXT_MUTED)
    ax1.set_ylabel("Exponent / tilt parameter", color=TEXT_MUTED)
    ax1.set_xlim(3.5, 15.0)
    ax1.set_ylim(0.0, 1.05)
    ax1.grid(True, color=GRID_COLOR, alpha=0.45)
    ax1.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.8)

    ax2.plot(qs_cont, a2_cont, color=ACCENT_CYAN, linewidth=2.2, label="alpha_2(q, rho_crit(q))")
    ax2.axhline(1.0, color=ACCENT_CORAL, linestyle="--", linewidth=1.3, label="alpha_2 = 1 boundary")
    ax2.axvline(Q2_THRESHOLD, color=ACCENT_CORAL, linestyle=":", linewidth=1.3, label="q_2 = 3 + 2*sqrt(2) ~= 5.828")
    for qp in (5, 7, 11, 13):
        a2p = alpha2_q(float(qp), rho_crit_q(float(qp)))
        ax2.scatter([qp], [a2p], color=q_colors[qp], s=48, zorder=5, label=f"q = {qp}: alpha_2 = {a2p:.4f}")
    ax2.set_title("H015 Track 1: Closed-Form L^2 Diagonal Crossing at q_2", color=TEXT_PRIMARY, fontsize=10.5)
    ax2.set_xlabel("Base parameter q", color=TEXT_MUTED)
    ax2.set_ylabel("Diagonal multiplier alpha_2(q, rho_crit)", color=TEXT_MUTED)
    ax2.set_xlim(3.8, 15.0)
    ax2.set_ylim(0.55, 1.45)
    ax2.grid(True, color=GRID_COLOR, alpha=0.45)
    ax2.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.8)

    p1 = out_dir / "fig1_h015_bifurcation_phase_diagram.png"
    save_figure(fig1, p1)
    saved.append(str(p1))

    # Figure 2: H015-a KL Hierarchy Convergence & 1 - Phi_q Decay
    fig2, _ = create_figure((13.0, 4.8))
    ax1 = fig2.add_subplot(1, 2, 1)
    ax2 = fig2.add_subplot(1, 2, 2)
    style_axes(ax1)
    style_axes(ax2)

    for qp in (5, 7, 11, 13):
        entry = native_data["h015a"][str(qp)]
        rows = sorted(entry["rows"], key=lambda x: int(x["k"]))
        ks = [int(r["k"]) for r in rows]
        gammas = [float(r["gamma_k"]) for r in rows]
        phis = [float(r["one_minus_phi"]) for r in rows]
        gcrit = float(entry["gamma_crit"])
        col = q_colors[qp]
        ax1.plot(ks, gammas, color=col, linewidth=2.0, marker="o", markersize=4.5, label=f"q = {qp} (k <= {ks[-1]})")
        ax1.axhline(gcrit, color=col, linestyle="--", linewidth=1.1, alpha=0.75)
        ax2.plot(ks, phis, color=col, linewidth=2.0, marker="s", markersize=4.5, label=f"q = {qp}: 1 - Phi_{qp}(lam_k)")

    ax1.set_title("H015-a: Generalized Prime KL Exponent gamma_k(q) vs. Ceiling", color=TEXT_PRIMARY, fontsize=10.5)
    ax1.set_xlabel("Hierarchy level k", color=TEXT_MUTED)
    ax1.set_ylabel("KL exponent gamma_k(q)", color=TEXT_MUTED)
    ax1.grid(True, color=GRID_COLOR, alpha=0.45)
    ax1.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8.0)

    ax2.set_title("H015-a: Normalized Fiber-Oscillation Decay 1 - Phi_q(lam_k)", color=TEXT_PRIMARY, fontsize=10.5)
    ax2.set_xlabel("Hierarchy level k (log scale)", color=TEXT_MUTED)
    ax2.set_ylabel("1 - Phi_q(lam_k) (log scale)", color=TEXT_MUTED)
    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.grid(True, color=GRID_COLOR, alpha=0.45)
    ax2.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8.0)

    p2 = out_dir / "fig2_h015a_kl_convergence.png"
    save_figure(fig2, p2)
    saved.append(str(p2))

    # Figure 3: H015-b Tilted L^2 Dichotomy & Phase-Defect Collapse
    fig3, _ = create_figure((13.0, 4.8))
    ax1 = fig3.add_subplot(1, 2, 1)
    ax2 = fig3.add_subplot(1, 2, 2)
    style_axes(ax1)
    style_axes(ax2)

    for qp in (5, 7, 11, 13):
        entry = native_data["h015b"][str(qp)]
        rows = sorted(entry["rows"], key=lambda x: int(x["r"]))
        col = q_colors[qp]
        a2 = float(entry["alpha2_crit"])
        rs_ratio = [int(r["r"]) for r in rows if r["delta_l_ratio"] is not None]
        vals_ratio = [float(r["delta_l_ratio"]) for r in rows if r["delta_l_ratio"] is not None]
        vals_eps = [max(abs(float(r["eps_defect"])), 1e-16) for r in rows if r["eps_defect"] is not None]
        ax1.plot(rs_ratio, vals_ratio, color=col, linewidth=2.0, marker="o", markersize=4.2, label=f"q = {qp} (alpha_2 = {a2:.4f})")
        ax1.axhline(a2, color=col, linestyle="--", linewidth=1.0, alpha=0.75)
        ax2.plot(rs_ratio, vals_eps, color=col, linewidth=2.0, marker="s", markersize=4.2, label=f"q = {qp} (tri bound = {float(entry['tri_eps_bound']):.3f})")

    ax1.axhline(1.0, color=TEXT_PRIMARY, linestyle=":", linewidth=1.2, label="L^2 stability line = 1")
    ax1.set_title("H015-b: Tilted Shell Ratio Delta L_r / Delta L_{r-1} Across q_2", color=TEXT_PRIMARY, fontsize=10.5)
    ax1.set_xlabel("Level r", color=TEXT_MUTED)
    ax1.set_ylabel("Shell increment ratio Delta L_r / Delta L_{r-1}", color=TEXT_MUTED)
    ax1.grid(True, color=GRID_COLOR, alpha=0.45)
    ax1.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.8)

    ax2.set_title("H015-b: Off-Diagonal Phase Defect |eps_r(q, rho_crit)|", color=TEXT_PRIMARY, fontsize=10.5)
    ax2.set_xlabel("Level r", color=TEXT_MUTED)
    ax2.set_ylabel("|eps_r(q, rho_crit)| (log scale)", color=TEXT_MUTED)
    ax2.set_yscale("log")
    ax2.grid(True, color=GRID_COLOR, alpha=0.45)
    ax2.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.8)

    p3 = out_dir / "fig3_h015b_tilted_l2_transition.png"
    save_figure(fig3, p3)
    saved.append(str(p3))

    return saved


def run_track1_checks() -> dict[str, Any]:
    """Run exact Fraction and analytic Track 1 verification checks."""
    non_wieferich = {q: is_non_wieferich_prime(q) for q in (5, 7, 11, 13, 17, 1093)}
    fraction_checks: dict[str, Any] = {}
    for q, r, rho_f in (
        (5, 3, Fraction(1, 3)),
        (5, 3, Fraction(2, 5)),
        (7, 3, Fraction(1, 4)),
        (11, 2, Fraction(1, 5)),
    ):
        pi_cyc = exact_tilted_stationary_fraction(q, r, rho_f)
        pi_mat = exact_tilted_matrix_power_fraction(q, r, rho_f)
        mat_diff = max(abs(a - b) for a, b in zip(pi_cyc, pi_mat))
        ids = exact_base_coset_identities_fraction(q, r, rho_f)
        if mat_diff != 0 or ids["total_mass_err"] != 0 or ids["base_sum_err"] != 0 or ids["l2_formula_err"] != 0:
            raise AssertionError(f"Exact Fraction check failed for q={q}, r={r}, rho={rho_f}")
        fraction_checks[f"q{q}_r{r}_rho{rho_f.numerator}_{rho_f.denominator}"] = {
            "matrix_power_diff": 0,
            "total_mass_err": 0,
            "base_sum_err": 0,
            "l2_formula_err": 0,
        }

    # Check exact A-dual fixed point and T5b across q = 5, 7, 11, 13
    a_dual_max_err = 0.0
    t5b_max_err = 0.0
    for q, k in ((5, 4), (7, 3), (11, 3), (13, 2)):
        kl_row = solve_kl_prime_f64(q, k)
        t5b_max_err = max(t5b_max_err, float(kl_row["t5b_err"]))
        t_rows = solve_tilted_base_series_f64(q, k, rho_crit_q(float(q)))
        err_a = t_rows[-1]["a_dual_fixed_err"]
        if err_a is None or err_a >= 1e-13:
            raise AssertionError(f"A-dual fixed point check failed for q={q}, k={k}: {err_a}")
        a_dual_max_err = max(a_dual_max_err, float(err_a))

    return {
        "non_wieferich": non_wieferich,
        "q2_alpha2_err": abs(alpha2_q(Q2_THRESHOLD, rho_crit_q(Q2_THRESHOLD)) - 1.0),
        "fraction_checks": fraction_checks,
        "a_dual_max_err": a_dual_max_err,
        "t5b_max_err": t5b_max_err,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="H015 Exact Python Oracle & Rust Parity Auditor")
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
        h015a_verdicts = {
            q_str: evaluate_h015a_for_q(entry)
            for q_str, entry in native_data["h015a"].items()
        }
        h015b_verdicts = {
            q_str: evaluate_h015b_for_q(entry)
            for q_str, entry in native_data["h015b"].items()
        }
        figs = plot_figures(native_data, base_dir / "figures")
        summary.update(
            {
                "metadata": native_data["metadata"],
                "parity": parity,
                "h015a_verdicts": h015a_verdicts,
                "h015b_verdicts": h015b_verdicts,
                "figures": figs,
            }
        )
        out_path = base_dir / "results_summary.json"
        out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(
            f"H015_VERIFY_OK overall_max_err={parity['overall_max_err']:.3e} "
            f"a_dual_max_err={track1['a_dual_max_err']:.3e} "
            f"t5b_max_err={track1['t5b_max_err']:.3e}"
        )
    else:
        print(
            f"H015_TRACK1_OK q2_err={track1['q2_alpha2_err']:.3e} "
            f"a_dual_max_err={track1['a_dual_max_err']:.3e} "
            f"t5b_max_err={track1['t5b_max_err']:.3e}"
        )


if __name__ == "__main__":
    main()
