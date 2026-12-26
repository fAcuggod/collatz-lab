"""H014 Exact Python Oracle, Rust Bit-Parity Auditor, Verdict Engine & Dark-Mode Plotter.

Track 1 checks (exact int / Fraction & complex double):
  - Theorem A1: stationarity pi_r T_r = pi_r, marginal consistency, |A_r(delta)| <= 2^floor((2+delta)r)
                for prime & composite odd q >= 5 (with q = 3 H013/H010 compatibility check).
  - Lemma A3: exact Fraction cross-identity L_r - (q/3) L_{r-1} = (2/3) int f_{r-1}(z) f_r(q z + 1) dmu_q
              (proving L_r >= (q/3)^r), exact Fourier functional equation, Parseval shell sum,
              d_q-orthogonality vanishing, S_{r-1} Neumann reduction parity, and sharpened
              multiplicative-order shell bounds for q in {3, 5, 7, 9, 15}.

Track 2 (--verify-rust):
  - Validates bit-for-bit parity (< 1e-12) against native/crates/h014-adic-measure on overlapping ranges
    (q=5: r<=5, q=7: r<=4 for H014-b; q=3: r<=8, q=5: r<=5, q=7: r<=4 for H014-c), evaluates all
    H014-b/c 3-way verdicts, writes results_summary.json, and renders 2 dark-mode figures via
    collatz_lab.viz._style.
"""

from __future__ import annotations

import argparse
import cmath
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any

ALPHA_GRID: tuple[float, ...] = (0.0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0)


def ord_mod(base: int, mod: int) -> int:
    """Multiplicative order of `base` modulo odd `mod >= 3`."""
    if mod <= 1 or math.gcd(base, mod) != 1:
        raise ValueError(f"Expected coprime base={base}, mod={mod}")
    d = 1
    cur = base % mod
    while cur != 1:
        cur = (cur * base) % mod
        d += 1
    return d


def exact_stationary_fraction(q: int, r: int) -> list[Fraction]:
    """Exact Fraction stationary measure pi_r^{(q)} on Z/q^r Z for any odd q >= 3, r >= 0."""
    if q < 3 or q % 2 == 0:
        raise ValueError(f"Expected odd q >= 3, got {q}")
    if r < 0:
        raise ValueError(f"Expected r >= 0, got {r}")
    pi: list[Fraction] = [Fraction(1, 1)]
    for lvl in range(1, r + 1):
        mod = q**lvl
        b = [Fraction(0, 1)] * mod
        for y in range(mod):
            w = (2 * y) % mod
            if w % q == 1:
                b[y] = Fraction(1, 2) * pi[(w - 1) // q]
        visited = [False] * mod
        new_pi = [Fraction(0, 1)] * mod
        for start in range(mod):
            if visited[start]:
                continue
            orbit: list[int] = []
            cur = start
            while not visited[cur]:
                visited[cur] = True
                orbit.append(cur)
                cur = (2 * cur) % mod
            length = len(orbit)
            denom = Fraction(1, 1) - Fraction(1, 1 << length)
            for i in range(length):
                acc = Fraction(0, 1)
                for j in range(length):
                    bj = b[orbit[(i + j) % length]]
                    if bj:
                        acc += bj * Fraction(1, 1 << j)
                new_pi[orbit[i]] = acc / denom
        pi = new_pi
    return pi


def exact_transition_matrix(q: int, r: int) -> list[list[Fraction]]:
    """Exact Fraction Syracuse transition matrix T_r^{(q)}(m -> y) on Z/q^r Z."""
    mod = q**r
    if r == 0:
        return [[Fraction(1, 1)]]
    mat = [[Fraction(0, 1) for _ in range(mod)] for _ in range(mod)]
    inv2 = pow(2, -1, mod)
    for m in range(mod):
        target = (q * m + 1) % mod
        # Walk y_v = 2^{-v} * target for v >= 1 until orbit repeats
        seen: dict[int, int] = {}
        cur = (inv2 * target) % mod
        v = 1
        orbit: list[int] = []
        while cur not in seen:
            seen[cur] = v - 1
            orbit.append(cur)
            cur = (inv2 * cur) % mod
            v += 1
        length = len(orbit)
        denom = Fraction(1, 1) - Fraction(1, 1 << length)
        for idx, y in enumerate(orbit):
            mat[m][y] = Fraction(1, 1 << (idx + 1)) / denom
    return mat


def exact_stationary_matrix_power(q: int, r: int) -> list[Fraction]:
    """Independent exact oracle: compute (T_r^{(q)})^r applied to delta_0 (r-step nilpotency)."""
    mod = q**r
    if r == 0:
        return [Fraction(1, 1)]
    mat = exact_transition_matrix(q, r)
    vec = [Fraction(0, 1)] * mod
    vec[0] = Fraction(1, 1)
    for _ in range(r):
        nxt = [Fraction(0, 1)] * mod
        for m, vm in enumerate(vec):
            if vm:
                row = mat[m]
                for y, p in enumerate(row):
                    if p:
                        nxt[y] += vm * p
        vec = nxt
    return vec


def exact_cross_identity_check(q: int, r: int) -> dict[str, Any]:
    """Exact Fraction verification of the universal odd-q cross-identity (Lemma A3 prerequisite)."""
    assert r >= 1
    pi_prev = exact_stationary_fraction(q, r - 1)
    pi_curr = exact_stationary_fraction(q, r)
    m_prev = q ** (r - 1)
    m_curr = q**r
    l_prev = Fraction(m_prev, 1) * sum(p * p for p in pi_prev)
    l_curr = Fraction(m_curr, 1) * sum(p * p for p in pi_curr)
    # (2/3) * integral_{Z_q} f_{r-1}(z) f_r(q z + 1) dmu_q(z)
    # = (2/3) * (1 / q^{r-1}) * sum_{z mod q^{r-1}} (q^{r-1} pi_{r-1}(z)) * (q^r pi_r(q z + 1))
    cross = Fraction(2, 3) * Fraction(m_curr, 1) * sum(
        pi_prev[z] * pi_curr[q * z + 1] for z in range(m_prev)
    )
    lhs = l_curr - Fraction(q, 3) * l_prev
    # Martingale orthogonality: int (f_r - f_{r-1})^2 dmu_q == L_r - L_{r-1}
    mart_sq = Fraction(1, m_curr) * sum(
        (Fraction(m_curr, 1) * pi_curr[y] - Fraction(m_prev, 1) * pi_prev[y % m_prev]) ** 2
        for y in range(m_curr)
    )
    return {
        "q": q,
        "r": r,
        "L_prev": l_prev,
        "L_curr": l_curr,
        "cross_diff": lhs - cross,
        "martingale_diff": mart_sq - (l_curr - l_prev),
    }


def exact_typical_prefix_count(r: int, max_sum: int) -> int:
    """Count tuples (g_0,...,g_{r-1}) in N_+^r with sum <= max_sum (equals C(max_sum, r))."""
    if max_sum < r:
        return 0
    return math.comb(max_sum, r)


def solve_single_coset_f64(q: int, max_r: int) -> list[dict[str, Any]]:
    """Fast single-coset float64 solver matching the Rust algorithm on small levels."""
    d_q = ord_mod(2, q)
    # Base coset: y == 2^{-1} mod q (the unique coset where 2y == 1 mod q).
    # For odd q, 2^{-1} mod q = (q + 1) // 2.
    # For j = 0..d_q-1, residues in coset 2^{-1-j} mod q satisfy pi_r(y) = 2^{-j} * pi_r(2^j y).
    # Recurrence on base coset: pi_r(y) = 2^{-d_q} pi_r(2^{d_q} y) + (1/2) pi_{r-1}((2y - 1)/q).
    rows: list[dict[str, Any]] = []
    prev_full = [1.0]  # r = 0: pi_0(0) = 1
    prev_l = 1.0
    prev_h1 = 0.0
    prev_h_alpha: dict[float, float] = {a: 0.0 for a in ALPHA_GRID}

    for r in range(1, max_r + 1):
        mod = q**r
        n_base = q ** (r - 1)
        y_base_mod_q = (q + 1) // 2  # 2*y_base == 1 mod q
        step_mul = pow(2, d_q, mod)
        factor = 0.5**d_q

        # Build base coset values: index i in 0..n_base-1 represents y = y_base_mod_q + q * i
        # Wait: map y -> idx = (y - y_base_mod_q) // q
        b = [0.0] * n_base
        for i in range(n_base):
            y = y_base_mod_q + q * i
            w = (2 * y) % mod
            src = (w - 1) // q
            b[i] = 0.5 * prev_full[src]

        # Walk orbits of *2^{d_q} mod q^r on the base coset
        visited = [False] * n_base
        base_pi = [0.0] * n_base
        for start in range(n_base):
            if visited[start]:
                continue
            orbit: list[int] = []
            cur_idx = start
            while not visited[cur_idx]:
                visited[cur_idx] = True
                orbit.append(cur_idx)
                y_cur = y_base_mod_q + q * cur_idx
                y_nxt = (step_mul * y_cur) % mod
                cur_idx = (y_nxt - y_base_mod_q) // q
            length = len(orbit)
            # Closed-form backward recursion on orbit:
            # base_pi[orbit[k]] = factor * base_pi[orbit[(k+1)%L]] + b[orbit[k]]
            acc = 0.0
            pow_f = 1.0
            for j in range(length):
                acc += pow_f * b[orbit[j]]
                pow_f *= factor
            base_pi[orbit[0]] = acc / (1.0 - pow_f)
            for k in range(length - 1, 0, -1):
                base_pi[orbit[k]] = b[orbit[k]] + factor * base_pi[orbit[(k + 1) % length]]

        # Expand full pi_r on Z/q^r Z (only used on small r in Python oracle)
        full_pi = [0.0] * mod
        inv2 = pow(2, -1, mod)
        for i in range(n_base):
            val = base_pi[i]
            y = y_base_mod_q + q * i
            for j in range(d_q):
                full_pi[y] = val
                y = (inv2 * y) % mod
                val *= 0.5

        mass = sum(full_pi)
        mass_err = abs(mass - 1.0)
        l_r = float(mod) * sum(v * v for v in full_pi)
        delta_l_r = l_r - prev_l

        log_q = math.log(q)
        supp_size = sum(1 for v in full_pi if v > 0.0)
        h_alpha: dict[float, float] = {}
        d_cap: dict[float, float] = {}
        d_diff: dict[float, float] = {}
        for a in ALPHA_GRID:
            if a == 0.0:
                ha = math.log(supp_size) / log_q
            elif a == 1.0:
                ha = -sum(v * math.log(v) for v in full_pi if v > 0.0) / log_q
            else:
                s_a = sum(v**a for v in full_pi if v > 0.0)
                ha = math.log(s_a) / ((1.0 - a) * log_q)
            h_alpha[a] = ha
            d_cap[a] = ha / r
            d_diff[a] = ha - prev_h_alpha[a]

        d_kl_q = float(r) - h_alpha[1.0]
        delta_d_kl_q = d_kl_q - (float(r - 1) - prev_h1)
        rows.append(
            {
                "q": q,
                "r": r,
                "d_q": d_q,
                "supp_size": supp_size,
                "mass_err": mass_err,
                "l_r": l_r,
                "delta_l_r": delta_l_r,
                "d_kl_q": d_kl_q,
                "delta_d_kl_q": delta_d_kl_q,
                "r_delta_d_kl_q": r * delta_d_kl_q,
                "H_alpha": h_alpha,
                "D_alpha": d_cap,
                "d_alpha": d_diff,
                "full_pi": full_pi,
            }
        )
        prev_full = full_pi
        prev_l = l_r
        prev_h1 = h_alpha[1.0]
        prev_h_alpha = h_alpha
    return rows


def dft_qadic(pi: list[float]) -> list[complex]:
    """Exact radix-q Cooley-Tukey DFT: phi[a] = sum_{y} pi[y] * exp(2 pi i a y / N)."""
    n = len(pi)
    if n == 1:
        return [complex(pi[0], 0.0)]
    # Factor out smallest prime factor p of n
    p = 2
    while p * p <= n and n % p != 0:
        p += 1
    if n % p != 0:
        p = n
    if p == n:
        out: list[complex] = []
        for a in range(n):
            acc = 0j
            for y, val in enumerate(pi):
                if val:
                    acc += val * cmath.exp(2j * math.pi * ((a * y) % n) / n)
            out.append(acc)
        return out
    m = n // p
    sub = [dft_qadic(pi[j::p]) for j in range(p)]
    out = [0j] * n
    twiddles = [cmath.exp(2j * math.pi * k / n) for k in range(n)]
    for k in range(m):
        for r_idx in range(p):
            a = k + r_idx * m
            acc = 0j
            for j in range(p):
                acc += sub[j][k] * twiddles[(a * j) % n]
            out[a] = acc
    return out


def fourier_shell_analysis(q: int, rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Compute Lemma A3 Fourier functional eq, d_q-orthogonality, S_{r-1} Neumann & M_inf."""
    d_q = ord_mod(2, q)
    out: list[dict[str, Any]] = []
    prev_phi: list[complex] | None = None
    prev_dl: float | None = None

    for row in rows:
        r = row["r"]
        mod = q**r
        pi = row["full_pi"]
        phi = dft_qadic(pi)
        inv2 = pow(2, -1, mod)

        # Functional equation check on ALL a in Z/q^r Z
        fe_max_err = 0.0
        for a in range(mod):
            a_half = (inv2 * a) % mod
            lhs = phi[a] - 0.5 * phi[a_half]
            rhs = 0.5 * cmath.exp(2j * math.pi * a_half / mod) * phi[(q * a_half) % mod]
            fe_max_err = max(fe_max_err, abs(lhs - rhs))

        shell = [a for a in range(mod) if a % q != 0]
        dl_fourier = sum(abs(phi[a]) ** 2 for a in shell)
        parseval_err = abs(dl_fourier - row["delta_l_r"])
        m_inf = 0.0
        argmax_a = -1
        for a in shell:
            val = abs(phi[a])
            if val > m_inf:
                m_inf = val
                argmax_a = a
        rms = math.sqrt(dl_fourier / len(shell))
        peak_to_rms = m_inf / rms if rms > 0 else 0.0

        eps_spatial: float | None = None
        eps_neumann: float | None = None
        eps_parity_err: float | None = None
        non_mult_orth_err: float | None = None
        if r >= 2 and prev_phi is not None and prev_dl is not None:
            eps_spatial = row["delta_l_r"] / ((q / 3.0) * prev_dl) - 1.0
            # Direct S_r check of d_q-orthogonality vanishing on small r
            if mod <= 2500:
                h_r = {
                    a: cmath.exp(2j * math.pi * ((inv2 * a) % mod) / mod)
                    * phi[(q * ((inv2 * a) % mod)) % mod]
                    for a in shell
                }
                h_norm2 = sum(abs(v) ** 2 for v in h_r.values())
                max_non_mult = 0.0
                for k in range(1, min(2 * d_q, 12)):
                    if k % d_q == 0:
                        continue
                    inv2k = pow(inv2, k, mod)
                    ip = sum(h_r[(inv2k * a) % mod] * h_r[a].conjugate() for a in shell)
                    max_non_mult = max(max_non_mult, abs(ip) / h_norm2)
                non_mult_orth_err = max_non_mult

            # Exact S_{r-1} Neumann reduction (Lemma A3.3)
            m_prev = q ** (r - 1)
            inv2_prev = pow(2, -1, m_prev)
            s_prev = [a for a in range(m_prev) if a % q != 0]
            max_m = max(1, math.ceil(56 / d_q))
            eps_acc = 0.0
            for m_idx in range(1, max_m + 1):
                k = m_idx * d_q
                rem_r = pow(2, k, mod)
                assert (rem_r - 1) % q == 0
                b_k_mod = ((rem_r - 1) // q) % m_prev
                inv2k_prev = pow(inv2_prev, k, m_prev)
                coeff = (inv2k_prev * b_k_mod) % m_prev
                re_sum = 0.0
                for a in s_prev:
                    a_shift = (inv2k_prev * a) % m_prev
                    phase = cmath.exp(-2j * math.pi * ((coeff * a) % m_prev) / m_prev)
                    re_sum += (phase * prev_phi[a_shift] * prev_phi[a].conjugate()).real
                eps_acc += (0.5**k) * re_sum
            eps_neumann = 2.0 * eps_acc / prev_dl
            eps_parity_err = abs(eps_spatial - eps_neumann)

        out.append(
            {
                "q": q,
                "r": r,
                "d_q": d_q,
                "delta_l_r": row["delta_l_r"],
                "fe_max_err": fe_max_err,
                "parseval_err": parseval_err,
                "non_mult_orth_err": non_mult_orth_err,
                "eps_spatial": eps_spatial,
                "eps_neumann": eps_neumann,
                "eps_parity_err": eps_parity_err,
                "m_inf": m_inf,
                "rms": rms,
                "peak_to_rms": peak_to_rms,
                "argmax_a": argmax_a,
            }
        )
        prev_phi = phi
        prev_dl = row["delta_l_r"]
    return out


def verify_track1_identities() -> dict[str, Any]:
    """Exact verification of Track 1 (Theorem A1 & Lemma A3) across prime and composite odd q."""
    a1_checks: list[dict[str, Any]] = []
    for q, max_r in ((3, 3), (5, 2), (7, 2), (9, 2)):
        pi_prev = exact_stationary_fraction(q, max_r - 1)
        pi_curr = exact_stationary_fraction(q, max_r)
        pi_mat = exact_stationary_matrix_power(q, max_r)
        mat_diff = max(abs(a - b) for a, b in zip(pi_curr, pi_mat))
        m_prev = q ** (max_r - 1)
        marg_diff = max(
            abs(sum(pi_curr[a + j * m_prev] for j in range(q)) - pi_prev[a])
            for a in range(m_prev)
        )
        a1_checks.append(
            {
                "q": q,
                "r": max_r,
                "matrix_power_diff": str(mat_diff),
                "marginal_diff": str(marg_diff),
                "dim_h_bound": (2.0 / math.log2(q)) if q >= 5 else None,
            }
        )
    # Subset-injection cardinality check: C(M, r) <= 2^M
    card_ok = all(
        exact_typical_prefix_count(r, m) <= (1 << m)
        for r in range(1, 9)
        for m in range(0, 25)
    )

    cross_checks: list[dict[str, Any]] = []
    for q, max_r in ((3, 4), (5, 3), (7, 2), (9, 2)):
        for r in range(1, max_r + 1):
            chk = exact_cross_identity_check(q, r)
            cross_checks.append(
                {
                    "q": q,
                    "r": r,
                    "cross_diff": str(chk["cross_diff"]),
                    "L_curr": float(chk["L_curr"]),
                }
            )

    a3_checks: list[dict[str, Any]] = []
    for q, max_r in ((3, 5), (5, 4), (7, 3), (9, 3), (15, 2)):
        d_q = ord_mod(2, q)
        rows = solve_single_coset_f64(q, max_r)
        frows = fourier_shell_analysis(q, rows)
        bound = 2.0 / ((1 << d_q) - 1)
        for fr in frows:
            in_sharp = True
            if fr["r"] >= 2 and fr["eps_spatial"] is not None:
                in_sharp = abs(fr["eps_spatial"]) <= bound + 1e-12
            a3_checks.append(
                {
                    "q": q,
                    "r": fr["r"],
                    "d_q": d_q,
                    "fe_max_err": fr["fe_max_err"],
                    "parseval_err": fr["parseval_err"],
                    "non_mult_orth_err": fr["non_mult_orth_err"],
                    "eps_spatial": fr["eps_spatial"],
                    "eps_neumann": fr["eps_neumann"],
                    "eps_parity_err": fr["eps_parity_err"],
                    "eps_sharp_bound": bound,
                    "in_sharp_bound": in_sharp,
                }
            )

    return {
        "A1": {"stationarity_and_marginal": a1_checks, "subset_injection_ok": card_ok},
        "A3_cross_identity": cross_checks,
        "A3": a3_checks,
    }


def _ols_fit(xs: list[float], ys: list[float]) -> tuple[float, float, float]:
    """Simple ordinary least squares returning (slope, intercept, r_squared)."""
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    syy = sum((y - my) ** 2 for y in ys)
    slope = sxy / sxx if sxx > 0 else 0.0
    intercept = my - slope * mx
    if syy > 0:
        ss_res = sum((y - (slope * x + intercept)) ** 2 for x, y in zip(xs, ys))
        r2 = max(0.0, 1.0 - ss_res / syy)
    else:
        r2 = 1.0
    return slope, intercept, r2


def _ols_slope(xs: list[float], ys: list[float]) -> tuple[float, float]:
    """Simple ordinary least squares returning (slope, intercept)."""
    slope, intercept, _ = _ols_fit(xs, ys)
    return slope, intercept


def evaluate_h014b_for_q(q: int, rows: list[dict[str, Any]]) -> dict[str, Any]:
    """Evaluate H014-b dual-tail (b1) and multifractal Rényi spectrum (b2) for q in {5, 7}."""
    by_r = {int(row["r"]): row for row in rows}
    max_r = max(by_r)
    bound_2_log2_q = 2.0 / math.log2(q)
    log_q_3 = math.log(3.0) / math.log(q)

    def get_d(r: int, alpha: float) -> float:
        d_dict = by_r[r]["d_alpha"]
        for key in (f"{alpha:g}", f"{alpha:.1f}", f"{alpha:.2f}", str(alpha)):
            if key in d_dict:
                return float(d_dict[key])
        raise KeyError(f"Alpha key {alpha} missing in {list(d_dict.keys())}")

    d1_seq = {r: get_d(r, 1.0) for r in range(1, max_r + 1)}
    delta_seq = {r: d1_seq[r] - d1_seq[r - 1] for r in range(2, max_r + 1)}
    lambda_seq = {
        r: (delta_seq[r] / delta_seq[r - 1] if delta_seq[r - 1] != 0.0 else float("nan"))
        for r in range(3, max_r + 1)
    }
    g_obs = bound_2_log2_q - d1_seq[max_r]
    g_min = 0.010 if q == 5 else 0.0015
    refute_gap = 1e-3 if q == 5 else 5e-4

    # Geometric Aitken tail check
    lam_top3 = [lambda_seq[r] for r in range(max_r - 2, max_r + 1)]
    geo_valid = (
        delta_seq[max_r] > 0.0
        and all(0.0 < lv < 0.85 for lv in lam_top3)
        and (lam_top3[2] <= lam_top3[1] <= lam_top3[0])
    )
    tail_geo: float | None = None
    if delta_seq[max_r] > 0.0 and 0.0 < lambda_seq[max_r] < 1.0:
        tail_geo = delta_seq[max_r] * lambda_seq[max_r] / (1.0 - lambda_seq[max_r])

    # Algebraic tail fit: Delta_r ~ c * r^{-(beta + 1)} on top 4 levels (max_r-3 .. max_r)
    # Discrete sum_{k > max_r} c * k^{-(beta+1)} approximated by midpoint integral from max_r + 0.5
    alg_rs = list(range(max_r - 3, max_r + 1))
    alg_valid = all(delta_seq[r] > 0.0 for r in alg_rs)
    beta_alg: float | None = None
    r2_alg: float | None = None
    tail_alg: float | None = None
    if alg_valid:
        xs = [math.log(float(r)) for r in alg_rs]
        ys = [math.log(delta_seq[r]) for r in alg_rs]
        slope, intercept, r2_alg = _ols_fit(xs, ys)
        beta_alg = -slope - 1.0
        c_alg = math.exp(intercept)
        if beta_alg > 0.0:
            tail_alg = c_alg / (beta_alg * ((float(max_r) + 0.5) ** beta_alg))

    # 3-way verdict for (b1) with explicit R^2 >= 0.95 and geometric/algebraic agreement guard
    if delta_seq[max_r] <= 0.0 or lambda_seq[max_r] <= 0.0:
        b1_verdict = "INCONCLUSIVE"
        tail_cons = None
        extrap_gap = None
    elif (
        beta_alg is None
        or beta_alg < 1.0
        or tail_alg is None
        or r2_alg is None
        or r2_alg < 0.95
    ):
        b1_verdict = "INCONCLUSIVE"
        tail_cons = tail_alg if tail_alg is not None else tail_geo
        extrap_gap = (g_obs - tail_cons) if tail_cons is not None else None
    else:
        tail_cons = max(tail_alg, tail_geo if tail_geo is not None else 0.0)
        extrap_gap = g_obs - tail_cons
        geo_refutes = (
            tail_geo is not None
            and ((g_obs - tail_geo) <= refute_gap or tail_geo > 0.50 * g_obs)
        )
        alg_refutes = (g_obs - tail_alg) <= refute_gap or tail_alg > 0.50 * g_obs
        if geo_valid and g_obs >= g_min and tail_cons <= 0.20 * g_obs:
            b1_verdict = "SUPPORTED_EMPIRICALLY"
        elif geo_refutes and alg_refutes:
            # Unanimous refutation by both conservative geometric lower tail and well-fit algebraic tail
            b1_verdict = "REFUTED"
        else:
            # Disagreement between geometric and algebraic tails or intermediate tail band
            b1_verdict = "INCONCLUSIVE"

    # (b2) Multifractal spectrum & H012 consistency check
    d_top = {f"{a:g}": get_d(max_r, a) for a in ALPHA_GRID}
    d0 = get_d(max_r, 0.0)
    d05 = get_d(max_r, 0.5)
    d1 = get_d(max_r, 1.0)
    d15 = get_d(max_r, 1.5)
    d2 = get_d(max_r, 2.0)
    strict_mono = d0 > d05 > d1 > d15 > d2
    d1_minus_d2 = d1 - d2
    h012_d2_err = abs(d2 - log_q_3)
    b2_verdict = (
        "SUPPORTED_EMPIRICALLY" if (strict_mono and d1_minus_d2 >= 0.10) else "REFUTED"
    )

    return {
        "q": q,
        "max_r": max_r,
        "bound_2_over_log2_q": bound_2_log2_q,
        "log_q_3": log_q_3,
        "d1_top4": {str(r): d1_seq[r] for r in range(max_r - 3, max_r + 1)},
        "delta_d1_top4": {str(r): delta_seq[r] for r in range(max_r - 3, max_r + 1)},
        "lambda_top4": {str(r): lambda_seq[r] for r in range(max_r - 3, max_r + 1)},
        "g_obs": g_obs,
        "geo_valid_nonincreasing": geo_valid,
        "tail_geo": tail_geo,
        "beta_alg": beta_alg,
        "r2_alg": r2_alg,
        "tail_alg": tail_alg,
        "tail_conservative": tail_cons,
        "extrapolated_gap": extrap_gap,
        "extrapolated_gap_geo": (g_obs - tail_geo) if tail_geo is not None else None,
        "b1_verdict": b1_verdict,
        "d_alpha_at_max_r": d_top,
        "strict_mono_d0_to_d2": strict_mono,
        "d1_minus_d2": d1_minus_d2,
        "h012_d2_err": h012_d2_err,
        "h012_d2_consistent": h012_d2_err <= 0.001,
        "b2_verdict": b2_verdict,
    }


def evaluate_h014c_for_q(q: int, rows: list[dict[str, Any]]) -> dict[str, Any]:
    """Evaluate H014-c (c1) phase decorrelation & (c2) finite-window Fourier decay."""
    by_r = {int(row["r"]): row for row in rows}
    max_r = max(by_r)
    eps_target_r = {3: 14, 5: 10, 7: 8}[q]

    # (c1) Phase defect epsilon_r(q)
    eps_pairs = [
        (r, abs(float(by_r[r]["eps_spatial"])))
        for r in range(2, max_r + 1)
        if by_r[r].get("eps_spatial") is not None and abs(float(by_r[r]["eps_spatial"])) > 0.0
    ]
    fit_rs = [float(r) for r, _ in eps_pairs[-6:]]
    fit_ys = [math.log(v) for _, v in eps_pairs[-6:]]
    slope_eps, _, r2_eps = _ols_fit(fit_rs, fit_ys)
    theta_q = math.exp(slope_eps)

    parity_errs = [
        float(by_r[r]["eps_parity_err"])
        for r in range(2, max_r + 1)
        if by_r[r].get("eps_parity_err") is not None
    ]
    max_parity_err = max(parity_errs) if parity_errs else float("inf")
    top4_eps = [abs(float(by_r[r]["eps_spatial"])) for r in range(max_r - 3, max_r + 1)]
    eps_at_target = abs(float(by_r[eps_target_r]["eps_spatial"]))

    if all(v > 1e-3 for v in top4_eps) or theta_q >= 1.0:
        c1_verdict = "REFUTED"
    elif theta_q <= 0.70 and eps_at_target <= 1e-3 and max_parity_err < 1e-12:
        c1_verdict = "SUPPORTED_EMPIRICALLY"
    else:
        c1_verdict = "INCONCLUSIVE"

    # (c2) Finite-window Fourier shell supremum M_inf(q, r)
    fft_rs = sorted(r for r, row in by_r.items() if row.get("m_inf") is not None)
    max_fft_r = max(fft_rs)
    top6 = fft_rs[-6:]
    slope_exp, _ = _ols_slope([float(r) for r in top6], [math.log(float(by_r[r]["m_inf"])) for r in top6])
    beta_q = math.exp(slope_exp)
    slope_pow, _ = _ols_slope(
        [math.log(float(r)) for r in top6], [math.log(float(by_r[r]["m_inf"])) for r in top6]
    )
    kappa_q = -slope_pow
    m_inf_top = float(by_r[max_fft_r]["m_inf"])
    top4_fft = [float(by_r[r]["m_inf"]) for r in fft_rs[-4:]]
    mono_top4 = all(top4_fft[i] < top4_fft[i - 1] for i in range(1, len(top4_fft)))

    if q == 3:
        if beta_q > 0.90 or m_inf_top >= 0.05:
            c2_verdict = "REFUTED"
        elif beta_q <= 0.85 and m_inf_top < 0.02:
            c2_verdict = "SUPPORTED_EMPIRICALLY"
        else:
            c2_verdict = "INCONCLUSIVE"
    else:
        if (not mono_top4) or (m_inf_top >= 0.15 and kappa_q < 0.5):
            c2_verdict = "REFUTED"
        elif mono_top4 and m_inf_top < 0.10 and (kappa_q > 1.0 or beta_q < 0.92):
            c2_verdict = "SUPPORTED_EMPIRICALLY"
        else:
            c2_verdict = "INCONCLUSIVE"

    return {
        "q": q,
        "max_spatial_r": max_r,
        "max_fft_r": max_fft_r,
        "theta_q": theta_q,
        "r2_eps_fit": r2_eps,
        "eps_at_target_r": {"r": eps_target_r, "abs_eps": eps_at_target},
        "max_abs_eps_top4": max(top4_eps),
        "max_neumann_parity_err": max_parity_err,
        "c1_verdict": c1_verdict,
        "m_inf_at_max_fft_r": m_inf_top,
        "rms_at_max_fft_r": float(by_r[max_fft_r]["rms"]),
        "peak_to_rms_at_max_fft_r": float(by_r[max_fft_r]["peak_to_rms"]),
        "beta_q_exp_fit": beta_q,
        "kappa_q_pow_fit": kappa_q,
        "mono_top4_shells": mono_top4,
        "c2_verdict": c2_verdict,
    }


def verify_rust_parity(native_data: dict[str, Any]) -> dict[str, float]:
    """Compare Python oracle against Rust output on overlapping small ranges."""
    overlaps = ((3, 8), (5, 5), (7, 4))
    max_b_err = 0.0
    max_c_err = 0.0

    for q, max_r in overlaps:
        py_rows = solve_single_coset_f64(q, max_r)
        py_frows = fourier_shell_analysis(q, py_rows)

        if q >= 5:
            rs_b = {int(row["r"]): row for row in native_data["h014b"][f"q{q}"]}
            for pr in py_rows:
                rr = rs_b[pr["r"]]
                assert int(rr["supp_size"]) == pr["supp_size"]
                max_b_err = max(max_b_err, abs(pr["l_r"] - float(rr["l_r"])) / max(1.0, pr["l_r"]))
                for a in ALPHA_GRID:
                    a_key = f"{a:g}"
                    rs_h = float(
                        rr["H_alpha"].get(a_key, rr["H_alpha"].get(f"{a:.1f}", rr["H_alpha"].get(f"{a:.2f}")))
                    )
                    max_b_err = max(max_b_err, abs(pr["H_alpha"][a] - rs_h))

        rs_c = {int(row["r"]): row for row in native_data["h014c"][f"q{q}"]}
        for pfr in py_frows:
            rfr = rs_c[pfr["r"]]
            max_c_err = max(max_c_err, abs(pfr["delta_l_r"] - float(rfr["delta_l_r"])))
            max_c_err = max(max_c_err, abs(pfr["m_inf"] - float(rfr["m_inf"])))
            max_c_err = max(max_c_err, abs(pfr["rms"] - float(rfr["rms"])))
            if pfr["eps_spatial"] is not None:
                max_c_err = max(max_c_err, abs(pfr["eps_spatial"] - float(rfr["eps_spatial"])))
                max_c_err = max(max_c_err, abs(pfr["eps_neumann"] - float(rfr["eps_neumann"])))

    return {
        "h014b_max_err": max_b_err,
        "h014c_max_err": max_c_err,
        "overall_max_err": max(max_b_err, max_c_err),
    }


def plot_figures(native_data: dict[str, Any], out_dir: Path) -> list[str]:
    """Generate 2 dark-mode research figures (H014-b & H014-c) via collatz_lab.viz._style."""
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

    # Figure 1: H014-b Full Rényi Spectrum d_alpha(q, r_max) & d_1(q, r) approach to 2/log2(q)
    fig1, _ = create_figure((12.2, 4.8))
    ax1 = fig1.add_subplot(1, 2, 1)
    ax2 = fig1.add_subplot(1, 2, 2)
    style_axes(ax1)
    style_axes(ax2)

    for q, col in ((5, ACCENT_CYAN), (7, ACCENT_AMBER)):
        b_rows = sorted(native_data["h014b"][f"q{q}"], key=lambda x: int(x["r"]))
        top = b_rows[-1]
        d_vals = [
            float(top["d_alpha"].get(f"{a:g}", top["d_alpha"].get(f"{a:.1f}", top["d_alpha"].get(f"{a:.2f}"))))
            for a in ALPHA_GRID
        ]
        ax1.plot(ALPHA_GRID, d_vals, color=col, linewidth=2.0, marker="o", markersize=4.0, label=f"q = {q} (r = {top['r']})")
        ax1.axhline(2.0 / math.log2(q), color=col, linestyle="--", linewidth=1.0, alpha=0.75)
        ax1.axhline(math.log(3.0) / math.log(q), color=col, linestyle=":", linewidth=1.1, alpha=0.85)

        rs_b = [int(row["r"]) for row in b_rows]
        d1_vals = [
            float(row["d_alpha"].get("1", row["d_alpha"].get("1.0")))
            for row in b_rows
        ]
        gaps = [2.0 / math.log2(q) - v for v in d1_vals]
        ax2.plot(rs_b[1:], gaps[1:], color=col, linewidth=2.0, marker="s", markersize=4.0, label=f"q = {q}: 2/log2({q}) - d_1(r)")

    ax1.set_title("H014-b: Differential Renyi Spectrum d_alpha(q, r_max)", color=TEXT_PRIMARY, fontsize=10.5)
    ax1.set_xlabel("Renyi order alpha", color=TEXT_MUTED)
    ax1.set_ylabel("Differential dimension d_alpha", color=TEXT_MUTED)
    ax1.grid(True, color=GRID_COLOR, alpha=0.45)
    ax1.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8.0)

    ax2.set_title("H014-b: Coding-Collision Gap 2/log2(q) - d_1(q, r)", color=TEXT_PRIMARY, fontsize=10.5)
    ax2.set_xlabel("Level r", color=TEXT_MUTED)
    ax2.set_ylabel("Observed gap g_obs(r)", color=TEXT_MUTED)
    ax2.set_yscale("log")
    ax2.grid(True, color=GRID_COLOR, alpha=0.45)
    ax2.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8.0)

    fig1.tight_layout()
    p1 = save_figure(fig1, out_dir / "fig1_h014b_renyi_spectrum.png")
    saved.append(str(p1))

    # Figure 2: H014-c Phase Defect |epsilon_r(q)| & Fourier Shell Sup M_inf(q, r) vs Parseval RMS
    fig2, _ = create_figure((12.2, 4.8))
    ax1 = fig2.add_subplot(1, 2, 1)
    ax2 = fig2.add_subplot(1, 2, 2)
    style_axes(ax1)
    style_axes(ax2)

    for q, col in ((3, ACCENT_EMERALD), (5, ACCENT_CYAN), (7, ACCENT_AMBER)):
        c_rows = sorted(native_data["h014c"][f"q{q}"], key=lambda x: int(x["r"]))
        rs_e = [int(row["r"]) for row in c_rows if row.get("eps_spatial") is not None]
        abs_e = [abs(float(row["eps_spatial"])) for row in c_rows if row.get("eps_spatial") is not None]
        ax1.plot(rs_e, abs_e, color=col, linewidth=1.9, marker="o", markersize=3.8, label=f"q = {q} (d_q = {ord_mod(2, q)})")

        rs_f = [int(row["r"]) for row in c_rows if row.get("m_inf") is not None]
        minf = [float(row["m_inf"]) for row in c_rows if row.get("m_inf") is not None]
        rms_v = [float(row["rms"]) for row in c_rows if row.get("rms") is not None]
        ax2.plot(rs_f, minf, color=col, linewidth=2.0, marker="o", markersize=3.8, label=f"M_inf (q = {q})")
        ax2.plot(rs_f, rms_v, color=col, linewidth=1.2, linestyle="--", alpha=0.75, label=f"RMS (q = {q})")

    ax1.axhline(1e-3, color=ACCENT_CORAL, linestyle=":", linewidth=1.1, label="1e-3 threshold")
    ax1.set_yscale("log")
    ax1.set_title("H014-c: Phase-Correlation Defect |epsilon_r(q)|", color=TEXT_PRIMARY, fontsize=10.5)
    ax1.set_xlabel("Level r", color=TEXT_MUTED)
    ax1.set_ylabel("|epsilon_r(q)|", color=TEXT_MUTED)
    ax1.grid(True, color=GRID_COLOR, alpha=0.45)
    ax1.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8.0)

    ax2.set_yscale("log")
    ax2.set_title("H014-c: Fourier Shell Supremum M_inf vs Parseval RMS", color=TEXT_PRIMARY, fontsize=10.5)
    ax2.set_xlabel("Level r", color=TEXT_MUTED)
    ax2.set_ylabel("Fourier magnitude on S_r", color=TEXT_MUTED)
    ax2.grid(True, color=GRID_COLOR, alpha=0.45)
    ax2.legend(facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.5, ncol=2)

    fig2.tight_layout()
    p2 = save_figure(fig2, out_dir / "fig2_h014c_fourier_shells.png")
    saved.append(str(p2))

    return saved


def main() -> None:
    parser = argparse.ArgumentParser(description="H014 Exact Oracle & Rust Parity Auditor")
    parser.add_argument(
        "--verify-rust",
        type=Path,
        default=None,
        help="Path to native_results.json from h014-adic-measure",
    )
    parser.add_argument(
        "--out-summary",
        type=Path,
        default=Path(__file__).resolve().parent / "results_summary.json",
        help="Output summary JSON path",
    )
    parser.add_argument(
        "--figures-dir",
        type=Path,
        default=Path(__file__).resolve().parent / "figures",
        help="Output figures directory",
    )
    parser.add_argument("--no-plots", action="store_true", help="Skip figure generation")
    args = parser.parse_args()

    track1 = verify_track1_identities()
    summary: dict[str, Any] = {"track1_exact_checks": track1}

    if args.verify_rust is not None:
        native_data = json.loads(args.verify_rust.read_text(encoding="utf-8"))
        parity = verify_rust_parity(native_data)
        summary["rust_parity"] = parity
        summary["rust_meta"] = native_data.get("meta", {})
        summary["h014b"] = {
            "q5": evaluate_h014b_for_q(5, native_data["h014b"]["q5"]),
            "q7": evaluate_h014b_for_q(7, native_data["h014b"]["q7"]),
        }
        summary["h014c"] = {
            "q3": evaluate_h014c_for_q(3, native_data["h014c"]["q3"]),
            "q5": evaluate_h014c_for_q(5, native_data["h014c"]["q5"]),
            "q7": evaluate_h014c_for_q(7, native_data["h014c"]["q7"]),
        }
        if not args.no_plots:
            summary["figures"] = plot_figures(native_data, args.figures_dir)

    args.out_summary.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"Wrote {args.out_summary}")
    if "rust_parity" in summary:
        print(f"Rust parity overall_max_err = {summary['rust_parity']['overall_max_err']:.3e}")


if __name__ == "__main__":
    main()
