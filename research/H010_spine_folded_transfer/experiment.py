"""Exact Stage 3 oracle, Rust parity verification, statistical evaluation, and figure generator for H010."""

from __future__ import annotations

from dataclasses import asdict, dataclass
from decimal import Decimal, getcontext
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from collatz_lab.core.maps import step_syracuse  # noqa: E402
from collatz_lab.tree.inverse import first_syracuse_child, is_dead_leaf, iter_syracuse_children  # noqa: E402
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

H010_DIR = Path(__file__).resolve().parent
NATIVE_RESULTS_PATH = H010_DIR / "native_results.json"
SUMMARY_PATH = H010_DIR / "results_summary.json"
FIGURE_PATH = H010_DIR / "figures" / "h010_spine_folded_transfer.png"


def sigma_step(x: int) -> int:
    """Inverse spine odometer sigma(x) = 4x + 1."""
    return 4 * x + 1


def c0_branch(y: int) -> int:
    """First inverse Syracuse branch c_0(y) for 3 not dividing y."""
    rem = y % 3
    if rem == 0:
        raise ValueError(f"Dead leaf y={y} has no odd inverse branch.")
    if rem == 1:
        return (4 * y - 1) // 3
    return (2 * y - 1) // 3


def half_mod(y: int, mod_n: int) -> int:
    """Return y * 2^(-1) mod mod_n for odd mod_n."""
    return (y // 2) if (y & 1 == 0) else ((y + mod_n) // 2)


def v0_branch(y: int) -> int:
    """Initial 2-adic exponent v_0(y) for 3 not dividing y."""
    rem = y % 3
    if rem == 0:
        raise ValueError(f"Dead leaf y={y} has no odd inverse branch.")
    return 2 if rem == 1 else 1


def build_kernel_K_exact(r: int) -> tuple[list[list[int]], int]:
    """Construct the exact cleared-denominator integer kernel K_r of size 3^r x 3^r and row sum D_r."""
    if r < 1:
        raise ValueError(f"Expected r >= 1, got {r}.")
    M = 3**r
    P_r = 2 * (3 ** (r - 1))
    D_r = (1 << P_r) - 1
    K = [[0] * M for _ in range(M)]
    for m in range(M):
        rhs = (3 * m + 1) % M
        for y in range(M):
            if y % 3 == 0:
                continue
            pow2 = 2 % M
            found_v = None
            for v in range(1, P_r + 1):
                if (pow2 * y) % M == rhs:
                    found_v = v
                    break
                pow2 = (pow2 * 2) % M
            assert found_v is not None, f"Missing exponent for r={r}, m={m}, y={y}"
            K[m][y] = 1 << (P_r - found_v)
    return K, D_r


def mat_mul_fraction(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    """Exact matrix multiplication over Fraction."""
    n = len(A)
    out = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik == 0:
                continue
            for j in range(n):
                out[i][j] += aik * B[k][j]
    return out


def solve_pi_exact_fraction(r_max: int) -> dict[int, list[Fraction]]:
    """Solve stationary pi_r exactly in Fraction for r = 0..r_max via the backward spine recurrence."""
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


def solve_pi_decimal(r_max: int, prec: int = 50) -> dict[int, list[Decimal]]:
    """Solve compact h_r[q] = pi_r(3q + 1) in high-precision Decimal for r = 1..r_max."""
    getcontext().prec = prec
    one = Decimal(1)
    two = Decimal(2)
    quarter = Decimal("0.25")
    h_prev: list[Decimal] = [one]  # r=0: pi_0(0) = 1
    out: dict[int, list[Decimal]] = {}

    def lookup(h: list[Decimal], r_lvl: int, y: int) -> Decimal:
        if r_lvl == 0:
            return h[0]
        if y % 3 == 0:
            return Decimal(0)
        if y % 3 == 1:
            return h[y // 3]
        n_mod = 3**r_lvl
        z = half_mod(y, n_mod)
        return two * h[z // 3]

    for r in range(1, r_max + 1):
        M = 3**r
        N = 3 ** (r - 1)
        inv4 = pow(4, -1, M)
        # Compute g_0 using backward Horner over min(N, 120) steps (4^-120 < 1e-72)
        lim = min(N, 120)
        cur = pow(4, lim - 1, M)
        acc = Decimal(0)
        for _ in range(lim):
            c0 = (4 * cur - 1) // 3
            a_t = quarter * lookup(h_prev, r - 1, c0 % N)
            acc = a_t + quarter * acc
            cur = (cur * inv4) % M
        denom = one - (Decimal(4) ** (-N) if N < 120 else Decimal(0))
        g_0 = acc / denom

        h_r = [Decimal(0)] * N
        h_r[0] = g_0  # cur = 4^0 = 1 -> q = 0
        g_next = g_0
        cur = inv4
        for _ in range(N - 1, 0, -1):
            c0 = (4 * cur - 1) // 3
            a_k = quarter * lookup(h_prev, r - 1, c0 % N)
            g_k = a_k + quarter * g_next
            h_r[(cur - 1) // 3] = g_k
            g_next = g_k
            cur = (cur * inv4) % M
        out[r] = h_r
        h_prev = h_r
    return out


def decimal_pi_full(h_r: list[Decimal], r: int) -> list[Decimal]:
    """Expand compact h_r[q] into full length 3^r Decimal vector."""
    M = 3**r
    two = Decimal(2)
    pi = [Decimal(0)] * M
    for y in range(M):
        rem = y % 3
        if rem == 1:
            pi[y] = h_r[y // 3]
        elif rem == 2:
            pi[y] = two * h_r[half_mod(y, M) // 3]
    return pi


def deterministic_window_counts(X: int, r: int, k: int) -> dict[str, Any]:
    """Exact unabsorbed deterministic Syracuse counts on half-open [X, 3X)."""
    M = 3**r
    counts = [0] * M
    unabsorbed = 0
    absorbed = 0
    for m in range(X | 1, 3 * X, 2):
        x = m
        ok = True
        for _ in range(k):
            if x <= 1:
                ok = False
                break
            x = step_syracuse(x)
            if x <= 1:
                ok = False
                break
        if ok:
            counts[x % M] += 1
            unabsorbed += 1
        else:
            absorbed += 1
    return {
        "X": X,
        "three_X": 3 * X,
        "r": r,
        "k": k,
        "unabsorbed_total": unabsorbed,
        "absorbed_total": absorbed,
        "count_minus_one": counts[M - 1],
        "counts": counts,
    }


def ols_fit(xs: list[float], ys: list[float]) -> tuple[float, float, float]:
    """Return (intercept, slope, rmse) for simple OLS y ~ a + b * x."""
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    slope = sxy / sxx
    intercept = my - slope * mx
    rmse = math.sqrt(sum((y - (intercept + slope * x)) ** 2 for x, y in zip(xs, ys)) / n)
    return intercept, slope, rmse


def evaluate_track1_exact() -> dict[str, Any]:
    """Verify exact Fraction laws, dense K_r nilpotency, Mod-9 law, and inverse-tree coherence."""
    pis = solve_pi_exact_fraction(6)

    # 1. Dense kernel K_r verification & r-step nilpotency for r = 1..4
    nilpotency_checks = []
    for r in range(1, 5):
        K, D_r = build_kernel_K_exact(r)
        M = 3**r
        T = [[Fraction(K[m][y], D_r) for y in range(M)] for m in range(M)]
        for m in range(M):
            assert sum(T[m]) == Fraction(1), f"Row sum != 1 at r={r}, m={m}"
        # Compute T^r
        T_pow = [[Fraction(1 if i == j else 0) for j in range(M)] for i in range(M)]
        for _ in range(r):
            T_pow = mat_mul_fraction(T_pow, T)
        pi_r = pis[r]
        for m in range(M):
            assert T_pow[m] == pi_r, f"T^{r} row {m} != pi_{r}"
        # Verify T^{r-1} is NOT yet uniform across rows for r >= 2 (if r >= 2)
        if r >= 2:
            T_prev = [[Fraction(1 if i == j else 0) for j in range(M)] for i in range(M)]
            for _ in range(r - 1):
                T_prev = mat_mul_fraction(T_prev, T)
            all_equal = all(T_prev[m] == pi_r for m in range(M))
            assert not all_equal, f"Expected T^{r-1} not yet collapsed to pi_{r}"
        nilpotency_checks.append({"r": r, "M": M, "D_r_bits": D_r.bit_length(), "exact_nilpotent": True})

    # 2. Exact L_r witnesses, L^2 increment identity, and -1 lower bound on r = 1..6
    L_vals: dict[int, Fraction] = {0: Fraction(1)}
    l2_checks = []
    for r in range(1, 7):
        M = 3**r
        N = 3 ** (r - 1)
        pi_r = pis[r]
        pi_prev = pis[r - 1]
        assert sum(pi_r) == Fraction(1)
        for y in range(M):
            if y % 3 == 0:
                assert pi_r[y] == 0
            elif y % 3 == 1:
                assert pi_r[(2 * y) % M] == 2 * pi_r[y]
        for y in range(N):
            assert sum(pi_r[y + t * N] for t in range(3)) == pi_prev[y]
        L_r = M * sum(v * v for v in pi_r)
        L_vals[r] = L_r
        # Direct cross term: 2 * 3^(r-1) * sum_{k=0}^{N-1} pi_{r-1}(c0(4^k) mod N) * g_{(k+1) mod N}
        cur = 1
        cross = Fraction(0)
        for _ in range(N):
            c0 = (4 * cur - 1) // 3
            nxt = (4 * cur) % M
            cross += pi_prev[c0 % N] * pi_r[nxt]
            cur = nxt
        delta_direct = 2 * N * cross
        assert L_r - L_vals[r - 1] == delta_direct
        # -1 lower bound
        lb = Fraction(4, 3) * Fraction(1, 2**r)
        if r == 1:
            assert pi_r[M - 1] == lb
        else:
            assert pi_r[M - 1] > lb
        l2_checks.append(
            {
                "r": r,
                "L_r_num": L_r.numerator,
                "L_r_den": L_r.denominator,
                "delta_L_num": delta_direct.numerator,
                "delta_L_den": delta_direct.denominator,
                "pi_minus_one_num": pi_r[M - 1].numerator,
                "pi_minus_one_den": pi_r[M - 1].denominator,
            }
        )

    assert L_vals[1] == Fraction(5, 3)
    assert L_vals[2] == Fraction(15, 7)
    assert L_vals[2] - L_vals[1] == Fraction(10, 21)
    assert [int(63 * v) for v in pis[2]] == [0, 8, 16, 0, 11, 4, 0, 2, 22]

    # 3. Mod-9 Dead-Shadow Anti-Correlation + inverse.py consistency
    mod9_pairs: dict[int, tuple[int, int]] = {}
    for y in range(1, 30, 2):
        if is_dead_leaf(y):
            assert first_syracuse_child(y) is None
        else:
            c0 = first_syracuse_child(y, exclude_self_loop=False)
            assert c0 == c0_branch(y)
            it = iter_syracuse_children(y, exclude_self_loop=False)
            c0_it, c1_it, c2_it = next(it), next(it), next(it)
            assert c0_it == c0 and c1_it == sigma_step(c0) and c2_it == sigma_step(c1_it)
            if y % 9 in (5, 7):
                assert c0_it % 3 == 0
                pair = (c1_it % 9, c2_it % 9)
                assert pair in {(1, 5), (4, 8), (7, 2)}
                assert not (pair[0] in (5, 7) and pair[1] in (5, 7))
                mod9_pairs[y] = pair

    # 4. Exact residue check across all y in 0..80 (odd/even congruence mod 9)
    allowed_pairs = {(1, 5), (4, 8), (7, 2)}
    for y in range(81):
        if y % 9 in (5, 7):
            c0 = c0_branch(y)
            assert c0 % 3 == 0
            c1 = sigma_step(c0)
            c2 = sigma_step(c1)
            assert (c1 % 9, c2 % 9) in allowed_pairs

    return {
        "nilpotency_checks": nilpotency_checks,
        "l2_exact_r1_to_r6": l2_checks,
        "pi2_times_63": [int(63 * v) for v in pis[2]],
        "mod9_sample_pairs": {str(k): list(v) for k, v in mod9_pairs.items()},
    }


def verify_rust_parity(native: dict[str, Any]) -> dict[str, Any]:
    """Cross-check Rust native_results.json against Decimal(50) and exact Python deterministic counts."""
    h_dec = solve_pi_decimal(10, prec=50)
    pis_frac = solve_pi_exact_fraction(6)
    levels = {row["r"]: row for row in native["transfer_levels"]}

    decimal_parity = []
    max_density_rel_err = 0.0
    max_L_err = 0.0
    max_L3_root_err = 0.0
    max_KL_err = 0.0

    for r in range(1, 11):
        M = 3**r
        pi_d = decimal_pi_full(h_dec[r], r)
        if r <= 6:
            max_frac_diff = max(abs(float(pis_frac[r][y]) - float(pi_d[y])) for y in range(M))
            assert max_frac_diff < 1e-15
        nz = [float(pi_d[y]) * M for y in range(M) if y % 3 != 0]
        min_d = min(nz)
        max_d = max(nz)
        L_d = float(Decimal(M) * sum(v * v for v in pi_d))
        l3_sum = Decimal(M * M) * sum(v * v * v for v in pi_d)
        l3_root_d = float(l3_sum) ** (1.0 / r)
        H3_d = -sum(float(v) * math.log(float(v), 3) for v in pi_d if v > 0)
        KL_d = r - H3_d

        row = levels[r]
        rel_min = abs(row["min_density"] - min_d) / min_d
        rel_max = abs(row["max_density"] - max_d) / max_d
        err_L = abs(row["L_r"] - L_d)
        err_L3 = abs(row["L3_root"] - l3_root_d)
        err_KL = abs(row["D_KL"] - KL_d)
        max_density_rel_err = max(max_density_rel_err, rel_min, rel_max)
        max_L_err = max(max_L_err, err_L)
        max_L3_root_err = max(max_L3_root_err, err_L3)
        max_KL_err = max(max_KL_err, err_KL)
        assert rel_min < 1e-12, f"Rust min_density parity failed at r={r}: {rel_min}"
        assert rel_max < 1e-12, f"Rust max_density parity failed at r={r}: {rel_max}"
        assert err_L < 1e-12, f"Rust L_r parity failed at r={r}: {err_L}"
        assert err_L3 < 1e-12, f"Rust L3_root parity failed at r={r}: {err_L3}"
        assert err_KL < 1e-12, f"Rust D_KL parity failed at r={r}: {err_KL}"
        decimal_parity.append(
            {
                "r": r,
                "rel_err_min_density": rel_min,
                "rel_err_max_density": rel_max,
                "abs_err_L_r": err_L,
                "abs_err_L3_root": err_L3,
                "abs_err_D_KL": err_KL,
            }
        )

    # Deterministic window parity on X in {2^16, 2^18, 2^20}, r in {4, 6}, k in {r, r+2}
    win_map = {(w["exp"], w["r"], w["k"]): w for w in native["deterministic_windows"]}
    det_parity = []
    for exp in (16, 18, 20):
        X = 1 << exp
        for r in (4, 6):
            for k in (r, r + 2):
                py_res = deterministic_window_counts(X, r, k)
                rust_res = win_map[(exp, r, k)]
                assert py_res["unabsorbed_total"] == rust_res["unabsorbed_total"]
                assert py_res["absorbed_total"] == rust_res["absorbed_total"]
                assert py_res["count_minus_one"] == rust_res["count_minus_one"]
                pi_d = [float(v) for v in decimal_pi_full(h_dec[r], r)]
                tot = py_res["unabsorbed_total"]
                l1_py = sum(abs(py_res["counts"][b] / tot - pi_d[b]) for b in range(3**r))
                assert abs(l1_py - rust_res["l1_err"]) < 1e-12
                det_parity.append(
                    {
                        "exp": exp,
                        "r": r,
                        "k": k,
                        "unabsorbed_total": tot,
                        "absorbed_total": py_res["absorbed_total"],
                        "count_minus_one": py_res["count_minus_one"],
                        "l1_diff": abs(l1_py - rust_res["l1_err"]),
                    }
                )

    return {
        "max_density_rel_err_r1_10": max_density_rel_err,
        "max_L_err_r1_10": max_L_err,
        "max_L3_root_err_r1_10": max_L3_root_err,
        "max_KL_err_r1_10": max_KL_err,
        "decimal_parity": decimal_parity,
        "deterministic_parity_count": len(det_parity),
        "deterministic_parity": det_parity,
    }


def evaluate_hypotheses(native: dict[str, Any]) -> dict[str, Any]:
    """Strictly evaluate H010-a, H010-b, and H010-c against HYPOTHESIS.md falsification criteria."""
    levels = native["transfer_levels"]
    by_r = {row["r"]: row for row in levels}

    # H010-a
    alphas_2_18 = [by_r[r]["alpha_eff"] for r in range(2, 19)]
    monotone_2_18 = all(alphas_2_18[i] < alphas_2_18[i - 1] for i in range(1, len(alphas_2_18)))
    monotone_12_18 = all(by_r[r]["alpha_eff"] < by_r[r - 1]["alpha_eff"] for r in range(12, 19))
    alpha_18 = by_r[18]["alpha_eff"]

    rs_fit = list(range(4, 19))
    log_mins = [math.log(by_r[r]["min_density"]) for r in rs_fit]
    _, slope_p, rmse_p = ols_fit([math.log(r) for r in rs_fit], log_mins)
    _, slope_e, rmse_e = ols_fit([r * math.log(3.0) for r in rs_fit], log_mins)
    rmse_ratio = rmse_e / rmse_p

    s_6_11 = -(math.log(by_r[11]["min_density"], 3) - math.log(by_r[6]["min_density"], 3)) / (11 - 6)
    s_12_18 = -(math.log(by_r[18]["min_density"], 3) - math.log(by_r[12]["min_density"], 3)) / (18 - 12)
    slope_ratio = s_12_18 / s_6_11

    if monotone_2_18 and alpha_18 < 0.17 and rmse_ratio >= 1.5 and slope_ratio < 0.70:
        h010a_verdict = "SUPPORTED_EMPIRICALLY"
    elif (not monotone_12_18) or rmse_ratio < 1.2 or slope_ratio >= 0.85:
        h010a_verdict = "REFUTED"
    else:
        h010a_verdict = "INCONCLUSIVE"

    # H010-b
    delta_L_in_band = all(0.45 <= by_r[r]["delta_L_direct"] <= 0.55 for r in range(6, 19))
    d2_12 = by_r[12]["delta2_L"]
    d2_18 = by_r[18]["delta2_L"]
    dL_18 = by_r[18]["delta_L_direct"]
    r_dkl_4_18 = [by_r[r]["r_delta_D_KL"] for r in range(4, 19)]
    r_dkl_monotone = all(r_dkl_4_18[i] < r_dkl_4_18[i - 1] for i in range(1, len(r_dkl_4_18)))
    r_dkl_18 = by_r[18]["r_delta_D_KL"]
    dkl_18 = by_r[18]["D_KL"] - by_r[17]["D_KL"]

    if (
        delta_L_in_band
        and d2_18 < d2_12
        and abs(d2_18) < 5e-4
        and r_dkl_monotone
        and r_dkl_18 < 0.15
    ):
        h010b_verdict = "SUPPORTED_EMPIRICALLY"
    elif dL_18 > 0.55 or d2_18 >= d2_12 or r_dkl_18 >= 0.20 or dkl_18 >= 0.02:
        h010b_verdict = "REFUTED"
    else:
        h010b_verdict = "INCONCLUSIVE"

    # H010-c
    wins = {(w["exp"], w["r"], w["k"]): w for w in native["deterministic_windows"]}
    w6_32 = wins[(32, 6, 6)]
    w8_32 = wins[(32, 8, 8)]
    w10_32 = wins[(32, 10, 10)]
    w4_32 = wins[(32, 4, 4)]

    monotone_4 = all(
        wins[(e, 4, 4)]["l1_err"] < wins[(prev_e, 4, 4)]["l1_err"]
        for prev_e, e in ((26, 30), (30, 32))
    )
    monotone_6 = all(
        wins[(e, 6, 6)]["l1_err"] < wins[(prev_e, 6, 6)]["l1_err"]
        for prev_e, e in ((26, 30), (30, 32))
    )
    monotone_8 = all(
        wins[(e, 8, 8)]["l1_err"] < wins[(prev_e, 8, 8)]["l1_err"]
        for prev_e, e in ((26, 30), (30, 32))
    )
    monotone_10 = all(
        wins[(e, 10, 10)]["l1_err"] < wins[(prev_e, 10, 10)]["l1_err"]
        for prev_e, e in ((26, 30), (30, 32))
    )
    all_monotone = monotone_4 and monotone_6 and monotone_8 and monotone_10
    ratios_ok_support = all(
        0.99 <= wins[(32, r, r)]["rat_minus_one"] <= 1.01 and 0.99 <= wins[(32, r, r)]["l2_rat"] <= 1.01
        for r in (4, 6, 8)
    )
    ratios_ok_refute = all(
        0.95 <= wins[(32, r, r)]["rat_minus_one"] <= 1.05 and 0.95 <= wins[(32, r, r)]["l2_rat"] <= 1.05
        for r in (4, 6)
    )

    if (
        w6_32["l1_err"] < 1e-3
        and w8_32["l1_err"] < 5e-3
        and w10_32["abs_frac"] < 1e-4
        and ratios_ok_support
        and all_monotone
    ):
        h010c_verdict = "SUPPORTED_EMPIRICALLY"
    elif (
        w6_32["l1_err"] >= 1e-2
        or w8_32["l1_err"] >= 5e-2
        or (not all_monotone)
        or (not ratios_ok_refute)
    ):
        h010c_verdict = "REFUTED"
    else:
        h010c_verdict = "INCONCLUSIVE"

    return {
        "H010-a": {
            "verdict": h010a_verdict,
            "monotone_2_18": monotone_2_18,
            "alpha_eff_18": alpha_18,
            "power_law_beta": -slope_p,
            "exp_alpha": -slope_e,
            "rmse_power": rmse_p,
            "rmse_exp": rmse_e,
            "rmse_ratio_E_over_P": rmse_ratio,
            "s_6_11": s_6_11,
            "s_12_18": s_12_18,
            "slope_ratio": slope_ratio,
        },
        "H010-b": {
            "verdict": h010b_verdict,
            "delta_L_in_band_6_18": delta_L_in_band,
            "L_18": by_r[18]["L_r"],
            "delta_L_18": dL_18,
            "delta2_L_12": d2_12,
            "delta2_L_18": d2_18,
            "D_KL_18": by_r[18]["D_KL"],
            "D_KL_units_18": by_r[18]["D_KL_units"],
            "r_delta_D_KL_monotone_4_18": r_dkl_monotone,
            "r_delta_D_KL_18": r_dkl_18,
            "delta_D_KL_18": dkl_18,
        },
        "H010-c": {
            "verdict": h010c_verdict,
            "l1_4_4_2p32": w4_32["l1_err"],
            "l1_6_6_2p32": w6_32["l1_err"],
            "l1_8_8_2p32": w8_32["l1_err"],
            "l1_10_10_2p32": w10_32["l1_err"],
            "abs_frac_10_2p32": w10_32["abs_frac"],
            "monotone_4_26_to_32": monotone_4,
            "monotone_6_26_to_32": monotone_6,
            "monotone_8_26_to_32": monotone_8,
            "monotone_10_26_to_32": monotone_10,
            "ratios_ok_support_r4_6_8": ratios_ok_support,
        },
    }


def make_figure(native: dict[str, Any], eval_res: dict[str, Any]) -> Path:
    """Generate dark-mode 4-panel diagnostic figure for H010."""
    levels = native["transfer_levels"]
    rs = [row["r"] for row in levels]
    mins = [row["min_density"] for row in levels]
    alphas = [row["alpha_eff"] for row in levels]
    dL = [row["delta_L_direct"] for row in levels]
    d2L = [row["delta2_L"] for row in levels]
    dkl = [row["D_KL"] for row in levels]
    rdkl = [row["r_delta_D_KL"] for row in levels]

    fig, canvas = create_figure((12.5, 9.0), dpi=180)
    axes = fig.subplots(2, 2)
    for row_ax in axes:
        for ax in row_ax:
            style_axes(ax)
            ax.grid(True, color=GRID_COLOR, linestyle="--", linewidth=0.5, alpha=0.6)

    # Panel A: H010-a min density & alpha_eff
    ax_a = axes[0, 0]
    ax_a.semilogy(rs, mins, "o-", color=ACCENT_CYAN, linewidth=1.8, markersize=4, label=r"$\min_{3\nmid y} 3^r\pi_r(y)$")
    rs_fit = list(range(4, 19))
    int_p, sl_p, _ = ols_fit([math.log(r) for r in rs_fit], [math.log(mins[r - 1]) for r in rs_fit])
    int_e, sl_e, _ = ols_fit([r * math.log(3.0) for r in rs_fit], [math.log(mins[r - 1]) for r in rs_fit])
    ax_a.semilogy(
        rs_fit,
        [math.exp(int_p + sl_p * math.log(r)) for r in rs_fit],
        "--",
        color=ACCENT_EMERALD,
        linewidth=1.5,
        label=f"Power fit $r^{{-{-sl_p:.2f}}}$",
    )
    ax_a.semilogy(
        rs_fit,
        [math.exp(int_e + sl_e * r * math.log(3.0)) for r in rs_fit],
        ":",
        color=ACCENT_CORAL,
        linewidth=1.5,
        label=f"Exp fit $3^{{-{-sl_e:.2f}r}}$",
    )
    ax_a.set_title("A. Lower-Tail Protection ($r=1..18$)", color=TEXT_PRIMARY, fontsize=10.5, fontweight="bold")
    ax_a.set_xlabel("Level $r$", color=TEXT_MUTED, fontsize=9)
    ax_a.set_ylabel(r"$\min_{3 \nmid y} 3^r \pi_r(y)$", color=TEXT_MUTED, fontsize=9)
    ax_a2 = ax_a.twinx()
    ax_a2.plot(rs[1:], alphas[1:], "s-", color=ACCENT_AMBER, linewidth=1.2, markersize=3.2, alpha=0.85, label=r"$\alpha_{\mathrm{eff}}(r)$")
    ax_a2.tick_params(colors=ACCENT_AMBER, labelsize=8)
    ax_a2.set_ylabel(r"$\alpha_{\mathrm{eff}}(r)$", color=ACCENT_AMBER, fontsize=8.5)
    ax_a.legend(loc="lower left", fontsize=7.5, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel B: H010-b L^2 drift & concavity
    ax_b = axes[0, 1]
    ax_b.plot(rs, dL, "o-", color=ACCENT_CYAN, linewidth=1.8, markersize=4, label=r"$\Delta L_r = L_r - L_{r-1}$")
    ax_b.axhline(0.45, color=GRID_COLOR, linestyle=":", linewidth=1.0)
    ax_b.axhline(0.55, color=GRID_COLOR, linestyle=":", linewidth=1.0)
    ax_b.set_title(r"B. $L^2$ Energy Drift & Concavity ($p=2 < p_c$)", color=TEXT_PRIMARY, fontsize=10.5, fontweight="bold")
    ax_b.set_xlabel("Level $r$", color=TEXT_MUTED, fontsize=9)
    ax_b.set_ylabel(r"$\Delta L_r$", color=TEXT_MUTED, fontsize=9)
    ax_b2 = ax_b.twinx()
    ax_b2.plot(rs[3:], d2L[3:], "^--", color=ACCENT_CORAL, linewidth=1.3, markersize=3.5, label=r"$\Delta^2 L_r$ ($r \ge 4$)")
    ax_b2.axhline(0.0, color=TEXT_MUTED, linestyle="--", linewidth=0.7, alpha=0.5)
    ax_b2.tick_params(colors=ACCENT_CORAL, labelsize=8)
    ax_b2.set_ylabel(r"$\Delta^2 L_r$", color=ACCENT_CORAL, fontsize=8.5)
    ax_b.legend(loc="upper right", fontsize=7.5, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel C: H010-b D_KL and r * Delta D_KL
    ax_c = axes[1, 0]
    ax_c.plot(rs, dkl, "o-", color=ACCENT_EMERALD, linewidth=1.8, markersize=4, label=r"$D_{\mathrm{KL}}(\pi_r \| U_r)$ (trits)")
    ax_c.axhline(math.log(1.5, 3), color=TEXT_MUTED, linestyle="--", linewidth=1.0, label=r"Dead-leaf floor $\log_3(3/2)$")
    ax_c.set_title(r"C. Base-3 KL Divergence & $L\log L$ Regularity", color=TEXT_PRIMARY, fontsize=10.5, fontweight="bold")
    ax_c.set_xlabel("Level $r$", color=TEXT_MUTED, fontsize=9)
    ax_c.set_ylabel(r"$D_{\mathrm{KL}}$ (trits)", color=TEXT_MUTED, fontsize=9)
    ax_c2 = ax_c.twinx()
    ax_c2.plot(rs[3:], rdkl[3:], "s-", color=ACCENT_AMBER, linewidth=1.4, markersize=3.5, label=r"$r\cdot\Delta D_{\mathrm{KL}}(r)$")
    ax_c2.tick_params(colors=ACCENT_AMBER, labelsize=8)
    ax_c2.set_ylabel(r"$r \cdot \Delta D_{\mathrm{KL}}(r)$", color=ACCENT_AMBER, fontsize=8.5)
    ax_c.legend(loc="center right", fontsize=7.5, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel D: H010-c deterministic convergence at k = r vs k = r + 2
    ax_d = axes[1, 1]
    wins = native["deterministic_windows"]
    palette = {4: ACCENT_CYAN, 6: ACCENT_EMERALD, 8: ACCENT_AMBER, 10: ACCENT_CORAL}
    for r in (4, 6, 8, 10):
        pts_r = sorted([w for w in wins if w["r"] == r and w["k"] == r], key=lambda w: w["exp"])
        pts_ctrl = sorted([w for w in wins if w["r"] == r and w["k"] == r + 2], key=lambda w: w["exp"])
        ax_d.semilogy(
            [w["exp"] for w in pts_r],
            [w["l1_err"] for w in pts_r],
            "o-",
            color=palette[r],
            linewidth=1.7,
            markersize=4,
            label=f"$r={r}, k={r}$",
        )
        ax_d.semilogy(
            [w["exp"] for w in pts_ctrl],
            [w["l1_err"] for w in pts_ctrl],
            "--",
            color=palette[r],
            linewidth=1.0,
            alpha=0.65,
        )
    ax_d.set_title(r"D. Deterministic $[X, 3X)$ $\ell^1$ Error ($k=r$ solid, $k=r+2$ dashed)", color=TEXT_PRIMARY, fontsize=10.5, fontweight="bold")
    ax_d.set_xlabel(r"Window scale $\log_2 X$", color=TEXT_MUTED, fontsize=9)
    ax_d.set_ylabel(r"$\Delta_1(r, k; X)$", color=TEXT_MUTED, fontsize=9)
    ax_d.legend(loc="lower left", fontsize=7.5, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, ncol=2)

    fig.suptitle(
        "H010 — 3-Adic Spine-Folded Transfer Law, L2/KL Drift & Nilpotent Inverse Subtrees",
        color=TEXT_PRIMARY,
        fontsize=12,
        fontweight="bold",
        y=0.98,
    )
    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.96])
    return save_figure(fig, FIGURE_PATH)


def main() -> None:
    track1 = evaluate_track1_exact()
    if not NATIVE_RESULTS_PATH.exists():
        raise FileNotFoundError(f"Missing Rust results at {NATIVE_RESULTS_PATH}")
    native = json.loads(NATIVE_RESULTS_PATH.read_text(encoding="utf-8"))
    parity = verify_rust_parity(native)
    eval_res = evaluate_hypotheses(native)
    fig_path = make_figure(native, eval_res)

    summary = {
        "track1_exact": track1,
        "rust_parity": parity,
        "hypothesis_evaluation": eval_res,
        "figure_path": str(fig_path.relative_to(ROOT)),
    }
    SUMMARY_PATH.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"H010 Python oracle + parity complete. Verdicts: "
          f"H010-a={eval_res['H010-a']['verdict']}, "
          f"H010-b={eval_res['H010-b']['verdict']}, "
          f"H010-c={eval_res['H010-c']['verdict']}.")


if __name__ == "__main__":
    main()
