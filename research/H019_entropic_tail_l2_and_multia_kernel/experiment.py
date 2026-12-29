"""Hypothesis H019 exact Python oracle, Rust parity auditor, and dark-mode plotter.

Covers:
- Track 1 finite-level numerical checks (Wall #6 exact stopping-time lower bound,
  supercritical cut ratios `log(q)/H(Geom(rho))`, and scale-invariant ballot masses).
- Track 2 Sub-engine `H019-a`: exact `[0]`-anchored multi-`A` surrogate for
  `SparseWordKernelQ` (`W_d = {[0]} * B_{d-1}`, `multiA_block_only` vs. `multiA_left_ballot`,
  exact `max_{y, z}` over all `(y, z) in Z/q^(d+m)Z x Z/q^mZ` capturing cross-`A`
  `z`-alignment via `2^{-A} mod q^m`).
- Track 2 Sub-engine `H019-b`: finite-window Wall #6 separation and left-vs.-right
  ballot orientation diagnostic (`archimedean_cut`, `super_total_only`,
  `super_right_ballot`, `super_left_ballot`) in exact probability-normalized `L^2`
  tail energy `E2_tail = q^n * sum_y nu(y)^2`.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

DEFAULT_NATIVE_JSON = HERE / "native_results.json"
DEFAULT_SUMMARY_JSON = HERE / "results_summary.json"
FIGURES_DIR = HERE / "figures"

LN_2 = math.log(2.0)


# ---------------------------------------------------------------------------
# Exact arithmetic & H018/H019 entropic thresholds
# ---------------------------------------------------------------------------


def geom_entropy(rho: float) -> float:
    return -math.log(rho) - ((1.0 - rho) / rho) * math.log1p(-rho)


def binary_entropy(rho: float) -> float:
    return -rho * math.log(rho) - (1.0 - rho) * math.log1p(-rho)


def sigma_geom(rho: float) -> float:
    return math.sqrt(1.0 - rho) / rho


def gamma_crit(q: float) -> float:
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


def rho_crit(q: float) -> float:
    g = gamma_crit(q)
    return -math.expm1(-g * LN_2)


def rho_H(q: float) -> float:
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


def ord_2_mod(m: int) -> int:
    assert m >= 3 and (m & 1) == 1
    d = 1
    p = 2 % m
    while p != 1:
        p = (p * 2) % m
        d += 1
    return d


def block_sum_bounds(rho: float, b: int) -> tuple[int, int]:
    """Exact H018 balancedBlockQ sum window `|S - b/rho| <= b^(3/5)`."""
    rad = b ** 0.6
    lo = max(b, math.ceil(b / rho - rad))
    hi = math.floor(b / rho + rad)
    return lo, hi


def ballot_sigma_bounds(rho: float, n_ref: int, t: int) -> tuple[int, int]:
    """Scale-invariant ballot bounds `|S_t - t/rho| <= 0.75 * sigma_rho * sqrt(t) * ln(max(n_ref, 2))`."""
    rad = 0.75 * sigma_geom(rho) * math.sqrt(t) * math.log(max(n_ref, 2))
    lo = max(t, math.ceil(t / rho - rad))
    hi = math.floor(t / rho + rad)
    return lo, hi


def concrete_kernel_b1(q: int, rho: float, d: int, m: int, total_gap_a: int) -> float:
    """El Jaouhari tilted ConcreteKernel (B = 1) at length `d`, terminal `m`, total gap `A`."""
    t1 = ((2.0 * rho) ** d) * ((2.0 * (1.0 - rho)) ** (total_gap_a - d))
    t2 = (float(q) ** (d + m)) * (rho ** d) * ((1.0 - rho) ** (total_gap_a - d))
    return t1 + t2


def wall6_stopping_diag_lb(q: int, rho: float, n: int) -> tuple[int, float]:
    """Exact Wall #6 stopping-time diagonal lower bound `q^n * (rho^2 + (1-rho)^2)^l_n`."""
    l_n = math.floor(n * math.log(q) / LN_2)
    lb = (float(q) ** n) * ((rho * rho + (1.0 - rho) * (1.0 - rho)) ** l_n)
    return l_n, lb


def supercritical_p(q: int, rho: float, n: int) -> int | None:
    """Supercritical tail length `p in (n*log(q)/H, n-1]` matching Rust `tail_l2.rs`."""
    h = geom_entropy(rho)
    th_min = math.log(q) / h
    p_lo = math.floor(th_min * n) + 1
    if p_lo >= n:
        return None
    target = 0.5 * (th_min + 1.0) * n
    # Half-away-from-zero to match Rust `f64::round()` deterministically
    p_mid = int(math.floor(target + 0.5))
    return min(n - 1, max(p_lo, p_mid))


def word_eval_mod(q: int, modulus: int, gaps: tuple[int, ...] | list[int]) -> int:
    """Exact `Phi_M(w) = sum_{r=0}^{len-1} q^r * 2^{-S_{r+1}} mod modulus`."""
    inv2 = pow(2, -1, modulus)
    s = 0
    acc = 0
    q_pow = 1
    for g in gaps:
        s += g
        acc = (acc + q_pow * pow(inv2, s, modulus)) % modulus
        q_pow = (q_pow * q) % modulus
    return acc


def _ols_slope(xs: list[float], ys: list[float]) -> float:
    if len(xs) < 2:
        return 0.0
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den if den > 0.0 else 0.0


# ---------------------------------------------------------------------------
# Sub-engine H019-a: Exact `[0]`-Anchored Multi-`A` Surrogate for SparseWordKernelQ
# ---------------------------------------------------------------------------


def _backward_horner_slice_exact_int(
    q: int,
    b: int,
    m: int,
    target_sum: int,
    rho: float,
    left_ballot: bool,
) -> list[int]:
    """Exact integer count table `cnt[y']` over `Z/q^(b+m)Z` for length-`b` words of sum `target_sum`.

    Uses backward Horner recursion `y_{k} = 2^{-g} * (1 + q * y_{k-1}) mod q^(m+k)` with
    exact left-prefix ballot constraint `S_t = target_sum - R_{b-t}` when `left_ballot=True`.
    """
    assert b >= 1
    if target_sum < b:
        return [0] * (q ** (b + m))

    # Precompute allowed suffix sum intervals `[r_lo[k], r_hi[k]]` at backward step `k = 0..b`
    r_lo = [0] * (b + 1)
    r_hi = [0] * (b + 1)
    r_lo[0] = 0
    r_hi[0] = 0
    r_lo[b] = target_sum
    r_hi[b] = target_sum
    for k in range(1, b):
        lo_k = k
        hi_k = target_sum - (b - k)
        if left_ballot:
            t = b - k
            s_lo, s_hi = ballot_sigma_bounds(rho, b, t)
            lo_k = max(lo_k, target_sum - s_hi)
            hi_k = min(hi_k, target_sum - s_lo)
        r_lo[k] = lo_k
        r_hi[k] = hi_k

    # Step 0: empty word, R_0 = 0, y_0 = 0 in Z/q^mZ
    dp: dict[int, list[int]] = {0: [0] * (q ** m)}
    dp[0][0] = 1

    for k in range(1, b + 1):
        mod_prev = q ** (m + k - 1)
        mod_cur = mod_prev * q
        inv2 = pow(2, -1, mod_cur)
        if r_lo[k] > r_hi[k]:
            return [0] * (q ** (b + m))
        ndp: dict[int, list[int]] = {}
        # Cache powers of inv2 mod mod_cur
        max_g = r_hi[k] - r_lo[k - 1]
        inv2_pows = [1] * (max_g + 1)
        for g in range(1, max_g + 1):
            inv2_pows[g] = (inv2_pows[g - 1] * inv2) % mod_cur

        for r_prev, vec_prev in dp.items():
            g_min = max(1, r_lo[k] - r_prev)
            g_max = r_hi[k] - r_prev
            if g_min > g_max:
                continue
            for r_cur in range(r_prev + g_min, r_prev + g_max + 1):
                if r_cur not in ndp:
                    ndp[r_cur] = [0] * mod_cur
            for y_prev, cnt in enumerate(vec_prev):
                if cnt == 0:
                    continue
                base = (1 + q * y_prev) % mod_cur
                for g in range(g_min, g_max + 1):
                    y_cur = (base * inv2_pows[g]) % mod_cur
                    ndp[r_prev + g][y_cur] += cnt
        dp = ndp
        if not dp:
            return [0] * (q ** (b + m))

    return dp.get(target_sum, [0] * (q ** (b + m)))


def exact_multia_kernel_dp(
    q: int,
    rho: float,
    d: int,
    m: int,
    mode: str,
) -> dict[str, Any]:
    """Exact Python integer DP for `H019-a` (`W_d = {[0]} * B_{d-1}`, exact `max_{y, z}`)."""
    assert mode in ("multiA_block_only", "multiA_left_ballot")
    assert d >= 3
    b = d - 1
    left_ballot = mode == "multiA_left_ballot"

    a_lo, a_hi = block_sum_bounds(rho, b)
    if left_ballot:
        s_lo, s_hi = ballot_sigma_bounds(rho, b, b)
        a_lo = max(a_lo, s_lo)
        a_hi = min(a_hi, s_hi)

    mod_b = q ** b
    mod_m = q ** m
    mod_bm = mod_b * mod_m
    mod_dm = mod_bm * q
    anchor_factor = float(q) * rho

    # Bucket `A` by `c = 2^{-A} mod q^m`
    if m == 0:
        c_list = [0]
        c_to_idx = {0: 0}
    else:
        inv2_m = pow(2, -1, mod_m)
        c_list = []
        c_to_idx = {}
        for a_val in range(a_lo, a_hi + 1):
            c_val = pow(inv2_m, a_val, mod_m)
            if c_val not in c_to_idx:
                c_to_idx[c_val] = len(c_list)
                c_list.append(c_val)
    n_buckets = len(c_list)

    # Accumulate weighted mass by bucket and `y' = y0 + q^b * r1`
    bucket_mass: list[list[float]] = [[0.0] * mod_bm for _ in range(n_buckets)]
    prob_b_total = [0.0] * mod_bm

    total_words_exact = 0
    max_slice_cnt_exact = 0
    k_single_max = 0.0
    k_concrete_multi = 0.0
    kept_mass_b = 0.0
    n_a_slices = 0

    for a_val in range(a_lo, a_hi + 1):
        n_a_slices += 1
        cnt_vec = _backward_horner_slice_exact_int(q, b, m, a_val, rho, left_ballot)
        slice_words = sum(cnt_vec)
        slice_max = max(cnt_vec) if cnt_vec else 0
        total_words_exact += slice_words
        if slice_max > max_slice_cnt_exact:
            max_slice_cnt_exact = slice_max

        w_prob = (rho ** b) * ((1.0 - rho) ** (a_val - b))
        kept_mass_b += slice_words * w_prob
        k_single_a = float(mod_dm) * rho * w_prob * float(slice_max)
        if k_single_a > k_single_max:
            k_single_max = k_single_a

        # Total gap of `0 :: v` is `a_val + 1`
        k_concrete_multi += concrete_kernel_b1(q, rho, d, m, a_val + 1)

        c_val = 0 if m == 0 else pow(pow(2, -1, mod_m), a_val, mod_m)
        b_idx = c_to_idx[c_val]
        b_vec = bucket_mass[b_idx]
        for yp, c_int in enumerate(cnt_vec):
            if c_int:
                mass = float(c_int) * w_prob
                b_vec[yp] += mass
                prob_b_total[yp] += mass

    # Exact `max_{y, z}` over all `y0 in 0..q^b`, `y1 in 0..q^m`, `z in 0..q^m`
    max_mass_z0 = max(prob_b_total) if prob_b_total else 0.0
    if m == 0:
        max_mass_all_z = max_mass_z0
    else:
        max_mass_all_z = 0.0
        for y0 in range(mod_b):
            # Gather small `n_buckets x mod_m` matrix for fixed `y0`
            rows = [
                [bucket_mass[bi][y0 + r1 * mod_b] for r1 in range(mod_m)]
                for bi in range(n_buckets)
            ]
            for z in range(mod_m):
                shifts = [(c_list[bi] * z) % mod_m for bi in range(n_buckets)]
                for y1 in range(mod_m):
                    s_val = 0.0
                    for bi in range(n_buckets):
                        s_val += rows[bi][(y1 - shifts[bi]) % mod_m]
                    if s_val > max_mass_all_z:
                        max_mass_all_z = s_val

    k_multi_max = float(mod_dm) * rho * max_mass_all_z
    k_multi_z0 = float(mod_dm) * rho * max_mass_z0
    r_z = (k_multi_max / k_multi_z0) if k_multi_z0 > 0.0 else 1.0
    r_stack = (k_multi_max / k_single_max) if k_single_max > 0.0 else 1.0
    e2_multi_z0 = float(mod_dm) * (rho * rho) * sum(p * p for p in prob_b_total)
    h_val = geom_entropy(rho)
    exc_ratio = (h_val - math.log(q)) / math.log(q)

    return {
        "q": q,
        "rho": rho,
        "d": d,
        "m": m,
        "mode": mode,
        "H_geom": h_val,
        "entropy_excess_ratio": exc_ratio,
        "in_entropy_window": float(m) <= exc_ratio * float(d),
        "A_lo": a_lo,
        "A_hi": a_hi,
        "n_A_slices": n_a_slices,
        "anchor_factor_q_rho": anchor_factor,
        "active_coset_frac": 1.0 / float(q),
        "total_words_exact": total_words_exact,
        "max_slice_cnt_exact": max_slice_cnt_exact,
        "kept_mass_W": rho * kept_mass_b,
        "K_multi_max": k_multi_max,
        "K_multi_z0": k_multi_z0,
        "R_z": r_z,
        "K_single_max": k_single_max,
        "R_stack": r_stack,
        "K_concrete_multi": k_concrete_multi,
        "ratio_multi_over_concrete": (k_multi_max / k_concrete_multi) if k_concrete_multi > 0.0 else 0.0,
        "E2_multi_z0": e2_multi_z0,
    }


def brute_force_multia_kernel_fraction(
    q: int,
    rho_frac: Fraction,
    rho_band: float,
    d: int,
    m: int,
    mode: str,
) -> dict[str, Any]:
    """Independent zero-float brute-force oracle directly on `W_d = {[0]} * B_{d-1}` over `Z/q^(d+m)Z`.

    Does NOT assume the `[0]`-anchor reduction shortcut: enumerates full length-`d` words
    `w = (1, g_1, ..., g_{d-1})` and evaluates `wordStepZMod` directly over all `(y, z)`.
    """
    assert mode in ("multiA_block_only", "multiA_left_ballot")
    b = d - 1
    left_ballot = mode == "multiA_left_ballot"
    a_lo, a_hi = block_sum_bounds(rho_band, b)
    if left_ballot:
        s_lo, s_hi = ballot_sigma_bounds(rho_band, b, b)
        a_lo = max(a_lo, s_lo)
        a_hi = min(a_hi, s_hi)

    mod_dm = q ** (d + m)
    mod_d = q ** d
    mod_m = q ** m
    inv2_dm = pow(2, -1, mod_dm)

    # Enumerate valid length-`b` suffixes `v = (g_1, ..., g_b)`
    words_v: list[tuple[int, ...]] = []

    def dfs(pos: int, cur_s: int, buf: list[int]) -> None:
        if pos == b:
            if a_lo <= cur_s <= a_hi:
                words_v.append(tuple(buf))
            return
        rem = b - pos - 1
        max_next = a_hi - rem
        if left_ballot:
            lo_t, hi_t = ballot_sigma_bounds(rho_band, b, pos + 1)
            min_s = max(cur_s + 1, lo_t)
            max_s = min(max_next, hi_t)
        else:
            min_s = cur_s + 1
            max_s = max_next
        for s_next in range(min_s, max_s + 1):
            buf.append(s_next - cur_s)
            dfs(pos + 1, s_next, buf)
            buf.pop()

    dfs(0, 0, [])

    # Exact kernel table `K[y, z] = q^(d+m) * sum_{w in W_d, wordStep(w, y) = z} P_rho(w)`
    # Recall `wordStepZMod w m y = some z <=> y = Phi_{d+m}(w) + q^d * 2^{-S(w)} * z (mod q^(d+m))`.
    kernel_yz: dict[tuple[int, int], Fraction] = {}
    prob_z0: dict[int, Fraction] = {}
    slice_cnt: dict[tuple[int, int], int] = {}
    kept_mass = Fraction(0, 1)

    for v in words_v:
        w = (1,) + v
        s_w = sum(w)
        a_v = s_w - 1
        prob_w = (rho_frac ** d) * ((Fraction(1, 1) - rho_frac) ** (s_w - d))
        kept_mass += prob_w
        phi_w = word_eval_mod(q, mod_dm, w)
        prob_z0[phi_w] = prob_z0.get(phi_w, Fraction(0, 1)) + prob_w
        slice_cnt[(a_v, phi_w)] = slice_cnt.get((a_v, phi_w), 0) + 1
        inv2_sw = pow(inv2_dm, s_w, mod_dm)
        for z in range(mod_m):
            y = (phi_w + mod_d * ((inv2_sw * z) % mod_m)) % mod_dm
            kernel_yz[(y, z)] = kernel_yz.get((y, z), Fraction(0, 1)) + prob_w

    max_mass_all_z = max(kernel_yz.values(), default=Fraction(0, 1))
    max_mass_z0 = max(prob_z0.values(), default=Fraction(0, 1))
    k_multi_max = Fraction(mod_dm, 1) * max_mass_all_z
    k_multi_z0 = Fraction(mod_dm, 1) * max_mass_z0
    e2_multi_z0 = Fraction(mod_dm, 1) * sum(p * p for p in prob_z0.values())
    max_slice_cnt = max(slice_cnt.values(), default=0)

    # Verify every active `y` lies strictly in the `1/q` base coset `2*y == 1 (mod q)`
    for y in prob_z0:
        assert (2 * y) % q == 1, f"Non-base-coset residue {y} mod {q}"

    return {
        "total_words_exact": len(words_v),
        "max_slice_cnt_exact": max_slice_cnt,
        "kept_mass_W": kept_mass,
        "K_multi_max": k_multi_max,
        "K_multi_z0": k_multi_z0,
        "E2_multi_z0": e2_multi_z0,
    }


# ---------------------------------------------------------------------------
# Sub-engine H019-b: Finite-Window Wall #6 Separation & Ballot Orientation L^2
# ---------------------------------------------------------------------------


def exact_tail_l2_dp(
    q: int,
    rho: float,
    n: int,
    p: int,
    mode: str,
) -> dict[str, Any]:
    """Exact Python DP/sparse oracle for `H019-b` across all 4 modes on `Z/q^nZ`."""
    assert mode in ("archimedean_cut", "super_total_only", "super_right_ballot", "super_left_ballot")
    mod_n = q ** n
    l_n, wall6_lb = wall6_stopping_diag_lb(q, rho, n)

    if mode == "archimedean_cut":
        p_arch = max(1, math.floor(rho * l_n))
        inv2_n = pow(2, -1, mod_n)
        inv2_pows = [1] * (l_n + 1)
        for s in range(1, l_n + 1):
            inv2_pows[s] = (inv2_pows[s - 1] * inv2_n) % mod_n
        q_pows = [1] * p_arch
        for r in range(1, p_arch):
            q_pows[r] = (q_pows[r - 1] * q) % mod_n

        nu: dict[int, float] = {}
        e2_diag_sum = 0.0
        kept_mass = 0.0
        a_seen: set[int] = set()

        def dfs_arch(pos: int, cur_s: int, cur_res: int) -> None:
            nonlocal e2_diag_sum, kept_mass
            if pos == p_arch:
                pr = (rho ** p_arch) * ((1.0 - rho) ** (cur_s - p_arch))
                nu[cur_res] = nu.get(cur_res, 0.0) + pr
                e2_diag_sum += pr * pr
                kept_mass += pr
                a_seen.add(cur_s)
                return
            rem = p_arch - pos - 1
            for s_next in range(cur_s + 1, l_n - rem + 1):
                res_next = (cur_res + q_pows[pos] * inv2_pows[s_next]) % mod_n
                dfs_arch(pos + 1, s_next, res_next)

        dfs_arch(0, 0, 0)
        e2_tail = float(mod_n) * sum(v * v for v in nu.values())
        e2_diag = float(mod_n) * e2_diag_sum
        max_prob = max(nu.values(), default=0.0)
        return {
            "q": q,
            "rho": rho,
            "n": n,
            "p_super": p,
            "p_used": p_arch,
            "mode": mode,
            "l_arch": l_n,
            "n_A_slices": len(a_seen),
            "kept_mass": kept_mass,
            "E2_tail": e2_tail,
            "E2_diag": e2_diag,
            "E2_offdiag": e2_tail - e2_diag,
            "max_prob": max_prob,
            "active_residues": len(nu),
            "wall6_stopping_diag_lb": wall6_lb,
        }

    # Supercritical modes (`p` steps, carry digits `m = n - p`)
    m = n - p
    a_lo, a_hi = ballot_sigma_bounds(rho, n, p)
    prob_y = [0.0] * mod_n
    e2_diag_sum = 0.0
    kept_mass = 0.0
    n_a_slices = 0

    if mode == "super_left_ballot":
        for a_val in range(a_lo, a_hi + 1):
            n_a_slices += 1
            # Exact backward Horner with `S_t = a_val - R_{p-t}` using `n_ref = n`!
            r_lo = [0] * (p + 1)
            r_hi = [0] * (p + 1)
            r_lo[p] = a_val
            r_hi[p] = a_val
            for k in range(1, p):
                t = p - k
                s_lo, s_hi = ballot_sigma_bounds(rho, n, t)
                r_lo[k] = max(k, a_val - s_hi)
                r_hi[k] = min(a_val - t, a_val - s_lo)
            dp: dict[int, list[int]] = {0: [0] * (q ** m)}
            dp[0][0] = 1
            for k in range(1, p + 1):
                mod_prev = q ** (m + k - 1)
                mod_cur = mod_prev * q
                inv2 = pow(2, -1, mod_cur)
                if r_lo[k] > r_hi[k]:
                    dp = {}
                    break
                max_g = r_hi[k] - r_lo[k - 1]
                inv2_pows = [1] * (max_g + 1)
                for g in range(1, max_g + 1):
                    inv2_pows[g] = (inv2_pows[g - 1] * inv2) % mod_cur
                ndp: dict[int, list[int]] = {}
                for r_prev, vec_prev in dp.items():
                    g_min = max(1, r_lo[k] - r_prev)
                    g_max = r_hi[k] - r_prev
                    if g_min > g_max:
                        continue
                    for r_cur in range(r_prev + g_min, r_prev + g_max + 1):
                        if r_cur not in ndp:
                            ndp[r_cur] = [0] * mod_cur
                    for y_prev, cnt in enumerate(vec_prev):
                        if cnt == 0:
                            continue
                        base = (1 + q * y_prev) % mod_cur
                        for g in range(g_min, g_max + 1):
                            ndp[r_prev + g][(base * inv2_pows[g]) % mod_cur] += cnt
                dp = ndp
                if not dp:
                    break
            cnt_vec = dp.get(a_val)
            if not cnt_vec:
                continue
            w_prob = (rho ** p) * ((1.0 - rho) ** (a_val - p))
            slice_words = sum(cnt_vec)
            kept_mass += float(slice_words) * w_prob
            e2_diag_sum += float(slice_words) * (w_prob * w_prob)
            for y, c_int in enumerate(cnt_vec):
                if c_int:
                    prob_y[y] += float(c_int) * w_prob
    else:
        # `super_total_only` or `super_right_ballot` — single backward Horner pass!
        right_ballot = mode == "super_right_ballot"
        r_lo = [0] * (p + 1)
        r_hi = [0] * (p + 1)
        r_lo[p] = a_lo
        r_hi[p] = a_hi
        for k in range(1, p):
            if right_ballot:
                lo_k, hi_k = ballot_sigma_bounds(rho, n, k)
                r_lo[k] = max(k, lo_k)
                r_hi[k] = min(a_hi - (p - k), hi_k)
            else:
                r_lo[k] = k
                r_hi[k] = a_hi - (p - k)
        dp = {0: [0] * (q ** m)}
        dp[0][0] = 1
        for k in range(1, p + 1):
            mod_prev = q ** (m + k - 1)
            mod_cur = mod_prev * q
            inv2 = pow(2, -1, mod_cur)
            if r_lo[k] > r_hi[k]:
                dp = {}
                break
            max_g = r_hi[k] - r_lo[k - 1]
            inv2_pows = [1] * (max_g + 1)
            for g in range(1, max_g + 1):
                inv2_pows[g] = (inv2_pows[g - 1] * inv2) % mod_cur
            ndp = {}
            for r_prev, vec_prev in dp.items():
                g_min = max(1, r_lo[k] - r_prev)
                g_max = r_hi[k] - r_prev
                if g_min > g_max:
                    continue
                for r_cur in range(r_prev + g_min, r_prev + g_max + 1):
                    if r_cur not in ndp:
                        ndp[r_cur] = [0] * mod_cur
                for y_prev, cnt in enumerate(vec_prev):
                    if cnt == 0:
                        continue
                    base = (1 + q * y_prev) % mod_cur
                    for g in range(g_min, g_max + 1):
                        ndp[r_prev + g][(base * inv2_pows[g]) % mod_cur] += cnt
            dp = ndp
            if not dp:
                break
        for a_val in range(a_lo, a_hi + 1):
            n_a_slices += 1
            cnt_vec = dp.get(a_val)
            if not cnt_vec:
                continue
            w_prob = (rho ** p) * ((1.0 - rho) ** (a_val - p))
            slice_words = sum(cnt_vec)
            kept_mass += float(slice_words) * w_prob
            e2_diag_sum += float(slice_words) * (w_prob * w_prob)
            for y, c_int in enumerate(cnt_vec):
                if c_int:
                    prob_y[y] += float(c_int) * w_prob

    e2_tail = float(mod_n) * sum(v * v for v in prob_y)
    e2_diag = float(mod_n) * e2_diag_sum
    max_prob = max(prob_y) if prob_y else 0.0
    active = sum(1 for v in prob_y if v > 0.0)
    return {
        "q": q,
        "rho": rho,
        "n": n,
        "p_super": p,
        "p_used": p,
        "mode": mode,
        "l_arch": l_n,
        "n_A_slices": n_a_slices,
        "kept_mass": kept_mass,
        "E2_tail": e2_tail,
        "E2_diag": e2_diag,
        "E2_offdiag": e2_tail - e2_diag,
        "max_prob": max_prob,
        "active_residues": active,
        "wall6_stopping_diag_lb": wall6_lb,
    }


def brute_force_tail_l2_fraction(
    q: int,
    rho_frac: Fraction,
    rho_band: float,
    n: int,
    p: int,
    mode: str,
) -> dict[str, Any]:
    """Independent zero-float `Fraction` brute-force oracle for all 4 `H019-b` modes."""
    assert mode in ("archimedean_cut", "super_total_only", "super_right_ballot", "super_left_ballot")
    mod_n = q ** n
    l_n, _ = wall6_stopping_diag_lb(q, rho_band, n)
    p_len = max(1, math.floor(rho_band * l_n)) if mode == "archimedean_cut" else p
    a_lo, a_hi = (p_len, l_n) if mode == "archimedean_cut" else ballot_sigma_bounds(rho_band, n, p)

    nu: dict[int, Fraction] = {}
    e2_diag_sum = Fraction(0, 1)
    kept_mass = Fraction(0, 1)

    def valid_word(gaps: list[int]) -> bool:
        tot = sum(gaps)
        if not (a_lo <= tot <= a_hi):
            return False
        if mode == "super_left_ballot":
            s = 0
            for t, g in enumerate(gaps, start=1):
                s += g
                lo_t, hi_t = ballot_sigma_bounds(rho_band, n, t)
                if not (lo_t <= s <= hi_t):
                    return False
        elif mode == "super_right_ballot":
            r = 0
            for k, g in enumerate(reversed(gaps), start=1):
                r += g
                lo_k, hi_k = ballot_sigma_bounds(rho_band, n, k)
                if not (lo_k <= r <= hi_k):
                    return False
        return True

    def dfs(pos: int, cur_s: int, buf: list[int]) -> None:
        nonlocal e2_diag_sum, kept_mass
        if pos == p_len:
            if valid_word(buf):
                pr = (rho_frac ** p_len) * ((Fraction(1, 1) - rho_frac) ** (cur_s - p_len))
                res = word_eval_mod(q, mod_n, buf)
                nu[res] = nu.get(res, Fraction(0, 1)) + pr
                e2_diag_sum += pr * pr
                kept_mass += pr
            return
        rem = p_len - pos - 1
        max_next = a_hi - rem
        min_next = cur_s + 1
        if mode == "super_left_ballot":
            lo_t, hi_t = ballot_sigma_bounds(rho_band, n, pos + 1)
            min_next = max(min_next, lo_t)
            max_next = min(max_next, hi_t)
        for s_next in range(min_next, max_next + 1):
            buf.append(s_next - cur_s)
            dfs(pos + 1, s_next, buf)
            buf.pop()

    dfs(0, 0, [])
    e2_tail = Fraction(mod_n, 1) * sum(v * v for v in nu.values())
    e2_diag = Fraction(mod_n, 1) * e2_diag_sum
    max_prob = max(nu.values(), default=Fraction(0, 1))
    return {
        "kept_mass": kept_mass,
        "E2_tail": e2_tail,
        "E2_diag": e2_diag,
        "max_prob": max_prob,
        "active_residues": len(nu),
    }


# ---------------------------------------------------------------------------
# Rust Bit-Parity Auditor & Verdict Computation
# ---------------------------------------------------------------------------


def _rel_err(a: float, b: float) -> float:
    denom = max(abs(a), abs(b), 1e-30)
    return abs(a - b) / denom


def verify_rust_results(native_path: Path, summary_path: Path) -> dict[str, Any]:
    data = json.loads(native_path.read_text(encoding="utf-8"))

    # --- H019-a parity ---
    a_int_overlaps = 0
    a_int_mismatches = 0
    a_max_rel_err = 0.0
    a_worst_key = ""

    for rec in data["multia_kernel_sweeps"]:
        q = int(rec["q"])
        d = int(rec["d"])
        m = int(rec["m"])
        b = d - 1
        if q ** (b + m) > 80_000:
            continue
        py_rec = exact_multia_kernel_dp(q, float(rec["rho"]), d, m, str(rec["mode"]))
        a_int_overlaps += 1
        if rec.get("total_words_exact") is not None:
            if int(rec["total_words_exact"]) != py_rec["total_words_exact"]:
                a_int_mismatches += 1
            if int(rec["max_slice_cnt_exact"]) != py_rec["max_slice_cnt_exact"]:
                a_int_mismatches += 1
        for fk_rec, fk_py in (
            ("total_words", "total_words_exact"),
            ("max_slice_cnt", "max_slice_cnt_exact"),
        ):
            err = _rel_err(float(rec[fk_rec]), float(py_rec[fk_py]))
            if err > a_max_rel_err:
                a_max_rel_err = err
                a_worst_key = f"H019-a q={q} {rec['regime']} {rec['mode']} d={d} m={m} {fk_rec}"
        for k in (
            "kept_mass_W",
            "K_multi_max",
            "K_multi_z0",
            "R_z",
            "K_single_max",
            "R_stack",
            "K_concrete_multi",
            "ratio_multi_over_concrete",
            "E2_multi_z0",
        ):
            err = _rel_err(float(rec[k]), float(py_rec[k]))
            if err > a_max_rel_err:
                a_max_rel_err = err
                a_worst_key = f"H019-a q={q} {rec['regime']} {rec['mode']} d={d} m={m} {k}"

    # --- H019-b parity ---
    b_overlaps = 0
    b_int_mismatches = 0
    b_max_rel_err = 0.0
    b_worst_key = ""

    for rec in data["tail_l2_sweeps"]:
        q = int(rec["q"])
        n = int(rec["n"])
        p = supercritical_p(q, float(rec["rho"]), n)
        assert p is not None, f"Missing supercritical p for q={q}, n={n}"
        if q ** n > 200_000:
            continue
        py_rec = exact_tail_l2_dp(q, float(rec["rho"]), n, p, str(rec["mode"]))
        b_overlaps += 1
        for ik in ("p_used", "active_residues", "n_A_slices"):
            if int(rec[ik]) != int(py_rec[ik]):
                b_int_mismatches += 1
        for fk in ("kept_mass", "E2_tail", "E2_diag", "max_prob", "wall6_stopping_diag_lb"):
            err = _rel_err(float(rec[fk]), float(py_rec[fk]))
            if err > b_max_rel_err:
                b_max_rel_err = err
                b_worst_key = f"H019-b q={q} {rec['regime']} {rec['mode']} n={n} {fk}"
        off_err = abs(float(rec["E2_offdiag"]) - float(py_rec["E2_offdiag"])) / max(
            abs(float(rec["E2_tail"])), 1.0
        )
        if off_err > b_max_rel_err:
            b_max_rel_err = off_err
            b_worst_key = f"H019-b q={q} {rec['regime']} {rec['mode']} n={n} E2_offdiag"

    # --- H019-a Honest Verdict Grouping (in-window sweeps) ---
    groups_a: dict[tuple[int, str, str, int], list[dict[str, Any]]] = {}
    for rec in data["multia_kernel_sweeps"]:
        if not rec["in_entropy_window"]:
            continue
        key = (int(rec["q"]), str(rec["regime"]), str(rec["mode"]), int(rec["m"]))
        groups_a.setdefault(key, []).append(rec)

    h019a_groups: list[dict[str, Any]] = []
    for (q, reg, mode, m), rows in sorted(groups_a.items()):
        rows.sort(key=lambda r: int(r["d"]))
        ds = [float(r["d"]) for r in rows]
        log_k = [math.log(max(float(r["K_multi_max"]), 1e-300)) for r in rows]
        log_rat = [math.log(max(float(r["ratio_multi_over_concrete"]), 1e-300)) for r in rows]
        slope_k = _ols_slope(ds, log_k)
        slope_rat = _ols_slope(ds, log_rat)
        top = rows[-1]
        if len(rows) < 3:
            verdict = "SINGLE_POINT_IN_WINDOW"
        elif (
            slope_k < 0.10
            and slope_rat < 0.0
            and float(top["R_stack"]) < float(top["n_A_slices"])
        ):
            verdict = "MULTIA_KERNEL_SUPPORTED"
        else:
            verdict = "MULTIA_GROWTH_FLAG"
        h019a_groups.append(
            {
                "q": q,
                "regime": reg,
                "mode": mode,
                "m": m,
                "n_points": len(rows),
                "d_min": int(rows[0]["d"]),
                "d_max": int(top["d"]),
                "K_multi_max_top": float(top["K_multi_max"]),
                "K_multi_z0_top": float(top["K_multi_z0"]),
                "R_z_top": float(top["R_z"]),
                "R_stack_top": float(top["R_stack"]),
                "n_A_slices_top": int(top["n_A_slices"]),
                "K_concrete_multi_top": float(top["K_concrete_multi"]),
                "kept_mass_W_top": float(top["kept_mass_W"]),
                "slope_log_K_multi": slope_k,
                "slope_log_ratio_concrete": slope_rat,
                "verdict": verdict,
            }
        )

    # --- H019-b Honest Verdict Grouping (6 prime-regime sweeps) ---
    groups_b: dict[tuple[int, str], dict[str, list[dict[str, Any]]]] = {}
    for rec in data["tail_l2_sweeps"]:
        key = (int(rec["q"]), str(rec["regime"]))
        groups_b.setdefault(key, {}).setdefault(str(rec["mode"]), []).append(rec)

    h019b_groups: list[dict[str, Any]] = []
    for (q, reg), by_mode in sorted(groups_b.items()):
        for rows in by_mode.values():
            rows.sort(key=lambda r: int(r["n"]))
        arch = by_mode["archimedean_cut"]
        tot = by_mode["super_total_only"]
        rbal = by_mode["super_right_ballot"]
        lbal = by_mode["super_left_ballot"]

        arch_mono = all(
            float(arch[i + 1]["E2_tail"]) >= float(arch[i]["E2_tail"])
            for i in range(len(arch) - 1)
        )
        diag_mono = all(
            float(lbal[i + 1]["E2_diag"]) <= float(lbal[i]["E2_diag"])
            for i in range(len(lbal) - 1)
        )
        e2_arch_top = float(arch[-1]["E2_tail"])
        e2_tot_top = float(tot[-1]["E2_tail"])
        e2_right_top = float(rbal[-1]["E2_tail"])
        e2_left_top = float(lbal[-1]["E2_tail"])
        mass_left_top = float(lbal[-1]["kept_mass"])

        wall6_sep = arch_mono and (e2_arch_top > e2_left_top)
        left_sup = (e2_left_top < e2_tot_top) and (e2_left_top < e2_right_top) and (mass_left_top >= 0.70)
        if wall6_sep and left_sup and diag_mono:
            verdict = "WALL6_AND_LEFT_BALLOT_CONFIRMED"
        elif wall6_sep and diag_mono:
            verdict = "MIXED_FINITE_WINDOW"
        else:
            verdict = "LEFT_BALLOT_NO_SUPPRESSION"

        h019b_groups.append(
            {
                "q": q,
                "regime": reg,
                "n_points": len(lbal),
                "n_min": int(lbal[0]["n"]),
                "n_max": int(lbal[-1]["n"]),
                "p_max": int(lbal[-1]["p_used"]),
                "E2_arch_top": e2_arch_top,
                "wall6_lb_top": float(arch[-1]["wall6_stopping_diag_lb"]),
                "E2_total_only_top": e2_tot_top,
                "E2_right_ballot_top": e2_right_top,
                "E2_left_ballot_top": e2_left_top,
                "E2_diag_left_first": float(lbal[0]["E2_diag"]),
                "E2_diag_left_top": float(lbal[-1]["E2_diag"]),
                "kept_mass_left_top": mass_left_top,
                "ratio_arch_over_left": e2_arch_top / max(e2_left_top, 1e-300),
                "ratio_right_over_left": e2_right_top / max(e2_left_top, 1e-300),
                "ratio_total_over_left": e2_tot_top / max(e2_left_top, 1e-300),
                "arch_monotone_up": arch_mono,
                "diag_monotone_down": diag_mono,
                "crit_wall6_magnitude_sep": e2_arch_top > max(e2_tot_top, e2_right_top, e2_left_top),
                "crit_left_lt_total": e2_left_top < e2_tot_top,
                "crit_left_lt_right": e2_left_top < e2_right_top,
                "crit_left_mass_ge_070": mass_left_top >= 0.70,
                "offdiag_left_first": float(lbal[0]["E2_offdiag"]),
                "offdiag_left_top": float(lbal[-1]["E2_offdiag"]),
                "offdiag_left_monotone_up": all(
                    float(lbal[i + 1]["E2_offdiag"]) >= float(lbal[i]["E2_offdiag"])
                    for i in range(len(lbal) - 1)
                ),
                "verdict": verdict,
            }
        )

    summary = {
        "meta": data["meta"],
        "parity": {
            "h019a_overlaps": a_int_overlaps,
            "h019a_int_mismatches": a_int_mismatches,
            "h019a_max_rel_err": a_max_rel_err,
            "h019a_worst_key": a_worst_key,
            "h019b_overlaps": b_overlaps,
            "h019b_int_mismatches": b_int_mismatches,
            "h019b_max_rel_err": b_max_rel_err,
            "h019b_worst_key": b_worst_key,
        },
        "h019a_groups": h019a_groups,
        "h019b_groups": h019b_groups,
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
    out_paths: list[Path] = []

    # ---- Figure 1: H019-a Exact [0]-Anchored Multi-A Kernel vs ConcreteKernel Vise ----
    fig, _ = create_figure(figsize=(13.8, 5.5), dpi=180)
    ax1, ax2 = fig.subplots(1, 2)
    style_axes(ax1)
    style_axes(ax2)

    q_colors = {5: ACCENT_CYAN, 7: ACCENT_EMERALD, 11: ACCENT_AMBER}
    for q in (5, 7, 11):
        col = q_colors[q]
        for mode, ls, mk, mlbl in (
            ("multiA_block_only", "--", "o", "block_only"),
            ("multiA_left_ballot", "-", "s", "left_ballot"),
        ):
            rows = sorted(
                [
                    r
                    for r in data["multia_kernel_sweeps"]
                    if int(r["q"]) == q
                    and r["regime"] == "crit"
                    and r["mode"] == mode
                    and int(r["m"]) == 0
                ],
                key=lambda r: int(r["d"]),
            )
            if not rows:
                continue
            ds = [int(r["d"]) for r in rows]
            ks = [float(r["K_multi_max"]) for r in rows]
            ax1.semilogy(
                ds,
                ks,
                color=col,
                ls=ls,
                marker=mk,
                ms=4.8,
                lw=1.9,
                label=f"$q={q}$ crit ({mlbl})",
            )
            if mode == "multiA_block_only":
                kc = [float(r["K_concrete_multi"]) for r in rows]
                ax1.semilogy(
                    ds,
                    kc,
                    color=col,
                    ls=":",
                    lw=1.3,
                    alpha=0.72,
                    label=f"$q={q}$ $K_{{\\mathrm{{Concrete}}}}^{{\\mathrm{{multi}}}}$",
                )

    ax1.grid(True, color=GRID_COLOR, alpha=0.45, lw=0.6)
    ax1.set_xlabel("Anchored Prefix Depth $d = b + 1$ ($m = 0$, Critical Tilt)", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_ylabel("Multi-$A$ Kernel Mass $K_{\\mathrm{multi}}^{\\max}(d, 0)$ (log)", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_title("H019-a: Exact [0]-Anchored Multi-Sum Kernel vs. Concrete Vise", color=TEXT_PRIMARY, fontsize=10.3)
    leg1 = ax1.legend(loc="upper left", fontsize=7.2, ncol=2, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, framealpha=0.92)
    for txt in leg1.get_texts():
        txt.set_color(TEXT_PRIMARY)

    # Panel 2: Stacking ratio `R_stack` vs `n_A_slices` and `z`-alignment ratio `R_z` (`m = 1`)
    m1_rows = [
        r
        for r in data["multia_kernel_sweeps"]
        if int(r["m"]) == 1 and r["in_entropy_window"]
    ]
    for q in (5, 7, 11):
        col = q_colors[q]
        for reg, mk, filled in (("sub75", "o", True), ("crit", "^", False)):
            pts = [
                r
                for r in m1_rows
                if int(r["q"]) == q
                and r["regime"] == reg
                and r["mode"] == "multiA_left_ballot"
            ]
            if not pts:
                continue
            xs = [float(r["n_A_slices"]) + (0.08 if reg == "crit" else -0.08) for r in pts]
            ys_stack = [float(r["R_stack"]) for r in pts]
            ys_rz = [float(r["R_z"]) for r in pts]
            ax2.scatter(
                xs,
                ys_stack,
                color=col if filled else "none",
                edgecolor=col,
                marker=mk,
                s=48,
                lw=1.6,
                label=f"$q={q}$ {reg} $R_{{\\mathrm{{stack}}}}$",
                zorder=4,
            )
            ax2.scatter(
                xs,
                ys_rz,
                color=ACCENT_CORAL,
                marker="x",
                s=36,
                lw=1.4,
                alpha=0.85,
                zorder=5,
            )
    ax2.scatter([], [], color=ACCENT_CORAL, marker="x", s=36, lw=1.4, label="Cross-$A$ $z$-ratio $R_z$ ($m=1$)")
    xs_line = np.linspace(2.5, 8.5, 50)
    ax2.plot(xs_line, xs_line, color=TEXT_MUTED, ls="--", lw=1.2, label="Worst-case linear $|\\mathcal{A}_b|$")
    ax2.axhline(1.0, color=ACCENT_VIOLET, ls=":", lw=1.1, label="No amplification ($1.0\\times$)")
    ax2.grid(True, color=GRID_COLOR, alpha=0.45, lw=0.6)
    ax2.set_xlabel("Multi-$A$ Band Width $|\\mathcal{A}_b|$ ($m = 1$, In-Window Sweeps)", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_ylabel("Amplification Ratio ($R_{\\mathrm{stack}}$ and $R_z$)", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_title("H019-a: Sub-Linear Multi-Sum Stacking & Cross-$A$ $z$-Alignment", color=TEXT_PRIMARY, fontsize=10.3)
    leg2 = ax2.legend(loc="upper left", fontsize=7.4, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, framealpha=0.92)
    for txt in leg2.get_texts():
        txt.set_color(TEXT_PRIMARY)

    fig.tight_layout()
    p1 = FIGURES_DIR / "fig1_h019_multia_sparse_kernel.png"
    save_figure(fig, p1)
    out_paths.append(p1)

    # ---- Figure 2: H019-b Wall #6 Separation & Left-vs.-Right Ballot Orientation ----
    fig2, _ = create_figure(figsize=(13.8, 5.5), dpi=180)
    bx1, bx2 = fig2.subplots(1, 2)
    style_axes(bx1)
    style_axes(bx2)

    mode_styles = {
        "archimedean_cut": (ACCENT_CORAL, "-", "^", "Wall #6 Archimedean cut"),
        "super_total_only": (ACCENT_AMBER, "--", "D", "Supercritical total-sum only"),
        "super_right_ballot": (ACCENT_VIOLET, ":", "s", "Supercritical right ballot (wrong orient.)"),
        "super_left_ballot": (ACCENT_EMERALD, "-", "o", "Supercritical left ballot (H019 orient.)"),
    }
    # Panel 1: `q = 7 sub75` and `q = 11 sub75` full supercritical trajectories across all 4 modes
    for q_sel, alpha_q, lw_q in ((7, 1.0, 2.1), (11, 0.82, 1.6)):
        for mode, (col, ls, mk, mlbl) in mode_styles.items():
            rows = sorted(
                [
                    r
                    for r in data["tail_l2_sweeps"]
                    if int(r["q"]) == q_sel and r["regime"] == "sub75" and r["mode"] == mode
                ],
                key=lambda r: int(r["n"]),
            )
            if not rows:
                continue
            ns = [int(r["n"]) for r in rows]
            e2s = [float(r["E2_tail"]) for r in rows]
            lbl = f"$q={q_sel}$ {mlbl}" if q_sel == 7 else f"$q={q_sel}$ ({mode.replace('super_', '')})"
            bx1.semilogy(
                ns,
                e2s,
                color=col,
                ls=ls,
                marker=mk,
                ms=4.8 if q_sel == 7 else 3.8,
                lw=lw_q,
                alpha=alpha_q,
                label=lbl,
            )
    bx1.axhline(1.0, color=TEXT_MUTED, ls="--", lw=0.9)
    bx1.grid(True, color=GRID_COLOR, alpha=0.45, lw=0.6)
    bx1.set_xlabel("Ring Level $n$ ($\\mathbb{Z}/q^n\\mathbb{Z}$, sub75 Supercritical)", color=TEXT_PRIMARY, fontsize=9.5)
    bx1.set_ylabel("Tail $L^2$ Energy $E_2(n) = q^n \\sum_y \\nu(y)^2$ (log)", color=TEXT_PRIMARY, fontsize=9.5)
    bx1.set_title("H019-b: Wall #6 Blowup vs. Supercritical Ballot Tail $L^2$ Energy", color=TEXT_PRIMARY, fontsize=10.3)
    leg3 = bx1.legend(loc="upper left", fontsize=7.0, ncol=1, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, framealpha=0.92)
    for txt in leg3.get_texts():
        txt.set_color(TEXT_PRIMARY)

    # Panel 2: Top-`n` grouped bar comparison across all 6 `(q, regime)` pairs + diagonal decay
    pairs = [(5, "sub75"), (5, "crit"), (7, "sub75"), (7, "crit"), (11, "sub75"), (11, "crit")]
    x_pos = np.arange(len(pairs))
    width = 0.19
    bar_modes = [
        ("archimedean_cut", ACCENT_CORAL, "Archimedean (Wall #6)"),
        ("super_total_only", ACCENT_AMBER, "Total-sum only"),
        ("super_right_ballot", ACCENT_VIOLET, "Right ballot"),
        ("super_left_ballot", ACCENT_EMERALD, "Left ballot (H019)"),
    ]
    for idx, (mode, col, lbl) in enumerate(bar_modes):
        vals = []
        for q, reg in pairs:
            rows = sorted(
                [
                    r
                    for r in data["tail_l2_sweeps"]
                    if int(r["q"]) == q and r["regime"] == reg and r["mode"] == mode
                ],
                key=lambda r: int(r["n"]),
            )
            vals.append(float(rows[-1]["E2_tail"]) if rows else 1e-6)
        bx2.bar(x_pos + (idx - 1.5) * width, vals, width=width, color=col, alpha=0.88, label=lbl)

    # Overlay top-n left-ballot diagonal `E2_diag` markers
    diag_vals = []
    xlabels = []
    for q, reg in pairs:
        rows = sorted(
            [
                r
                for r in data["tail_l2_sweeps"]
                if int(r["q"]) == q and r["regime"] == reg and r["mode"] == "super_left_ballot"
            ],
            key=lambda r: int(r["n"]),
        )
        diag_vals.append(float(rows[-1]["E2_diag"]))
        xlabels.append(f"$q={q}$\n{reg}\n($n={int(rows[-1]['n'])}$)")
    bx2.scatter(x_pos + 1.5 * width, diag_vals, color=ACCENT_CYAN, marker="D", s=44, zorder=6, label="Left-ballot diagonal $E_2^{\\mathrm{diag}}$")
    bx2.set_yscale("log")
    bx2.set_xticks(x_pos)
    bx2.set_xticklabels(xlabels, color=TEXT_PRIMARY, fontsize=8.0)
    bx2.grid(True, axis="y", color=GRID_COLOR, alpha=0.45, lw=0.6)
    bx2.set_ylabel("Top-$n$ Tail $L^2$ Energy & Diagonal (log)", color=TEXT_PRIMARY, fontsize=9.5)
    bx2.set_title("H019-b: Top-$n$ Separation Across All 6 $(q, \\mathrm{regime})$ Sweeps", color=TEXT_PRIMARY, fontsize=10.3)
    leg4 = bx2.legend(loc="upper left", fontsize=7.2, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, framealpha=0.92)
    for txt in leg4.get_texts():
        txt.set_color(TEXT_PRIMARY)

    fig2.tight_layout()
    p2 = FIGURES_DIR / "fig2_h019_wall6_and_ballot_tail_l2.png"
    save_figure(fig2, p2)
    out_paths.append(p2)

    return out_paths


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def main() -> None:
    parser = argparse.ArgumentParser(description="H019 Python exact oracle, Rust parity auditor, and plotter")
    parser.add_argument("--native", type=Path, default=DEFAULT_NATIVE_JSON)
    parser.add_argument("--summary", type=Path, default=DEFAULT_SUMMARY_JSON)
    parser.add_argument("--verify-rust", action="store_true")
    parser.add_argument("--plot", action="store_true")
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()

    if args.all or args.verify_rust:
        summary = verify_rust_results(args.native, args.summary)
        p = summary["parity"]
        print(
            f"H019_PARITY: a_overlaps={p['h019a_overlaps']} a_int_err={p['h019a_int_mismatches']} "
            f"a_max_rel={p['h019a_max_rel_err']:.3e} | b_overlaps={p['h019b_overlaps']} "
            f"b_int_err={p['h019b_int_mismatches']} b_max_rel={p['h019b_max_rel_err']:.3e}"
        )
        assert p["h019a_int_mismatches"] == 0, f"H019-a int mismatch: {p}"
        assert p["h019b_int_mismatches"] == 0, f"H019-b int mismatch: {p}"
        assert p["h019a_max_rel_err"] < 1e-12, f"H019-a float drift: {p}"
        assert p["h019b_max_rel_err"] < 1e-12, f"H019-b float drift: {p}"

    if args.all or args.plot:
        figs = generate_figures(args.native)
        for fp in figs:
            print(f"FIGURE_SAVED: {fp}")


if __name__ == "__main__":
    main()
