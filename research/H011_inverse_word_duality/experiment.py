"""Exact Stage 3 oracle, Rust parity verification, and dark-mode plotting for H011."""

from __future__ import annotations

import argparse
from collections import Counter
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

from collatz_lab.core.maps import step_syracuse, syracuse_transition, v2  # noqa: E402
from collatz_lab.tree.inverse import is_dead_leaf  # noqa: E402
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

H011_DIR = Path(__file__).resolve().parent
FIGURES_DIR = H011_DIR / "figures"


# ---------------------------------------------------------------------------
# Track 1 Exact Word Primitives & Generating-Function Helpers
# ---------------------------------------------------------------------------


def inv_word_d(u: tuple[int, ...] | list[int]) -> int:
    """Compute exact inverse-order polynomial D_u via D_k = 2^{u_k} D_{k-1} + 3^{k-1}."""
    d_val = 0
    pow3 = 1
    for uk in u:
        if uk < 1:
            raise ValueError(f"Inverse Syracuse word entries must be >= 1, got {uk}.")
        d_val = (d_val << uk) + pow3
        pow3 *= 3
    return d_val


def inv_word_root_mod(u: tuple[int, ...] | list[int]) -> int:
    """Return unique 3-adic root residue a_u in (Z/3^s Z)^x with 2^V a_u == D_u (mod 3^s)."""
    s = len(u)
    if s == 0:
        return 0
    mod3 = 3**s
    v_total = sum(u)
    return (inv_word_d(u) * pow(2, -v_total, mod3)) % mod3


def inv_word_leaf_mod2k(u: tuple[int, ...] | list[int], k_bits: int) -> int:
    """Return unique odd 2-adic leaf residue m_u(K) mod 2^K solving 3^s m == 2^V - D_u (mod 2^K)."""
    s = len(u)
    v_total = sum(u)
    if k_bits < 1 or k_bits > v_total + 1:
        raise ValueError(f"Expected 1 <= K <= V + 1, got K={k_bits}, V={v_total}.")
    mod2k = 1 << k_bits
    d_val = inv_word_d(u)
    return (((1 << v_total) - d_val) * pow(3, -s, mod2k)) % mod2k


def splitmix64_next(state: int) -> tuple[int, int]:
    """Deterministic 64-bit SplitMix64 step matching Rust implementation bit-for-bit."""
    state = (state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    z = z ^ (z >> 31)
    return state, z


def sample_uniform_units_seeded(s: int, count: int, seed: int = 0x2026041100000011) -> list[int]:
    """Sample deterministic uniform units in (Z/3^s Z)^x matching Rust SplitMix64 stream."""
    if not (1 <= s <= 39):
        raise ValueError(f"Expected 1 <= s <= 39, got s={s}.")
    n_half = 3 ** (s - 1)
    n_units = 2 * n_half
    state = (seed ^ s) & 0xFFFFFFFFFFFFFFFF
    u64_max = 0xFFFFFFFFFFFFFFFF
    limit = u64_max - (u64_max % n_units)
    units: list[int] = []
    while len(units) < count:
        state, x = splitmix64_next(state)
        if x < limit:
            idx = x % n_units
            q = idx >> 1
            r = (idx & 1) + 1
            units.append(3 * q + r)
    return units


# ---------------------------------------------------------------------------
# H010 Exact Stationary Law (for Generating Function & Delta L_r Comparison)
# ---------------------------------------------------------------------------


def h010_pi_exact_fraction(r: int) -> list[Fraction]:
    """Exact rational stationary distribution pi_r from H010 Kernel K_r^r."""
    if r == 0:
        return [Fraction(1)]
    mod3 = 3**r
    p_r = 2 * (3 ** (r - 1))
    d_r = (1 << p_r) - 1
    vec = [Fraction(0)] * mod3
    vec[0] = Fraction(1)
    for _ in range(r):
        nxt = [Fraction(0)] * mod3
        for m in range(mod3):
            if vec[m] == 0:
                continue
            rhs = (3 * m + 1) % mod3
            for v in range(1, p_r + 1):
                y = (rhs * pow(2, -v, mod3)) % mod3
                if not is_dead_leaf(y):
                    nxt[y] += vec[m] * Fraction(1 << (p_r - v), d_r)
        vec = nxt
    return vec


def h010_shell_delta_l_float(r_max: int) -> list[float]:
    """Compute Delta L_r(pi_r) for r = 1..r_max via H010 spine-folded backward solver."""
    pi = [1.0]
    l_vals = [1.0]
    for r in range(1, r_max + 1):
        n_coset = 3 ** (r - 1)
        mod3 = 3**r
        prev_mod = 3 ** (r - 1)
        a_vec = [0.0] * n_coset
        cur = 1
        for k in range(n_coset):
            c0 = (4 * cur - 1) // 3
            a_vec[k] = 0.25 * pi[c0 % prev_mod]
            cur = (4 * cur) % mod3
        g = [0.0] * n_coset
        s0 = 0.0
        w = 1.0
        for t in range(min(n_coset, 45)):
            s0 += w * a_vec[t]
            w *= 0.25
        if n_coset < 45:
            s0 /= 1.0 - 4.0 ** (-n_coset)
        g[0] = s0
        for k in range(n_coset - 1, 0, -1):
            g[k] = a_vec[k] + 0.25 * g[(k + 1) % n_coset]
        pi_new = [0.0] * mod3
        cur = 1
        for k in range(n_coset):
            pi_new[cur] = g[k]
            pi_new[(2 * cur) % mod3] = 2.0 * g[k]
            cur = (4 * cur) % mod3
        pi = pi_new
        l_vals.append(mod3 * sum(x * x for x in pi))
    return [l_vals[r] - l_vals[r - 1] for r in range(1, r_max + 1)]


# ---------------------------------------------------------------------------
# H011-a Exact 1D Oracle (Backward Horner DP + Parseval Shell Energies)
# ---------------------------------------------------------------------------


def horner_1d_counts(s: int, v_total: int) -> list[int]:
    """Exact counts N_mod(s, V; a) over all a mod 3^s using backward Horner DP."""
    if s < 1 or v_total < s:
        raise ValueError(f"Expected s >= 1 and V >= s, got s={s}, V={v_total}.")
    # State at step k (from s down to 1): rem_sum in [s-k+1 .. V-(k-1)], A_{k-1} mod 3^{s-k+1}
    # Base before step k=s: A_s = 0 mod 1, rem_sum = 0 -> count 1
    dp: dict[int, list[int]] = {0: [1]}
    for k in range(s, 0, -1):
        rem_steps = s - k + 1
        mod_cur = 3**rem_steps
        mod_prev = 3 ** (rem_steps - 1)
        inv2 = [pow(2, -u, mod_cur) for u in range(v_total + 1)]
        min_rem_next = rem_steps
        max_rem_next = v_total - (k - 1)
        nxt: dict[int, list[int]] = {}
        for rem_prev, arr_prev in dp.items():
            # u_k >= 1 and rem_prev + u_k <= max_rem_next
            low_u = max(1, min_rem_next - rem_prev)
            high_u = max_rem_next - rem_prev
            if k == 1:
                low_u = high_u = v_total - rem_prev
            for u_k in range(low_u, high_u + 1):
                if u_k < 1:
                    continue
                rem_cur = rem_prev + u_k
                arr_cur = nxt.get(rem_cur)
                if arr_cur is None:
                    arr_cur = [0] * mod_cur
                    nxt[rem_cur] = arr_cur
                step_inv2 = inv2[u_k]
                for a_prev, cnt in enumerate(arr_prev):
                    if cnt == 0:
                        continue
                    # A_{k-1} = (2^{-u_k} * (1 + 3 * A_k)) mod 3^{s-k+1}
                    val = ((1 + 3 * a_prev) * step_inv2) % mod_cur
                    arr_cur[val] += cnt
        dp = nxt
    counts = dp[v_total]
    assert len(counts) == 3**s
    assert sum(counts) == math.comb(v_total - 1, s - 1)
    return counts


def parseval_shell_metrics(s: int, v_total: int, counts: list[int]) -> dict[str, Any]:
    """Compute exact cumulative L_s(r; V), shell energies E_r(s, V), and shot baselines."""
    tot = sum(counts)
    l_cum = [1.0]
    folded = counts
    # Fold top-down from r = s down to 1
    l_rev = []
    cur = counts
    for r in range(s, 0, -1):
        mod_r = 3**r
        l_r = mod_r * sum((c / tot) ** 2 for c in cur)
        l_rev.append(l_r)
        if r > 1:
            mod_prev = 3 ** (r - 1)
            nxt = [0] * mod_prev
            for idx, c in enumerate(cur):
                nxt[idx % mod_prev] += c
            cur = nxt
    l_cum.extend(reversed(l_rev))
    e_shells = [l_cum[r] - l_cum[r - 1] for r in range(1, s + 1)]
    shots = [(1.5 / tot) if r == 1 else (2.0 * (3 ** (r - 1)) / tot) for r in range(1, s + 1)]
    return {
        "s": s,
        "V": v_total,
        "total_words": tot,
        "N_mod_1": counts[1],
        "N_mod_minus1": counts[-1],
        "L_cum": l_cum,
        "E_shells": e_shells,
        "shot_r": shots,
    }


# ---------------------------------------------------------------------------
# H011-b Exact 2D Oracle (General Overlap Enumeration & Disjoint Convolution)
# ---------------------------------------------------------------------------


def exact_2d_bruteforce(s: int, v_total: int, r: int, k_bits: int) -> dict[str, Any]:
    """Exact 2D joint metrics via exhaustive composition DFS (valid for all s, including overlap)."""
    mod3r = 3**r
    mod2k = 1 << k_bits
    n_odds = mod2k >> 1
    inv2_pows = [pow(2, -u, mod3r) for u in range(v_total + 1)]
    inv3s_mod2k = pow(3, -s, mod2k)
    pow3 = [3**i for i in range(s)]

    joint = [[0] * n_odds for _ in range(mod3r)]
    marg_a = [0] * mod3r
    marg_m = [0] * n_odds
    tot = 0

    def dfs(depth: int, u_sum: int, d_val: int) -> None:
        nonlocal tot
        rem = s - depth
        if rem == 0:
            if u_sum != v_total:
                return
            a_res = (d_val * inv2_pows[v_total]) % mod3r
            m_res = (((1 << v_total) - d_val) * inv3s_mod2k) % mod2k
            j = m_res >> 1
            joint[a_res][j] += 1
            marg_a[a_res] += 1
            marg_m[j] += 1
            tot += 1
            return
        max_u = v_total - u_sum - (rem - 1)
        p3 = pow3[depth]
        for u_step in range(1, max_u + 1):
            dfs(depth + 1, u_sum + u_step, (d_val << u_step) + p3)

    dfs(0, 0, 0)
    return _reduce_2d_metrics(s, v_total, r, k_bits, tot, joint, marg_a, marg_m)


def exact_2d_disjoint_dp(s: int, v_total: int, r: int, k_bits: int) -> dict[str, Any]:
    """Exact 2D joint metrics in the disjoint regime s >= r + K - 1 via binomial convolution."""
    if s < r + k_bits - 1:
        raise ValueError(f"Disjoint DP requires s >= r + K - 1, got s={s}, r={r}, K={k_bits}.")
    mod3r = 3**r
    mod2k = 1 << k_bits
    n_odds = mod2k >> 1
    inv2 = [pow(2, -u, mod3r) for u in range(v_total + 1)]

    # Left prefix DP: k = 1..r -> dict[U_L][a mod 3^r] = count
    dp_left: dict[int, dict[int, int]] = {0: {0: 1}}
    for k in range(1, r + 1):
        p3 = 3 ** (k - 1)
        nxt: dict[int, dict[int, int]] = {}
        for u_prev, adict in dp_left.items():
            max_u = v_total - (s - k) - u_prev
            for u_k in range(1, max_u + 1):
                u_cur = u_prev + u_k
                shift = (p3 * inv2[u_cur]) % mod3r
                dst = nxt.setdefault(u_cur, {})
                for a_prev, cnt in adict.items():
                    a_cur = (a_prev + shift) % mod3r
                    dst[a_cur] = dst.get(a_cur, 0) + cnt
        dp_left = nxt

    # Right suffix enumeration: forward steps stopping at first W_t >= K - 1
    right_by_tw: dict[tuple[int, int], Counter[int]] = {}

    def dfs_right(t: int, w_prev: int, d_fwd: int) -> None:
        if w_prev >= k_bits - 1:
            inv3t = pow(3, -t, mod2k)
            m_res = (((1 << w_prev) - d_fwd) * inv3t) % mod2k
            bucket = right_by_tw.setdefault((t, w_prev), Counter())
            bucket[m_res >> 1] += 1
            return
        max_v = v_total - r - (s - r - t - 1) - w_prev
        new_d = 3 * d_fwd + (1 << w_prev)
        for v_step in range(1, max_v + 1):
            dfs_right(t + 1, w_prev + v_step, new_d)

    dfs_right(0, 0, 0)

    tot = math.comb(v_total - 1, s - 1)
    mid_by_ul: dict[int, list[int]] = {}
    for u_l in dp_left:
        arr = [0] * n_odds
        for (t, w_t), m_counts in right_by_tw.items():
            rem_s = s - r - t
            rem_v = v_total - u_l - w_t
            if rem_s == 0:
                c_mid = 1 if rem_v == 0 else 0
            elif rem_v >= rem_s:
                c_mid = math.comb(rem_v - 1, rem_s - 1)
            else:
                c_mid = 0
            if c_mid:
                for j, cnt_m in m_counts.items():
                    arr[j] += cnt_m * c_mid
        mid_by_ul[u_l] = arr

    joint = [[0] * n_odds for _ in range(mod3r)]
    marg_a = [0] * mod3r
    marg_m = [0] * n_odds
    for u_l, adict in dp_left.items():
        m_arr = mid_by_ul[u_l]
        sum_m = sum(m_arr)
        for a_res, cnt_a in adict.items():
            marg_a[a_res] += cnt_a * sum_m
            row = joint[a_res]
            for j in range(n_odds):
                val = cnt_a * m_arr[j]
                row[j] += val
                marg_m[j] += val

    return _reduce_2d_metrics(s, v_total, r, k_bits, tot, joint, marg_a, marg_m)


def _reduce_2d_metrics(
    s: int,
    v_total: int,
    r: int,
    k_bits: int,
    tot: int,
    joint: list[list[int]],
    marg_a: list[int],
    marg_m: list[int],
) -> dict[str, Any]:
    mod3r = 3**r
    n_odds = 1 << (k_bits - 1)
    assert sum(marg_a) == tot and sum(marg_m) == tot
    pm = [x / tot for x in marg_m]
    tv = 0.0
    c_l2 = 0.0
    for a_res in range(mod3r):
        if marg_a[a_res] == 0:
            continue
        pa = marg_a[a_res] / tot
        row = joint[a_res]
        for j in range(n_odds):
            diff = (row[j] / tot) - pa * pm[j]
            tv += abs(diff)
            c_l2 += diff * diff
    tv *= 0.5
    c_l2 *= mod3r * n_odds
    return {
        "s": s,
        "V": v_total,
        "r": r,
        "K": k_bits,
        "total_words": tot,
        "TV_indep": tv,
        "C_L2": c_l2,
        "s_TV": s * tv,
        "s2_C_L2": (s * s) * c_l2,
    }


# ---------------------------------------------------------------------------
# H011-c Exact Oracles (Forward Sweep, Pruned DFS, MitM, Analytic Root Shift)
# ---------------------------------------------------------------------------


def forward_sweep_a1(max_m: int, targets: list[tuple[int, int]], k_bits: int = 5) -> dict[tuple[int, int], dict[str, Any]]:
    """Exact forward Syracuse sweep up to max_m collecting primitive & padded histograms mod 2^K."""
    mod2k = 1 << k_bits
    memo: dict[int, tuple[int, int]] = {1: (0, 0)}
    for m in range(3, max_m + 1, 2):
        if m in memo:
            continue
        path: list[tuple[int, int]] = []
        cur = m
        while cur not in memo:
            tr = syracuse_transition(cur)
            path.append((cur, tr.valuation))
            cur = tr.next_value
        s_acc, v_acc = memo[cur]
        for node, val in reversed(path):
            s_acc += 1
            v_acc += val
            memo[node] = (s_acc, v_acc)

    target_set = set(targets)
    prim_hists = {sv: Counter() for sv in targets}
    cum_hists = {sv: Counter() for sv in targets}

    # Note: an odd m with (t, Vt) pads to (s, V) iff t <= s and V - Vt == 2*(s - t), i.e., V - 2s == Vt - 2t!
    by_delta: dict[int, list[tuple[int, int]]] = {}
    for sv in targets:
        s_val, v_val = sv
        box = (1 << v_val) // (3**s_val)
        if box > max_m:
            raise ValueError(f"max_m={max_m} insufficient for exact box {box} at (s={s_val}, V={v_val}).")
        by_delta.setdefault(v_val - 2 * s_val, []).append(sv)

    for m in range(1, max_m + 1, 2):
        t, v_t = memo[m]
        if (t, v_t) in target_set:
            prim_hists[(t, v_t)][m % mod2k] += 1
        delta = v_t - 2 * t
        if delta in by_delta:
            for sv in by_delta[delta]:
                s_val, _ = sv
                if t <= s_val:
                    cum_hists[sv][m % mod2k] += 1

    out: dict[tuple[int, int], dict[str, Any]] = {}
    for sv in targets:
        s_val, v_val = sv
        p_h = [prim_hists[sv][m] for m in range(1, mod2k, 2)]
        c_h = [cum_hists[sv][m] for m in range(1, mod2k, 2)]
        out[sv] = {
            "s": s_val,
            "V": v_val,
            "N_prim": sum(p_h),
            "N_mod": sum(c_h),
            "prim_hist": p_h,
            "cum_hist": c_h,
        }
    return out


def exact_unconditioned_mod2k(s: int, v_total: int, k_bits: int = 5) -> list[float]:
    """Exact unconditioned marginal P(m_u mod 2^K) over all C(V-1, s-1) words."""
    mod2k = 1 << k_bits
    res_weights = Counter()
    total_w = math.comb(v_total - 1, s - 1)

    def dfs(t: int, w_prev: int, d_fwd: int) -> None:
        if w_prev >= k_bits - 1:
            rem_s = s - t
            rem_v = v_total - w_prev
            if rem_s == 0:
                cnt = 1 if rem_v == 0 else 0
            elif rem_v >= rem_s:
                cnt = math.comb(rem_v - 1, rem_s - 1)
            else:
                cnt = 0
            if cnt:
                inv3t = pow(3, -t, mod2k)
                res_weights[(((1 << w_prev) - d_fwd) * inv3t) % mod2k] += cnt
            return
        if t == s:
            return
        max_v = v_total - (s - t - 1) - w_prev
        new_d = 3 * d_fwd + (1 << w_prev)
        for v_step in range(1, max_v + 1):
            dfs(t + 1, w_prev + v_step, new_d)

    dfs(0, 0, 0)
    assert sum(res_weights.values()) == total_w
    return [res_weights[m] / total_w for m in range(1, mod2k, 2)]


def analytic_root_conditioned_mod2k(s: int, v_total: int, depth_d: int, k_bits: int = 5) -> list[float]:
    """Purely analytic d-step root-1 conditioned De Bruijn marginal mod 2^K (zero empirical weights).

    For depth_d in {1, 2}, enumerate all valid inverse prefixes (u_1, ..., u_d) starting from a = 1
    (excluding u_1 = 2 trivial self-loop and 3 | y_1 dead leaves) and weight each surviving suffix
    class (s - d, V - U_d) by exact combinatorial multiplicity binom(V - U_d - 1, s - d - 1).
    """
    if depth_d not in (1, 2):
        raise ValueError(f"Expected depth_d in (1, 2), got {depth_d}.")
    mod2k = 1 << k_bits
    weights = Counter()

    def enum_prefix(step: int, y_cur: int, u_sum: int) -> None:
        if step == depth_d:
            rem_s = s - depth_d
            rem_v = v_total - u_sum
            if rem_s < 1 or rem_v < rem_s:
                return
            # Compute unconditioned marginal on (rem_s, rem_v) and scale by 1 (combinatorial count)
            def dfs_suf(t: int, w_prev: int, d_fwd: int) -> None:
                if w_prev >= k_bits - 1:
                    rs = rem_s - t
                    rv = rem_v - w_prev
                    if rs == 0:
                        cnt = 1 if rv == 0 else 0
                    elif rv >= rs:
                        cnt = math.comb(rv - 1, rs - 1)
                    else:
                        cnt = 0
                    if cnt:
                        inv3t = pow(3, -t, mod2k)
                        weights[(((1 << w_prev) - d_fwd) * inv3t) % mod2k] += cnt
                    return
                if t == rem_s:
                    return
                max_v = rem_v - (rem_s - t - 1) - w_prev
                new_d = 3 * d_fwd + (1 << w_prev)
                for v_step in range(1, max_v + 1):
                    dfs_suf(t + 1, w_prev + v_step, new_d)

            dfs_suf(0, 0, 0)
            return

        if y_cur % 3 == 0:
            return
        v0 = 2 if (y_cur % 3 == 1) else 1
        max_u = v_total - (s - step - 1) - u_sum
        u_step = v0
        while u_step <= max_u:
            if step == 0 and u_step == 2:
                u_step += 2
                continue
            y_nxt = ((y_cur << u_step) - 1) // 3
            if not (s > step + 1 and y_nxt % 3 == 0):
                enum_prefix(step + 1, y_nxt, u_sum + u_step)
            u_step += 2

    enum_prefix(0, 1, 0)
    tot = sum(weights.values())
    assert tot > 0
    return [weights[m] / tot for m in range(1, mod2k, 2)]


def pruned_dfs_root_count(s: int, v_total: int, a_mod: int) -> int:
    """Exact mod-3^{s-k} pruned inverse-tree DFS counting N_mod(s, V; a_mod)."""
    pow3 = [3**i for i in range(s + 1)]
    cnt = 0

    def dfs(k: int, u_sum: int, y_mod: int) -> None:
        nonlocal cnt
        rem = s - k
        if rem == 0:
            if u_sum == v_total:
                cnt += 1
            return
        r3 = y_mod % 3
        if r3 == 0:
            return
        v0 = 2 if r3 == 1 else 1
        if rem == 1:
            u_step = v_total - u_sum
            if u_step >= v0 and (u_step - v0) % 2 == 0:
                cnt += 1
            return
        mod_cur = pow3[rem]
        max_u = v_total - u_sum - (rem - 1)
        u_step = v0
        while u_step <= max_u:
            y_nxt = (((y_mod << u_step) - 1) % mod_cur) // 3
            dfs(k + 1, u_sum + u_step, y_nxt)
            u_step += 2

    dfs(0, 0, a_mod % pow3[s])
    return cnt


def mitm_root_count(s: int, v_total: int, a_mod: int, s_l: int | None = None) -> int:
    """Independent Meet-in-the-Middle count N_mod(s, V; a_mod) via y_{s_L} * 2^{U_R} == D_{u_R} (mod 3^{s_R})."""
    if s_l is None:
        s_l = s // 2
    s_r = s - s_l
    mod3_l = 3**s_l
    mod3_r = 3**s_r
    mod3_all = mod3_l * mod3_r

    # Left half: enumerate compositions of U_L in [s_L, V - s_R] preserving 3^{s_L} | (2^{U_L} * a - D_{u_L})
    # Note: y_{s_L} = (2^{U_L} * a_mod - D_{u_L}) // 3^{s_L} (can be negative for a_mod > 1, reduced mod 3^{s_R})
    left_buckets: dict[tuple[int, int], int] = {}
    pow3_l = [3**i for i in range(s_l)]

    def dfs_l(depth: int, u_sum: int, d_cur: int) -> None:
        rem = s_l - depth
        if rem == 0:
            num = (a_mod << u_sum) - d_cur
            if num % mod3_l == 0:
                y_mod_r = (num // mod3_l) % mod3_r
                key = (u_sum, y_mod_r)
                left_buckets[key] = left_buckets.get(key, 0) + 1
            return
        max_u = (v_total - s_r) - u_sum - (rem - 1)
        p3 = pow3_l[depth]
        for u_step in range(1, max_u + 1):
            dfs_l(depth + 1, u_sum + u_step, (d_cur << u_step) + p3)

    dfs_l(0, 0, 0)

    inv2_r = [pow(2, -u, mod3_r) for u in range(v_total + 1)]
    pow3_r = [3**i for i in range(s_r)]
    total = 0

    def dfs_r(depth: int, u_sum: int, d_cur: int) -> None:
        nonlocal total
        rem = s_r - depth
        if rem == 0:
            u_l = v_total - u_sum
            target_y = (d_cur * inv2_r[u_sum]) % mod3_r
            total += left_buckets.get((u_l, target_y), 0)
            return
        max_u = (v_total - s_l) - u_sum - (rem - 1)
        p3 = pow3_r[depth]
        for u_step in range(1, max_u + 1):
            dfs_r(depth + 1, u_sum + u_step, (d_cur << u_step) + p3)

    dfs_r(0, 0, 0)
    assert 0 <= a_mod < mod3_all
    return total


def multinomial_chi2_tv(counts: list[int], probs: list[float]) -> tuple[float, float]:
    """Return (chi2, TV) comparing observed integer bin counts against probability vector probs."""
    tot = sum(counts)
    chi2 = sum((c - tot * p) ** 2 / (tot * p) for c, p in zip(counts, probs))
    tv = 0.5 * sum(abs((c / tot) - p) for c, p in zip(counts, probs))
    return chi2, tv


# ---------------------------------------------------------------------------
# Rust Parity Verification & Dark-Mode Figure Generation
# ---------------------------------------------------------------------------


def verify_rust_parity(rust_data: dict[str, Any]) -> list[str]:
    """Verify bit-for-bit parity between Python exact oracle and Rust JSON output on overlapping ranges."""
    checks: list[str] = []

    # 1. H011-a parity: s = 6..9 + H010 Delta_L_pi check
    if "h011a" in rust_data:
        rust_a = {entry["s"]: entry for entry in rust_data["h011a"]["records"]}
        py_dl = h010_shell_delta_l_float(14)
        for s in (6, 7, 8, 9):
            assert s in rust_a, f"Missing s={s} in Rust h011a"
            counts = horner_1d_counts(s, 2 * s)
            py_m = parseval_shell_metrics(s, 2 * s, counts)
            rr = rust_a[s]
            assert int(rr["total_words"]) == py_m["total_words"]
            assert int(rr["N_mod_1"]) == py_m["N_mod_1"]
            assert int(rr["N_mod_minus1"]) == py_m["N_mod_minus1"]
            for e_py, e_rs in zip(py_m["E_shells"], rr["E_r"]):
                assert abs(e_py - e_rs) < 1e-12, f"E_shell mismatch at s={s}: {e_py} vs {e_rs}"
        for dl_py, dl_rs in zip(py_dl, rust_a[14]["Delta_L_pi"]):
            assert abs(dl_py - dl_rs) < 1e-12, f"Delta_L_pi mismatch: {dl_py} vs {dl_rs}"
        checks.append("H011-a exact 1D DP & H010 Delta_L_pi parity verified for s=6..9 / r=1..14 (< 1e-12)")

    # 2. H011-b parity: (3,4), (4,5), (6,5), (7,5), (8,5) up to s=24
    if "h011b" in rust_data:
        for pair_entry in rust_data["h011b"]["pairs"]:
            r, k_bits = pair_entry["r"], pair_entry["K"]
            if (r, k_bits) not in ((3, 4), (4, 5), (6, 5), (7, 5), (8, 5)):
                continue
            for row in pair_entry["points"]:
                s = row["s"]
                if s > 24:
                    continue
                if s < r + k_bits - 1:
                    if s <= 8:
                        py_row = exact_2d_bruteforce(s, 2 * s, r, k_bits)
                    else:
                        continue
                else:
                    py_row = exact_2d_disjoint_dp(s, 2 * s, r, k_bits)
                assert int(row["total_words"]) == py_row["total_words"]
                assert abs(row["TV_indep"] - py_row["TV_indep"]) < 1e-12
                assert abs(row["C_L2"] - py_row["C_L2"]) < 1e-12
        checks.append("H011-b exact 2D DP parity verified on (3,4), (4,5), (6,5), (7,5), (8,5) up to s=24 (< 1e-12)")

    # 3. H011-c parity: a=1 sweep s<=48, off-center (20,50),(24,56),(30,66), DFS/MitM s=16,18
    if "h011c" in rust_data:
        c_data = rust_data["h011c"]
        targets_v2s = [(s, 2 * s) for s in range(18, 49)]
        targets_off = [(20, 50), (24, 56), (30, 66)]
        py_sweep = forward_sweep_a1(1_000_000, targets_v2s + targets_off, k_bits=5)

        rust_v2s = {row["s"]: row for row in c_data["forward_sweep"]}
        for s in range(18, 49):
            rr = rust_v2s[s]
            pr = py_sweep[(s, 2 * s)]
            assert int(rr["N_prim"]) == pr["N_prim"], f"N_prim mismatch s={s}: {rr['N_prim']} vs {pr['N_prim']}"
            assert int(rr["N_mod"]) == pr["N_mod"], f"N_mod mismatch s={s}: {rr['N_mod']} vs {pr['N_mod']}"
            assert [int(x) for x in rr["hist_prim"]] == pr["prim_hist"], f"hist_prim mismatch s={s}"
            assert [int(x) for x in rr["hist_mod"]] == pr["cum_hist"], f"hist_mod mismatch s={s}"

        rust_off = {(row["s"], row["V"]): row for row in c_data["offcenter_sweep"]}
        for sv in targets_off:
            rr = rust_off[sv]
            pr = py_sweep[sv]
            assert int(rr["N_prim"]) == pr["N_prim"]
            assert [int(x) for x in rr["hist_prim"]] == pr["prim_hist"]
            p_unc = exact_unconditioned_mod2k(sv[0], sv[1], 5)
            p_d1 = analytic_root_conditioned_mod2k(sv[0], sv[1], 1, 5)
            p_d2 = analytic_root_conditioned_mod2k(sv[0], sv[1], 2, 5)
            chi2_unc, _ = multinomial_chi2_tv(pr["prim_hist"], p_unc)
            chi2_d1, _ = multinomial_chi2_tv(pr["prim_hist"], p_d1)
            chi2_d2, _ = multinomial_chi2_tv(pr["prim_hist"], p_d2)
            assert abs(rr["chi2_prim_vs_uncond"] - chi2_unc) < 1e-9
            assert abs(rr["chi2_prim_vs_d1"] - chi2_d1) < 1e-9
            assert abs(rr["chi2_prim_vs_d2"] - chi2_d2) < 1e-9

        rust_dfs = {row["s"]: row for row in c_data["unit_contrast"]}
        for s in (16, 18):
            rr = rust_dfs[s]
            n1_dfs = pruned_dfs_root_count(s, 2 * s, 1)
            n1_mitm = mitm_root_count(s, 2 * s, 1)
            nm1_dfs = pruned_dfs_root_count(s, 2 * s, (3**s) - 1)
            nm1_mitm = mitm_root_count(s, 2 * s, (3**s) - 1)
            assert int(rr["N_mod_1"]) == n1_dfs == n1_mitm
            assert int(rr["N_mod_minus1"]) == nm1_dfs == nm1_mitm
            units = sample_uniform_units_seeded(s, 256)
            u_counts = [pruned_dfs_root_count(s, 2 * s, a) for a in units]
            py_mean = sum(u_counts) / 256.0
            assert abs(py_mean - rr["ensemble_mean_count"]) < 1e-9
        checks.append(
            "H011-c bit-parity verified: a=1 sweep s=18..48, off-center (20,50)/(24,56)/(30,66), "
            "analytic d=1,2 priors, and DFS=MitM=Rust for s=16,18 (a=1,-1,256 units)"
        )

    return checks


def generate_figures(rust_data: dict[str, Any]) -> list[Path]:
    """Generate all 4 dark-mode H011 figures from verified Rust/Python datasets."""
    saved: list[Path] = []

    # Figure 1: Multi-scale 3-adic Fourier shell spectrum & r=s rebound
    fig, _ = create_figure((11.5, 4.8))
    ax1, ax2 = fig.subplots(1, 2)
    rows_a = {r["s"]: r for r in rust_data["h011a"]["records"]}
    delta_l = rows_a[14]["Delta_L_pi"]
    for s_val, color, marker in [(8, TEXT_MUTED, "o"), (10, ACCENT_AMBER, "s"), (12, ACCENT_EMERALD, "^"), (14, ACCENT_CYAN, "D")]:
        row = rows_a[s_val]
        rs = list(range(1, s_val + 1))
        ax1.semilogy(rs, row["E_r"], marker=marker, ms=4.5, lw=1.7, color=color, label=f"$E_r(s={s_val}, 2s)$")
        if s_val == 14:
            ax1.semilogy(rs[1:], row["shot_r"][1:], ls="--", lw=1.4, color=ACCENT_CORAL, label=r"Poisson $\mathrm{shot}_r$ ($s=14$)")
    ax1.semilogy(range(1, 15), delta_l[:14], ls=":", lw=1.8, color=TEXT_PRIMARY, label=r"H010 $\Delta L_r(\pi_r)$")
    style_axes(ax1)
    ax1.set_title("H011-a: 3-Adic Fourier Shell Spectrum & Singularity Cutoff", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax1.set_xlabel("3-Adic Shell Level $r$", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_ylabel("Shell Energy $E_r$", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.grid(True, color=GRID_COLOR, alpha=0.45, ls="--")
    ax1.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8, loc="lower right")

    s_list = sorted(rows_a)
    shot_rat = [rows_a[s]["shot_s1_over_Es1"] for s in s_list]
    rebound = [rows_a[s]["Es_over_Es1"] for s in s_list]
    ax2.plot(s_list, shot_rat, marker="o", lw=1.9, color=ACCENT_EMERALD, label=r"$\mathrm{shot}_{s-1} / E_{s-1}$ (sub-Poisson)")
    ax2.plot(s_list, rebound, marker="D", lw=1.9, color=ACCENT_AMBER, label=r"Top-shell rebound $E_s / E_{s-1}$")
    ax2.axhline(2.5, color=ACCENT_CORAL, ls="--", lw=1.2, label="Falsification floor (2.5x)")
    style_axes(ax2)
    ax2.set_title("Sub-Poisson Suppression vs. Top-Shell Rebound ($V = 2s$)", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax2.set_xlabel("Word Length $s$", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_ylabel("Dimensionless Ratio", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.grid(True, color=GRID_COLOR, alpha=0.45, ls="--")
    ax2.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8, loc="center right")
    fig.tight_layout()
    saved.append(save_figure(fig, FIGURES_DIR / "fig1_shell_spectrum_rebound.png"))

    # Figure 2: 2D Decoupling vs Overlap Jump
    fig, _ = create_figure((11.5, 4.8))
    ax1, ax2 = fig.subplots(1, 2)
    pair_styles = {
        (3, 4): (ACCENT_CYAN, "o", "$r=3, K=4$"),
        (4, 5): (ACCENT_EMERALD, "s", "$r=4, K=5$"),
        (6, 5): (ACCENT_AMBER, "D", "$r=6, K=5$"),
        (7, 5): (ACCENT_CORAL, "^", "$r=7, K=5$"),
    }
    for pair in rust_data["h011b"]["pairs"]:
        key = (pair["r"], pair["K"])
        if key not in pair_styles:
            continue
        color, marker, lbl = pair_styles[key]
        rows = pair["points"]
        ss = [x["s"] for x in rows]
        tvs = [x["TV_indep"] for x in rows]
        s2c = [x["s2_C_L2"] for x in rows]
        ax1.loglog(ss, tvs, marker=marker, ms=4, lw=1.6, color=color, label=lbl)
        ax2.semilogy(ss, s2c, marker=marker, ms=4, lw=1.6, color=color, label=lbl)
        bnd = pair["r"] + pair["K"] - 1
        bnd_row = next((x for x in rows if x["s"] == bnd), None)
        if bnd_row:
            ax2.scatter([bnd], [bnd_row["s2_C_L2"]], s=75, facecolors="none", edgecolors=TEXT_PRIMARY, lw=1.5, zorder=5)
    s_ref = [14, 30]
    ax1.loglog(s_ref, [0.52 / x for x in s_ref], ls="--", color=TEXT_PRIMARY, lw=1.2, label=r"$\propto 1/s$ reference")
    style_axes(ax1)
    ax1.set_title(r"H011-b: $\mathrm{TV}_{\mathrm{indep}}(r, K; s, 2s)$ Scaling", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax1.set_xlabel("Word Length $s$", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_ylabel(r"$\mathrm{TV}_{\mathrm{indep}}$", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.grid(True, which="both", color=GRID_COLOR, alpha=0.4, ls="--")
    ax1.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8)

    style_axes(ax2)
    ax2.set_title(r"Scaled 2D Coupling $s^2 C_{L^2}$: Overlap Jump vs. Disjoint Plateau", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax2.set_xlabel("Word Length $s$ (circled: $s = r + K - 1$)", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_ylabel(r"$s^2 C_{L^2}(r, K; s, 2s)$", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.grid(True, color=GRID_COLOR, alpha=0.45, ls="--")
    ax2.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8)
    fig.tight_layout()
    saved.append(save_figure(fig, FIGURES_DIR / "fig2_2d_decoupling_overlap.png"))

    # Figure 3: Primitive vs Padded De Bruijn mod 32 & Off-Center Root-Overhead Shift
    fig, _ = create_figure((11.5, 4.8))
    ax1, ax2 = fig.subplots(1, 2)
    v2s_rows = [r for r in rust_data["h011c"]["forward_sweep"] if r["s"] >= 32]
    ss_3 = [r["s"] for r in v2s_rows]
    chi_prim = [r["chi2_prim_vs_unif"] for r in v2s_rows]
    chi_cum = [r["chi2_mod_vs_unif"] for r in v2s_rows]
    chi_unc = [r["chi2_prim_vs_uncond"] for r in v2s_rows]
    ax1.semilogy(ss_3, chi_prim, marker="o", ms=4, lw=1.8, color=ACCENT_CYAN, label=r"Primitive $N_{\mathrm{prim}}$ vs. Uniform")
    ax1.semilogy(ss_3, chi_cum, marker="s", ms=3.5, lw=1.5, color=ACCENT_AMBER, label=r"Padded $N_{\mathrm{mod}}$ vs. Uniform")
    ax1.semilogy(ss_3, chi_unc, marker="^", ms=3.5, lw=1.4, color=ACCENT_CORAL, ls="--", label=r"Primitive vs. Unconditioned $(s, 2s)$")
    # Plot barrier null points if present
    b_pts = [(r["s"], r["barrier_null"]["chi2_prim_vs_barrier"]) for r in v2s_rows if r.get("barrier_null")]
    if b_pts:
        ax1.scatter([p[0] for p in b_pts], [p[1] for p in b_pts], marker="X", s=65, color="#f472b6", zorder=6, label=r"Primitive vs. Barrier Null ($D_u < 2^V$)")
    ax1.axhline(30.0, color=TEXT_MUTED, ls=":", lw=1.2, label=r"Falsification $\chi^2_{32} = 30$")
    style_axes(ax1)
    ax1.set_title(r"H011-c: Primitive vs. Padded Mod-32 $\chi^2$ ($V = 2s$)", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax1.set_xlabel("Word Length $s$", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.set_ylabel(r"$\chi^2_{32}$ (df = 15)", color=TEXT_PRIMARY, fontsize=9.5)
    ax1.grid(True, color=GRID_COLOR, alpha=0.45, ls="--")
    ax1.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=7.6, loc="upper left")

    off_rows = rust_data["h011c"]["offcenter_sweep"]
    labels_off = [f"({r['s']},{r['V']})" for r in off_rows]
    x_pos = list(range(len(off_rows)))
    w = 0.27
    c_raw = [r["chi2_prim_vs_uncond"] for r in off_rows]
    c_d1 = [r["chi2_prim_vs_d1"] for r in off_rows]
    c_d2 = [r["chi2_prim_vs_d2"] for r in off_rows]
    ax2.bar([x - w for x in x_pos], c_raw, width=w, color=ACCENT_CORAL, label="Unconditioned $(s, V)$")
    ax2.bar(x_pos, c_d1, width=w, color=ACCENT_AMBER, label="Analytic $d=1$ root shift")
    ax2.bar([x + w for x in x_pos], c_d2, width=w, color=ACCENT_EMERALD, label="Analytic $d=2$ root shift")
    ax2.set_xticks(x_pos)
    ax2.set_xticklabels(labels_off, rotation=20, fontsize=8)
    style_axes(ax2)
    ax2.set_title(r"Off-Center ($V/s \in [2.2, 2.5]$) Mod-32 $\chi^2$ Reduction", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax2.set_xlabel("Slice $(s, V)$", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.set_ylabel(r"$\chi^2_{32}$ vs. Primitive Leaves", color=TEXT_PRIMARY, fontsize=9.5)
    ax2.grid(True, axis="y", color=GRID_COLOR, alpha=0.45, ls="--")
    ax2.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8)
    fig.tight_layout()
    saved.append(save_figure(fig, FIGURES_DIR / "fig3_debruijn_prim_vs_root_shift.png"))

    # Figure 4: Root Contrast (a=1 deficit vs a=-1 blowup vs M=256 unit ensemble)
    fig, _ = create_figure((8.8, 4.9))
    ax = fig.add_subplot(1, 1, 1)
    rc_rows = rust_data["h011c"]["unit_contrast"]
    ss_4 = [r["s"] for r in rc_rows]
    r_1 = [r["ratio_1"] for r in rc_rows]
    r_m1 = [r["ratio_minus1"] for r in rc_rows]
    r_mean = [r["ensemble_mean_ratio"] for r in rc_rows]
    r_se = [r["ensemble_se_ratio"] for r in rc_rows]
    r_med = [r["ensemble_median_ratio"] for r in rc_rows]

    ax.semilogy(ss_4, r_m1, marker="D", lw=2.0, color=ACCENT_CORAL, label=r"$a = -1$ ($3^s - 1$ singularity)")
    ax.semilogy(ss_4, r_mean, marker="o", lw=2.0, color=ACCENT_CYAN, label=r"$M=256$ unit ensemble mean ($\pm 2\,\mathrm{SE}$)")
    ax.fill_between(
        ss_4,
        [max(m - 2.0 * se, 1e-2) for m, se in zip(r_mean, r_se)],
        [m + 2.0 * se for m, se in zip(r_mean, r_se)],
        color=ACCENT_CYAN,
        alpha=0.18,
    )
    ax.semilogy(ss_4, r_med, marker="s", lw=1.6, ls="--", color=ACCENT_EMERALD, label=r"$M=256$ unit ensemble median")
    ax.semilogy(ss_4, r_1, marker="^", lw=2.0, color=ACCENT_AMBER, label=r"$a = 1$ (Archimedean cutoff)")
    ax.axhline(1.0, color=TEXT_MUTED, ls=":", lw=1.2, label=r"Uniform unit expectation ($1.0\times$)")
    style_axes(ax)
    ax.set_title(r"H011-c: Root-Collision Density Contrast ($V = 2s$, $s = 16..30$)", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax.set_xlabel("Word Length $s$", color=TEXT_PRIMARY, fontsize=9.5)
    ax.set_ylabel(r"Collision Ratio $N_{\mathrm{mod}}(s, 2s; a) / \mathrm{unit\_exp}$", color=TEXT_PRIMARY, fontsize=9.5)
    ax.grid(True, which="both", color=GRID_COLOR, alpha=0.45, ls="--")
    ax.legend(facecolor="#161b22", edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY, fontsize=8.2, loc="center right")
    fig.tight_layout()
    saved.append(save_figure(fig, FIGURES_DIR / "fig4_root_contrast_ensemble.png"))

    return saved


def run_oracle_smoke() -> dict[str, Any]:
    """Run fast standalone Python exact oracle checks."""
    h010_dl = h010_shell_delta_l_float(9)
    rows_a = [parseval_shell_metrics(s, 2 * s, horner_1d_counts(s, 2 * s)) for s in range(6, 10)]
    rows_b_34 = [exact_2d_disjoint_dp(s, 2 * s, 3, 4) for s in (6, 10, 16, 24)]
    sweep_48 = forward_sweep_a1(200_000, [(40, 82)], k_bits=5)
    return {
        "h010_delta_L_1_to_9": h010_dl,
        "h011a_s6_to_9": rows_a,
        "h011b_3_4": rows_b_34,
        "h011c_40_82": sweep_48[(40, 82)],
        "dfs_s16_a1": pruned_dfs_root_count(16, 32, 1),
        "mitm_s16_a1": mitm_root_count(16, 32, 1),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="H011 exact Python oracle, Rust parity check, and plotter.")
    parser.add_argument("--oracle", action="store_true", help="Run standalone exact Python oracle summary.")
    parser.add_argument("--verify-rust", type=Path, help="Path to Rust JSON output to verify bit-for-bit.")
    parser.add_argument("--plot", action="store_true", help="Generate all 4 dark-mode figures (requires --verify-rust).")
    args = parser.parse_args()

    if args.oracle:
        summary = run_oracle_smoke()
        print(json.dumps(summary, indent=2))

    if args.verify_rust is not None:
        rust_data = json.loads(args.verify_rust.read_text(encoding="utf-8"))
        checks = verify_rust_parity(rust_data)
        for line in checks:
            print(f"[PARITY OK] {line}")
        if args.plot:
            figs = generate_figures(rust_data)
            for path in figs:
                print(f"[PLOT SAVED] {path}")


if __name__ == "__main__":
    main()
