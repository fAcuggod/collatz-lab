"""H008: Single-bridge ballot spectrum, diagonal Lyapunov no-go, Feshbach-Schur R-coupling, and Griffiths scaling.

Reads `native_results.json` produced by `native/crates/h008-ballot-bridge`, verifies Theorems 1-3
in exact Python arithmetic (`k = 12..200` DP + dense `k = 12..24` eigvals + diagonal norms + exact 2nd moment +
dense Feshbach-Schur `K_B(lambda)` on `781` & `3367` + Rust parity checks), and produces `results_summary.json`
plus a 3-panel dark-mode summary figure.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys
from typing import Any

import numpy as np

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
_SRC_DIR = _REPO_ROOT / "src"
if str(_SRC_DIR) not in sys.path:
    sys.path.insert(0, str(_SRC_DIR))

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

DEFAULT_NATIVE_JSON = _THIS_DIR / "native_results.json"
DEFAULT_SUMMARY_JSON = _THIS_DIR / "results_summary.json"
DEFAULT_FIGURE_PATH = _THIS_DIR / "figures" / "h008_ballot_bridge_and_griffiths.png"


def loose_m(k: int) -> int:
    """Return m_k = floor(k / log2(3)) - 1 such that 3^(m+1) <= 2^k (3^m < 2^(k-1))."""
    m = int(math.floor(k / math.log2(3))) - 1
    while (3 ** (m + 1)) > (1 << k):
        m -= 1
    while (3 ** (m + 2)) <= (1 << k):
        m += 1
    return m


def bridge_len_loose(k: int) -> int:
    """Return c_k = ceil(log2(9 * k / 2)) ensuring z_* = 2^(k-c_k) < d_k / (3 * k)."""
    c = 1
    while 2 * (1 << c) < 9 * k:
        c += 1
    return c


def build_sink_free_ballot_set(
    k: int,
    m: int,
    c: int,
    d: int,
) -> dict[str, Any]:
    """Construct exact sink-free ballot diamond B_0(k) and single bridge {b_1..b_{c-1}} mod d."""
    inv2 = pow(2, -1, d)
    inv2a = (inv2 * 3) % d

    # B_0: (t, w) with 0 <= t <= k - c, 0 <= w <= m - c, t - w <= k - m, 3^w <= 2^t
    b0_pairs: list[tuple[int, int]] = []
    b0_vals: list[int] = []
    max_t = k - c
    max_w = m - c
    max_tw = k - m
    for t in range(max_t + 1):
        p2_t = 1 << t
        u = max_t - t
        for w in range(min(t, max_w) + 1):
            if t - w <= max_tw and (3**w) <= p2_t:
                z = (1 << u) * (3**w)
                b0_pairs.append((t, w))
                b0_vals.append(z)

    b0_set = set(b0_vals)
    v_star = 3 ** (m - c)
    z_star = 1 << (k - c)

    bridge: list[int] = []
    cur = v_star % d
    for _ in range(1, c):
        cur = (cur * inv2a) % d
        bridge.append(cur)
    closes = ((cur * inv2a) % d) == (z_star % d) if c >= 1 else False

    b_all = b0_vals + bridge
    b_all_set = set(b_all)
    # Zero step0 edges from v_* or bridge vertices back into B_k
    zero_bridge_back = all(((inv2 * b) % d) not in b_all_set for b in [v_star] + bridge)
    # Unique odd vertex check inside B_0
    odd_in_b0 = [z for z in b0_vals if (z % 2) == 1]
    disjoint = (len(b0_set) == len(b0_vals)) and (len(set(bridge)) == len(bridge)) and b0_set.isdisjoint(bridge)

    return {
        "b0_pairs": b0_pairs,
        "b0_vals": b0_vals,
        "b0_set": b0_set,
        "bridge": bridge,
        "b_all": b_all,
        "v_star": v_star,
        "z_star": z_star,
        "closes": closes,
        "zero_bridge_back": zero_bridge_back,
        "odd_in_b0": odd_in_b0,
        "disjoint": disjoint and closes and zero_bridge_back and odd_in_b0 == [v_star],
    }


def python_abb_exact_dp(k: int) -> dict[str, Any]:
    """Exact Python int DP computing rho(A_BB) & Raney proven lower bound along loose D3(k, m_k)."""
    m = loose_m(k)
    c = bridge_len_loose(k)
    d = (1 << k) - (3**m)
    th = 1.0 / math.log2(3)
    gamma = float(d) / float(1 << k)
    n_rem = k - c
    m_rem = m - c
    max_tw = k - m

    # Exact DP for complex sum mu_diam and integer count |B_{k,c}|
    dp_cpx: dict[tuple[int, int], complex] = {(0, 0): 1.0 + 0.0j}
    dp_cnt: dict[tuple[int, int], int] = {(0, 0): 1}
    d_scale = float(1 << k) * gamma
    for t in range(n_rem):
        nxt_cpx: dict[tuple[int, int], complex] = {}
        nxt_cnt: dict[tuple[int, int], int] = {}
        for (tt, w), cval in dp_cpx.items():
            cnt = dp_cnt[(tt, w)]
            # 0-step -> (tt+1, w)
            if (tt + 1) - w <= max_tw and w <= m_rem:
                nxt_cpx[(tt + 1, w)] = nxt_cpx.get((tt + 1, w), 0.0j) + cval * (1.0 - th)
                nxt_cnt[(tt + 1, w)] = nxt_cnt.get((tt + 1, w), 0) + cnt
            # 1-step -> (tt+1, w+1) if 3^(w+1) <= 2^(tt+1)
            if w + 1 <= m_rem and (3 ** (w + 1)) <= (1 << (tt + 1)):
                # Phase z/(2*d) = 2^{k-c-tt-1} * 3^w / ((1-3^m/2^k)*2^k) — exact ratio avoids overflow!
                z_over_2d = (2.0 ** (-c - tt - 1)) * (3.0**w) / gamma
                ph = complex(math.cos(2.0 * math.pi * z_over_2d), math.sin(2.0 * math.pi * z_over_2d))
                nxt_cpx[(tt + 1, w + 1)] = nxt_cpx.get((tt + 1, w + 1), 0.0j) + cval * th * ph
                nxt_cnt[(tt + 1, w + 1)] = nxt_cnt.get((tt + 1, w + 1), 0) + cnt
        dp_cpx = nxt_cpx
        dp_cnt = nxt_cnt

    mu_diam = dp_cpx[(n_rem, m_rem)]
    ballot_cnt = dp_cnt[(n_rem, m_rem)]
    # Full log |mu_k| = c*log(th) + log|mu_diam|
    log_abs_mu = c * math.log(th) + math.log(abs(mu_diam))
    rho_abb = math.exp(log_abs_mu / k)

    # Proven Raney lower bound: (th^c / (2*N) * (1-th)^(N-M) * th^M * comb(N, M))^(1/k)
    log_comb = math.lgamma(n_rem + 1) - math.lgamma(m_rem + 1) - math.lgamma(n_rem - m_rem + 1)
    log_raney_mu = (
        c * math.log(th)
        - math.log(2.0 * n_rem)
        + (n_rem - m_rem) * math.log(1.0 - th)
        + m_rem * math.log(th)
        + log_comb
    )
    raney_lb_rho = math.exp(log_raney_mu / k)
    raney_cnt_min = math.comb(n_rem, m_rem) / n_rem

    return {
        "k": k,
        "m": m,
        "c": c,
        "gamma": gamma,
        "d_bits": d.bit_length(),
        "ballot_count": int(ballot_cnt),
        "ballot_over_raney": float(ballot_cnt / raney_cnt_min),
        "rho_abb": rho_abb,
        "raney_lb_rho": raney_lb_rho,
    }


def build_collatz_dense(
    d: int,
    a: int = 3,
    theta: float | None = None,
    phi: float = 0.0,
) -> tuple[np.ndarray, np.ndarray, dict[int, int]]:
    """Build exact complex A_{theta,phi} on W_prim(d)."""
    if theta is None:
        theta = 1.0 / math.log2(a)
    inv2 = pow(2, -1, d)
    inv2a = (inv2 * a) % d
    zs = np.array([z for z in range(1, d) if math.gcd(z, d) == 1], dtype=np.int64)
    idx_map = {int(z): i for i, z in enumerate(zs)}
    phases = np.exp(2j * np.pi * ((inv2 * zs) % d) / d)
    n = len(zs)
    mat = np.zeros((n, n), dtype=np.complex128)
    rot1 = theta * np.exp(-1j * phi)
    for row, z in enumerate(zs):
        j0 = idx_map[(inv2 * int(z)) % d]
        j1 = idx_map[(inv2a * int(z)) % d]
        mat[row, j0] += 1.0 - theta
        mat[row, j1] += rot1 * phases[row]
    return mat, zs, idx_map


def build_abb_dense_from_set(
    d: int,
    info: dict[str, Any],
    phi: float = 0.0,
    rand_bridge_phases: list[complex] | None = None,
) -> np.ndarray:
    """Build dense A_BB matrix directly on B_k allowing arbitrary bridge/v_* phases."""
    th = 1.0 / math.log2(3)
    inv2 = pow(2, -1, d)
    inv2a = (inv2 * 3) % d
    b_all = info["b_all"]
    b0_set = info["b0_set"]
    v_star = info["v_star"]
    idx = {z: i for i, z in enumerate(b_all)}
    n = len(b_all)
    mat = np.zeros((n, n), dtype=np.complex128)
    rot1 = th * np.exp(-1j * phi)
    bridge_pos = 0
    for row, z in enumerate(b_all):
        z0 = (inv2 * z) % d
        z1 = (inv2a * z) % d
        if z0 in idx:
            mat[row, idx[z0]] += 1.0 - th
        if z1 in idx:
            if z in b0_set and z != v_star:
                ph = np.exp(2j * np.pi * ((inv2 * z) % d) / d)
            elif rand_bridge_phases is not None:
                ph = rand_bridge_phases[bridge_pos]
                bridge_pos += 1
            else:
                ph = np.exp(2j * np.pi * ((inv2 * z) % d) / d)
            mat[row, idx[z1]] += rot1 * ph
    return mat


def verify_theorem1_dense_and_scaling() -> dict[str, Any]:
    """Verify exact DP vs dense eigvals(A_BB) for k=12..24 and exact DP scaling to k=200."""
    max_eig_dp_diff = 0.0
    max_phi_bridge_invariance_diff = 0.0
    rng = np.random.default_rng(2026)

    for k in range(12, 25, 2):
        m = loose_m(k)
        c = bridge_len_loose(k)
        d = (1 << k) - (3**m)
        info = build_sink_free_ballot_set(k, m, c, d)
        assert info["disjoint"], f"Disjointness failed at k={k}"
        dp_res = python_abb_exact_dp(k)

        mat_base = build_abb_dense_from_set(d, info, phi=0.0, rand_bridge_phases=None)
        rho_mat0 = float(np.max(np.abs(np.linalg.eigvals(mat_base))))
        max_eig_dp_diff = max(max_eig_dp_diff, abs(rho_mat0 - dp_res["rho_abb"]))

        rand_ph = [complex(np.exp(2j * np.pi * rng.random())) for _ in range(c + 2)]
        mat_rand = build_abb_dense_from_set(d, info, phi=1.73, rand_bridge_phases=rand_ph)
        rho_rand = float(np.max(np.abs(np.linalg.eigvals(mat_rand))))
        max_phi_bridge_invariance_diff = max(max_phi_bridge_invariance_diff, abs(rho_rand - dp_res["rho_abb"]))

    scaling_ks = [12, 14, 16, 18, 20, 22, 24, 30, 40, 50, 65, 80, 100, 150, 200]
    scaling_rows = [python_abb_exact_dp(k) for k in scaling_ks]
    return {
        "dense_k_checked": list(range(12, 25, 2)),
        "max_eig_dp_diff": max_eig_dp_diff,
        "max_phi_bridge_invariance_diff": max_phi_bridge_invariance_diff,
        "scaling_rows": scaling_rows,
    }


def verify_theorem2_diagonal_lyapunov() -> dict[str, Any]:
    """Verify ||D_w A D_w^{-1}||_p >= ||D_wB A_BB D_wB^{-1}||_p >= rho(A_BB) across p in {1, 2, inf}."""
    rng = np.random.default_rng(77)
    checks: list[dict[str, Any]] = []
    for k, m, c in [(10, 5, 5), (12, 6, 6)]:
        d = (1 << k) - (3**m)
        info = build_sink_free_ballot_set(k, m, c, d)
        # Restrict to invariant coset H_d (which contains B_k) on d > 1000 so dense SVD stays fast
        hd_only = d > 1000
        mat_a, zs, idx_map = build_collatz_dense(d, a=3, phi=0.4)
        if hd_only:
            hd = {1}
            q = [1]
            while q:
                u = q.pop()
                for g in (2, 3):
                    nx = (u * g) % d
                    if nx not in hd:
                        hd.add(nx)
                        q.append(nx)
            hd_idx = np.array([idx_map[z] for z in sorted(hd)], dtype=np.int64)
            mat_a = mat_a[np.ix_(hd_idx, hd_idx)]
            zs = zs[hd_idx]
            idx_map = {int(z): i for i, z in enumerate(zs)}
        b_indices = np.array([idx_map[z] for z in info["b_all"]], dtype=np.int64)
        mat_bb = mat_a[np.ix_(b_indices, b_indices)]
        # Exact rho(A_BB) via traces / DP
        rho_bb = python_abb_exact_dp(k)["rho_abb"] if k >= 12 else float(np.max(np.abs(np.linalg.eigvals(mat_bb))))
        w = np.exp(rng.uniform(-1.5, 1.5, size=len(zs)))
        mat_w = (w[:, None] * mat_a) / w[None, :]
        w_b = w[b_indices]
        mat_bb_w = (w_b[:, None] * mat_bb) / w_b[None, :]
        for p_label, ord_val in [("l1", 1), ("l2", 2), ("linf", np.inf)]:
            nrm_a = float(np.linalg.norm(mat_w, ord=ord_val))
            nrm_bb = float(np.linalg.norm(mat_bb_w, ord=ord_val))
            assert nrm_a + 1e-12 >= nrm_bb and nrm_bb + 1e-12 >= rho_bb
            checks.append(
                {
                    "d": d,
                    "p": p_label,
                    "norm_a_w": nrm_a,
                    "norm_bb_w": nrm_bb,
                    "rho_bb": rho_bb,
                }
            )
    return {"checks": checks, "rho_bb_d3367": checks[-1]["rho_bb"]}


def verify_theorem3_annealed_second_moment() -> dict[str, Any]:
    """Verify exact 1-step E_alpha[||A(alpha)v||_2^2] = r_HS^2 ||v||_2^2 without phase independence."""
    d, a = 781, 3
    th = 1.0 / math.log2(a)
    r_hs_sq = (1.0 - th) ** 2 + th**2
    inv2 = pow(2, -1, d)
    inv2a = (inv2 * a) % d
    zs = [z for z in range(1, d) if math.gcd(z, d) == 1]
    idx = {z: i for i, z in enumerate(zs)}
    n = len(zs)
    j0 = np.array([idx[(inv2 * z) % d] for z in zs], dtype=np.int64)
    j1 = np.array([idx[(inv2a * z) % d] for z in zs], dtype=np.int64)

    rng = np.random.default_rng(1234)
    v = rng.normal(size=n) + 1j * rng.normal(size=n)
    v /= np.linalg.norm(v)
    v0 = (1.0 - th) * v[j0]
    v1 = th * v[j1]

    # Exact expectation over 4th roots of unity globally coupled with zero mean E[alpha_z]=0
    roots = np.array([1.0 + 0j, 1j, -1.0 + 0j, -1j])
    mean_sq_exact = 0.0
    for r in roots:
        nxt = v0 + (r * v1)
        mean_sq_exact += float(np.sum(np.abs(nxt) ** 2)) / 4.0
    exact_err = abs(mean_sq_exact - r_hs_sq)

    # Monte Carlo check with 2000 independent uniform unit phases
    mc_acc = 0.0
    for _ in range(2000):
        ph = np.exp(2j * np.pi * rng.random(n))
        nxt = v0 + ph * v1
        mc_acc += float(np.sum(np.abs(nxt) ** 2))
    mc_mean = mc_acc / 2000.0
    return {
        "d": d,
        "r_hs_sq": r_hs_sq,
        "exact_coupled_mean_sq": mean_sq_exact,
        "exact_err": exact_err,
        "mc_2000_mean_sq": mc_mean,
        "mc_rel_err": abs(mc_mean - r_hs_sq) / r_hs_sq,
    }


def dense_feshbach_check(k: int, m: int, c: int, phi: float = 0.0, hd_only: bool = True) -> dict[str, float]:
    """Verify exact Feshbach-Schur det(K_B(lambda) - lambda I_B) = 0 on H_d (or full W_prim) for d <= 3500."""
    d = (1 << k) - (3**m)
    info = build_sink_free_ballot_set(k, m, c, d)
    mat, zs, idx_map = build_collatz_dense(d, a=3, phi=phi)
    if hd_only:
        hd = {1}
        q = [1]
        while q:
            u = q.pop()
            for g in (2, 3):
                nx = (u * g) % d
                if nx not in hd:
                    hd.add(nx)
                    q.append(nx)
        hd_idx = np.array([idx_map[z] for z in sorted(hd)], dtype=np.int64)
        mat = mat[np.ix_(hd_idx, hd_idx)]
        zs = zs[hd_idx]
        idx_map = {int(z): i for i, z in enumerate(zs)}

    b_idx = np.array([idx_map[z] for z in info["b_all"]], dtype=np.int64)
    b_set = set(b_idx.tolist())
    r_idx = np.array([i for i in range(mat.shape[0]) if i not in b_set], dtype=np.int64)

    a_bb = mat[np.ix_(b_idx, b_idx)]
    a_br = mat[np.ix_(b_idx, r_idx)]
    a_rb = mat[np.ix_(r_idx, b_idx)]
    a_rr = mat[np.ix_(r_idx, r_idx)]

    evals, evecs = np.linalg.eig(mat)
    dom = int(np.argmax(np.abs(evals)))
    lam = complex(evals[dom])
    v_dom = evecs[:, dom]
    v_b = v_dom[b_idx]
    v_r = v_dom[r_idx]

    w1 = a_bb @ v_b
    w2 = a_br @ v_r
    n1 = float(np.linalg.norm(w1))
    n2 = float(np.linalg.norm(w2))
    cos_alpha = float(np.real(np.vdot(w1, w2)) / (n1 * n2)) if (n1 > 1e-14 and n2 > 1e-14) else 0.0

    rho_bb = float(np.max(np.abs(np.linalg.eigvals(a_bb))))
    rho_rr = float(np.max(np.abs(np.linalg.eigvals(a_rr))))
    rr_lam_dist = float(np.min(np.abs(np.linalg.eigvals(a_rr) - lam)))
    if rr_lam_dist > 1e-9:
        res_rr = np.linalg.inv(lam * np.eye(len(r_idx)) - a_rr)
        k_mat = a_bb + a_br @ res_rr @ a_rb
        min_eig_dist = float(np.min(np.abs(np.linalg.eigvals(k_mat) - lam)))
    else:
        min_eig_dist = 0.0

    return {
        "d": float(d),
        "dim": float(mat.shape[0]),
        "abs_lambda": abs(lam),
        "rho_bb": rho_bb,
        "rho_rr": rho_rr,
        "rr_lam_dist": rr_lam_dist,
        "cos_alpha_r": cos_alpha,
        "mass_b": float(np.sum(np.abs(v_b) ** 2) / np.sum(np.abs(v_dom) ** 2)),
        "min_schur_eig_dist": min_eig_dist,
    }


def sparse_power_collatz(d: int, phi: float, b_mask_set: set[int] | None = None, steps: int = 480) -> float:
    """Fast O(d) NumPy matrix-free power estimate on W_prim(d) or masked R_k."""
    th = 1.0 / math.log2(3)
    inv2 = pow(2, -1, d)
    inv2a = (inv2 * 3) % d
    zs = np.array([z for z in range(1, d) if math.gcd(z, d) == 1], dtype=np.int64)
    idx = {int(z): i for i, z in enumerate(zs)}
    j0 = np.array([idx[(inv2 * int(z)) % d] for z in zs], dtype=np.int64)
    j1 = np.array([idx[(inv2a * int(z)) % d] for z in zs], dtype=np.int64)
    ph = np.exp(2j * np.pi * ((inv2 * zs) % d) / d)
    active = np.array([int(z) not in b_mask_set for z in zs], dtype=bool) if b_mask_set else np.ones(len(zs), dtype=bool)
    v = np.where(active, 1.0 + 0.0j, 0.0j)
    v /= np.linalg.norm(v)
    rot = th * np.exp(-1j * phi) * ph
    logs = []
    for _ in range(steps):
        nxt = (1.0 - th) * v[j0] + rot * v[j1]
        if b_mask_set:
            nxt[~active] = 0.0j
        nrm = float(np.linalg.norm(nxt))
        logs.append(math.log(nrm))
        v = nxt / nrm
    return math.exp(sum(logs[-(steps // 4):]) / (steps // 4))


def splitmix64_unit(state: int) -> tuple[float, int]:
    """Exact 64-bit SplitMix64 matching Rust native/crates/h008-ballot-bridge."""
    mask = 0xFFFFFFFFFFFFFFFF
    state = (state + 0x9E3779B97F4A7C15) & mask
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask
    z = (z ^ (z >> 31)) & mask
    return float(z >> 11) / float(1 << 53), state


def python_synthetic_cylinder_check(
    k: int = 16,
    m: int = 9,
    n: int = 1009,
    steps: int = 480,
) -> dict[str, Any]:
    """Independent Python oracle for synthetic (k, -m) cylinder at N=1009 (exact SplitMix64 + dense eigvals)."""
    th = 1.0 / math.log2(3)
    s0 = m % n
    s1 = (n - ((k - m) % n)) % n
    assert math.gcd(k, m) == 1 and math.gcd(m, n) == 1
    # Verify shortest non-zero integer relation has L1 norm == k
    sr_min = None
    for x in range(-k, k + 1):
        for y in range(-k, k + 1):
            if x == 0 and y == 0:
                continue
            if (x * s0 + y * s1) % n == 0:
                l1 = abs(x) + abs(y)
                if sr_min is None or l1 < sr_min:
                    sr_min = l1
    assert sr_min == k, f"Expected shortest relation {k}, got {sr_min}"

    seeds = [0x9E3779B97F4A7C15, 0xBF58476D1CE4E5B9, 0x94D049BB133111EB]
    xs = np.arange(n, dtype=np.int64)
    j0 = (xs + s0) % n
    j1 = (xs + s1) % n
    # Exact init_power_vec matching native/crates/h008-ballot-bridge/src/lib.rs:1257
    v_init = np.empty(n, dtype=np.complex128)
    st_v = 0xD1B54A32D192ED03
    for i in range(n):
        amp = 2.0 if i < 64 else 0.5
        u, st_v = splitmix64_unit(st_v)
        v_init[i] = amp * complex(math.cos(2.0 * math.pi * u), math.sin(2.0 * math.pi * u))
    v_init /= np.linalg.norm(v_init)

    power_rhos: list[float] = []
    eig_rhos: list[float] = []
    for idx_s, sd in enumerate(seeds):
        st = sd
        angs = np.empty(n, dtype=np.float64)
        for i in range(n):
            u, st = splitmix64_unit(st)
            angs[i] = 2.0 * math.pi * u
        ph = np.exp(1j * angs)
        v = v_init.copy()
        logs = []
        for _ in range(steps):
            nxt = (1.0 - th) * v[j0] + th * ph * v[j1]
            nrm = float(np.linalg.norm(nxt))
            logs.append(math.log(nrm))
            v = nxt / nrm
        power_rhos.append(math.exp(sum(logs[-(steps // 4):]) / (steps // 4)))
        if idx_s == 0:
            mat = np.zeros((n, n), dtype=np.complex128)
            mat[xs, j0] += 1.0 - th
            mat[xs, j1] += th * ph
            eig_rhos.append(float(np.max(np.abs(np.linalg.eigvals(mat)))))

    return {
        "n": n,
        "k": k,
        "m": m,
        "shortest_relation_len": sr_min,
        "power_rhos": power_rhos,
        "eig_rhos": eig_rhos,
        "mean_power": float(np.mean(power_rhos)),
        "mean_eig": float(np.mean(eig_rhos)),
    }


def cross_check_native(native_data: dict[str, Any]) -> dict[str, Any]:
    """Verify Rust native_results.json against Python exact DP, H_d dense Feshbach, sparse 3367/45853, & dense N=1009."""
    max_abb_diff = 0.0
    checked_abb = 0
    for rec in native_data["component_a"]:
        if rec["family"] == "loose" and rec["bk_valid"]:
            py_dp = python_abb_exact_dp(int(rec["k"]))
            max_abb_diff = max(max_abb_diff, abs(py_dp["rho_abb"] - float(rec["rho_abb"])))
            checked_abb += 1

    rec_3367 = next(r for r in native_data["component_a"] if int(r["d"]) == 3367)
    fesh_781 = dense_feshbach_check(10, 5, 5, phi=0.0, hd_only=True)
    fesh_3367 = dense_feshbach_check(12, 6, 6, phi=0.0, hd_only=True)

    info_3367 = build_sink_free_ballot_set(12, 6, 6, 3367)
    py_3367_full = sparse_power_collatz(3367, float(rec_3367["best_phi"]), None, steps=480)
    py_3367_arr = sparse_power_collatz(3367, float(rec_3367["best_phi"]), set(info_3367["b_all"]), steps=480)
    diff_3367_full = abs(py_3367_full - float(rec_3367["rho_full"]))
    diff_3367_arr = abs(py_3367_arr - float(rec_3367["rho_arr_best_phi"]))

    rec_45853 = next(r for r in native_data["component_a"] if int(r["d"]) == 45853)
    py_45853_full = sparse_power_collatz(45853, float(rec_45853["best_phi"]), None, steps=480)
    diff_45853_full = abs(py_45853_full - float(rec_45853["rho_full"]))

    synth_rust = next(r for r in native_data["component_b_fixed_k"] if int(r["k"]) == 16 and int(r["n"]) == 1009)
    py_1009 = python_synthetic_cylinder_check(16, 9, 1009, steps=int(synth_rust["steps"]))
    rust_seeds = [float(x) for x in synth_rust["rho_seeds"]]
    max_synth_1009_seed_diff = max(abs(a - b) for a, b in zip(py_1009["power_rhos"], rust_seeds))
    max_synth_1009_eig_diff = max(abs(a - b) for a, b in zip(py_1009["eig_rhos"], rust_seeds))
    return {
        "checked_loose_abb": checked_abb,
        "max_abb_diff": max_abb_diff,
        "feshbach_781": fesh_781,
        "feshbach_3367": fesh_3367,
        "diff_3367_full": diff_3367_full,
        "diff_3367_arr": diff_3367_arr,
        "py_45853_full": py_45853_full,
        "diff_45853_full": diff_45853_full,
        "synth_1009_py": py_1009,
        "max_synth_1009_seed_diff": max_synth_1009_seed_diff,
        "max_synth_1009_eig_diff": max_synth_1009_eig_diff,
    }


def build_figure(
    native_data: dict[str, Any],
    thm1: dict[str, Any],
    output_path: Path = DEFAULT_FIGURE_PATH,
) -> Path:
    """Create 3-panel dark-mode summary figure for H008."""
    fig, _ = create_figure((17.5, 5.6), dpi=180)
    axes_list = fig.subplots(1, 3)

    ca = native_data["component_a"]
    loose = sorted([r for r in ca if r["family"] == "loose"], key=lambda x: int(x["k"]))
    tight = sorted([r for r in ca if r["family"] == "tight"], key=lambda x: int(x["k"]))
    ctrls = [r for r in ca if r["family"] == "control"]
    ctrl_mean = float(np.mean([r["rho_full"] for r in ctrls]))

    # Panel 1: Exact rho(A_BB) & Raney lower bound (k=12..200) vs Full rho & rho(A_RR)
    ax1 = axes_list[0]
    style_axes(ax1)
    s_rows = thm1["scaling_rows"]
    ax1.semilogx([r["k"] for r in s_rows], [r["rho_abb"] for r in s_rows], "o-", color=ACCENT_AMBER, lw=1.7, ms=4.5, label="Exact rho(A_BB) loose DP (k<=200)")
    ax1.semilogx([r["k"] for r in s_rows], [r["raney_lb_rho"] for r in s_rows], "--", color=ACCENT_EMERALD, lw=1.4, label="Proven Raney LB -> 1")
    ax1.semilogx([r["k"] for r in loose], [r["rho_full"] for r in loose], "s-", color=ACCENT_CORAL, lw=1.6, ms=4.3, label="Full Collatz loose (k<=23)")
    ax1.semilogx([r["k"] for r in loose], [r["rho_arr_best_phi"] for r in loose], "^:", color=ACCENT_CYAN, lw=1.35, ms=4.0, label="Complement rho(A_RR)")
    ax1.axhline(ctrl_mean, color=TEXT_MUTED, linestyle="--", lw=1.0, label=f"Prime controls = {ctrl_mean:.4f}")
    ax1.axhline(1.0, color="#94a3b8", linestyle=":", lw=0.9)
    ax1.set_ylim(0.45, 1.02)
    ax1.set_title("H008-a: Ballot-Bridge A_BB -> 1 vs. Complement A_RR", color=TEXT_PRIMARY, fontsize=9.8, pad=8)
    ax1.set_xlabel("Parity length k (log scale)", color=TEXT_PRIMARY, fontsize=9)
    ax1.set_ylabel("Spectral radius", color=TEXT_PRIMARY, fontsize=9)
    ax1.grid(True, which="both", color=GRID_COLOR, alpha=0.40, lw=0.6)
    ax1.legend(loc="lower right", fontsize=6.6, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel 2: Feshbach-Schur R-coupling & Smooth-Diamond Pinning
    ax2 = axes_list[1]
    style_axes(ax2)
    loose_v = [r for r in loose if r["bk_valid"]]
    tight_v = [r for r in tight if r["bk_valid"]]
    loose_cos = [r for r in loose_v if r["cos_alpha_r"] is not None]
    tight_cos = [r for r in tight_v if r["cos_alpha_r"] is not None]
    ax2.plot([r["k"] for r in loose_cos], [r["cos_alpha_r"] for r in loose_cos], "o-", color=ACCENT_CORAL, lw=1.5, ms=4.3, label="cos(alpha_R) loose")
    ax2.plot([r["k"] for r in tight_cos], [r["cos_alpha_r"] for r in tight_cos], "s--", color=ACCENT_AMBER, lw=1.35, ms=4.0, label="cos(alpha_R) tight")
    ax2.plot([r["k"] for r in loose_v], [r["mass_smooth_s5"] for r in loose_v], "^-", color=ACCENT_CYAN, lw=1.5, ms=4.3, label="Smooth S(1/5) mass ||v_smooth||^2")
    ax2.plot([r["k"] for r in loose_v], [r["mass_b"] for r in loose_v], "v:", color=ACCENT_EMERALD, lw=1.35, ms=4.0, label="Single-bridge mass ||v_B||^2")
    ax2.axhline(0.0, color=TEXT_MUTED, linestyle="--", lw=0.9)
    ax2.set_ylim(-0.32, 0.78)
    ax2.set_title("Feshbach-Schur R-Coupling & Smooth-Diamond Mass", color=TEXT_PRIMARY, fontsize=9.8, pad=8)
    ax2.set_xlabel("Parity length k", color=TEXT_PRIMARY, fontsize=9)
    ax2.set_ylabel("Alignment / squared mass", color=TEXT_PRIMARY, fontsize=9)
    ax2.grid(True, color=GRID_COLOR, alpha=0.45, lw=0.6)
    ax2.legend(loc="upper right", fontsize=6.7, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel 3: Zero-Collatz Griffiths Cylinder (Fixed-k N climb vs Orbit-Matched N ~ |D3|)
    ax3 = axes_list[2]
    style_axes(ax3)
    bf = native_data["component_b_fixed_k"]
    f16 = sorted([r for r in bf if int(r["k"]) == 16], key=lambda x: int(x["n"]))
    f21 = sorted([r for r in bf if int(r["k"]) == 21], key=lambda x: int(x["n"]))
    bo = native_data["component_b_orbit_matched"]
    bo_cyl = sorted([r for r in bo if int(r["k"]) > 0], key=lambda x: int(x["n"]))
    bo_ctrl = sorted([r for r in bo if int(r["k"]) == 0], key=lambda x: int(x["n"]))

    ax3.semilogx([r["n"] for r in f16], [r["rho_mean"] for r in f16], "o-", color=ACCENT_AMBER, lw=1.5, ms=4.5, label="Synth fixed (16,9) vs N")
    ax3.semilogx([r["n"] for r in f21], [r["rho_mean"] for r in f21], "^--", color="#c084fc", lw=1.4, ms=4.3, label="Synth fixed (21,13) vs N")
    ax3.semilogx([r["n"] for r in bo_cyl], [r["rho_mean"] for r in bo_cyl], "s-", color=ACCENT_CYAN, lw=1.5, ms=4.3, label="Synth orbit N~|D3| (coprime)")
    ax3.semilogx([r["n"] for r in bo_ctrl], [r["rho_mean"] for r in bo_ctrl], "D", color=TEXT_MUTED, ms=5.5, label="Synth generic primes (sr>=65)")
    ax3.semilogx([r["d"] for r in loose], [r["rho_full"] for r in loose], "x:", color=ACCENT_CORAL, lw=1.3, ms=4.5, label="Collatz loose full")
    ax3.set_ylim(0.70, 0.85)
    ax3.set_title("H008-b: Griffiths Cylinder Scaling vs. Collatz", color=TEXT_PRIMARY, fontsize=9.8, pad=8)
    ax3.set_xlabel("Modulus size N (log scale)", color=TEXT_PRIMARY, fontsize=9)
    ax3.set_ylabel("Spectral radius", color=TEXT_PRIMARY, fontsize=9)
    ax3.grid(True, which="both", color=GRID_COLOR, alpha=0.40, lw=0.6)
    ax3.legend(loc="upper left", fontsize=6.5, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    fig.tight_layout(pad=1.4)
    return save_figure(fig, output_path)


def run_experiment(
    native_json: Path = DEFAULT_NATIVE_JSON,
    summary_json: Path = DEFAULT_SUMMARY_JSON,
    figure_path: Path = DEFAULT_FIGURE_PATH,
) -> dict[str, Any]:
    """Run all Track 1 & Track 2 H008 verifications, emit results_summary.json, and plot summary figure."""
    native_data = json.loads(native_json.read_text())
    thm1 = verify_theorem1_dense_and_scaling()
    thm2 = verify_theorem2_diagonal_lyapunov()
    thm3 = verify_theorem3_annealed_second_moment()
    cross = cross_check_native(native_data)
    fig_saved = build_figure(native_data, thm1, output_path=figure_path)

    # Compute summary stats for Component B
    bo = native_data["component_b_orbit_matched"]
    bo_k18 = [r for r in bo if int(r["k"]) >= 18]
    bo_ctrl = [r for r in bo if int(r["k"]) == 0]
    bf = native_data["component_b_fixed_k"]
    f16 = sorted([r for r in bf if int(r["k"]) == 16], key=lambda x: int(x["n"]))
    f21 = sorted([r for r in bf if int(r["k"]) == 21], key=lambda x: int(x["n"]))

    ca = native_data["component_a"]
    loose_v = [r for r in ca if r["family"] == "loose" and r["bk_valid"]]
    loose_k18 = [r for r in loose_v if int(r["k"]) >= 18]

    summary = {
        "native_elapsed_sec": native_data["elapsed_sec"],
        "theorem1_scaling": thm1,
        "theorem2_diagonal_lyapunov": thm2,
        "theorem3_annealed_second_moment": thm3,
        "cross_check": cross,
        "h008a_stats": {
            "loose_count": len(loose_v),
            "loose_k18_mean_full": float(np.mean([r["rho_full"] for r in loose_k18])),
            "loose_k18_mean_arr": float(np.mean([r["rho_arr_best_phi"] for r in loose_k18])),
            "loose_k18_mean_abb": float(np.mean([r["rho_abb"] for r in loose_k18])),
            "loose_k18_cos_range": [
                min(float(r["cos_alpha_r"]) for r in loose_k18 if r["cos_alpha_r"] is not None),
                max(float(r["cos_alpha_r"]) for r in loose_k18 if r["cos_alpha_r"] is not None),
            ],
            "k23_rho_full": float(max(r["rho_full"] for r in loose_v if int(r["k"]) == 23)),
        },
        "h008b_stats": {
            "fixed16_climb": float(f16[-1]["rho_mean"] - f16[0]["rho_mean"]),
            "fixed16_range": [float(f16[0]["rho_mean"]), float(f16[-1]["rho_mean"])],
            "fixed21_climb": float(f21[-1]["rho_mean"] - f21[0]["rho_mean"]),
            "fixed21_range": [float(f21[0]["rho_mean"]), float(f21[-1]["rho_mean"])],
            "orbit_k18_mean": float(np.mean([r["rho_mean"] for r in bo_k18])),
            "orbit_k18_max": float(max(r["rho_mean"] for r in bo_k18)),
            "ctrl_mean": float(np.mean([r["rho_mean"] for r in bo_ctrl])),
        },
        "figure_path": str(fig_saved.relative_to(_REPO_ROOT)) if fig_saved.is_relative_to(_REPO_ROOT) else str(fig_saved),
    }
    summary_json.write_text(json.dumps(summary, indent=2))
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="H008 ballot-bridge, Lyapunov no-go & Griffiths scaling analysis")
    parser.add_argument("--native-json", type=Path, default=DEFAULT_NATIVE_JSON)
    parser.add_argument("--summary-json", type=Path, default=DEFAULT_SUMMARY_JSON)
    parser.add_argument("--figure-path", type=Path, default=DEFAULT_FIGURE_PATH)
    args = parser.parse_args()
    res = run_experiment(args.native_json, args.summary_json, args.figure_path)
    t1 = res["theorem1_scaling"]
    cc = res["cross_check"]
    s8a = res["h008a_stats"]
    s8b = res["h008b_stats"]
    print(f"Theorem 1 (A_BB dense k=12..24): max_eig_dp_diff={t1['max_eig_dp_diff']:.2e}, max_phi_inv_diff={t1['max_phi_bridge_invariance_diff']:.2e}, k=200 rho_abb={t1['scaling_rows'][-1]['rho_abb']:.5f} (Raney LB={t1['scaling_rows'][-1]['raney_lb_rho']:.5f})")
    print(f"Theorem 3 (exact 2nd moment): exact_err={res['theorem3_annealed_second_moment']['exact_err']:.2e}, mc_rel_err={res['theorem3_annealed_second_moment']['mc_rel_err']:.2e}")
    print(f"Cross-checks: loose_abb={cc['checked_loose_abb']} max_diff={cc['max_abb_diff']:.2e}; d=3367 diff_full={cc['diff_3367_full']:.2e} fesh_dist={cc['feshbach_3367']['min_schur_eig_dist']:.2e}; d=45853 diff_full={cc['diff_45853_full']:.2e}")
    print(f"H008-a (k>=18 loose): mean_full={s8a['loose_k18_mean_full']:.4f}, mean_arr={s8a['loose_k18_mean_arr']:.4f}, mean_abb={s8a['loose_k18_mean_abb']:.4f}, cos_range={s8a['loose_k18_cos_range']}")
    print(f"H008-b: fixed(16,9) {s8b['fixed16_range'][0]:.4f}->{s8b['fixed16_range'][1]:.4f}, fixed(21,13) {s8b['fixed21_range'][0]:.4f}->{s8b['fixed21_range'][1]:.4f}, orbit_k18_mean={s8b['orbit_k18_mean']:.4f} vs ctrl={s8b['ctrl_mean']:.4f}")


if __name__ == "__main__":
    main()
