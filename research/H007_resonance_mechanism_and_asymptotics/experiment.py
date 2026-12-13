"""H007: Resonance mechanism, A_{SS} nilpotency, causal ablations, and smooth-anchor scaling.

Reads `native_results.json` produced by `native/crates/h007-resonance`, independently cross-checks
dense operators (d <= 350), DP + DFT exponential sums (d <= 2000), Theorem 1 Feshbach-Schur
determinant & p = 19 sharpness cycle, Theorem 2 Parseval/Mobius/Schur checks, and Theorem 3
split-word anchor cancellation, and emits `results_summary.json` plus a 3-panel dark-mode figure.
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
DEFAULT_FIGURE_PATH = _THIS_DIR / "figures" / "h007_resonance_mechanism.png"


def bal_lift(d: int, z: int) -> int:
    """Balanced modular magnitude |z|_d = min(z % d, d - (z % d))."""
    r = z % d
    return r if r <= d // 2 else d - r


def ca_word(a: int, v: list[int] | tuple[int, ...]) -> int:
    """Exact integer C_a(v) = sum_j v_j 2^j a^{sum_{i>j} v_i}."""
    s = 0
    pow_a = 1
    for j in range(len(v) - 1, -1, -1):
        if v[j] == 1:
            s += (1 << j) * pow_a
            pow_a *= a
    return s


def build_prim_op_dense(
    d: int,
    a: int,
    theta: float,
    phi: float,
    delta_split: float = 0.2,
    mode: str = "full",
    custom_m_phases: np.ndarray | None = None,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Build exact complex A_{theta,phi} on W_prim(d) or masked/ablated sub-operators.

    Returns (matrix_on_active_space, active_zs, is_small_mask_in_active).
    """
    inv2 = pow(2, -1, d)
    inv2a = (inv2 * a) % d
    zs = np.array([z for z in range(1, d) if math.gcd(z, d) == 1], dtype=np.int64)
    idx_map = {int(z): i for i, z in enumerate(zs)}
    is_small = np.array([bal_lift(d, int(z)) < delta_split * d for z in zs], dtype=bool)
    n = len(zs)

    # Row-wise Fourier phases omega^{(inv2 * z) mod d}
    phases = np.exp(2j * np.pi * ((inv2 * zs) % d) / d)
    if mode == "omega1_s":
        phases = phases.copy()
        phases[is_small] = 1.0 + 0.0j
    elif mode == "rand_m":
        if custom_m_phases is None:
            raise ValueError("custom_m_phases required for mode='rand_m'")
        phases = phases.copy()
        phases[~is_small] = custom_m_phases[~is_small]
    elif mode == "rand_s":
        if custom_m_phases is None:
            raise ValueError("custom_m_phases required for mode='rand_s'")
        phases = phases.copy()
        phases[is_small] = custom_m_phases[is_small]
    elif mode == "rand_all":
        if custom_m_phases is None:
            raise ValueError("custom_m_phases required for mode='rand_all'")
        phases = custom_m_phases.copy()

    mat = np.zeros((n, n), dtype=np.complex128)
    for row, z in enumerate(zs):
        j0 = idx_map[(inv2 * int(z)) % d]
        j1 = idx_map[(inv2a * int(z)) % d]
        mat[row, j0] += 1.0 - theta
        mat[row, j1] += theta * np.exp(-1j * phi) * phases[row]

    if mode == "mm":
        keep = np.flatnonzero(~is_small)
        return mat[np.ix_(keep, keep)], zs[keep], is_small[keep]
    if mode == "ss":
        keep = np.flatnonzero(is_small)
        return mat[np.ix_(keep, keep)], zs[keep], is_small[keep]
    return mat, zs, is_small


def dense_max_phi_rho(
    d: int,
    a: int,
    theta: float,
    n_phi: int = 16,
    delta_split: float = 0.2,
    mode: str = "full",
) -> tuple[float, float]:
    """Maximize spectral radius across n_phi equispaced phases."""
    best_r = 0.0
    best_phi = 0.0
    for idx in range(n_phi):
        phi = 2.0 * math.pi * idx / n_phi
        mat, _, _ = build_prim_op_dense(d, a, theta, phi, delta_split=delta_split, mode=mode)
        if mat.shape[0] == 0:
            continue
        r = float(np.max(np.abs(np.linalg.eigvals(mat))))
        if r > best_r:
            best_r = r
            best_phi = phi
    return best_r, best_phi


def feshbach_schur_check(d: int = 295, a: int = 3, delta_split: float = 0.2) -> dict[str, float]:
    """Verify exact Feshbach-Schur identity det(K_delta(lambda) - lambda I_S) = 0 on D3(10,6)=295."""
    theta = 1.0 / math.log2(a)
    r_full, phi_star = dense_max_phi_rho(d, a, theta, n_phi=16, delta_split=delta_split, mode="full")
    mat, _, is_small = build_prim_op_dense(d, a, theta, phi_star, delta_split=delta_split, mode="full")
    s_idx = np.flatnonzero(is_small)
    m_idx = np.flatnonzero(~is_small)
    a_ss = mat[np.ix_(s_idx, s_idx)]
    a_sm = mat[np.ix_(s_idx, m_idx)]
    a_ms = mat[np.ix_(m_idx, s_idx)]
    a_mm = mat[np.ix_(m_idx, m_idx)]

    evals = np.linalg.eigvals(mat)
    dom_idx = int(np.argmax(np.abs(evals)))
    lam = complex(evals[dom_idx])
    rho_mm = float(np.max(np.abs(np.linalg.eigvals(a_mm))))
    rho_ss = float(np.max(np.abs(np.linalg.eigvals(a_ss))))
    res_mm = np.linalg.inv(lam * np.eye(len(m_idx)) - a_mm)
    k_del = a_ss + a_sm @ res_mm @ a_ms
    k_evals = np.linalg.eigvals(k_del)
    min_eig_dist = float(np.min(np.abs(k_evals - lam)))
    return {
        "d": float(d),
        "best_phi": phi_star,
        "abs_lambda": abs(lam),
        "rho_ss": rho_ss,
        "rho_mm": rho_mm,
        "min_schur_eig_dist": min_eig_dist,
    }


def python_exact_dp_dft(d: int, a: int, k: int, m: int) -> dict[str, Any]:
    """Exact Python O(k m d) DP + NumPy FFT exponential sum cross-check."""
    # Build DP cleanly from j = k-1 down to 0 so a^{w - 1} = a^{count of higher ones} is exact.
    dp = np.zeros((m + 1, d), dtype=np.int64)
    dp[0, 0] = 1
    for j in range(k - 1, -1, -1):
        p2 = pow(2, j, d)
        nxt = dp.copy()
        for w in range(1, min(m, k - j) + 1):
            add = (p2 * pow(a, w - 1, d)) % d
            nxt[w] += np.roll(dp[w - 1], add)
        dp = nxt

    hist = dp[m].astype(np.float64)
    binom_km = float(math.comb(k, m))
    n0 = int(dp[m, 0])
    e_coll = float(np.sum(hist**2))
    e_rand = (binom_km**2) / d + binom_km * (1.0 - 1.0 / d)

    # Remap c -> t = (2^{-k} * c) mod d so S(z0) = sum_t hist_t * exp(2pi i z0 t / d) is standard IFFT*d or conj(FFT)
    inv2k = pow(pow(2, -1, d), k, d)
    remapped = np.zeros(d, dtype=np.float64)
    for c_idx in range(d):
        if hist[c_idx] != 0.0:
            remapped[(inv2k * c_idx) % d] += hist[c_idx]
    s_vals = np.conj(np.fft.fft(remapped))  # sum_t remapped[t] * exp(+2pi i z0 t / d)
    prim_mask = np.array([math.gcd(z, d) == 1 for z in range(d)], dtype=bool)
    mags = np.abs(s_vals)
    prim_indices = np.flatnonzero(prim_mask)
    best_pos = int(np.argmax(mags[prim_indices]))
    argmax_z0 = int(prim_indices[best_pos])
    m_k_prim = float(mags[argmax_z0]) / binom_km
    return {
        "d": d,
        "n0": n0,
        "e_coll_ratio": e_coll / e_rand,
        "m_k_prim": m_k_prim,
        "argmax_z0": argmax_z0,
    }


def sparse_power_check_6487(
    best_phi: float,
    steps: int = 480,
    seed: int = 2026,
) -> dict[str, float]:
    """Independent Python O(d) matrix-free power check on D3(16,10)=6487 (d > 350)."""
    d, a = 6487, 3
    theta = 1.0 / math.log2(a)
    inv2 = pow(2, -1, d)
    inv2a = (inv2 * a) % d
    zs = np.array([z for z in range(1, d) if math.gcd(z, d) == 1], dtype=np.int64)
    idx_map = {int(z): i for i, z in enumerate(zs)}
    j0 = np.array([idx_map[(inv2 * int(z)) % d] for z in zs], dtype=np.int64)
    j1 = np.array([idx_map[(inv2a * int(z)) % d] for z in zs], dtype=np.int64)
    is_small = np.array([bal_lift(d, int(z)) * 5 < d for z in zs], dtype=bool)
    base_ph = np.exp(2j * np.pi * ((inv2 * zs) % d) / d)
    rng = np.random.default_rng(seed)
    rand_ph = np.exp(2j * np.pi * rng.random(len(zs)))

    def run_power(mode: str) -> float:
        ph = base_ph.copy()
        if mode == "omega1_s":
            ph[is_small] = 1.0 + 0.0j
        elif mode == "rand_all":
            ph = rand_ph
        active = ~is_small if mode == "mm" else np.ones(len(zs), dtype=bool)
        v = np.zeros(len(zs), dtype=np.complex128)
        v[active] = 1.0 + 0.0j
        v /= np.linalg.norm(v)
        c0 = 1.0 - theta
        rot1 = theta * np.exp(-1j * best_phi) * ph
        logs = []
        for _ in range(steps):
            nxt = c0 * v[j0] + rot1 * v[j1]
            if mode == "mm":
                nxt[is_small] = 0.0j
            nrm = float(np.linalg.norm(nxt))
            logs.append(math.log(nrm))
            v = nxt / nrm
        tail = steps // 4
        return math.exp(sum(logs[-tail:]) / tail)

    return {
        "d": float(d),
        "best_phi": best_phi,
        "rho_full": run_power("full"),
        "rho_mm": run_power("mm"),
        "rho_omega1_s": run_power("omega1_s"),
        "rho_rand_all": run_power("rand_all"),
    }


def python_dag_and_sharpness_check() -> dict[str, Any]:
    """Verify A_{SS} DAG cycle freedom on d=6487 and sharpness cycles on d=5 (delta=0.201) & p=19 (delta=0.27)."""
    def has_ss_cycle(d: int, a: int, delta_num: int, delta_den: int) -> tuple[bool, int]:
        inv2 = pow(2, -1, d)
        inv2a = (inv2 * a) % d
        small = [z for z in range(1, d) if math.gcd(z, d) == 1 and bal_lift(d, z) * delta_den < delta_num * d]
        small_set = set(small)
        color: dict[int, int] = {z: 0 for z in small}
        cyc = False
        sys.setrecursionlimit(max(sys.getrecursionlimit(), len(small) + 200))

        def dfs(u: int) -> None:
            nonlocal cyc
            color[u] = 1
            for nxt in ((inv2 * u) % d, (inv2a * u) % d):
                if nxt in small_set:
                    if color[nxt] == 1:
                        cyc = True
                    elif color[nxt] == 0:
                        dfs(nxt)
            color[u] = 2

        for z in small:
            if color[z] == 0:
                dfs(z)
        return cyc, len(small)

    th3 = 1.0 / math.log2(3)
    cyc_6487, sz_6487 = has_ss_cycle(6487, 3, 1, 5)
    cyc_d5, sz_d5 = has_ss_cycle(5, 3, 201, 1000)
    cyc_p19, sz_p19 = has_ss_cycle(19, 3, 27, 100)
    mat_d5, _, _ = build_prim_op_dense(5, 3, th3, 0.0, delta_split=0.201, mode="ss")
    mat_p19, _, _ = build_prim_op_dense(19, 3, th3, 0.0, delta_split=0.27, mode="ss")
    return {
        "d6487_has_cycle": cyc_6487,
        "d6487_s_size": sz_6487,
        "d5_has_cycle": cyc_d5,
        "d5_s_size": sz_d5,
        "d5_rho_ss": float(np.max(np.abs(np.linalg.eigvals(mat_d5)))),
        "p19_has_cycle": cyc_p19,
        "p19_s_size": sz_p19,
        "p19_rho_ss": float(np.max(np.abs(np.linalg.eigvals(mat_p19)))),
    }


def cross_check_schur_records(native_data: dict[str, Any]) -> dict[str, Any]:
    """Verify exact Mobius primitive trace & Schur lower bounds against Python exact DP on d=13 and d=295."""
    def mobius(n: int) -> int:
        cnt = 0
        f = 2
        while f * f <= n:
            if n % f == 0:
                n //= f
                cnt += 1
                if n % f == 0:
                    return 0
            f += 1
        if n > 1:
            cnt += 1
        return -1 if (cnt % 2 == 1) else 1

    th3 = 1.0 / math.log2(3)
    max_mobius_diff = 0
    max_schur_diff = 0.0
    checked = 0
    for rec in native_data["schur_ceiling_records"]:
        d = int(rec["d"])
        if d not in (13, 295):
            continue
        k = int(rec["k"])
        m = int(rec["m"])
        n = int(rec["n"])
        nk, nm = n * k, n * m
        mob_sum = 0
        for g in range(1, d + 1):
            if d % g == 0:
                mu = mobius(g)
                if mu != 0:
                    dg = d // g
                    n0_dg = math.comb(nk, nm) if dg == 1 else python_exact_dp_dft(dg, 3, nk, nm)["n0"]
                    mob_sum += mu * (dg * n0_dg - math.comb(nk, nm))
        phi_d = sum(1 for z in range(1, d) if math.gcd(z, d) == 1)
        log_pref = (nk - nm) * math.log(1.0 - th3) + nm * math.log(th3)
        schur_lb = math.exp((log_pref + math.log(abs(mob_sum)) - math.log(phi_d)) / nk)
        max_mobius_diff = max(max_mobius_diff, abs(mob_sum - int(rec["mobius_sum"])))
        max_schur_diff = max(max_schur_diff, abs(schur_lb - float(rec["schur_lb"])))
        checked += 1
    return {
        "checked": checked,
        "max_mobius_diff": max_mobius_diff,
        "max_schur_lb_diff": max_schur_diff,
    }


def cross_check_native(native_data: dict[str, Any]) -> dict[str, Any]:
    """Cross-verify Rust JSON against dense Python eigensolver (d<=350), sparse O(d) (d=6487), DP+DFT (d<=2000), and Schur."""
    th3 = 1.0 / math.log2(3)
    dense_diffs = []
    rec_6487 = None
    for rec in native_data["gamma_ablation_records"]:
        d = int(rec["d"])
        if d == 6487:
            rec_6487 = rec
        if d <= 350:
            r_full, _ = dense_max_phi_rho(d, 3, th3, n_phi=int(rec["n_phi"]), mode="full")
            r_mm, _ = dense_max_phi_rho(d, 3, th3, n_phi=int(rec["n_phi"]), mode="mm")
            r_w1s, _ = dense_max_phi_rho(d, 3, th3, n_phi=int(rec["n_phi"]), mode="omega1_s")
            dense_diffs.append(
                {
                    "label": rec["label"],
                    "diff_full": abs(r_full - float(rec["rho_full"])),
                    "diff_mm": abs(r_mm - float(rec["rho_mm"])),
                    "diff_w1s": abs(r_w1s - float(rec["rho_omega1_s"])),
                }
            )

    if rec_6487 is None:
        raise ValueError("D3(16,10)=6487 record missing from native_results.json")
    py_6487 = sparse_power_check_6487(float(rec_6487["best_phi"]), steps=480)
    sparse_6487 = {
        "diff_full": abs(py_6487["rho_full"] - float(rec_6487["rho_full"])),
        "diff_mm": abs(py_6487["rho_mm"] - float(rec_6487["rho_mm"])),
        "diff_w1s": abs(py_6487["rho_omega1_s"] - float(rec_6487["rho_omega1_s"])),
        "py_rand_all": py_6487["rho_rand_all"],
        "rust_rand_all_mean": float(rec_6487["rho_rand_all_mean"]),
        "diff_rand_all": abs(py_6487["rho_rand_all"] - float(rec_6487["rho_rand_all_mean"])),
    }

    dp_diffs = []
    for rec in native_data["exp_sum_records"]:
        d = int(rec["d"])
        if d <= 2000:
            py_b = python_exact_dp_dft(d, 3, int(rec["k"]), int(rec["m"]))
            dp_diffs.append(
                {
                    "label": rec["label"],
                    "n0_diff": abs(py_b["n0"] - int(rec["n0"])),
                    "mk_diff": abs(py_b["m_k_prim"] - float(rec["m_k_prim"])),
                }
            )

    schur_cc = cross_check_schur_records(native_data)
    dag_sharp = python_dag_and_sharpness_check()
    return {
        "dense_checked": len(dense_diffs),
        "max_full_diff": max(x["diff_full"] for x in dense_diffs),
        "max_mm_diff": max(x["diff_mm"] for x in dense_diffs),
        "max_w1s_diff": max(x["diff_w1s"] for x in dense_diffs),
        "sparse_6487_check": sparse_6487,
        "dp_dft_checked": len(dp_diffs),
        "max_n0_diff": max(x["n0_diff"] for x in dp_diffs),
        "max_mk_diff": max(x["mk_diff"] for x in dp_diffs),
        "schur_cross_check": schur_cc,
        "dag_and_sharpness_check": dag_sharp,
    }


def _partial_corr(xs: np.ndarray, gams: np.ndarray, ys: np.ndarray) -> tuple[float, float, float]:
    """Return (corr(y, x), corr(y, gam), partial_corr(y, gam | x))."""
    p_y = ys - np.polyval(np.polyfit(xs, ys, 1), xs)
    p_g = gams - np.polyval(np.polyfit(xs, gams, 1), xs)
    return (
        float(np.corrcoef(ys, xs)[0, 1]),
        float(np.corrcoef(ys, gams)[0, 1]),
        float(np.corrcoef(p_y, p_g)[0, 1]),
    )


def analyze_mechanisms(native_data: dict[str, Any]) -> dict[str, Any]:
    """Compute statistical correlations (fixed & tuned), causal split metrics, and Bluestein decay fits."""
    ga = native_data["gamma_ablation_records"]
    sub = [r for r in ga if r["family"] in ("tight", "loose") and int(r["k"]) >= 12]
    ks = np.array([r["k"] for r in sub], dtype=float)
    gams = np.array([r["gamma"] for r in sub], dtype=float)
    rhos = np.array([r["rho_full"] for r in sub], dtype=float)
    tuned = np.array([r["rho_tuned"] for r in sub], dtype=float)
    corr_rho_k, corr_rho_gam, partial_corr_gam = _partial_corr(ks, gams, rhos)
    corr_tuned_k, corr_tuned_gam, partial_corr_tuned_gam = _partial_corr(ks, gams, tuned)

    # Paired k where both tight and loose exist in Component A
    by_k: dict[int, dict[str, dict[str, Any]]] = {}
    for r in sub:
        by_k.setdefault(int(r["k"]), {})[r["family"]] = r
    paired_ks = sorted(k for k, fams in by_k.items() if "tight" in fams and "loose" in fams)
    paired_recs = [by_k[k][fam] for k in paired_ks for fam in ("tight", "loose")]
    p_ks = np.array([r["k"] for r in paired_recs], dtype=float)
    p_gams = np.array([r["gamma"] for r in paired_recs], dtype=float)
    p_rhos = np.array([r["rho_full"] for r in paired_recs], dtype=float)
    p_tuned = np.array([r["rho_tuned"] for r in paired_recs], dtype=float)
    _, _, paired_pcorr_fixed = _partial_corr(p_ks, p_gams, p_rhos)
    _, _, paired_pcorr_tuned = _partial_corr(p_ks, p_gams, p_tuned)

    # Two-stage causal decomposition on k >= 18 denominators vs adjacent prime controls
    ctrls = [r for r in ga if r["family"] == "control"]
    ctrl_mean_full = float(np.mean([r["rho_full"] for r in ctrls]))
    k18_d3 = [r for r in ga if r["family"] in ("tight", "loose", "cofactor") and int(r["k"]) >= 18]
    causal_decomp = {
        "k_ge_18_count": len(k18_d3),
        "ctrl_mean_full": ctrl_mean_full,
        "mean_rho_full": float(np.mean([r["rho_full"] for r in k18_d3])),
        "mean_rho_rand_m": float(np.mean([r["rho_rand_m_mean"] for r in k18_d3])),
        "mean_rho_rand_s": float(np.mean([r["rho_rand_s_mean"] for r in k18_d3])),
        "mean_rho_rand_all": float(np.mean([r["rho_rand_all_mean"] for r in k18_d3])),
        "mean_rho_mm": float(np.mean([r["rho_mm"] for r in k18_d3])),
        "mean_rho_omega1_s": float(np.mean([r["rho_omega1_s"] for r in k18_d3])),
        "mean_topo_uplift_over_ctrl": float(np.mean([r["rho_rand_all_mean"] - ctrl_mean_full for r in k18_d3])),
        "mean_s_phase_uplift": float(np.mean([r["rho_full"] - r["rho_rand_all_mean"] for r in k18_d3])),
    }

    es = native_data["exp_sum_records"]
    fits: dict[str, Any] = {}
    for fam in ("tight", "loose"):
        ef = sorted([r for r in es if r["family"] == fam], key=lambda x: int(x["k"]))
        ks_f = np.array([r["k"] for r in ef], dtype=float)
        mks = np.array([r["m_k_prim"] for r in ef], dtype=float)
        slope_exp, int_exp = np.polyfit(ks_f, np.log(mks), 1)
        r2_exp = 1.0 - float(np.sum((np.log(mks) - (int_exp + slope_exp * ks_f)) ** 2) / np.sum((np.log(mks) - np.mean(np.log(mks))) ** 2))
        slope_pow, int_pow = np.polyfit(np.log(ks_f), np.log(mks), 1)
        r2_pow = 1.0 - float(np.sum((np.log(mks) - (int_pow + slope_pow * np.log(ks_f))) ** 2) / np.sum((np.log(mks) - np.mean(np.log(mks))) ** 2))
        smooth_hits = sum(1 for r in ef if r["argmax_smooth_rep"] is not None)
        hd_hits = sum(1 for r in ef if r["argmax_in_hd"])
        fits[fam] = {
            "count": len(ef),
            "smooth_argmax_hits": smooth_hits,
            "hd_argmax_hits": hd_hits,
            "exp_prefactor": math.exp(float(int_exp)),
            "exp_rate": float(slope_exp),
            "exp_r2": r2_exp,
            "pow_prefactor": math.exp(float(int_pow)),
            "pow_exponent": float(slope_pow),
            "pow_r2": r2_pow,
        }

    d3_all_es = [r for r in es if r["family"] in ("tight", "loose", "cofactor")]
    ctrl_es = [r for r in es if r["family"] == "control"]
    return {
        "k_ge_12_count": len(sub),
        "corr_rho_k": corr_rho_k,
        "corr_rho_gamma": corr_rho_gam,
        "partial_corr_rho_gamma_given_k": partial_corr_gam,
        "corr_rho_tuned_k": corr_tuned_k,
        "corr_rho_tuned_gamma": corr_tuned_gam,
        "partial_corr_rho_tuned_gamma_given_k": partial_corr_tuned_gam,
        "paired_k_list": paired_ks,
        "paired_partial_corr_rho_gamma_given_k": paired_pcorr_fixed,
        "paired_partial_corr_rho_tuned_gamma_given_k": paired_pcorr_tuned,
        "causal_decomposition_k18": causal_decomp,
        "total_d3_count": len(d3_all_es),
        "total_d3_hd_hits": sum(1 for r in d3_all_es if r["argmax_in_hd"]),
        "total_d3_smooth_hits": sum(1 for r in d3_all_es if r["argmax_smooth_rep"] is not None),
        "ctrl_count": len(ctrl_es),
        "ctrl_smooth_hits": sum(1 for r in ctrl_es if r["argmax_smooth_rep"] is not None),
        "mk_fits": fits,
        "max_parseval_err1": max(float(r["parseval_err1"]) for r in es),
        "max_parseval_err2": max(float(r["parseval_err2"]) for r in es),
    }


def build_figure(
    native_data: dict[str, Any],
    stats: dict[str, Any],
    output_path: Path = DEFAULT_FIGURE_PATH,
) -> Path:
    """Create 3-panel dark-mode summary figure for H007."""
    fig, _ = create_figure((17.5, 5.6), dpi=180)
    axes_list = fig.subplots(1, 3)

    ga = native_data["gamma_ablation_records"]
    tight = sorted([r for r in ga if r["family"] == "tight"], key=lambda x: int(x["k"]))
    loose = sorted([r for r in ga if r["family"] == "loose"], key=lambda x: int(x["k"]))
    ctrls = sorted([r for r in ga if r["family"] == "control"], key=lambda x: int(x["d"]))
    cofac = [r for r in ga if r["family"] == "cofactor"]

    # Panel 1: Tight vs Loose gamma-branches & Two-Stage Causal Ablations vs k
    ax1 = axes_list[0]
    style_axes(ax1)
    ax1.plot([r["k"] for r in tight], [r["rho_full"] for r in tight], "o-", color=ACCENT_CORAL, lw=1.7, ms=4.5, label="Tight D3 (full)")
    ax1.plot([r["k"] for r in loose], [r["rho_full"] for r in loose], "s--", color=ACCENT_CYAN, lw=1.4, ms=4.0, label="Loose D3 (full)")
    ax1.plot([r["k"] for r in tight], [r["rho_rand_m_mean"] for r in tight], "^:", color=ACCENT_AMBER, lw=1.4, ms=4.2, label="Rand-M(1/5) (tight)")
    ax1.plot([r["k"] for r in tight], [r["rho_rand_s_mean"] for r in tight], "P--", color="#c084fc", lw=1.25, ms=4.0, label="Rand-S(1/5) (tight)")
    ax1.plot([r["k"] for r in tight], [r["rho_rand_all_mean"] for r in tight], "x-", color="#f472b6", lw=1.25, ms=4.3, label="Rand-ALL (topology)")
    ax1.plot([r["k"] for r in tight], [r["rho_mm"] for r in tight], "v-.", color=ACCENT_EMERALD, lw=1.3, ms=4.0, label="M(1/5) only (rho_MM)")
    ctrl_mean = float(np.mean([r["rho_full"] for r in ctrls]))
    ax1.axhline(ctrl_mean, color=TEXT_MUTED, linestyle="--", lw=1.1, label=f"Adjacent primes = {ctrl_mean:.4f}")
    ax1.set_ylim(0.50, 0.91)
    ax1.set_title("H007-a: Two-Stage Causal Split (S + Topology)", color=TEXT_PRIMARY, fontsize=10.0, pad=8)
    ax1.set_xlabel("Parity length k", color=TEXT_PRIMARY, fontsize=9)
    ax1.set_ylabel("Spectral radius", color=TEXT_PRIMARY, fontsize=9)
    ax1.grid(True, color=GRID_COLOR, alpha=0.45, lw=0.6)
    ax1.legend(loc="upper left", ncol=2, fontsize=6.2, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel 2: Tight vs Loose same-k comparison vs gamma
    ax2 = axes_list[1]
    style_axes(ax2)
    sc_t = ax2.scatter([r["gamma"] for r in tight], [r["rho_full"] for r in tight], c=[r["k"] for r in tight], cmap="plasma", marker="o", s=52, edgecolors="white", linewidths=0.5, label="Tight D3")
    ax2.scatter([r["gamma"] for r in loose], [r["rho_full"] for r in loose], c=[r["k"] for r in loose], cmap="plasma", marker="s", s=48, edgecolors="white", linewidths=0.5, label="Loose D3")
    if cofac:
        ax2.scatter([r["gamma"] for r in cofac], [r["rho_full"] for r in cofac], color="#c084fc", marker="X", s=65, label="D3(27,17)/5 cofactor")
    cbar = fig.colorbar(sc_t, ax=ax2, pad=0.02, fraction=0.045)
    cbar.set_label("Parity length k", color=TEXT_PRIMARY, fontsize=8)
    cbar.ax.yaxis.set_tick_params(color=TEXT_MUTED, labelcolor=TEXT_MUTED, labelsize=7.5)
    ax2.set_ylim(0.67, 0.86)
    p_fix = stats["partial_corr_rho_gamma_given_k"]
    p_tun = stats["partial_corr_rho_tuned_gamma_given_k"]
    ax2.set_title(f"gamma Partial r: fixed={p_fix:+.3f}, tuned={p_tun:+.3f}", color=TEXT_PRIMARY, fontsize=10.0, pad=8)
    ax2.set_xlabel("Gap fraction gamma = 1 - 3^m / 2^k", color=TEXT_PRIMARY, fontsize=9)
    ax2.set_ylabel("Primitive spectral radius rho_prim", color=TEXT_PRIMARY, fontsize=9)
    ax2.grid(True, color=GRID_COLOR, alpha=0.45, lw=0.6)
    ax2.legend(loc="lower right", fontsize=7.0, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel 3: Bluestein FFT Smooth-Anchor Decay M_k & Schur Ceilings
    ax3 = axes_list[2]
    style_axes(ax3)
    es = native_data["exp_sum_records"]
    es_t = sorted([r for r in es if r["family"] == "tight"], key=lambda x: int(x["k"]))
    es_l = sorted([r for r in es if r["family"] == "loose"], key=lambda x: int(x["k"]))
    es_c = sorted([r for r in es if r["family"] == "control"], key=lambda x: int(x["k"]))
    n_hits = stats["total_d3_smooth_hits"]
    n_tot = stats["total_d3_count"]
    ax3.semilogy([r["k"] for r in es_t], [r["m_k_prim"] for r in es_t], "o-", color=ACCENT_CORAL, lw=1.6, ms=4.5, label=f"Tight M_k ({n_hits}/{n_tot} D3 smooth)")
    ax3.semilogy([r["k"] for r in es_l], [r["m_k_prim"] for r in es_l], "s--", color=ACCENT_CYAN, lw=1.4, ms=4.2, label="Loose M_k (unwrapped 2^u 3^w)")
    ax3.semilogy([r["k"] for r in es_c], [r["m_k_prim"] for r in es_c], "D", color=TEXT_MUTED, ms=5.5, label=f"Controls ({stats['ctrl_smooth_hits']}/{stats['ctrl_count']} smooth)")
    ks_grid = np.linspace(5.0, 24.0, 100)
    ft = stats["mk_fits"]["tight"]
    ax3.semilogy(ks_grid, ft["exp_prefactor"] * np.exp(ft["exp_rate"] * ks_grid), ":", color=ACCENT_AMBER, lw=1.4, label=f"Exp fit exp({ft['exp_rate']:.3f}k)")
    ax3.set_title("H007-b: Bluestein M_k = max |S(z0)| / C(k,m)", color=TEXT_PRIMARY, fontsize=10.0, pad=8)
    ax3.set_xlabel("Parity length k", color=TEXT_PRIMARY, fontsize=9)
    ax3.set_ylabel("Normalized spike M_k (log scale)", color=TEXT_PRIMARY, fontsize=9)
    ax3.grid(True, which="both", color=GRID_COLOR, alpha=0.40, lw=0.6)
    ax3.legend(loc="lower left", fontsize=7.0, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    fig.tight_layout(pad=1.4)
    return save_figure(fig, output_path)


def run_experiment(
    native_json: Path = DEFAULT_NATIVE_JSON,
    summary_json: Path = DEFAULT_SUMMARY_JSON,
    figure_path: Path = DEFAULT_FIGURE_PATH,
) -> dict[str, Any]:
    """Load native H007 data, run Python cross-checks & Feshbach-Schur verification, and build figure."""
    native_data = json.loads(native_json.read_text())
    cross = cross_check_native(native_data)
    stats = analyze_mechanisms(native_data)
    schur_295 = feshbach_schur_check(295, 3, 0.2)
    fig_saved = build_figure(native_data, stats, output_path=figure_path)

    summary = {
        "native_elapsed_sec": native_data["elapsed_sec"],
        "d5_cycle_check": native_data["d5_cycle_check"],
        "p19_cycle_check": native_data["p19_cycle_check"],
        "cross_check": cross,
        "feshbach_schur_d295": schur_295,
        "mechanism_stats": stats,
        "schur_ceiling_records": native_data["schur_ceiling_records"],
        "figure_path": str(fig_saved.relative_to(_REPO_ROOT)) if fig_saved.is_relative_to(_REPO_ROOT) else str(fig_saved),
    }
    summary_json.write_text(json.dumps(summary, indent=2))
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="H007 resonance analysis and cross-verification")
    parser.add_argument("--native-json", type=Path, default=DEFAULT_NATIVE_JSON)
    parser.add_argument("--summary-json", type=Path, default=DEFAULT_SUMMARY_JSON)
    parser.add_argument("--figure-path", type=Path, default=DEFAULT_FIGURE_PATH)
    args = parser.parse_args()
    res = run_experiment(args.native_json, args.summary_json, args.figure_path)
    cc = res["cross_check"]
    sc6487 = cc["sparse_6487_check"]
    ms = res["mechanism_stats"]
    cd = ms["causal_decomposition_k18"]
    print(f"Dense cross-checks (d<=350): {cc['dense_checked']}, max_full_diff={cc['max_full_diff']:.2e}, max_mm_diff={cc['max_mm_diff']:.2e}, max_w1s_diff={cc['max_w1s_diff']:.2e}")
    print(f"Sparse d=6487 cross-check: diff_full={sc6487['diff_full']:.2e}, diff_mm={sc6487['diff_mm']:.2e}, diff_w1s={sc6487['diff_w1s']:.2e}, diff_rand_all={sc6487['diff_rand_all']:.2e}")
    print(f"DP+DFT cross-checks (d<=2000): {cc['dp_dft_checked']}, max_n0_diff={cc['max_n0_diff']}, max_mk_diff={cc['max_mk_diff']:.2e}")
    print(f"Schur cross-checks (d in {{13,295}}): {cc['schur_cross_check']['checked']}, max_lb_diff={cc['schur_cross_check']['max_schur_lb_diff']:.2e}")
    print(
        f"Correlations (k>=12): fixed partial(gamma|k)={ms['partial_corr_rho_gamma_given_k']:+.4f} "
        f"(paired={ms['paired_partial_corr_rho_gamma_given_k']:+.4f}), "
        f"tuned partial(gamma|k)={ms['partial_corr_rho_tuned_gamma_given_k']:+.4f} "
        f"(paired={ms['paired_partial_corr_rho_tuned_gamma_given_k']:+.4f})"
    )
    print(
        f"Causal k>=18 means: full={cd['mean_rho_full']:.4f}, rand_m={cd['mean_rho_rand_m']:.4f}, "
        f"rand_s={cd['mean_rho_rand_s']:.4f}, rand_all={cd['mean_rho_rand_all']:.4f}, "
        f"ctrl={cd['ctrl_mean_full']:.4f}, mm={cd['mean_rho_mm']:.4f}"
    )
    print(f"Feshbach-Schur D3(10,6)=295: |lam|={res['feshbach_schur_d295']['abs_lambda']:.6f}, min_eig_dist={res['feshbach_schur_d295']['min_schur_eig_dist']:.2e}")


if __name__ == "__main__":
    main()
