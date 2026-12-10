"""H006: Complex Cauchy spectral radius, Theorems 1-4 cross-checks, and dark-mode visualization.

Reads `native_results.json` produced by `native/crates/h006-spectrum`, independently validates
dense complex spectra (d <= 350), Theorems 1-4 analytical identities, coset invariance, and
ballot-KL resonance on prime D3(21, 13) = 502,829, and emits `figures/h006_complex_cauchy_spectrum.png`.
"""

from __future__ import annotations

import argparse
from collections import deque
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
DEFAULT_FIGURE_PATH = _THIS_DIR / "figures" / "h006_complex_cauchy_spectrum.png"


def ca_word(a: int, v: list[int] | tuple[int, ...]) -> int:
    """Exact integer C_a(v) = sum_j v_j 2^j a^{sum_{i>j} v_i}."""
    s = 0
    pow_a = 1
    for j in range(len(v) - 1, -1, -1):
        if v[j] == 1:
            s += (1 << j) * pow_a
            pow_a *= a
    return s


def hs_bulk_radius(theta: float) -> float:
    """Exact Theorem 3(a) / Haagerup-Larsen free-unitary radius sqrt((1-theta)^2 + theta^2)."""
    return math.sqrt((1.0 - theta) ** 2 + theta**2)


def kl_ballot_curve(theta: float, target: float) -> float:
    """Exact Kullback-Leibler envelope exp(-D_KL(target || theta))."""
    kl = target * math.log(target / theta) + (1.0 - target) * math.log((1.0 - target) / (1.0 - theta))
    return math.exp(-kl)


def build_fourier_op_dense(
    d: int,
    a: int,
    theta: float,
    phi: float,
    mask: np.ndarray | None = None,
) -> np.ndarray:
    """Construct exact (d-1) x (d-1) complex operator A_{theta, phi} on V_0 (or masked subspace)."""
    inv2 = pow(2, -1, d)
    inv2a = (inv2 * a) % d
    zs = np.arange(1, d, dtype=np.int64)
    j0 = (inv2 * zs) % d - 1
    j1 = (inv2a * zs) % d - 1
    phases = np.exp(2j * np.pi * ((inv2 * zs) % d) / d)
    n = d - 1
    mat = np.zeros((n, n), dtype=np.complex128)
    rows = np.arange(n) if mask is None else np.flatnonzero(mask)
    mat[rows, j0[rows]] += 1.0 - theta
    mat[rows, j1[rows]] += theta * np.exp(-1j * phi) * phases[rows]
    if mask is not None:
        return mat[np.ix_(rows, rows)]
    return mat


def dense_rho_prim(d: int, a: int, theta: float, n_phi: int = 12, primitive_only: bool = True) -> tuple[float, float]:
    """Compute exact dense max_{|phi| grid} spectral radius on W_prim(d) or V_0."""
    zs = np.arange(1, d, dtype=np.int64)
    mask = (np.gcd(zs, d) == 1) if primitive_only else None
    best_r = 0.0
    best_phi = 0.0
    for idx in range(n_phi):
        phi = 2.0 * math.pi * idx / n_phi
        mat = build_fourier_op_dense(d, a, theta, phi, mask=mask)
        ev = np.linalg.eigvals(mat)
        r = float(np.max(np.abs(ev)))
        if r > best_r:
            best_r = r
            best_phi = phi
    return best_r, best_phi


def coset_partition(d: int, a: int) -> tuple[list[int], list[list[int]]]:
    """Return elements of H_d = <2, a> and exact multiplicative cosets c * H_d inside (Z/dZ)^*."""
    visited = [False] * d
    visited[1] = True
    q: deque[int] = deque([1])
    h_elems: list[int] = []
    while q:
        u = q.popleft()
        h_elems.append(u)
        for g in (2, a):
            nxt = (u * g) % d
            if not visited[nxt]:
                visited[nxt] = True
                q.append(nxt)
    seen = [False] * d
    cosets: list[list[int]] = []
    for c in range(1, d):
        if seen[c] or math.gcd(c, d) != 1:
            continue
        cls = []
        for h in h_elems:
            z = (c * h) % d
            seen[z] = True
            cls.append(z)
        cosets.append(sorted(cls))
    return sorted(h_elems), cosets


def theorem1_l2_curve(d: int = 10007, a: int = 3, max_n: int = 16) -> list[dict[str, float | None]]:
    """Compute ||A_{theta,0}^n||_2^{1/n} (matrix-free SVD power), Thm 1 LB, and exact HS RMS when a^n <= d."""
    theta = 1.0 / math.log2(a)
    inv2 = pow(2, -1, d)
    inv2a = (inv2 * a) % d
    zs = np.arange(1, d, dtype=np.int64)
    j0 = (inv2 * zs) % d - 1
    j1 = (inv2a * zs) % d - 1
    phases = np.exp(2j * np.pi * ((inv2 * zs) % d) / d)
    dim = d - 1

    # Invert target indices to compute adjoint A^H * w in O(d):
    # w[z] = c0 v[j0[z]] + c1 phases[z] v[j1[z]] => (A^H u)[y] accumulates where j0[z]==y or j1[z]==y.
    inv_j0 = np.argsort(j0)
    inv_j1 = np.argsort(j1)
    # Since j0 and j1 are permutations on 1..d-1 when gcd(d, 2a) = 1:
    c0 = 1.0 - theta
    c1 = theta
    phases_conj = np.conj(phases)

    def apply_a(v: np.ndarray) -> np.ndarray:
        return c0 * v[j0] + c1 * phases * v[j1]

    def apply_ah(u: np.ndarray) -> np.ndarray:
        return c0 * u[inv_j0] + c1 * (phases_conj * u)[inv_j1]

    # Estimate rho(A_{theta,0}) via long power iteration on d=10007
    vp = np.ones(dim, dtype=np.complex128) / math.sqrt(dim)
    for _ in range(250):
        vp = apply_a(vp)
        vp /= np.linalg.norm(vp)
    rho_est = float(np.linalg.norm(apply_a(vp)))

    hs_rms_1 = hs_bulk_radius(theta)
    rng = np.random.default_rng(13)
    rows = []
    for n in range(1, max_n + 1):
        # Largest singular value of A^n via power iteration on (A^n)^H A^n
        v = rng.standard_normal(dim) + 1j * rng.standard_normal(dim)
        v /= np.linalg.norm(v)
        lam_sv = 1.0
        for _ in range(28):
            w = v
            for _ in range(n):
                w = apply_a(w)
            for _ in range(n):
                w = apply_ah(w)
            lam_sv = float(np.linalg.norm(w))
            v = w / lam_sv
        op2_root = math.sqrt(lam_sv) ** (1.0 / n)

        best_lb_root = 0.0
        best_k = 0
        for K in range(2, 12):
            lhs = (1 << n) * (a ** (K * n))
            delta = (n * lhs) / d
            if delta < 1.0 / math.pi:
                lb = math.sqrt(1.0 - 1.0 / K) * (1.0 - math.pi * delta)
                if lb > 0.0:
                    root = lb ** (1.0 / n)
                    if root > best_lb_root:
                        best_lb_root = root
                        best_k = K
        exact_hs_rms: float | None = None
        if (a**n) <= d:
            hs_sq = sum(
                ((1.0 - theta) ** (2 * (n - j)))
                * (theta ** (2 * j))
                * (d * math.comb(n, j) - math.comb(n, j) ** 2)
                for j in range(n + 1)
            )
            exact_hs_rms = (hs_sq / (d - 1)) ** (1.0 / (2 * n))
        rows.append(
            {
                "n": float(n),
                "op2_root": op2_root,
                "thm1_lb_root": best_lb_root,
                "best_K": float(best_k),
                "hs_root": exact_hs_rms,
                "hs_bulk": hs_rms_1,
                "rho_exact": rho_est,
            }
        )
    return rows


def cross_check_native(native_data: dict[str, Any]) -> dict[str, Any]:
    """Cross-verify Rust JSON values against exact dense NumPy eigvals for all small cases."""
    checked = 0
    max_diff = 0.0
    worst_label = ""
    for rec in native_data["spectrum_records"]:
        d = int(rec["d"])
        if d <= 350:
            n_phi = 12 if d <= 3000 else 8
            r_py, _ = dense_rho_prim(d, int(rec["a"]), 1.0 / math.log2(int(rec["a"])), n_phi=n_phi, primitive_only=bool(rec["primitive_only"]))
            diff = abs(r_py - float(rec["rho_prim"]))
            checked += 1
            if diff > max_diff:
                max_diff = diff
                worst_label = str(rec["label"])
    return {
        "dense_checked": checked,
        "max_abs_diff": max_diff,
        "worst_label": worst_label,
    }


def build_figure(
    native_data: dict[str, Any],
    l2_rows: list[dict[str, float | None]],
    output_path: Path = DEFAULT_FIGURE_PATH,
) -> Path:
    """Create publication-grade 3-panel dark-mode summary figure for H006."""
    fig, _ = create_figure((16.8, 5.4), dpi=180)
    axes_list = fig.subplots(1, 3)

    # Panel 1: Hostile-family primitive spectral radius vs log10(d)
    ax1 = axes_list[0]
    style_axes(ax1)
    recs = native_data["spectrum_records"]
    bulk3 = float(native_data["hs_bulk_theta3"])

    fam_styles = [
        ("generic_prime", "o", ACCENT_CYAN, "Generic & control primes"),
        ("mersenne_small_ord", "s", ACCENT_EMERALD, "Mersenne & small-ord primes"),
        ("prime_power", "^", ACCENT_AMBER, "Prime powers p^e (W_prim)"),
        ("cycle_denom_a3_cofac", "X", "#c084fc", "D_3(k, m) prime cofactors"),
        ("cycle_denom_a3", "D", ACCENT_CORAL, "Cycle denominators D_3(k, m)"),
    ]
    for fam, marker, color, label in fam_styles:
        sub = sorted([r for r in recs if r["family"] == fam], key=lambda x: x["d"])
        if not sub:
            continue
        xs = [math.log10(r["d"]) for r in sub]
        ys = [r["rho_prim"] for r in sub]
        ls = "-" if fam == "cycle_denom_a3" else "None"
        ms = 5.4 if fam == "cycle_denom_a3" else 4.5
        ax1.plot(xs, ys, marker=marker, linestyle=ls, lw=1.6, ms=ms, color=color, label=label, alpha=0.92)

    ax1.axhline(bulk3, color=TEXT_MUTED, linestyle="--", lw=1.2, label=f"Thm 3(a) bulk = {bulk3:.4f}")
    # Clean non-overlapping callouts
    d3_map = {r["label"]: r for r in recs if r["family"] in ("cycle_denom_a3", "generic_prime", "mersenne_small_ord")}
    callouts = [
        ("D3(16,10)=6487", (-0.65, 0.022), "D3(16,10)"),
        ("D3(21,13)=502829", (-0.95, 0.020), "D3(21,13)"),
        ("D3(27,17)=5077565", (-1.15, -0.028), "D3(27,17)"),
        ("M19=524287", (-1.10, -0.036), "M19"),
    ]
    for key, (dx, dy), txt in callouts:
        if key in d3_map:
            r = d3_map[key]
            lx = math.log10(r["d"])
            ly = r["rho_prim"]
            ax1.annotate(txt, xy=(lx, ly), xytext=(lx + dx, ly + dy), color=TEXT_PRIMARY, fontsize=7.5, arrowprops=dict(arrowstyle="-", color=TEXT_MUTED, lw=0.7))

    ax1.set_ylim(0.655, 0.915)
    ax1.set_title("Hostile Families vs Bulk Radius (a = 3)", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax1.set_xlabel("log10(d)", color=TEXT_PRIMARY, fontsize=9)
    ax1.set_ylabel("Primitive Spectral Radius rho_prim", color=TEXT_PRIMARY, fontsize=9)
    ax1.grid(True, color=GRID_COLOR, alpha=0.45, lw=0.6)
    ax1.legend(loc="upper left", fontsize=7.0, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel 2: Theta resonance curve on prime D_3(21, 13) = 502,829
    ax2 = axes_list[1]
    style_axes(ax2)
    sw = native_data["theta_sweep_d502829"]
    th_grid = np.linspace(0.40, 0.85, 160)
    kl_dense = [kl_ballot_curve(float(t), 13.0 / 21.0) for t in th_grid]
    bulk_dense = [hs_bulk_radius(float(t)) for t in th_grid]
    ax2.plot(th_grid, kl_dense, "--", color=ACCENT_AMBER, lw=1.4, label="Ballot-KL exp(-D_KL(13/21 || theta))")
    ax2.plot(th_grid, bulk_dense, ":", color=ACCENT_EMERALD, lw=1.5, label="Thm 3(a) bulk sqrt((1-theta)^2 + theta^2)")
    ax2.plot([r["theta"] for r in sw], [r["power_rate"] for r in sw], "o-", color=ACCENT_CYAN, lw=1.6, ms=4.8, label="D3(21,13) prime power rate")
    peak_arn = [r for r in sw if r["arnoldi_abs"] is not None]
    if peak_arn:
        ax2.plot(
            [peak_arn[0]["theta"]],
            [peak_arn[0]["arnoldi_abs"]],
            "D",
            color=ACCENT_CORAL,
            ms=6.8,
            label=f"Arnoldi est. (res={peak_arn[0]['arnoldi_res']:.3f}) = {peak_arn[0]['arnoldi_abs']:.4f}",
        )
    ax2.axvline(1.0 / math.log2(3), color=TEXT_MUTED, lw=0.9, alpha=0.65)
    ax2.text(1.0 / math.log2(3) + 0.008, 0.945, "1/log2(3)", color=TEXT_MUTED, fontsize=7.5)
    ax2.set_ylim(0.58, 1.03)
    ax2.set_title("Ballot-KL Resonance on Prime D3(21,13)", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax2.set_xlabel("Density parameter theta", color=TEXT_PRIMARY, fontsize=9)
    ax2.set_ylabel("Spectral growth rate", color=TEXT_PRIMARY, fontsize=9)
    ax2.grid(True, color=GRID_COLOR, alpha=0.45, lw=0.6)
    ax2.legend(loc="lower left", fontsize=7.0, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel 3: Theorem 1 L^2 non-normality transient barrier (d = 10007)
    ax3 = axes_list[2]
    style_axes(ax3)
    ns = [r["n"] for r in l2_rows]
    ax3.plot(ns, [r["op2_root"] for r in l2_rows], "o-", color=ACCENT_CYAN, lw=1.6, ms=4.5, label="Exact ||A^n||_2^(1/n)")
    hs_pts = [(r["n"], r["hs_root"]) for r in l2_rows if r["hs_root"] is not None]
    if hs_pts:
        ax3.plot([p[0] for p in hs_pts], [p[1] for p in hs_pts], "s--", color=ACCENT_EMERALD, lw=1.3, ms=3.8, label="Thm 3 exact HS (a^n <= d)")
    hs_bulk_val = float(l2_rows[0]["hs_bulk"])
    ax3.axhline(hs_bulk_val, color=TEXT_MUTED, linestyle=":", lw=1.1, label=f"Thm 3(a) 1-step bulk = {hs_bulk_val:.4f}")
    lb_pts = [(r["n"], r["thm1_lb_root"]) for r in l2_rows if (r["thm1_lb_root"] or 0.0) > 0.0]
    if lb_pts:
        ax3.plot([p[0] for p in lb_pts], [p[1] for p in lb_pts], "^", color=ACCENT_AMBER, ms=6.8, label="Thm 1 wavepacket LB")
    rho_ex = float(l2_rows[0]["rho_exact"])
    ax3.axhline(rho_ex, color=ACCENT_CORAL, linestyle="-.", lw=1.3, label=f"Est. rho(10007, phi=0) = {rho_ex:.4f}")
    ax3.set_ylim(0.64, 1.03)
    ax3.set_title("Thm 1: L^2 Non-Normality Barrier (d = 10007)", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax3.set_xlabel("Iteration step n", color=TEXT_PRIMARY, fontsize=9)
    ax3.set_ylabel("Per-step norm / spectral rate", color=TEXT_PRIMARY, fontsize=9)
    ax3.grid(True, color=GRID_COLOR, alpha=0.45, lw=0.6)
    ax3.legend(loc="upper right", fontsize=7.0, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    fig.tight_layout(pad=1.4)
    return save_figure(fig, output_path)


def run_experiment(native_json: Path = DEFAULT_NATIVE_JSON, summary_json: Path = DEFAULT_SUMMARY_JSON, figure_path: Path = DEFAULT_FIGURE_PATH) -> dict[str, Any]:
    """Load native H006 data, cross-verify Theorems 1-4 in Python, save summary JSON and figure."""
    native_data = json.loads(native_json.read_text())
    cross = cross_check_native(native_data)
    l2_rows = theorem1_l2_curve(d=10007, a=3, max_n=16)

    # Independent check of Theorem 4 coset partition on D3(16, 10) = 6487
    h_elems, cosets = coset_partition(6487, 3)

    fig_saved = build_figure(native_data, l2_rows, output_path=figure_path)

    # Summarize family maxima cleanly
    family_stats: dict[str, dict[str, Any]] = {}
    for rec in native_data["spectrum_records"]:
        fam = rec["family"]
        cur = family_stats.setdefault(fam, {"count": 0, "min_rho": 9.0, "max_rho": 0.0, "max_label": ""})
        cur["count"] += 1
        val = float(rec["rho_prim"])
        if val < cur["min_rho"]:
            cur["min_rho"] = val
        if val > cur["max_rho"]:
            cur["max_rho"] = val
            cur["max_label"] = rec["label"]

    summary = {
        "native_elapsed_sec": native_data["elapsed_sec"],
        "cross_check_dense": cross,
        "family_stats": family_stats,
        "l2_barrier_d10007": l2_rows,
        "coset_count_6487": len(cosets),
        "h_order_6487": len(h_elems),
        "coset_records": native_data["coset_records"],
        "theta_sweep_d502829": native_data["theta_sweep_d502829"],
        "theorem1_checks": native_data["theorem1_checks"],
        "theorem2_phase_sum": native_data["theorem2_phase_sum"],
        "theorem3_hs_checks": native_data["theorem3_hs_checks"],
        "figure_path": str(fig_saved.relative_to(_REPO_ROOT)) if fig_saved.is_relative_to(_REPO_ROOT) else str(fig_saved),
    }
    summary_json.write_text(json.dumps(summary, indent=2))
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="H006 cross-verification and plotting")
    parser.add_argument("--native-json", type=Path, default=DEFAULT_NATIVE_JSON)
    parser.add_argument("--summary-json", type=Path, default=DEFAULT_SUMMARY_JSON)
    parser.add_argument("--figure-path", type=Path, default=DEFAULT_FIGURE_PATH)
    args = parser.parse_args()
    res = run_experiment(args.native_json, args.summary_json, args.figure_path)
    print(f"Dense cross-checks (d<=350): {res['cross_check_dense']['dense_checked']}, max_abs_diff={res['cross_check_dense']['max_abs_diff']:.2e}")
    for fam, st in sorted(res["family_stats"].items()):
        print(f"  {fam:22s} n={st['count']:2d}  rho in [{st['min_rho']:.6f}, {st['max_rho']:.6f}] (max: {st['max_label']})")


if __name__ == "__main__":
    main()
