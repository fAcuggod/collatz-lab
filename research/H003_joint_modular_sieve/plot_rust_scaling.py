"""Generate dark-mode 3-panel visualization for H003 scaled Rust results."""

from __future__ import annotations

import json
import math
from pathlib import Path
import sys

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
_SRC_DIR = _REPO_ROOT / "src"
if str(_SRC_DIR) not in sys.path:
    sys.path.insert(0, str(_SRC_DIR))

from collatz_lab.viz._style import (
    ACCENT_AMBER,
    ACCENT_CORAL,
    ACCENT_CYAN,
    ACCENT_EMERALD,
    BG_DARK,
    GRID_COLOR,
    PANEL_DARK,
    TEXT_MUTED,
    TEXT_PRIMARY,
    create_figure,
    save_figure,
    style_axes,
)

DEFAULT_JSON = _THIS_DIR / "native_results.json"
DEFAULT_OUT = _THIS_DIR / "figures" / "h003_rust_scaling.png"


def plot_rust_scaling(json_path: Path = DEFAULT_JSON, out_path: Path = DEFAULT_OUT) -> Path:
    data = json.loads(json_path.read_text(encoding="utf-8"))
    pre_rows = data["pre_results"]
    bin_rows = data["binary_results"]
    pareto_rows = data["extended_pareto"]
    bench_rows = data["benchmark"]

    fig, _ = create_figure((19.0, 6.0), dpi=180)
    ax1, ax2, ax3 = fig.subplots(1, 3)
    for ax in (ax1, ax2, ax3):
        style_axes(ax)
        ax.grid(True, color=GRID_COLOR, linewidth=0.5, alpha=0.45)

    # Panel 1: pre(r) for r = 0..20 (Plateau vs Active Drop + tail zoom inset)
    r_vals = [row["r"] for row in pre_rows]
    s_pct = [100.0 * int(row["surviving"]) / int(row["modulus"]) for row in pre_rows]
    act_r = [row["r"] for row in pre_rows if not row["is_plateau"]]
    act_y = [100.0 * int(row["surviving"]) / int(row["modulus"]) for row in pre_rows if not row["is_plateau"]]
    plat_r = [row["r"] for row in pre_rows if row["is_plateau"]]
    plat_y = [100.0 * int(row["surviving"]) / int(row["modulus"]) for row in pre_rows if row["is_plateau"]]

    ax1.plot(r_vals, s_pct, lw=1.8, color=ACCENT_AMBER, zorder=2)
    ax1.scatter(act_r, act_y, s=36, color=ACCENT_AMBER, marker="o", zorder=3, label="Active drop (a_max increases)")
    ax1.scatter(plat_r, plat_y, s=42, color=ACCENT_CYAN, marker="s", zorder=4, label="Plateau step (a_max unchanged, 0 new)")
    ax1.axhline(100.0 / 3.0, color=ACCENT_CORAL, ls="--", lw=1.3, label="Dead-leaf floor (33.33%)")
    ax1.set_title("1. Preimage Sieve pre(r) to r = 20 (3.49B classes)", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax1.set_xlabel("Ternary depth r (modulus 3^r)", color=TEXT_PRIMARY, fontsize=9)
    ax1.set_ylabel("Surviving fraction (%)", color=TEXT_PRIMARY, fontsize=9)
    ax1.set_xticks(range(0, max(r_vals) + 1, 2))
    ax1.set_ylim(28, 105)
    ax1.legend(loc="upper right", fontsize=7.2, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    ax_in = ax1.inset_axes([0.33, 0.42, 0.63, 0.35])
    style_axes(ax_in)
    ax_in.grid(True, color=GRID_COLOR, linewidth=0.4, alpha=0.4)
    tail = [row for row in pre_rows if row["r"] >= 4]
    ax_in.plot([r["r"] for r in tail], [100.0 * int(r["surviving"]) / int(r["modulus"]) for r in tail], lw=1.5, color=ACCENT_AMBER)
    ax_in.scatter([r["r"] for r in tail if r["is_plateau"]], [100.0 * int(r["surviving"]) / int(r["modulus"]) for r in tail if r["is_plateau"]], s=22, color=ACCENT_CYAN, marker="s", zorder=4)
    ax_in.set_title("Tail zoom (r = 4..20; 53.2273% at r=20)", color=TEXT_PRIMARY, fontsize=7.8, pad=3)
    ax_in.set_xticks(range(4, 21, 2))
    ax_in.set_ylim(53.0, 54.5)
    ax_in.tick_params(labelsize=6.8)

    # Panel 2: A(k) vs B(k) up to k = 24 + Extended Single-Modulus Pareto Frontier
    ks = [row["k"] for row in bin_rows]
    sa = [100.0 * row["a_surviving"] / row["modulus"] for row in bin_rows]
    sb = [100.0 * row["b_surviving"] / row["modulus"] for row in bin_rows]
    ax2.plot(ks, sa, marker="o", ms=3.5, lw=1.8, color=ACCENT_CYAN, label="A(k): pure descent mod 2^k")
    ax2.plot(ks, sb, marker="s", ms=3.5, lw=1.8, color=ACCENT_EMERALD, label="B(k): + free mod 2^k coalescence")

    px = [math.log2(int(pt["budget"])) for pt in pareto_rows]
    py = [100.0 * int(pt["surv_num"]) / int(pt["surv_den"]) for pt in pareto_rows]
    ax2.plot(px, py, color=ACCENT_AMBER, lw=1.7, ls="-", marker="D", ms=3.2, label="Extended {A,B,C,BC} Pareto (r* in {1,2})")
    ax2.annotate(
        f"BC(22,1): {py[-1]:.3f}%",
        xy=(px[-1], py[-1]),
        xytext=(-68, -14),
        textcoords="offset points",
        color=ACCENT_AMBER,
        fontsize=7.5,
    )
    ax2.annotate(
        f"B(24): {sb[-1]:.3f}%",
        xy=(ks[-1], sb[-1]),
        xytext=(-62, 16),
        textcoords="offset points",
        color=ACCENT_EMERALD,
        fontsize=7.5,
    )
    ax2.set_yscale("log")
    ax2.set_title("2. Binary Sieves (k <= 24) & Extended Pareto", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax2.set_xlabel("Effective bits log2(M) = k + r*log2(3)", color=TEXT_PRIMARY, fontsize=9)
    ax2.set_ylabel("Surviving fraction (%)", color=TEXT_PRIMARY, fontsize=9)
    ax2.set_xticks(range(2, 25, 2))
    ax2.legend(loc="lower left", fontsize=7.3, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel 3: Real CPU Wall-Clock Benchmark (100M integers)
    select_names = [
        "None (odd step check)",
        "BC_flat(14,1) dyn %49152",
        "BC_flat(14,1) const %49152",
        "A(16) [8 KB]",
        "A(20) [128 KB]",
        "B(16) [8 KB]",
        "B(20) [128 KB]",
        "B(20)+LA4 [128 KB]",
        "BC(16,2) dyn %9",
        "BC(16,2) const %9",
        "BC(16,7) const %2187",
        "BC(20,2) const %9",
    ]
    by_name = {row["name"]: row for row in bench_rows}
    chosen = [by_name[n] for n in select_names if n in by_name]
    y_pos = list(range(len(chosen)))
    sieve_ns = [r["sieve_only_ns_per_int"] for r in chosen]
    e2e_ns = [r["end_to_end_ns_per_int"] for r in chosen]
    labels = [r["name"] for r in chosen]

    h = 0.36
    ax3.barh([y + h / 2 for y in y_pos], e2e_ns, height=h, color=ACCENT_EMERALD, alpha=0.9, label="End-to-end verify (ns/int)")
    ax3.barh([y - h / 2 for y in y_pos], sieve_ns, height=h, color=ACCENT_CYAN, alpha=0.85, label="Sieve lookup only (ns/int)")
    for y, e_val in zip(y_pos, e2e_ns):
        ax3.text(e_val + 0.08, y + h / 2, f"{e_val:.2f}", va="center", color=TEXT_PRIMARY, fontsize=7.0)
    ax3.set_yticks(y_pos)
    ax3.set_yticklabels(labels, fontsize=7.4, color=TEXT_PRIMARY)
    ax3.invert_yaxis()
    ax3.set_xlim(0, max(e2e_ns) * 1.15)
    ax3.set_xlabel("Median CPU time (ns / integer, N = 100M)", color=TEXT_PRIMARY, fontsize=9)
    ax3.set_title("3. CPU Benchmark (Single-Thread Release)", color=TEXT_PRIMARY, fontsize=10.5, pad=8)
    ax3.legend(loc="lower right", fontsize=7.2, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    fig.subplots_adjust(wspace=0.33, left=0.045, right=0.985, top=0.90, bottom=0.12)
    return save_figure(fig, out_path)


if __name__ == "__main__":
    out = plot_rust_scaling()
    print(f"Saved {out}")
