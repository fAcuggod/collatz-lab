"""H004 exact Python reference oracle, cross-verifier against Rust MitM, and dark-mode plotter."""

from __future__ import annotations

import json
import math
from collections import Counter
from pathlib import Path
from typing import Any

from collatz_lab.viz._style import (
    ACCENT_AMBER,
    ACCENT_CYAN,
    ACCENT_EMERALD,
    ACCENT_CORAL,
    GRID_COLOR,
    PANEL_DARK,
    TEXT_MUTED,
    TEXT_PRIMARY,
    create_figure,
    save_figure,
    style_axes,
)

HERE = Path(__file__).resolve().parent
DEFAULT_JSON = HERE / "native_results.json"
DEFAULT_PNG = HERE / "figures" / "h004_mitm_and_affine_cycles.png"


def step_generalized_terras(n: int, a: int, c: int) -> int:
    """Apply one generalized accelerated Terras step T_{a, c}(n)."""
    if (n & 1) == 0:
        return n >> 1
    return (a * n + c) >> 1


def exact_upper_cf_pairs(a: int, max_k: int) -> list[tuple[int, int, str]]:
    """Generate exact upper convergents and semiconvergents of log2(a) via Stern-Brocot integers."""
    if a < 3 or a % 2 == 0:
        raise ValueError(f"Multiplier a={a} must be odd >= 3")
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    out: list[tuple[int, int, str]] = []
    for idx in range(48):
        is_upper = (idx & 1) == 1
        q_term = 0
        while True:
            nq = q_term + 1
            kc = nq * p_prev1 + p_prev2
            mc = nq * q_prev1 + q_prev2
            if kc > max_k and not is_upper:
                break
            if kc > 120:
                break
            holds = (1 << kc) > (a**mc) if is_upper else (1 << kc) < (a**mc)
            if holds:
                q_term = nq
            else:
                break
        if q_term == 0:
            break
        if is_upper:
            for t in range(1, q_term + 1):
                ks = t * p_prev1 + p_prev2
                ms = t * q_prev1 + q_prev2
                if ks > max_k:
                    break
                out.append((ks, ms, "convergent" if t == q_term else "semiconvergent"))
        kc = q_term * p_prev1 + p_prev2
        mc = q_term * q_prev1 + q_prev2
        if kc > max_k:
            break
        p_prev2, p_prev1 = p_prev1, kc
        q_prev2, q_prev1 = q_prev1, mc
    return out


def exact_upper_pairs(a: int, max_k: int) -> list[tuple[int, int, str, int]]:
    """Build sorted deduplicated catalog (k, m, pair_kind, D_a) for odd a >= 3 and k <= max_k."""
    pairs: dict[tuple[int, int], str] = {}
    for k, m, kind in exact_upper_cf_pairs(a, max_k):
        if m >= 1 and k <= max_k:
            pairs[(k, m)] = kind
    m = 1
    while True:
        k = (a**m).bit_length()
        if k > max_k:
            break
        pairs.setdefault((k, m), "minimal_upper")
        m += 1
    return [(k, m, pairs[(k, m)], (1 << k) - (a**m)) for k, m in sorted(pairs)]


def is_prime_64(n: int) -> bool:
    """Deterministic 64-bit Miller-Rabin primality test."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in small:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factor_exact_int(n: int) -> dict[int, int]:
    """Exact prime factorization using trial division + deterministic Pollard-rho."""
    if n < 1:
        raise ValueError("n must be >= 1")
    factors: dict[int, int] = {}
    d = 2
    while d <= 1000 and d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2

    def split(val: int) -> None:
        if val == 1:
            return
        if is_prime_64(val):
            factors[val] = factors.get(val, 0) + 1
            return
        for c in range(1, 500):
            x, y, g = 2, 2, 1
            while g == 1:
                x = (x * x + c) % val
                y = (y * y + c) % val
                y = (y * y + c) % val
                g = math.gcd(abs(x - y), val)
            if g < val:
                split(g)
                split(val // g)
                return
        raise RuntimeError(f"Failed to split composite {val}")

    if n > 1:
        split(n)
    return dict(sorted(factors.items()))


def divisors_int(n: int) -> list[int]:
    """Sorted list of all positive divisors of n."""
    divs = [1]
    for p, exp in factor_exact_int(n).items():
        cur = list(divs)
        pe = 1
        for _ in range(exp):
            pe *= p
            divs.extend(x * pe for x in cur)
    return sorted(divs)


def mobius(n: int) -> int:
    """Exact Mobius function mu(n)."""
    if n == 1:
        return 1
    pf = factor_exact_int(n)
    if any(e > 1 for e in pf.values()):
        return 0
    return 1 if len(pf) % 2 == 0 else -1


def compute_ca(mask: int, k: int, m: int, a: int) -> int:
    """Exact affine numerator C_a(v) from bitmask `mask` of length k and weight m."""
    total = 0
    pow_a = a ** (m - 1) if m > 0 else 1
    for i in range(k):
        if (mask >> i) & 1:
            total += pow_a * (1 << i)
            pow_a //= a
    return total


def brute_force_count_zero(k: int, m: int, a: int, d: int) -> int:
    """Exhaustive ground-truth count N_0^{(a)}(k, m; d) for small k."""
    if d == 1:
        return math.comb(k, m)
    if m == 0 or m > k:
        return 1 if m == 0 else 0
    cnt = 0
    for mask in range(1 << k):
        if mask.bit_count() == m and compute_ca(mask, k, m, a) % d == 0:
            cnt += 1
    return cnt


def _gen_half_residues(
    rem: int,
    max_pos: int,
    picked: int,
    acc: int,
    d: int,
    terms: list[list[int]],
    out: list[int],
) -> None:
    if rem == 0:
        out.append(acc)
        return
    row = terms[picked]
    np = picked + 1
    for pos in range(rem - 1, max_pos):
        _gen_half_residues(rem - 1, pos, np, (acc + row[pos]) % d, d, terms, out)


def mitm_count_zero(k: int, m: int, a: int, d: int, *, pin_v0: bool = True) -> int:
    """Exact Python Meet-in-the-Middle count N_0^{(a)}(k, m; d) with runtime guards."""
    if a < 3 or a % 2 == 0:
        raise ValueError(f"a={a} must be odd >= 3")
    if d < 1:
        raise ValueError("d must be >= 1")
    if d == 1:
        return math.comb(k, m)
    if m == 0 or m > k:
        return 1 if m == 0 else 0
    if d % 2 == 0 or math.gcd(d, a) != 1:
        raise ValueError(f"d={d} must be coprime to 2*a={2 * a}")
    denom = abs((1 << k) - (a**m))
    if pin_v0 and denom % d != 0:
        raise ValueError(f"pin_v0=True requires d={d} | |2^{k} - {a}^{m}|")

    if pin_v0:
        k_rem, m_rem, shift_base = k - 1, m - 1, 1
        root_l = pow(a, m - 1, d)
    else:
        k_rem, m_rem, shift_base = k, m, 0
        root_l = 0

    k1 = k_rem // 2
    k2 = k_rem - k1
    min_m1 = max(0, m_rem - k2)
    max_m1 = min(m_rem, k1)
    pow2 = [pow(2, i, d) for i in range(k + 2)]
    powa = [pow(a, i, d) for i in range(m + 2)]

    hits = 0
    for m1 in range(min_m1, max_m1 + 1):
        m2 = m_rem - m1
        terms_l = [
            [(powa[m2 + p] * pow2[shift_base + pos]) % d for pos in range(k1)]
            for p in range(m1)
        ]
        terms_r = [
            [(-powa[p] * pow2[shift_base + k1 + pos]) % d for pos in range(k2)]
            for p in range(m2)
        ]
        left_vals: list[int] = []
        right_vals: list[int] = []
        _gen_half_residues(m1, k1, 0, root_l, d, terms_l, left_vals)
        _gen_half_residues(m2, k2, 0, 0, d, terms_r, right_vals)
        if len(left_vals) <= len(right_vals):
            freq = Counter(left_vals)
            hits += sum(freq.get(rv, 0) for rv in right_vals)
        else:
            freq = Counter(right_vals)
            hits += sum(freq.get(lv, 0) for lv in left_vals)

    if pin_v0:
        num = k * hits
        assert num % m == 0, f"Orbit symmetry invariant violated: m={m} does not divide {num}"
        return num // m
    return hits


def double_primitive_count(k: int, m: int, a: int, c: int) -> dict[str, Any]:
    """Exact commuting double-primitivity count for generalized map T_{a, c}."""
    if a < 3 or a % 2 == 0 or c < 1 or c % 2 == 0 or math.gcd(a, c) != 1:
        raise ValueError("Invalid (a, c)")
    denom = (1 << k) - (a**m)
    d_eff = denom // math.gcd(denom, c)
    c_divides_d = denom % c == 0

    total_n0 = mitm_count_zero(k, m, a, d_eff, pin_v0=True)
    r_divs = divisors_int(math.gcd(k, m))

    period_prim = 0
    for r in r_divs:
        mu_r = mobius(r)
        if mu_r == 0:
            continue
        kr, mr = k // r, m // r
        dr = (1 << kr) - (a**mr)
        dr_eff = dr // math.gcd(dr, c)
        period_prim += mu_r * mitm_count_zero(kr, mr, a, dr_eff, pin_v0=True)

    scale_prim = 0
    double_prim = 0
    if c_divides_d:
        c_divs = divisors_int(c)
        for q in c_divs:
            mu_q = mobius(q)
            if mu_q == 0:
                continue
            scale_prim += mu_q * mitm_count_zero(k, m, a, q * d_eff, pin_v0=True)
            for r in r_divs:
                mu_r = mobius(r)
                if mu_r == 0:
                    continue
                kr, mr = k // r, m // r
                dr = (1 << kr) - (a**mr)
                if dr % c != 0:
                    continue
                double_prim += mu_q * mu_r * mitm_count_zero(kr, mr, a, q * (dr // c), pin_v0=True)

    return {
        "denominator": denom,
        "d_eff": d_eff,
        "c_divides_d": c_divides_d,
        "total_n0": total_n0,
        "scale_primitive_n0": scale_prim,
        "period_primitive_n0": period_prim,
        "double_primitive_n0": double_prim,
    }


def replay_cycle_witness(n_min: int, parity_bits: int, k: int, a: int, c: int) -> tuple[bool, int]:
    """Replay k generalized Terras steps from n_min checking exact bit parity, minimality, and closure."""
    cur = n_min
    min_seen = cur
    for i in range(k):
        bit = (parity_bits >> i) & 1
        if (cur & 1) != bit:
            return False, -1
        if cur < min_seen:
            min_seen = cur
        cur = step_generalized_terras(cur, a, c)
    if cur != n_min or min_seen != n_min:
        return False, -1
    # Determine exact minimal period dividing k
    for r in range(1, k + 1):
        if k % r == 0:
            chunk = parity_bits & ((1 << r) - 1)
            if all(((parity_bits >> (j * r)) & ((1 << r) - 1)) == chunk for j in range(1, k // r)):
                return True, r
    return True, k


def verify_rust_results(json_path: Path = DEFAULT_JSON) -> dict[str, int]:
    """Independently verify Rust native_results.json counts and replay all cycle witnesses."""
    data = json.loads(json_path.read_text(encoding="utf-8"))
    replayed_witnesses = 0
    checked_mitm = 0
    checked_valves = 0
    checked_gen = 0
    checked_pairs = 0

    # Verify exact upper pair catalogs for a in {3, 5, 7}
    for a_val in (3, 5, 7):
        py_pairs = [(k, m, kind, D) for k, m, kind, D in exact_upper_pairs(a_val, data["max_k"])]
        rust_pairs = [
            (p["k"], p["m"], p["pair_kind"], int(p["denominator"]))
            for p in data["pairs_by_a"]
            if p["a"] == a_val
        ]
        assert py_pairs == rust_pairs, f"Catalog mismatch for a={a_val}"
        checked_pairs += len(py_pairs)

    for row in data["mitm_a3_scans"]:
        k, m, d = row["k"], row["m"], int(row["d"])
        rust_n0 = int(row["n0"])
        if k <= 35:
            py_n0 = mitm_count_zero(k, m, 3, d, pin_v0=True)
            assert py_n0 == rust_n0, f"MitM mismatch ({k},{m}) d={d}: rust={rust_n0} py={py_n0}"
            checked_mitm += 1

    for v in data["valves_3n_plus_c"]:
        k, m, c = v["k"], v["m"], int(v["c"])
        tot = int(v["total_n0"])
        sc = int(v["scale_primitive_n0"])
        per = int(v["period_primitive_n0"])
        dbl = int(v["double_primitive_n0"])
        assert dbl <= per <= tot and dbl <= sc <= tot
        expected_cls = (
            "Obstructed" if tot == 0 else ("RepetitionMirage" if dbl == 0 else "PrimitiveUnlocked")
        )
        assert v["classification"] == expected_cls
        for w in v["sample_witnesses"]:
            ok, min_p = replay_cycle_witness(int(w["n_min"]), int(w["parity_bits"]), w["k"], w["a"], w["c"])
            assert ok and min_p == w["minimal_period"], f"Witness replay failed: {w}"
            assert (math.gcd(int(w["n_min"]), w["c"]) == 1) == w["scale_primitive"]
            replayed_witnesses += 1
        if k <= 26:
            py_pr = double_primitive_count(k, m, 3, c)
            assert py_pr["total_n0"] == tot
            assert py_pr["scale_primitive_n0"] == sc
            assert py_pr["period_primitive_n0"] == per
            assert py_pr["double_primitive_n0"] == dbl
            checked_valves += 1

    for g in data["generalized_full"]:
        a, k, m = g["a"], g["k"], g["m"]
        for w in g["sample_witnesses"]:
            ok, min_p = replay_cycle_witness(int(w["n_min"]), int(w["parity_bits"]), w["k"], w["a"], w["c"])
            assert ok and min_p == w["minimal_period"], f"Gen witness replay failed: {w}"
            replayed_witnesses += 1
        if k <= 35:
            py_pr = double_primitive_count(k, m, a, 1)
            assert py_pr["total_n0"] == int(g["total_n0"])
            assert py_pr["period_primitive_n0"] == int(g["period_primitive_n0"])
            checked_gen += 1

    for r in data.get("generalized_dense_divisors", []):
        if r["k"] <= 35:
            py_n0 = mitm_count_zero(r["k"], r["m"], r["a"], int(r["d"]), pin_v0=True)
            assert py_n0 == int(r["n0"])
            checked_mitm += 1

    return {
        "checked_pairs": checked_pairs,
        "checked_mitm": checked_mitm,
        "checked_valves": checked_valves,
        "checked_gen": checked_gen,
        "replayed_witnesses": replayed_witnesses,
    }


def binary_entropy(p: float) -> float:
    return -(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p))


def render_figure(json_path: Path = DEFAULT_JSON, output_path: Path = DEFAULT_PNG) -> Path:
    """Render 3-panel dark-mode summary figure from H004 Rust MitM JSON."""
    data = json.loads(json_path.read_text(encoding="utf-8"))
    fig, axes = create_figure((15.8, 5.1), dpi=180)
    ax1, ax2, ax3 = fig.subplots(1, 3)
    for ax in (ax1, ax2, ax3):
        style_axes(ax)
        ax.grid(True, color=GRID_COLOR, linestyle=":", linewidth=0.6, alpha=0.7)

    # Panel 1: a = 3 MitM reach beyond d = 10^6 (k <= 53)
    scans = [r for r in data["mitm_a3_scans"] if int(r["d"]) > 1]
    surv = [r for r in scans if not r["obstructed"]]
    obs_p = [r for r in scans if r["obstructed"] and r["is_prime_d"] and not r["full_d"]]
    obs_comp = [r for r in scans if r["obstructed"] and not r["full_d"] and not r["is_prime_d"]]
    obs_full = [r for r in scans if r["obstructed"] and r["full_d"]]

    ax1.scatter(
        [r["k"] for r in surv],
        [math.log10(int(r["d"])) for r in surv],
        s=28,
        color=ACCENT_CYAN,
        alpha=0.75,
        label=f"N_0 > 0 survivors (n={len(surv)})",
    )
    ax1.scatter(
        [r["k"] for r in obs_full],
        [math.log10(int(r["d"])) for r in obs_full],
        s=50,
        color=ACCENT_CORAL,
        edgecolors=TEXT_PRIMARY,
        lw=0.6,
        zorder=5,
        label=f"Full D_3 obstructed (n={len(obs_full)})",
    )
    if obs_comp:
        ax1.scatter(
            [r["k"] for r in obs_comp],
            [math.log10(int(r["d"])) for r in obs_comp],
            s=58,
            marker="^",
            color=ACCENT_EMERALD,
            edgecolors=TEXT_PRIMARY,
            lw=0.6,
            zorder=5,
            label=f"Proper composite obs. (n={len(obs_comp)})",
        )
    ax1.scatter(
        [r["k"] for r in obs_p],
        [math.log10(int(r["d"])) for r in obs_p],
        s=72,
        marker="D",
        color=ACCENT_AMBER,
        edgecolors=TEXT_PRIMARY,
        lw=0.6,
        zorder=6,
        label=f"Proper prime obs. (n={len(obs_p)})",
    )
    ax1.axhline(6.0, color=TEXT_MUTED, ls="--", lw=1.1, label="H002 DP ceiling (d=10^6)")

    # Highlight notable primes > 10^6 (new obstructions vs dense survivors)
    highlights = [
        (35, 425525537, (-78, -2), ACCENT_AMBER),
        (51, 5462734586759, (6, -4), ACCENT_AMBER),
        (53, 118901334075361, (6, -3), ACCENT_AMBER),
        (46, 44110909, (6, -3), ACCENT_CYAN),
        (50, 5581410661, (6, 2), ACCENT_CYAN),
    ]
    scan_map = {(r["k"], int(r["d"])): r for r in scans}
    for k_h, d_h, off, col in highlights:
        if (k_h, d_h) in scan_map:
            ax1.annotate(
                f"({k_h}) {d_h:,}",
                xy=(k_h, math.log10(d_h)),
                xytext=off,
                textcoords="offset points",
                color=col,
                fontsize=6.9,
            )

    ax1.set_title("1. Modulus-Independent MitM (a = 3, k <= 53)", color=TEXT_PRIMARY, fontsize=10.2, pad=8)
    ax1.set_xlabel("Parity vector length k", color=TEXT_PRIMARY, fontsize=9)
    ax1.set_ylabel("log10(modulus d)", color=TEXT_PRIMARY, fontsize=9)
    ax1.set_xlim(0, 72)
    ax1.legend(loc="lower right", fontsize=6.9, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel 2: 3n + c Valve classification
    valves = data["valves_3n_plus_c"]
    cls_styles = [
        ("Obstructed", ACCENT_CORAL, "o", 26),
        ("RepetitionMirage", ACCENT_AMBER, "D", 44),
        ("PrimitiveUnlocked", ACCENT_EMERALD, "^", 44),
    ]
    for cls, col, mk, sz in cls_styles:
        pts = [v for v in valves if v["classification"] == cls]
        if pts:
            ax2.scatter(
                [v["k"] for v in pts],
                [math.log10(int(v["c"])) for v in pts],
                s=sz,
                marker=mk,
                color=col,
                alpha=0.85,
                edgecolors=TEXT_PRIMARY if cls != "Obstructed" else "none",
                lw=0.4,
                label=f"{cls} (n={len(pts)})",
            )
    ax2.set_title("2. 3n + c Modular Valves (c | D_3, k <= 31)", color=TEXT_PRIMARY, fontsize=10.2, pad=8)
    ax2.set_xlabel("Parity vector length k", color=TEXT_PRIMARY, fontsize=9)
    ax2.set_ylabel("log10(offset c)", color=TEXT_PRIMARY, fontsize=9)
    ax2.legend(loc="upper left", fontsize=7.0, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel 3: Generalized T_{a, 1} density & primitive cycle discovery (a in {3, 5, 7})
    ks_curve = list(range(2, 54))
    a_cfg = [
        (3, ACCENT_CYAN, "o", "3n + 1"),
        (5, ACCENT_AMBER, "s", "5n + 1"),
        (7, ACCENT_EMERALD, "^", "7n + 1"),
    ]
    for a_val, col, mk, lbl in a_cfg:
        h_val = binary_entropy(1.0 / math.log2(a_val))
        curve = [2.0 ** ((h_val - 1.0) * kv) / max(kv, 1) for kv in ks_curve]
        ax3.plot(ks_curve, curve, color=col, ls="--", lw=1.0, alpha=0.55)

        rows = [g for g in data["generalized_full"] if g["a"] == a_val]
        non_prim = [g for g in rows if int(g["period_primitive_n0"]) == 0]
        prim = [g for g in rows if int(g["period_primitive_n0"]) > 0]

        ax3.scatter(
            [g["k"] for g in non_prim],
            [max(g["density"], 1e-6) for g in non_prim],
            s=28,
            marker=mk,
            color=col,
            alpha=0.45,
            label=f"{lbl} (H={h_val:.3f})",
        )
        if prim:
            ax3.scatter(
                [g["k"] for g in prim],
                [max(g["density"], 1e-6) for g in prim],
                s=95,
                marker="*",
                color=col,
                edgecolors=TEXT_PRIMARY,
                lw=0.6,
                zorder=7,
                label=f"{lbl} primitive cycle (n={len(prim)})",
            )
            for g in prim:
                mins = sorted({w["n_min"] for w in g["sample_witnesses"] if w["minimal_period"] == g["k"]}, key=int)[:3]
                ax3.annotate(
                    f"({g['k']},{g['m']}) n={','.join(mins)}",
                    xy=(g["k"], g["density"]),
                    xytext=(6, 4 if a_val != 7 else -10),
                    textcoords="offset points",
                    color=col,
                    fontsize=7.0,
                )

    ax3.axhline(1e-2, color=ACCENT_CORAL, ls=":", lw=1.0, label="Falsification lambda = 1e-2")
    ax3.set_yscale("log")
    ax3.set_title("3. Entropy Slope vs. Primitive Cycles (a in {3,5,7})", color=TEXT_PRIMARY, fontsize=10.2, pad=8)
    ax3.set_xlabel("Parity vector length k", color=TEXT_PRIMARY, fontsize=9)
    ax3.set_ylabel("Density binom(k, m) / (k * D_a)", color=TEXT_PRIMARY, fontsize=9)
    ax3.legend(loc="lower left", fontsize=6.6, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    fig.tight_layout()
    return save_figure(fig, output_path)


def main() -> None:
    if not DEFAULT_JSON.exists():
        raise FileNotFoundError(f"Missing {DEFAULT_JSON}; run native Rust binary h004-mitm first.")
    stats = verify_rust_results(DEFAULT_JSON)
    print("Python independent cross-verification summary:", stats)
    out = render_figure(DEFAULT_JSON, DEFAULT_PNG)
    print(f"Saved {out}")


if __name__ == "__main__":
    main()
