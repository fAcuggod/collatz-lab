"""H002: Exact modular cycle obstructions, spectral decay, and CRT independence.

Reuses the exact-arithmetic primitives of ``collatz_lab`` to:
1. Validate a 3-way equivalence (brute-force enumeration == exact O(k*m*d) DP ==
   exact affine-operator trace) plus cyclic divisibility k | N_0(k, m; d) when
   gcd(k, m) = 1 and H_d = <2, 3>-coset invariance (Track 1).
2. Catalog exact single-prime cycle obstructions N_0(k, m; p) = 0 and measure
   exponential decay of relative deviations delta(k, m; p) against the saddle-point
   spectral radius rho(M_theta|_{V_0}) up to k <= 120 (Track 2 / H002-a).
3. Measure exact composite CRT ratios R = N_0(p1*p2) * C(k,m) / (N_0(p1) * N_0(p2))
   in fractions.Fraction to separate genuine composite CRT obstructions from
   asymptotic prime independence (Track 3 / H002-b).
"""

from __future__ import annotations

import argparse
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import math
from pathlib import Path
import sys
import time
from typing import Any, Literal

_REPO_ROOT = Path(__file__).resolve().parents[2]
_SRC_DIR = _REPO_ROOT / "src"
if str(_SRC_DIR) not in sys.path:
    sys.path.insert(0, str(_SRC_DIR))

from collatz_lab.cycles.convergents import continued_fraction_log2_3  # noqa: E402
from collatz_lab.parity.vectors import compute_c  # noqa: E402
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

PairKind = Literal["convergent", "semiconvergent", "minimal_upper"]
FIXED_DECAY_PRIMES: tuple[int, ...] = (5, 7, 11, 13, 19, 23, 29)
DEFAULT_MAX_M: int = 41
DEFAULT_MAX_D: int = 3_000
DEFAULT_FIXED_MAX_K: int = 120
DEFAULT_FIGURE_PATH: Path = (
    Path(__file__).resolve().parent / "figures" / "h002_modular_spectrum.png"
)

# Deterministic Miller-Rabin bases proven exact for all integers < 2^64.
_MR_BASES_64: tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


# ---------------------------------------------------------------------------
# Exact Pair Generators & Integer Factorization
# ---------------------------------------------------------------------------


def minimal_upper_k(m: int) -> int:
    """Return the exact smallest integer k such that 2^k > 3^m (no floats).

    Since 3^m is never a power of 2 for m >= 1, 2^{b-1} < 3^m < 2^b where
    b = (3^m).bit_length().
    """
    if m < 1:
        raise ValueError(f"odd count m must be >= 1, got {m}.")
    return (3**m).bit_length()


def upper_cf_pairs(
    max_k: int,
) -> list[tuple[int, int, Literal["convergent", "semiconvergent"]]]:
    """Return all upper CF convergents and semiconvergents (k, m) with 1 <= k <= max_k."""
    if max_k < 2:
        raise ValueError(f"max_k must be >= 2, got {max_k}.")

    coeffs = continued_fraction_log2_3(terms=max(40, max_k.bit_length() * 4 + 10))
    pairs: list[tuple[int, int, Literal["convergent", "semiconvergent"]]] = []

    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0

    for idx, a in enumerate(coeffs):
        if idx >= 1 and (idx & 1 == 1):
            for j in range(1, a + 1):
                k = j * p_prev1 + p_prev2
                m = j * q_prev1 + q_prev2
                if k > max_k:
                    return pairs
                if (1 << k) > 3**m:
                    kind: Literal["convergent", "semiconvergent"] = (
                        "convergent" if j == a else "semiconvergent"
                    )
                    pairs.append((k, m, kind))

        k_conv = a * p_prev1 + p_prev2
        m_conv = a * q_prev1 + q_prev2
        p_prev2, p_prev1 = p_prev1, k_conv
        q_prev2, q_prev1 = q_prev1, m_conv
        if k_conv > max_k and (idx & 1 == 0):
            break

    return pairs


def is_prime_exact_64(n: int) -> bool:
    """Deterministic primality test for integers 0 <= n < 2^64."""
    if n < 0 or n >= (1 << 64):
        raise ValueError(f"is_prime_exact_64 requires 0 <= n < 2^64, got {n}.")
    if n < 2:
        return False
    for p in _MR_BASES_64:
        if n == p:
            return True
        if n % p == 0:
            return False

    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1

    for a in _MR_BASES_64:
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


def trial_prime_factors(n: int, max_prime: int) -> tuple[list[tuple[int, int]], int]:
    """Return ([(p, exp), ...], cofactor) for all prime factors p <= max_prime of n."""
    if n < 1:
        raise ValueError(f"Expected positive integer n, got {n}.")
    if max_prime < 2:
        raise ValueError(f"max_prime must be >= 2, got {max_prime}.")

    factors: list[tuple[int, int]] = []
    rem = n

    if (rem & 1) == 0:
        exp = 0
        while (rem & 1) == 0:
            rem >>= 1
            exp += 1
        factors.append((2, exp))

    d = 3
    while d <= max_prime and d * d <= rem:
        if rem % d == 0:
            exp = 0
            while rem % d == 0:
                rem //= d
                exp += 1
            factors.append((d, exp))
        d += 2

    if rem > 1 and rem <= max_prime:
        factors.append((rem, 1))
        rem = 1

    return factors, rem


# ---------------------------------------------------------------------------
# Track 1: Exact DP, Brute Force, Trace Identity & Coset Invariance
# ---------------------------------------------------------------------------


def count_residues_mod_d(k: int, m: int, d: int) -> list[int]:
    """Count exact weight-m parity vectors in {0,1}^k by C(v) mod d in O(k*m*d)."""
    if k < 1:
        raise ValueError(f"k must be >= 1, got {k}.")
    if m < 0 or m > k:
        raise ValueError(f"m must satisfy 0 <= m <= k ({k}), got {m}.")
    if d < 1 or math.gcd(d, 6) != 1:
        raise ValueError(f"d must be positive and coprime to 6, got {d}.")

    if d == 1:
        return [math.comb(k, m)]

    dp: list[list[int]] = [[0] * d for _ in range(m + 1)]
    dp[0][0] = 1
    mul3 = [(3 * r) % d for r in range(d)]
    w_i = 1 % d

    for i in range(k):
        lo = max(0, m - (k - i))
        hi = min(i, m - 1)
        if lo <= hi:
            trans = [x + w_i - d if x + w_i >= d else x + w_i for x in mul3]
            for j in range(hi, lo - 1, -1):
                src = dp[j]
                dst = dp[j + 1]
                for r, val in enumerate(src):
                    if val:
                        dst[trans[r]] += val
        w_i = (w_i << 1) % d

    return dp[m]


def brute_force_residues_mod_d(k: int, m: int, d: int) -> list[int]:
    """Enumerate all C(k, m) parity vectors directly using collatz_lab.compute_c."""
    if k < 1 or m < 0 or m > k or d < 1:
        raise ValueError(f"Invalid parameters (k={k}, m={m}, d={d}).")
    counts = [0] * d
    for ones_positions in combinations(range(k), m):
        vec = [0] * k
        for pos in ones_positions:
            vec[pos] = 1
        counts[compute_c(vec) % d] += 1
    return counts


def trace_zero_count_mod_d(k: int, m: int, d: int) -> tuple[int, bool]:
    """Compute (sum_diag // d, all_diag_equal) via the affine transfer operator mod d.

    When d | (2^k - 3^m), F_v(x) = x + 2^{-k} C(v) mod d, so every diagonal
    entry equals N_0(k, m; d) and ``all_diag_equal`` is True.
    """
    if k < 1 or m < 0 or m > k or d < 1 or math.gcd(d, 6) != 1:
        raise ValueError(f"Invalid parameters (k={k}, m={m}, d={d}).")

    inv2 = pow(2, -1, d)
    a0 = [(x * inv2) % d for x in range(d)]
    a1 = [((3 * x + 1) * inv2) % d for x in range(d)]
    diag: list[int] = []

    for start in range(d):
        cur = [[0] * d for _ in range(m + 1)]
        cur[0][start] = 1
        for i in range(k):
            rem = k - 1 - i
            lo_next = max(0, m - rem)
            hi_cur = min(i, m)
            nxt = [[0] * d for _ in range(m + 1)]
            for j in range(max(0, lo_next - 1), hi_cur + 1):
                row = cur[j]
                if not any(row):
                    continue
                if j >= lo_next:
                    dst0 = nxt[j]
                    for x, val in enumerate(row):
                        if val:
                            dst0[a0[x]] += val
                if j < m and (j + 1) >= lo_next:
                    dst1 = nxt[j + 1]
                    for x, val in enumerate(row):
                        if val:
                            dst1[a1[x]] += val
            cur = nxt
        diag.append(cur[m][start])

    all_equal = all(val == diag[0] for val in diag)
    return sum(diag) // d, all_equal


def verify_coset_invariance(k: int, m: int, d: int) -> bool:
    """Exhaustively check cyclic zero-invariance and <2,3>-coset invariance of C(v) mod d."""
    if d < 1 or math.gcd(d, 6) != 1 or ((1 << k) - 3**m) % d != 0:
        raise ValueError(f"Requires d | (2^k - 3^m) with gcd(d, 6) = 1, got ({k}, {m}, {d}).")

    subgroup: set[int] = set()
    frontier = [1 % d]
    while frontier:
        cur = frontier.pop()
        if cur in subgroup:
            continue
        subgroup.add(cur)
        frontier.append((2 * cur) % d)
        frontier.append((3 * cur) % d)

    for ones_positions in combinations(range(k), m):
        vec = [0] * k
        for pos in ones_positions:
            vec[pos] = 1
        rot = vec[1:] + vec[:1]
        c_v = compute_c(vec) % d
        c_r = compute_c(rot) % d
        if (c_v == 0) != (c_r == 0):
            return False
        if c_v != 0:
            inv_v = pow(c_v, -1, d) if math.gcd(c_v, d) == 1 else None
            if inv_v is not None:
                if (c_r * inv_v) % d not in subgroup:
                    return False
            else:
                if not any((c_v * h) % d == c_r for h in subgroup):
                    return False
    return True


@dataclass(frozen=True, slots=True)
class Track1Validation:
    """Summary of Track 1 3-way validation and coset invariance checks."""

    cross_checked_cases: int
    trace_checked_cases: int
    coset_checked_cases: int
    negative_cycle_11_7_n0: int
    classic_8_5_n0: int
    all_passed: bool


def run_track1_validation() -> Track1Validation:
    """Validate DP against brute force, affine trace, negative cycle, and coset invariance."""
    bf_dp_cases: list[tuple[int, int, int, bool]] = [
        (4, 2, 7, True),
        (5, 3, 5, True),
        (7, 4, 47, True),
        (8, 5, 13, True),
        (10, 6, 5, True),
        (10, 6, 59, False),
        (11, 7, 139, False),  # negative cycle n = -17
        (12, 7, 23, True),
        (12, 7, 83, False),
        (13, 8, 7, True),
        (13, 8, 233, False),
    ]
    trace_checked = 0
    neg_n0 = -1
    classic_n0 = -1

    for k, m, d, check_trace in bf_dp_cases:
        dp_counts = count_residues_mod_d(k, m, d)
        bf_counts = brute_force_residues_mod_d(k, m, d)
        if dp_counts != bf_counts or sum(dp_counts) != math.comb(k, m):
            raise AssertionError(f"DP/BF mismatch at ({k}, {m}, {d}).")
        if math.gcd(k, m) == 1 and dp_counts[0] % k != 0:
            raise AssertionError(f"Cyclic divisibility failed at ({k}, {m}, {d}).")
        if check_trace:
            tr_n0, all_eq = trace_zero_count_mod_d(k, m, d)
            if not all_eq or tr_n0 != dp_counts[0]:
                raise AssertionError(f"Trace mismatch at ({k}, {m}, {d}).")
            trace_checked += 1
        if (k, m, d) == (11, 7, 139):
            neg_n0 = dp_counts[0]
        if (k, m, d) == (8, 5, 13):
            classic_n0 = dp_counts[0]

    coset_cases = [(4, 2, 7), (5, 3, 5), (7, 4, 47), (8, 5, 13), (10, 6, 5), (11, 7, 139)]
    for k, m, d in coset_cases:
        if not verify_coset_invariance(k, m, d):
            raise AssertionError(f"Coset invariance failed at ({k}, {m}, {d}).")

    return Track1Validation(
        cross_checked_cases=len(bf_dp_cases),
        trace_checked_cases=trace_checked,
        coset_checked_cases=len(coset_cases),
        negative_cycle_11_7_n0=neg_n0,
        classic_8_5_n0=classic_n0,
        all_passed=(neg_n0 >= 11 and neg_n0 % 11 == 0 and classic_n0 == 0),
    )


# ---------------------------------------------------------------------------
# Track 2 & Track 3: Single-Prime Catalog, Spectral Decay, and CRT Tests
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class SinglePrimeObservation:
    """Exact DP result for (k, m) modulo a prime factor p | (2^k - 3^m)."""

    k: int
    m: int
    pair_kind: PairKind
    prime: int
    is_full_d: bool
    gcd_km: int
    total_vectors: int
    n0: int
    expected: Fraction
    rel_dev: float
    density_ratio: float
    is_obstruction: bool


@dataclass(frozen=True, slots=True)
class FixedPrimeDecayPoint:
    """Exact deviation delta(k, m; p) along a fixed-prime relation lattice."""

    prime: int
    k: int
    m: int
    is_minimal: bool
    total_vectors: int
    n0: int
    rel_dev: float


@dataclass(frozen=True, slots=True)
class CompositeCrtObservation:
    """Exact composite CRT test for d = p1 * p2 | (2^k - 3^m)."""

    k: int
    m: int
    pair_kind: PairKind
    p1: int
    p2: int
    d: int
    is_full_d: bool
    total_vectors: int
    n0_1: int
    n0_2: int
    n0_12: int
    crt_ratio: Fraction | None
    abs_r_minus_1: float | None
    density_ratio: float
    category: Literal[
        "single_prime_obstruction",
        "crt_composite_obstruction",
        "surviving",
    ]


def spectral_radii_v0(
    p: int, theta: float, *, cauchy_grid: int = 180
) -> tuple[float, float]:
    """Compute (rho_saddle, rho_cauchy) on the mean-zero subspace V_0 mod p."""
    import numpy as np

    if p < 5 or math.gcd(p, 6) != 1:
        raise ValueError(f"Expected prime p >= 5 coprime to 6, got {p}.")
    if not (0.0 < theta < 1.0):
        raise ValueError(f"theta must lie in (0, 1), got {theta}.")

    inv2 = pow(2, -1, p)
    p0 = np.zeros((p, p), dtype=np.float64)
    p1 = np.zeros((p, p), dtype=np.float64)
    for x in range(p):
        p0[(x * inv2) % p, x] = 1.0
        p1[((3 * x + 1) * inv2) % p, x] = 1.0

    # Build explicit (p, p-1) orthonormal basis Q of V_0 = {x : sum(x) == 0}.
    raw_basis = np.zeros((p, p - 1), dtype=np.float64)
    raw_basis[0, :] = 1.0
    for j in range(p - 1):
        raw_basis[j + 1, j] = -1.0
    q_basis, _ = np.linalg.qr(raw_basis)

    p0_v0 = q_basis.T @ p0 @ q_basis
    p1_v0 = q_basis.T @ p1 @ q_basis

    m_theta = (1.0 - theta) * p0_v0 + theta * p1_v0
    rho_saddle = float(np.max(np.abs(np.linalg.eigvals(m_theta))))

    z0 = theta / (1.0 - theta)
    inv_norm = 1.0 - theta
    rho_cauchy = 0.0
    for idx in range(cauchy_grid):
        phi = 2.0 * math.pi * idx / cauchy_grid
        m_phi = (p0_v0 + (z0 * np.exp(1j * phi)) * p1_v0) * inv_norm
        spec = float(np.max(np.abs(np.linalg.eigvals(m_phi))))
        if spec > rho_cauchy:
            rho_cauchy = spec

    return rho_saddle, rho_cauchy


def _exact_rel_dev(n0: int, d: int, total: int) -> float:
    """Compute |n0 - total/d| / (total/d) = |n0*d - total| / total safely for huge ints."""
    diff = abs(n0 * d - total)
    if diff == 0:
        return 0.0
    if total.bit_length() < 900 and diff.bit_length() < 900:
        return diff / total
    db = diff.bit_length()
    tb = total.bit_length()
    exp = db - tb
    if exp < -1075:
        return 0.0
    if exp > 1020:
        return float("inf")
    d_top = (diff >> (db - 64)) if db > 64 else (diff << (64 - db))
    t_top = (total >> (tb - 64)) if tb > 64 else (total << (64 - tb))
    return math.ldexp(d_top / t_top, exp)


def _build_pair_catalog(max_m: int, max_cf_k: int) -> list[tuple[int, int, PairKind]]:
    """Combine CF upper convergents/semiconvergents with minimal upper pairs m <= max_m."""
    tag_priority: dict[PairKind, int] = {
        "convergent": 3,
        "semiconvergent": 2,
        "minimal_upper": 1,
    }
    catalog: dict[tuple[int, int], PairKind] = {}
    for m in range(2, max_m + 1):
        k = minimal_upper_k(m)
        catalog[(k, m)] = "minimal_upper"
    for k, m, kind in upper_cf_pairs(max_cf_k):
        if m >= 2:
            existing = catalog.get((k, m))
            if existing is None or tag_priority[kind] > tag_priority[existing]:
                catalog[(k, m)] = kind
    return [(k, m, catalog[(k, m)]) for k, m in sorted(catalog)]


def run_track2_and_track3(
    *,
    max_m: int = DEFAULT_MAX_M,
    max_d: int = DEFAULT_MAX_D,
    fixed_max_k: int = DEFAULT_FIXED_MAX_K,
    fixed_primes: Sequence[int] = FIXED_DECAY_PRIMES,
) -> dict[str, Any]:
    """Run Track 2 (single-prime catalog + spectral decay) and Track 3 (composite CRT)."""
    catalog = _build_pair_catalog(max_m=max_m, max_cf_k=max(65, minimal_upper_k(max_m)))
    dp_cache: dict[tuple[int, int, int], list[int]] = {}

    def get_counts(k: int, m: int, d: int) -> list[int]:
        key = (k, m, d)
        cached = dp_cache.get(key)
        if cached is None:
            cached = count_residues_mod_d(k, m, d)
            dp_cache[key] = cached
        return cached

    single_obs: list[SinglePrimeObservation] = []
    crt_obs: list[CompositeCrtObservation] = []
    prime_cofactors_64 = 0
    fully_factored_d = 0

    for k, m, kind in catalog:
        d_val = (1 << k) - (3**m)
        facs, rem = trial_prime_factors(d_val, max_d)
        if rem == 1:
            fully_factored_d += 1
        elif rem < (1 << 64) and is_prime_exact_64(rem):
            prime_cofactors_64 += 1
            fully_factored_d += 1
        primes = [p for p, _ in facs]
        total = math.comb(k, m)
        gcd_km = math.gcd(k, m)

        for p in primes:
            counts = get_counts(k, m, p)
            n0 = counts[0]
            if gcd_km == 1 and n0 % k != 0:
                raise AssertionError(f"k={k} did not divide N_0={n0} at ({k}, {m}, {p}).")
            single_obs.append(
                SinglePrimeObservation(
                    k=k,
                    m=m,
                    pair_kind=kind,
                    prime=p,
                    is_full_d=(p == d_val),
                    gcd_km=gcd_km,
                    total_vectors=total,
                    n0=n0,
                    expected=Fraction(total, p),
                    rel_dev=_exact_rel_dev(n0, p, total),
                    density_ratio=float(Fraction(total, k * p)),
                    is_obstruction=(n0 == 0),
                )
            )

        for idx_i in range(len(primes)):
            p1 = primes[idx_i]
            for idx_j in range(idx_i + 1, len(primes)):
                p2 = primes[idx_j]
                comp_d = p1 * p2
                if comp_d > max_d:
                    continue
                n0_1 = get_counts(k, m, p1)[0]
                n0_2 = get_counts(k, m, p2)[0]
                n0_12 = get_counts(k, m, comp_d)[0]
                if gcd_km == 1 and n0_12 % k != 0:
                    raise AssertionError(
                        f"k={k} did not divide N_0={n0_12} at ({k}, {m}, {comp_d})."
                    )

                if n0_1 == 0 or n0_2 == 0:
                    cat: Literal[
                        "single_prime_obstruction",
                        "crt_composite_obstruction",
                        "surviving",
                    ] = "single_prime_obstruction"
                elif n0_12 == 0:
                    cat = "crt_composite_obstruction"
                else:
                    cat = "surviving"

                ratio: Fraction | None = None
                abs_rm1: float | None = None
                if n0_1 > 0 and n0_2 > 0:
                    ratio = Fraction(n0_12 * total, n0_1 * n0_2)
                    abs_rm1 = float(abs(ratio - 1))

                crt_obs.append(
                    CompositeCrtObservation(
                        k=k,
                        m=m,
                        pair_kind=kind,
                        p1=p1,
                        p2=p2,
                        d=comp_d,
                        is_full_d=(comp_d == d_val),
                        total_vectors=total,
                        n0_1=n0_1,
                        n0_2=n0_2,
                        n0_12=n0_12,
                        crt_ratio=ratio,
                        abs_r_minus_1=abs_rm1,
                        density_ratio=float(Fraction(total, k * comp_d)),
                        category=cat,
                    )
                )

    # Fixed-prime relation lattice decay up to fixed_max_k
    fixed_decay: dict[int, list[FixedPrimeDecayPoint]] = {p: [] for p in fixed_primes}
    for m in range(2, fixed_max_k):
        k_min = minimal_upper_k(m)
        if k_min > fixed_max_k:
            break
        for k in range(k_min, min(fixed_max_k, k_min + 3) + 1):
            total = math.comb(k, m)
            gcd_km = math.gcd(k, m)
            for p in fixed_primes:
                if (pow(2, k, p) - pow(3, m, p)) % p == 0:
                    counts = get_counts(k, m, p)
                    n0 = counts[0]
                    if gcd_km == 1 and n0 % k != 0:
                        raise AssertionError(
                            f"k={k} did not divide N_0={n0} in fixed lattice ({k}, {m}, {p})."
                        )
                    fixed_decay[p].append(
                        FixedPrimeDecayPoint(
                            prime=p,
                            k=k,
                            m=m,
                            is_minimal=(k == k_min),
                            total_vectors=total,
                            n0=n0,
                            rel_dev=_exact_rel_dev(n0, p, total),
                        )
                    )

    theta_log = 1.0 / math.log2(3.0)
    spectral_summary: dict[int, dict[str, float]] = {}
    for p in fixed_primes:
        rho_saddle, rho_cauchy = spectral_radii_v0(p, theta_log)
        pts = [pt for pt in fixed_decay[p] if pt.rel_dev > 0.0 and pt.k >= 20]
        if len(pts) >= 4:
            xs = [float(pt.k) for pt in pts]
            ys = [math.log(pt.rel_dev) for pt in pts]
            mx = sum(xs) / len(xs)
            my = sum(ys) / len(ys)
            denom = sum((x - mx) ** 2 for x in xs)
            slope = (
                sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / denom
                if denom > 0.0
                else 0.0
            )
            empirical_rho = math.exp(slope)
        else:
            empirical_rho = float("nan")
        spectral_summary[p] = {
            "rho_saddle": rho_saddle,
            "rho_cauchy": rho_cauchy,
            "empirical_rho": empirical_rho,
        }

    # Exact-ray complex-saddle diagnostic for p = 13 along (8t, 5t), t = 1..20
    ray13_points: list[tuple[int, int, float]] = []
    for mult in range(1, 21):
        rk, rm = 8 * mult, 5 * mult
        rcounts = get_counts(rk, rm, 13)
        ray13_points.append((rk, rcounts[0], _exact_rel_dev(rcounts[0], 13, math.comb(rk, rm))))

    # Preserve exact full residue histograms for Panel 1
    panel1_histograms = {
        (8, 5, 13): get_counts(8, 5, 13),
        (65, 41, 19): get_counts(65, 41, 19) if max_m >= 41 and max_d >= 19 else [],
        (65, 41, 29): get_counts(65, 41, 29) if max_m >= 41 and max_d >= 29 else [],
    }

    return {
        "catalog_size": len(catalog),
        "fully_factored_d": fully_factored_d,
        "prime_cofactors_64": prime_cofactors_64,
        "single_obs": single_obs,
        "crt_obs": crt_obs,
        "fixed_decay": fixed_decay,
        "spectral_summary": spectral_summary,
        "ray13_points": ray13_points,
        "panel1_histograms": panel1_histograms,
    }


# ---------------------------------------------------------------------------
# Visualization
# ---------------------------------------------------------------------------


def render_figure(
    t23: dict[str, Any],
    output_path: Path,
) -> Path:
    """Render the 3-panel dark-mode figure for H002."""
    fig, canvas = create_figure((16.2, 5.1), dpi=180)
    axes = [fig.add_subplot(1, 3, idx + 1) for idx in range(3)]
    for ax in axes:
        style_axes(ax)
        ax.grid(True, color=GRID_COLOR, alpha=0.45, linewidth=0.6)

    # Panel 1: Residue-level relative deviations |(N_r - mu)/mu|
    ax1 = axes[0]
    hist = t23["panel1_histograms"]
    panel1_specs = [
        ((8, 5, 13), "(8, 5) mod 13 [D=13, N0=0]", ACCENT_CORAL, "o"),
        ((65, 41, 19), "(65, 41) mod 19 [3.9e17 vecs]", ACCENT_CYAN, "s"),
        ((65, 41, 29), "(65, 41) mod 29 [3.9e17 vecs]", ACCENT_AMBER, "^"),
    ]
    for (k, m, p), label, color, marker in panel1_specs:
        counts = hist.get((k, m, p), [])
        if not counts:
            continue
        total = math.comb(k, m)
        rs = list(range(p))
        devs = [max(1e-18, _exact_rel_dev(counts[r], p, total)) for r in rs]
        ax1.semilogy(
            rs,
            devs,
            linestyle="-",
            marker=marker,
            color=color,
            linewidth=1.2,
            markersize=4.0,
            alpha=0.9,
            label=label,
        )
        ax1.scatter([0], [devs[0]], color=color, s=110, marker="*", zorder=6)

    ax1.set_title("Residue Deviation |(N_r - mu)/mu| (r=0 starred)", color=TEXT_PRIMARY, fontsize=10.2)
    ax1.set_xlabel("Residue class r mod p", color=TEXT_MUTED, fontsize=9)
    ax1.set_ylabel("Relative deviation (log scale)", color=TEXT_MUTED, fontsize=9)
    ax1.set_ylim(1e-12, 5.0)
    ax1.legend(
        fontsize=7.3,
        facecolor=BG_DARK,
        edgecolor=GRID_COLOR,
        labelcolor=TEXT_PRIMARY,
        loc="lower right",
    )

    # Panel 2: Fixed-prime exponential decay delta(k, m; p) vs Cauchy spectral envelope
    ax2 = axes[1]
    fixed_decay = t23["fixed_decay"]
    spectral = t23["spectral_summary"]
    plot_primes = [
        (5, ACCENT_EMERALD, "o"),
        (13, ACCENT_CYAN, "s"),
        (19, ACCENT_AMBER, "^"),
        (29, ACCENT_CORAL, "D"),
    ]
    for p, color, marker in plot_primes:
        pts = [pt for pt in fixed_decay.get(p, []) if pt.rel_dev > 0.0]
        if not pts:
            continue
        ks = [pt.k for pt in pts]
        ds = [max(1e-16, pt.rel_dev) for pt in pts]
        rho_c = spectral[p]["rho_cauchy"]
        ax2.semilogy(
            ks,
            ds,
            linestyle="",
            marker=marker,
            color=color,
            markersize=4.0,
            alpha=0.85,
            label=f"p={p} (rho_cauchy={rho_c:.3f})",
        )
        anchor = min(pts, key=lambda pt: abs(pt.k - 25))
        k_line = [float(min(ks)), float(max(ks))]
        y_line = [
            max(1e-16, anchor.rel_dev * (rho_c ** (kx - anchor.k))) for kx in k_line
        ]
        ax2.semilogy(k_line, y_line, "--", color=color, linewidth=1.2, alpha=0.75)

    ax2.set_title("Exponential Decay of delta(k, m; p) vs. rho_cauchy^k", color=TEXT_PRIMARY, fontsize=10.2)
    ax2.set_xlabel("Parity vector length k", color=TEXT_MUTED, fontsize=9)
    ax2.set_ylabel("|N_0 - E| / E (log scale)", color=TEXT_MUTED, fontsize=9)
    ax2.set_ylim(1e-16, 10.0)
    ax2.legend(
        fontsize=7.3,
        facecolor=BG_DARK,
        edgecolor=GRID_COLOR,
        labelcolor=TEXT_PRIMARY,
        loc="lower left",
    )

    # Panel 3: Composite CRT independence |R - 1| vs density C(k,m)/(k*p1*p2)
    ax3 = axes[2]
    crt_obs: list[CompositeCrtObservation] = t23["crt_obs"]
    comp_obstr = [
        o for o in crt_obs if o.category == "crt_composite_obstruction"
    ]
    surv_dense = [
        o for o in crt_obs if o.category == "surviving" and o.abs_r_minus_1 is not None
    ]

    if comp_obstr:
        ax3.loglog(
            [o.density_ratio for o in comp_obstr],
            [1.0 for _ in comp_obstr],
            "D",
            color=ACCENT_CORAL,
            markersize=6.5,
            label="Genuine CRT obstruction (N0(p1*p2)=0)",
            zorder=5,
        )
    if surv_dense:
        ax3.loglog(
            [o.density_ratio for o in surv_dense],
            [max(1e-16, o.abs_r_minus_1 or 1e-16) for o in surv_dense],
            "o",
            color=ACCENT_CYAN,
            markersize=4.5,
            alpha=0.85,
            label="Surviving composite pairs",
            zorder=4,
        )

    # Annotate (65, 41) mod 551 if present
    for o in surv_dense:
        if (o.k, o.m, o.d) == (65, 41, 551):
            y_val = max(1e-16, o.abs_r_minus_1 or 1e-16)
            ax3.scatter([o.density_ratio], [y_val], color=ACCENT_AMBER, s=80, zorder=6)
            ax3.annotate(
                "(65,41) mod 551",
                (o.density_ratio, y_val),
                textcoords="offset points",
                xytext=(-65, 10),
                fontsize=7.5,
                color=ACCENT_AMBER,
            )

    ax3.axvline(20.0, color=GRID_COLOR, linestyle=":", linewidth=1.2)
    ax3.plot(
        [20.0, 1e14],
        [0.05, 0.05],
        "--",
        color=ACCENT_EMERALD,
        linewidth=1.3,
        label="Dense threshold (|R-1|=0.05, dens>=20)",
    )
    ax3.set_title("CRT Prime Independence: |R - 1| vs. Density", color=TEXT_PRIMARY, fontsize=10.2)
    ax3.set_xlabel("Density ratio C(k, m) / (k * p1 * p2)", color=TEXT_MUTED, fontsize=9)
    ax3.set_ylabel("|R(k, m; p1, p2) - 1| (log scale)", color=TEXT_MUTED, fontsize=9)
    ax3.set_ylim(1e-15, 5.0)
    ax3.legend(
        fontsize=7.0,
        facecolor=BG_DARK,
        edgecolor=GRID_COLOR,
        labelcolor=TEXT_PRIMARY,
        loc="lower left",
    )

    fig.suptitle(
        "H002: Modular Cycle Obstructions, Spectral Decay, and CRT Independence",
        color=TEXT_PRIMARY,
        fontsize=12,
        fontweight="bold",
        y=1.01,
    )
    fig.text(
        0.5,
        -0.02,
        "Exact integer DP counts N_r(k, m; d) over parity vectors (zero sampling, exact Fraction CRT ratios).",
        ha="center",
        color=TEXT_MUTED,
        fontsize=8.2,
    )
    fig.subplots_adjust(wspace=0.25)
    _ = canvas
    return save_figure(fig, output_path)


# ---------------------------------------------------------------------------
# Full Runner
# ---------------------------------------------------------------------------


def run_full_experiment(
    *,
    max_m: int = DEFAULT_MAX_M,
    max_d: int = DEFAULT_MAX_D,
    fixed_max_k: int = DEFAULT_FIXED_MAX_K,
    generate_plot: bool = True,
    figure_path: Path = DEFAULT_FIGURE_PATH,
) -> dict[str, Any]:
    """Run all 3 tracks of H002 and optionally generate the dark-mode figure."""
    t0 = time.perf_counter()
    track1 = run_track1_validation()
    t1 = time.perf_counter()

    t23 = run_track2_and_track3(
        max_m=max_m, max_d=max_d, fixed_max_k=fixed_max_k
    )
    t2 = time.perf_counter()

    saved_fig: Path | None = None
    if generate_plot:
        saved_fig = render_figure(t23, figure_path)
    t3 = time.perf_counter()

    return {
        "timings": {
            "track1_s": t1 - t0,
            "track23_s": t2 - t1,
            "plot_s": t3 - t2,
            "total_s": t3 - t0,
        },
        "track1": track1,
        "t23": t23,
        "figure_path": saved_fig,
    }


def _print_summary(out: dict[str, Any]) -> None:
    tm = out["timings"]
    tr1: Track1Validation = out["track1"]
    t23 = out["t23"]
    single_obs: list[SinglePrimeObservation] = t23["single_obs"]
    crt_obs: list[CompositeCrtObservation] = t23["crt_obs"]
    spectral: dict[int, dict[str, float]] = t23["spectral_summary"]

    print("=== H002 Exact Modular Cycle Obstructions & CRT Independence ===")
    print(
        f"Timings: track1={tm['track1_s']:.2f}s, track2+3={tm['track23_s']:.2f}s, "
        f"plot={tm['plot_s']:.2f}s, total={tm['total_s']:.2f}s"
    )
    print(
        f"[Track 1] bf_dp_cases={tr1.cross_checked_cases}, trace_cases={tr1.trace_checked_cases}, "
        f"coset_cases={tr1.coset_checked_cases}, N0(11,7;139)={tr1.negative_cycle_11_7_n0}, "
        f"N0(8,5;13)={tr1.classic_8_5_n0}, all_passed={tr1.all_passed}"
    )

    obstrs = [o for o in single_obs if o.is_obstruction]
    dense_obstrs = [o for o in obstrs if o.density_ratio >= 20.0]
    print(
        f"\n[Track 2] catalog_pairs={t23['catalog_size']}, fully_factored_D={t23['fully_factored_d']} "
        f"(cofactor_primes_64={t23['prime_cofactors_64']}), single_prime_evals={len(single_obs)}, "
        f"obstructions={len(obstrs)}, dense_obstructions(dens>=20)={len(dense_obstrs)}"
    )
    print("--- Single-Prime Obstructions (N0 == 0) ---")
    for o in obstrs:
        print(
            f"  ({o.k:2d},{o.m:2d}) [{o.pair_kind:<14}] p={o.prime:<4} fullD={str(o.is_full_d):<5} "
            f"C(k,m)={o.total_vectors} E={float(o.expected):.3f} dens={o.density_ratio:.4f}"
        )

    print("\n--- Convergents & Semiconvergents Single-Prime Highlights ---")
    for o in single_obs:
        if o.pair_kind in ("convergent", "semiconvergent"):
            print(
                f"  ({o.k:2d},{o.m:2d}) [{o.pair_kind:<14}] p={o.prime:<4} "
                f"N0={o.n0} C(k,m)={o.total_vectors} delta={o.rel_dev:.3e} dens={o.density_ratio:.3e}"
            )

    print("\n--- Fixed-Prime Spectral Decay Summary (k >= 20 empirical vs V0 spectrum) ---")
    for p, vals in spectral.items():
        pts = t23["fixed_decay"][p]
        print(
            f"  p={p:2d}: n_pts={len(pts):2d}, empirical_rho={vals['empirical_rho']:.4f}, "
            f"rho_saddle={vals['rho_saddle']:.4f}, rho_cauchy={vals['rho_cauchy']:.4f}"
        )
    r13 = t23["ray13_points"]
    if r13:
        last_k, _, last_d = r13[-1]
        print(
            f"  p=13 exact ray (8t, 5t) up to k={last_k}: delta^(1/k)={last_d**(1.0/last_k):.4f}"
        )

    gen_crt = [o for o in crt_obs if o.category == "crt_composite_obstruction"]
    dense_crt_fail = [
        o
        for o in crt_obs
        if o.density_ratio >= 20.0
        and (o.abs_r_minus_1 is None or o.abs_r_minus_1 > 0.05)
    ]
    print(
        f"\n[Track 3] composite_evals={len(crt_obs)}, genuine_crt_obstructions={len(gen_crt)}, "
        f"dense_violations(|R-1|>0.05 & dens>=20)={len(dense_crt_fail)}"
    )
    for o in crt_obs:
        r_str = f"{float(o.crt_ratio):.6f}" if o.crt_ratio is not None else "N/A"
        rm1_str = f"{o.abs_r_minus_1:.3e}" if o.abs_r_minus_1 is not None else "N/A"
        print(
            f"  ({o.k:2d},{o.m:2d}) d={o.p1}*{o.p2}={o.d:<4} fullD={str(o.is_full_d):<5} "
            f"[{o.category:<25}] N0=({o.n0_1},{o.n0_2})->{o.n0_12} "
            f"R={r_str} |R-1|={rm1_str} dens={o.density_ratio:.3e}"
        )

    if out["figure_path"] is not None:
        print(f"\nFigure saved to: {out['figure_path']}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Run H002 modular cycle obstruction experiment.")
    parser.add_argument("--no-plot", action="store_true", help="Skip PNG rendering.")
    parser.add_argument("--max-m", type=int, default=DEFAULT_MAX_M)
    parser.add_argument("--max-d", type=int, default=DEFAULT_MAX_D)
    parser.add_argument("--fixed-max-k", type=int, default=DEFAULT_FIXED_MAX_K)
    args = parser.parse_args()
    out = run_full_experiment(
        max_m=args.max_m,
        max_d=args.max_d,
        fixed_max_k=args.fixed_max_k,
        generate_plot=not args.no_plot,
    )
    _print_summary(out)


if __name__ == "__main__":
    main()
