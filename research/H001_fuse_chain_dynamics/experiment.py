"""H001: Fuse-chain congruence algebra and glide large-deviation dynamics.

Reuses the exact-arithmetic primitives of ``collatz_lab`` to:
1. Verify exhaustively (B <= 16) the Syracuse fuse-chain <-> Terras parity-vector
   bijection and minimal non-multiple-of-3 congruence witnesses.
2. Decompose exact Syracuse glides over all odd m in [3, 199_999] into fuse-drop
   cycles (t_i, v_i), isolating regenerated interior cycles (i >= 2, excluding
   the censored exit cycle) to compare extreme cohorts against raw Z_2, the
   1-parameter Cramer-tilted Z_2 prediction, and a finite-walk barrier MC control.
"""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from fractions import Fraction
import math
from pathlib import Path
import random
import sys
import time
from typing import Any

_REPO_ROOT = Path(__file__).resolve().parents[2]
_SRC_DIR = _REPO_ROOT / "src"
if str(_SRC_DIR) not in sys.path:
    sys.path.insert(0, str(_SRC_DIR))

from collatz_lab.binary.bits import trailing_ones  # noqa: E402
from collatz_lab.core.maps import syracuse_transition  # noqa: E402
from collatz_lab.parity.vectors import ParityBit, residue_for_parity_vector  # noqa: E402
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

ALPHA: float = math.log2(3.0) - 1.0
MAX_ODD_START: int = 199_999
MC_SEED: int = 20260401
MC_NONTRIVIAL_WALKS: int = 200_000
DEFAULT_FIGURE_PATH: Path = (
    Path(__file__).resolve().parent / "figures" / "h001_fuse_vs_cramer.png"
)


# ---------------------------------------------------------------------------
# Track 1: Fuse-Chain Congruence Algebra
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class FuseChain:
    """Exact Syracuse fuse chain (t_1 ->[v_1] t_2 -> ... ->[v_{L-1}] t_L)."""

    fuses: tuple[int, ...]
    drops: tuple[int, ...]

    def __post_init__(self) -> None:
        if len(self.fuses) == 0:
            raise ValueError("FuseChain requires at least one fuse length.")
        if len(self.drops) != len(self.fuses) - 1:
            raise ValueError(
                f"Expected {len(self.fuses) - 1} intermediate drops, "
                f"got {len(self.drops)}."
            )
        for idx, t in enumerate(self.fuses):
            if t < 1:
                raise ValueError(f"Fuse length at index {idx} must be >= 1, got {t}.")
        for idx, v in enumerate(self.drops):
            if v < 2:
                raise ValueError(f"Drop valuation at index {idx} must be >= 2, got {v}.")

    @property
    def bit_length(self) -> int:
        """Total length B of the corresponding Terras parity vector."""
        return sum(self.fuses) + sum(v - 1 for v in self.drops) + 1


@dataclass(frozen=True, slots=True)
class Track1Summary:
    """Exhaustive verification summary for Track 1 up to ``max_bits``."""

    max_bits: int
    total_chains: int
    verified_chains: int
    failures: int
    mod3_residue_counts: dict[int, int]
    classic_27_witness: tuple[int, int, int]


def fuse_chain_to_parity_vector(chain: FuseChain) -> tuple[ParityBit, ...]:
    """Convert a Syracuse fuse chain to its bijective Terras parity vector."""
    bits: list[ParityBit] = []
    for idx, t in enumerate(chain.fuses):
        bits.extend([1] * t)
        if idx < len(chain.drops):
            bits.extend([0] * (chain.drops[idx] - 1))
        else:
            bits.append(0)
    return tuple(bits)


def parity_vector_to_fuse_chain(vector: Sequence[ParityBit]) -> FuseChain:
    """Parse a valid Terras fuse-chain vector (starts with 1, ends with 10)."""
    if len(vector) < 2 or vector[0] != 1 or vector[-2:] != (1, 0):
        raise ValueError(
            "Fuse-chain parity vector must have length >= 2, start with 1, and end with 10."
        )
    fuses: list[int] = []
    drops: list[int] = []
    idx = 0
    n = len(vector)
    while idx < n:
        if vector[idx] != 1:
            raise ValueError(f"Expected 1 at start of fuse at index {idx}.")
        ones = 0
        while idx < n and vector[idx] == 1:
            ones += 1
            idx += 1
        zeros = 0
        while idx < n and vector[idx] == 0:
            zeros += 1
            idx += 1
        if zeros == 0:
            raise ValueError("Fuse chain vector must terminate with a single trailing 0.")
        fuses.append(ones)
        if idx < n:
            drops.append(zeros + 1)
        elif zeros != 1:
            raise ValueError(
                f"Final trailing zero block must have length 1, got {zeros}."
            )
    return FuseChain(fuses=tuple(fuses), drops=tuple(drops))


def minimal_witness(chain: FuseChain) -> tuple[int, int, int]:
    """Return (r, 2^B, minimal_non_multiple_of_3_witness) for a fuse chain."""
    vector = fuse_chain_to_parity_vector(chain)
    modulus = 1 << len(vector)
    residue = residue_for_parity_vector(vector)
    non_mult3 = residue if (residue % 3 != 0) else (residue + modulus)
    return residue, modulus, non_mult3


def verify_chain_on_start(m: int, chain: FuseChain) -> bool:
    """Verify with exact integer Syracuse transitions that ``m`` realizes ``chain``."""
    if m < 1 or (m & 1 == 0):
        return False
    current = m
    for idx, t in enumerate(chain.fuses):
        if trailing_ones(current) != t:
            return False
        for _ in range(t - 1):
            tr = syracuse_transition(current)
            if tr.valuation != 1:
                return False
            current = tr.next_value
        drop_tr = syracuse_transition(current)
        if drop_tr.valuation < 2:
            return False
        if idx < len(chain.drops) and drop_tr.valuation != chain.drops[idx]:
            return False
        current = drop_tr.next_value
    return True


def iter_fuse_chains_up_to_bits(max_bits: int) -> Iterator[FuseChain]:
    """Yield every exact Syracuse fuse chain with Terras bit-length 2 <= B <= max_bits."""
    if max_bits < 2:
        raise ValueError(f"max_bits must be >= 2, got {max_bits}.")
    yield FuseChain(fuses=(1,), drops=())
    for total_bits in range(3, max_bits + 1):
        mid_bits = total_bits - 3
        for mask in range(1 << mid_bits):
            vec: list[ParityBit] = [1]
            for shift in range(mid_bits):
                vec.append(1 if ((mask >> shift) & 1) else 0)
            vec.append(1)
            vec.append(0)
            yield parity_vector_to_fuse_chain(tuple(vec))


def run_track1_verification(max_bits: int = 16) -> Track1Summary:
    """Exhaustively verify Track 1 fuse chains and mod-3 witness rules up to ``max_bits``."""
    total = 0
    verified = 0
    failures = 0
    mod3_counts: dict[int, int] = {0: 0, 1: 0, 2: 0}

    for chain in iter_fuse_chains_up_to_bits(max_bits):
        total += 1
        residue, modulus, non_mult3 = minimal_witness(chain)
        mod3_counts[residue % 3] += 1

        is_minimal_non_mult3 = all(
            (residue + q * modulus) % 3 == 0
            for q in range((non_mult3 - residue) // modulus)
        )
        ok = (
            residue >= 1
            and (residue & 1 == 1)
            and verify_chain_on_start(residue, chain)
            and verify_chain_on_start(residue + modulus, chain)
            and (non_mult3 % 3 != 0)
            and is_minimal_non_mult3
            and verify_chain_on_start(non_mult3, chain)
            and (residue % 3 != 0 or non_mult3 == residue + modulus)
        )
        if ok:
            verified += 1
        else:
            failures += 1

    classic_27 = minimal_witness(FuseChain(fuses=(2, 5), drops=(2,)))
    return Track1Summary(
        max_bits=max_bits,
        total_chains=total,
        verified_chains=verified,
        failures=failures,
        mod3_residue_counts=mod3_counts,
        classic_27_witness=classic_27,
    )


# ---------------------------------------------------------------------------
# Track 2: Exact Glide Decomposition & Statistical Diagnostics
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class GlideRecord:
    """Exact Syracuse glide decomposition of an odd integer m >= 3."""

    start: int
    bit_length: int
    syracuse_steps: int
    cycles: tuple[tuple[int, int], ...]
    cycle_starts: tuple[int, ...]
    cycle_bit_lengths: tuple[int, ...]
    glide_peak: int
    peak_cycle_idx: int

    @property
    def peak_ratio(self) -> Fraction:
        """Exact rational ratio glide_peak / start."""
        return Fraction(self.glide_peak, self.start)


@dataclass(frozen=True, slots=True)
class GofResult:
    """Goodness-of-fit result for a discrete geometric distribution."""

    sample_size: int
    mean: float
    se_mean: float
    model_p: float
    model_mean: float
    num_bins: int
    df: int | None
    chi2_stat: float
    p_value: float | None
    kl_nats: float
    tail_start: int


@dataclass(frozen=True, slots=True)
class CorrelationMetrics:
    """Lag-1 and within-cycle correlation diagnostics strictly within orbits."""

    n_pairs: int
    se: float
    pearson_tt: float
    spearman_tt: float
    z_tt: float
    pearson_ut: float
    spearman_ut: float
    z_ut: float
    n_within: int
    pearson_tu: float
    z_tu: float


@dataclass(frozen=True, slots=True)
class SliceStats:
    """Full statistical summary for a cycle slice of a cohort."""

    cohort_name: str
    slice_name: str
    total_cohort_orbits: int
    n_orbits: int
    n_cycles: int
    t_counts: Counter[int]
    u_counts: Counter[int]
    mean_t: float
    se_t: float
    mean_u: float
    se_u: float
    mean_drift: float
    cramer_lambda: float
    cramer_pt: float
    cramer_pu: float
    gof_t_raw: GofResult
    gof_u_raw: GofResult
    gof_t_cramer: GofResult
    gof_u_cramer: GofResult
    corr_all: CorrelationMetrics
    corr_truncated_safe: CorrelationMetrics | None


def decompose_glide_cycles(m: int) -> GlideRecord:
    """Decompose the exact Syracuse glide of an odd integer m >= 3 into (t_i, v_i)."""
    if m < 3 or (m & 1 == 0):
        raise ValueError(f"Expected an odd integer m >= 3, got {m}.")

    current = m
    peak = m
    peak_cycle_idx = 0
    total_steps = 0
    cycles: list[tuple[int, int]] = []
    cycle_starts: list[int] = []
    cycle_bits: list[int] = []

    while current >= m:
        cycle_idx = len(cycles)
        cycle_starts.append(current)
        cycle_bits.append(current.bit_length())
        t = trailing_ones(current)
        for _ in range(t - 1):
            current = syracuse_transition(current).next_value
            if current > peak:
                peak = current
                peak_cycle_idx = cycle_idx
        drop_tr = syracuse_transition(current)
        cycles.append((t, drop_tr.valuation))
        total_steps += t
        current = drop_tr.next_value

    return GlideRecord(
        start=m,
        bit_length=m.bit_length(),
        syracuse_steps=total_steps,
        cycles=tuple(cycles),
        cycle_starts=tuple(cycle_starts),
        cycle_bit_lengths=tuple(cycle_bits),
        glide_peak=peak,
        peak_cycle_idx=peak_cycle_idx,
    )


def cramer_params(lam: float) -> tuple[float, float, float]:
    """Return (p_t, p_u, drift_mu) for the 1-parameter Cramer exponential tilt."""
    lower = -math.log(2.0)
    upper = math.log(2.0) / ALPHA
    if not (lower < lam < upper):
        raise ValueError(
            f"Cramer tilt lambda={lam} must lie strictly inside ({lower:.6f}, {upper:.6f})."
        )
    p_t = 1.0 - 0.5 * math.exp(ALPHA * lam)
    p_u = 1.0 - 0.5 * math.exp(-lam)
    mu = ALPHA / p_t - 1.0 / p_u
    return p_t, p_u, mu


def solve_cramer_lambda(target_mu: float, tol: float = 1e-13) -> float:
    """Uniquely invert mu(lambda) = target_mu via bisection."""
    lo = -math.log(2.0) + 1e-12
    hi = math.log(2.0) / ALPHA - 1e-12
    _, _, mu_lo = cramer_params(lo)
    _, _, mu_hi = cramer_params(hi)
    if not (mu_lo <= target_mu <= mu_hi):
        raise ValueError(
            f"target_mu={target_mu} out of feasible Cramer range [{mu_lo}, {mu_hi}]."
        )
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        _, _, mu_mid = cramer_params(mid)
        if mu_mid < target_mu:
            lo = mid
        else:
            hi = mid
        if hi - lo < tol:
            break
    return 0.5 * (lo + hi)


def chi2_sf(x: float, df: int) -> float:
    """Exact upper-tail chi-square survival function Q(df/2, x/2) using stdlib math."""
    if df < 1:
        raise ValueError(f"Degrees of freedom df must be >= 1, got {df}.")
    if x <= 0.0:
        return 1.0

    a = 0.5 * df
    z = 0.5 * x
    log_pref = -z + a * math.log(z) - math.lgamma(a)

    if z < a + 1.0:
        ap = a
        term = 1.0 / a
        total = term
        for _ in range(10_000):
            ap += 1.0
            term *= z / ap
            total += term
            if abs(term) <= abs(total) * 1e-15:
                break
        if log_pref < -745.0:
            return 1.0
        p_lower = total * math.exp(log_pref)
        return max(0.0, min(1.0, 1.0 - p_lower))

    tiny = 1e-300
    b = z + 1.0 - a
    c = 1.0 / tiny
    d = 1.0 / b
    h = d
    for idx in range(1, 10_000):
        an = -idx * (idx - a)
        b += 2.0
        d = an * d + b
        if abs(d) < tiny:
            d = tiny
        c = b + an / c
        if abs(c) < tiny:
            c = tiny
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) <= 1e-15:
            break

    if log_pref < -745.0:
        return 0.0
    return max(0.0, min(1.0, math.exp(log_pref) * h))


def _mean_and_se_from_counts(counts: Counter[int]) -> tuple[int, float, float]:
    n = sum(counts.values())
    if n == 0:
        return 0, 0.0, 0.0
    total = sum(k * c for k, c in counts.items())
    mean = total / n
    if n == 1:
        return n, mean, 0.0
    ss = sum(((k - mean) ** 2) * c for k, c in counts.items())
    se = math.sqrt((ss / (n - 1)) / n)
    return n, mean, se


def geometric_gof(counts: Counter[int], p: float, *, fitted_params: int) -> GofResult:
    """Tail-binned chi-square goodness-of-fit and KL divergence against Geom(p) on {1,2,...}."""
    n_total, mean, se = _mean_and_se_from_counts(counts)
    if n_total == 0:
        raise ValueError("Cannot compute geometric GOF on an empty sample.")

    # Choose k_tail so that every single bin 1..k_tail-1 and tail >= k_tail has expected >= 5.0.
    k_tail = 1
    while True:
        exp_single = n_total * p * ((1.0 - p) ** (k_tail - 1))
        exp_next_tail = n_total * ((1.0 - p) ** k_tail)
        if exp_single >= 5.0 and exp_next_tail >= 5.0:
            k_tail += 1
        else:
            break

    while k_tail > 1 and n_total * ((1.0 - p) ** (k_tail - 1)) < 5.0:
        k_tail -= 1

    bins_obs: list[int] = [counts.get(k, 0) for k in range(1, k_tail)]
    bins_exp: list[float] = [
        n_total * p * ((1.0 - p) ** (k - 1)) for k in range(1, k_tail)
    ]
    tail_obs = sum(c for k, c in counts.items() if k >= k_tail)
    tail_exp = n_total * ((1.0 - p) ** (k_tail - 1))
    bins_obs.append(tail_obs)
    bins_exp.append(tail_exp)

    chi2_stat = sum(
        ((obs - exp) ** 2) / exp for obs, exp in zip(bins_obs, bins_exp) if exp > 0.0
    )
    kl_nats = 0.0
    for obs, exp in zip(bins_obs, bins_exp):
        if obs > 0 and exp > 0.0:
            p_obs = obs / n_total
            p_mod = exp / n_total
            kl_nats += p_obs * math.log(p_obs / p_mod)

    num_bins = len(bins_obs)
    df_raw = num_bins - 1 - fitted_params
    df: int | None = df_raw if df_raw >= 1 else None
    p_value = chi2_sf(chi2_stat, df) if df is not None else None

    return GofResult(
        sample_size=n_total,
        mean=mean,
        se_mean=se,
        model_p=p,
        model_mean=1.0 / p,
        num_bins=num_bins,
        df=df,
        chi2_stat=chi2_stat,
        p_value=p_value,
        kl_nats=kl_nats,
        tail_start=k_tail,
    )


def _pearson_from_pairs(xs: Sequence[int], ys: Sequence[int]) -> float:
    n = len(xs)
    if n < 2:
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = sum((x - mx) ** 2 for x in xs)
    dy = sum((y - my) ** 2 for y in ys)
    denom = math.sqrt(dx * dy)
    if denom == 0.0:
        return 0.0
    return num / denom


def _average_ranks(vals: Sequence[int]) -> list[float]:
    counts = Counter(vals)
    rank_map: dict[int, float] = {}
    pos = 1
    for val in sorted(counts):
        c = counts[val]
        rank_map[val] = pos + 0.5 * (c - 1)
        pos += c
    return [rank_map[v] for v in vals]


def _spearman_from_pairs(xs: Sequence[int], ys: Sequence[int]) -> float:
    n = len(xs)
    if n < 2:
        return 0.0
    rx = _average_ranks(xs)
    ry = _average_ranks(ys)
    mx = sum(rx) / n
    my = sum(ry) / n
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    dx = sum((a - mx) ** 2 for a in rx)
    dy = sum((b - my) ** 2 for b in ry)
    denom = math.sqrt(dx * dy)
    if denom == 0.0:
        return 0.0
    return num / denom


def compute_correlations(
    orbit_slices: Sequence[tuple[tuple[int, int], ...]],
    *,
    orbit_bit_slices: Sequence[tuple[int, ...]] | None = None,
    truncate_to_half_bits: bool = False,
) -> CorrelationMetrics:
    """Compute within-orbit lag-1 and within-cycle correlations without cross-orbit leakage."""
    t_curr: list[int] = []
    u_curr: list[int] = []
    t_next: list[int] = []
    within_t: list[int] = []
    within_u: list[int] = []

    for idx, sl in enumerate(orbit_slices):
        bits_sl = orbit_bit_slices[idx] if orbit_bit_slices is not None else None
        for j, (t_val, v_val) in enumerate(sl):
            u_val = v_val - 1
            if not truncate_to_half_bits or (
                bits_sl is not None and t_val <= bits_sl[j] // 2
            ):
                within_t.append(t_val)
                within_u.append(u_val)
        for j in range(len(sl) - 1):
            t_i, v_i = sl[j]
            t_j, _ = sl[j + 1]
            if truncate_to_half_bits:
                if bits_sl is None or t_i > bits_sl[j] // 2 or t_j > bits_sl[j + 1] // 2:
                    continue
            t_curr.append(t_i)
            u_curr.append(v_i - 1)
            t_next.append(t_j)

    n_pairs = len(t_curr)
    se = 1.0 / math.sqrt(n_pairs) if n_pairs > 0 else 0.0
    p_tt = _pearson_from_pairs(t_curr, t_next)
    s_tt = _spearman_from_pairs(t_curr, t_next)
    p_ut = _pearson_from_pairs(u_curr, t_next)
    s_ut = _spearman_from_pairs(u_curr, t_next)
    p_tu = _pearson_from_pairs(within_t, within_u)
    n_within = len(within_t)
    return CorrelationMetrics(
        n_pairs=n_pairs,
        se=se,
        pearson_tt=p_tt,
        spearman_tt=s_tt,
        z_tt=p_tt * math.sqrt(n_pairs) if n_pairs > 0 else 0.0,
        pearson_ut=p_ut,
        spearman_ut=s_ut,
        z_ut=p_ut * math.sqrt(n_pairs) if n_pairs > 0 else 0.0,
        n_within=n_within,
        pearson_tu=p_tu,
        z_tu=p_tu * math.sqrt(n_within) if n_within > 0 else 0.0,
    )


def analyze_slice(
    cohort_name: str,
    slice_name: str,
    orbit_slices: Sequence[tuple[tuple[int, int], ...]],
    *,
    orbit_bit_slices: Sequence[tuple[int, ...]] | None = None,
) -> SliceStats:
    """Compute complete marginal, Cramer, and correlation statistics for an orbit slice."""
    nonempty = [sl for sl in orbit_slices if len(sl) > 0]
    t_counts: Counter[int] = Counter()
    u_counts: Counter[int] = Counter()
    for sl in nonempty:
        for t_val, v_val in sl:
            t_counts[t_val] += 1
            u_counts[v_val - 1] += 1

    n_cycles, mean_t, se_t = _mean_and_se_from_counts(t_counts)
    _, mean_u, se_u = _mean_and_se_from_counts(u_counts)
    mean_drift = ALPHA * mean_t - mean_u
    lam = solve_cramer_lambda(mean_drift)
    p_t_cr, p_u_cr, _ = cramer_params(lam)

    gof_t_raw = geometric_gof(t_counts, 0.5, fitted_params=0)
    gof_u_raw = geometric_gof(u_counts, 0.5, fitted_params=0)
    # Conservative 1-df deduction because cramer_lambda is fitted on this same slice.
    gof_t_cramer = geometric_gof(t_counts, p_t_cr, fitted_params=1)
    gof_u_cramer = geometric_gof(u_counts, p_u_cr, fitted_params=1)

    corr_all = compute_correlations(orbit_slices, orbit_bit_slices=orbit_bit_slices)
    corr_safe = (
        compute_correlations(
            orbit_slices,
            orbit_bit_slices=orbit_bit_slices,
            truncate_to_half_bits=True,
        )
        if orbit_bit_slices is not None
        else None
    )

    return SliceStats(
        cohort_name=cohort_name,
        slice_name=slice_name,
        total_cohort_orbits=len(orbit_slices),
        n_orbits=len(nonempty),
        n_cycles=n_cycles,
        t_counts=t_counts,
        u_counts=u_counts,
        mean_t=mean_t,
        se_t=se_t,
        mean_u=mean_u,
        se_u=se_u,
        mean_drift=mean_drift,
        cramer_lambda=lam,
        cramer_pt=p_t_cr,
        cramer_pu=p_u_cr,
        gof_t_raw=gof_t_raw,
        gof_u_raw=gof_u_raw,
        gof_t_cramer=gof_t_cramer,
        gof_u_cramer=gof_u_cramer,
        corr_all=corr_all,
        corr_truncated_safe=corr_safe,
    )


def two_sample_chi2(
    counts_a: Counter[int], counts_b: Counter[int]
) -> tuple[float, int | None, float | None]:
    """Two-sample contingency chi-square test on positive integer counts with tail merging."""
    total_a = sum(counts_a.values())
    total_b = sum(counts_b.values())
    grand = total_a + total_b
    if total_a == 0 or total_b == 0:
        raise ValueError("Both count tables must be non-empty.")

    max_k = max(max(counts_a, default=1), max(counts_b, default=1))
    k_tail = max_k + 1
    while k_tail > 1:
        tail_a = sum(c for k, c in counts_a.items() if k >= k_tail)
        tail_b = sum(c for k, c in counts_b.items() if k >= k_tail)
        tail_sum = tail_a + tail_b
        exp_a = tail_sum * total_a / grand
        exp_b = tail_sum * total_b / grand
        if exp_a >= 5.0 and exp_b >= 5.0:
            break
        k_tail -= 1

    # Merge any sparse interior bins >= k_split into the tail so all expected >= 5.0.
    bins_a: list[int] = []
    bins_b: list[int] = []
    rem_a = total_a
    rem_b = total_b
    for k in range(1, k_tail):
        ca = counts_a.get(k, 0)
        cb = counts_b.get(k, 0)
        row = ca + cb
        if row * total_a / grand >= 5.0 and row * total_b / grand >= 5.0:
            bins_a.append(ca)
            bins_b.append(cb)
            rem_a -= ca
            rem_b -= cb
        else:
            break
    bins_a.append(rem_a)
    bins_b.append(rem_b)

    chi2_stat = 0.0
    for ca, cb in zip(bins_a, bins_b):
        row = ca + cb
        if row > 0:
            ea = row * total_a / grand
            eb = row * total_b / grand
            chi2_stat += ((ca - ea) ** 2) / ea + ((cb - eb) ** 2) / eb

    df = len(bins_a) - 1
    if df < 1:
        return chi2_stat, None, None
    return chi2_stat, df, chi2_sf(chi2_stat, df)


def deduplicate_regenerated_interior(records: Sequence[GlideRecord]) -> dict[str, Any]:
    """Deduplicate regenerated interior cycles (i >= 2) by exact starting integer x."""
    raw_cycles = 0
    seen_states: dict[int, tuple[int, int]] = {}
    for rec in records:
        for idx in range(1, len(rec.cycles) - 1):
            raw_cycles += 1
            state_x = rec.cycle_starts[idx]
            if state_x not in seen_states:
                seen_states[state_x] = rec.cycles[idx]

    t_counts: Counter[int] = Counter(t for t, _ in seen_states.values())
    u_counts: Counter[int] = Counter(v - 1 for _, v in seen_states.values())
    n_unique, mean_t, se_t = _mean_and_se_from_counts(t_counts)
    _, mean_u, se_u = _mean_and_se_from_counts(u_counts)
    shared_frac = (raw_cycles - n_unique) / raw_cycles if raw_cycles > 0 else 0.0
    return {
        "raw_cycles": raw_cycles,
        "unique_cycles": n_unique,
        "shared_fraction": shared_frac,
        "t_counts": t_counts,
        "u_counts": u_counts,
        "mean_t": mean_t,
        "se_t": se_t,
        "mean_u": mean_u,
        "se_u": se_u,
    }


def pre_post_peak_correlations(records: Sequence[GlideRecord]) -> dict[str, Any]:
    """Split regenerated interior lag-1 pairs into strictly pre-peak vs post-peak regimes."""
    pre_slices: list[tuple[tuple[int, int], ...]] = []
    post_slices: list[tuple[tuple[int, int], ...]] = []
    for rec in records:
        if len(rec.cycles) < 3:
            continue
        # Regenerated interior covers indices 1 .. len(cycles) - 2.
        split_end = min(rec.peak_cycle_idx + 1, len(rec.cycles) - 1)
        if split_end > 1:
            pre_slices.append(rec.cycles[1:split_end])
        if rec.peak_cycle_idx < len(rec.cycles) - 1:
            post_start = max(1, rec.peak_cycle_idx)
            post_slices.append(rec.cycles[post_start:-1])
    return {
        "pre_peak": compute_correlations(pre_slices),
        "post_peak": compute_correlations(post_slices),
    }


def _extract_slice(
    records: Sequence[GlideRecord], slice_name: str
) -> tuple[list[tuple[tuple[int, int], ...]], list[tuple[int, ...]]]:
    slices: list[tuple[tuple[int, int], ...]] = []
    bit_slices: list[tuple[int, ...]] = []
    for rec in records:
        if slice_name == "regenerated_interior":
            slices.append(rec.cycles[1:-1])
            bit_slices.append(rec.cycle_bit_lengths[1:-1])
        elif slice_name == "all_interior":
            slices.append(rec.cycles[:-1])
            bit_slices.append(rec.cycle_bit_lengths[:-1])
        elif slice_name == "initial_cycle":
            slices.append(rec.cycles[0:1])
            bit_slices.append(rec.cycle_bit_lengths[0:1])
        elif slice_name == "exit_cycle":
            slices.append(rec.cycles[-1:])
            bit_slices.append(rec.cycle_bit_lengths[-1:])
        else:
            raise ValueError(f"Unknown slice_name: {slice_name}")
    return slices, bit_slices


# ---------------------------------------------------------------------------
# Finite-Walk Barrier-Conditioned i.i.d. Z_2 Monte Carlo Control
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class McWalkRecord:
    """Synthetic i.i.d. Z_2 glide walk under the exact multiplicative barrier 3^M < 2^K."""

    syracuse_steps: int
    cycles: tuple[tuple[int, int], ...]
    peak_p3: int
    peak_div: int
    hit_cap: bool


def _sample_geom_half(rng: random.Random) -> int:
    """Sample K ~ Geom(1/2) on {1, 2, 3, ...} via trailing zero bits."""
    acc = 1
    while True:
        chunk = rng.getrandbits(30)
        if chunk != 0:
            tz = (chunk & -chunk).bit_length() - 1
            return acc + tz
        acc += 30


def run_mc_barrier_control(
    num_walks: int = MC_NONTRIVIAL_WALKS,
    seed: int = MC_SEED,
    *,
    max_cycles: int = 10_000,
) -> tuple[list[McWalkRecord], int]:
    """Simulate ``num_walks`` i.i.d. Z_2 m == 3 (mod 4) walks with exact barrier 3^M < 2^K."""
    rng = random.Random(seed)
    walks: list[McWalkRecord] = []
    cap_hits = 0

    for _ in range(num_walks):
        p3 = 1
        div_exp = 0
        peak_p3 = 1
        peak_div = 0
        steps = 0
        cycles: list[tuple[int, int]] = []
        hit_cap = False

        for cycle_idx in range(max_cycles):
            t = 1 + _sample_geom_half(rng) if cycle_idx == 0 else _sample_geom_half(rng)
            u = _sample_geom_half(rng)

            cand_p3 = p3 * (3 ** (t - 1))
            cand_div = div_exp + (t - 1)
            if (cand_p3 << peak_div) > (peak_p3 << cand_div):
                peak_p3, peak_div = cand_p3, cand_div

            p3 = cand_p3 * 3
            div_exp = cand_div + u + 1
            cycles.append((t, u + 1))
            steps += t

            if p3 < (1 << div_exp):
                break
        else:
            hit_cap = True
            cap_hits += 1

        walks.append(
            McWalkRecord(
                syracuse_steps=steps,
                cycles=tuple(cycles),
                peak_p3=peak_p3,
                peak_div=peak_div,
                hit_cap=hit_cap,
            )
        )

    return walks, cap_hits


# ---------------------------------------------------------------------------
# Visualization
# ---------------------------------------------------------------------------


def render_figure(
    collatz_stats: dict[str, SliceStats],
    mc_stats: dict[str, SliceStats],
    output_path: Path,
) -> Path:
    """Render the 3-panel dark-mode comparison figure for H001."""
    fig, canvas = create_figure((15.8, 5.0), dpi=180)
    axes = [fig.add_subplot(1, 3, idx + 1) for idx in range(3)]
    for ax in axes:
        style_axes(ax)
        ax.grid(True, color=GRID_COLOR, alpha=0.45, linewidth=0.6)

    typ = collatz_stats["typical"]
    g1 = collatz_stats["glide_top1pct"]
    p1 = collatz_stats["peak_top1pct"]

    # Panel 1: Fuse length t distribution (regenerated interior)
    ax1 = axes[0]
    ts = list(range(1, 13))
    ax1.semilogy(
        ts,
        [typ.t_counts.get(k, 0) / typ.n_cycles for k in ts],
        "o-",
        color=TEXT_MUTED,
        linewidth=1.5,
        markersize=4,
        label=f"Collatz Typical (E[t]={typ.mean_t:.3f})",
    )
    ax1.semilogy(
        ts,
        [g1.t_counts.get(k, 0) / g1.n_cycles for k in ts],
        "s-",
        color=ACCENT_CYAN,
        linewidth=2.0,
        markersize=4.5,
        label=f"Collatz Glide Top 1% (E[t]={g1.mean_t:.3f})",
    )
    ax1.semilogy(
        ts,
        [p1.t_counts.get(k, 0) / p1.n_cycles for k in ts],
        "^-",
        color=ACCENT_AMBER,
        linewidth=1.8,
        markersize=4.5,
        label=f"Collatz Peak/m Top 1% (E[t]={p1.mean_t:.3f})",
    )
    ax1.semilogy(
        ts,
        [0.5**k for k in ts],
        ":",
        color=TEXT_PRIMARY,
        linewidth=1.3,
        label="Raw Z_2: Geom(0.5)",
    )
    ax1.semilogy(
        ts,
        [g1.cramer_pt * ((1.0 - g1.cramer_pt) ** (k - 1)) for k in ts],
        "--",
        color=ACCENT_CORAL,
        linewidth=1.8,
        label=f"Cramer Fit Glide 1% (p_t={g1.cramer_pt:.3f})",
    )
    ax1.set_title("Regenerated Fuse Length t (i >= 2)", color=TEXT_PRIMARY, fontsize=10.5)
    ax1.set_xlabel("Fuse length t (trailing ones)", color=TEXT_MUTED, fontsize=9)
    ax1.set_ylabel("Probability mass (log scale)", color=TEXT_MUTED, fontsize=9)
    ax1.set_xticks(ts)
    ax1.set_ylim(1e-4, 0.75)
    ax1.legend(
        fontsize=7.3,
        facecolor=BG_DARK,
        edgecolor=GRID_COLOR,
        labelcolor=TEXT_PRIMARY,
        loc="lower left",
    )

    # Panel 2: Drop excess u = v2 - 1 distribution
    ax2 = axes[1]
    us = list(range(1, 11))
    ax2.semilogy(
        us,
        [max(1e-6, typ.u_counts.get(k, 0) / typ.n_cycles) for k in us],
        "o-",
        color=TEXT_MUTED,
        linewidth=1.5,
        markersize=4,
        label=f"Collatz Typical (E[u]={typ.mean_u:.3f})",
    )
    ax2.semilogy(
        us,
        [max(1e-6, g1.u_counts.get(k, 0) / g1.n_cycles) for k in us],
        "s-",
        color=ACCENT_CYAN,
        linewidth=2.0,
        markersize=4.5,
        label=f"Collatz Glide Top 1% (E[u]={g1.mean_u:.3f})",
    )
    ax2.semilogy(
        us,
        [max(1e-6, p1.u_counts.get(k, 0) / p1.n_cycles) for k in us],
        "^-",
        color=ACCENT_AMBER,
        linewidth=1.8,
        markersize=4.5,
        label=f"Collatz Peak/m Top 1% (E[u]={p1.mean_u:.3f})",
    )
    ax2.semilogy(
        us,
        [0.5**k for k in us],
        ":",
        color=TEXT_PRIMARY,
        linewidth=1.3,
        label="Raw Z_2: Geom(0.5)",
    )
    ax2.semilogy(
        us,
        [g1.cramer_pu * ((1.0 - g1.cramer_pu) ** (k - 1)) for k in us],
        "--",
        color=ACCENT_CORAL,
        linewidth=1.8,
        label=f"Cramer Fit Glide 1% (p_u={g1.cramer_pu:.3f})",
    )
    ax2.set_title("Regenerated Drop Excess u = v2 - 1 (i >= 2)", color=TEXT_PRIMARY, fontsize=10.5)
    ax2.set_xlabel("Drop excess u = v2(3m'+1) - 1", color=TEXT_MUTED, fontsize=9)
    ax2.set_ylabel("Probability mass (log scale)", color=TEXT_MUTED, fontsize=9)
    ax2.set_xticks(us)
    ax2.set_ylim(1e-4, 0.9)
    ax2.legend(
        fontsize=7.3,
        facecolor=BG_DARK,
        edgecolor=GRID_COLOR,
        labelcolor=TEXT_PRIMARY,
        loc="lower left",
    )

    # Panel 3: Phase plane (E[t], E[u]) with exact 1D Cramer curve
    ax3 = axes[2]
    lam_grid = [(-0.08 + i * (0.72 / 120)) for i in range(121)]
    curve_et: list[float] = []
    curve_eu: list[float] = []
    for lam in lam_grid:
        pt, pu, _ = cramer_params(lam)
        curve_et.append(1.0 / pt)
        curve_eu.append(1.0 / pu)

    ax3.plot(
        curve_et,
        curve_eu,
        color=ACCENT_CORAL,
        linewidth=2.0,
        label="1D Cramer Tilt Curve",
        zorder=2,
    )
    et_zero = [1.85, 3.05]
    ax3.plot(
        et_zero,
        [ALPHA * x for x in et_zero],
        "--",
        color=GRID_COLOR,
        linewidth=1.2,
        label="Zero-Drift Line (mu = 0)",
        zorder=1,
    )
    ax3.scatter([2.0], [2.0], color=TEXT_PRIMARY, s=45, zorder=4, label="Raw Z_2 (2, 2)")

    plotted_collatz = [
        ("typical", "Collatz Typical", TEXT_MUTED, "o", (-24, -14)),
        ("glide_top1pct", "C-Glide 1%", ACCENT_CYAN, "s", (10, -9)),
        ("glide_top01pct", "C-Glide 0.1%", ACCENT_CYAN, "D", (10, 7)),
        ("peak_top1pct", "C-Peak 1%", ACCENT_AMBER, "^", (8, -4)),
        ("peak_top01pct", "C-Peak 0.1%", ACCENT_AMBER, "v", (-28, 10)),
    ]
    for key, label, color, marker, offset in plotted_collatz:
        st = collatz_stats[key]
        ax3.errorbar(
            st.mean_t,
            st.mean_u,
            xerr=2.0 * st.se_t,
            yerr=2.0 * st.se_u,
            fmt=marker,
            color=color,
            markersize=6,
            capsize=2.5,
            linewidth=1.1,
            zorder=5,
            label=label,
        )
        ax3.annotate(
            label,
            (st.mean_t, st.mean_u),
            textcoords="offset points",
            xytext=offset,
            fontsize=7.0,
            color=color,
        )

    plotted_mc = [
        ("mc_glide_top1pct", "MC-Glide 1%", ACCENT_EMERALD, "P", (-62, -10)),
        ("mc_peak_top1pct", "MC-Peak 1%", ACCENT_EMERALD, "*", (-62, 6)),
    ]
    for key, label, color, marker, offset in plotted_mc:
        st = mc_stats[key]
        ax3.errorbar(
            st.mean_t,
            st.mean_u,
            xerr=2.0 * st.se_t,
            yerr=2.0 * st.se_u,
            fmt=marker,
            color=color,
            markersize=6.5,
            capsize=2.5,
            linewidth=1.0,
            zorder=4,
            label=label,
        )
        ax3.annotate(
            label,
            (st.mean_t, st.mean_u),
            textcoords="offset points",
            xytext=offset,
            fontsize=7.0,
            color=color,
        )

    ax3.set_title("Phase Plane: Fuse Growth vs. Drop Excess", color=TEXT_PRIMARY, fontsize=10.5)
    ax3.set_xlabel("Mean regenerated fuse length E[t]", color=TEXT_MUTED, fontsize=9)
    ax3.set_ylabel("Mean regenerated drop excess E[u]", color=TEXT_MUTED, fontsize=9)
    ax3.set_xlim(1.85, 3.05)
    ax3.set_ylim(1.20, 2.15)
    ax3.legend(
        fontsize=6.6,
        facecolor=BG_DARK,
        edgecolor=GRID_COLOR,
        labelcolor=TEXT_PRIMARY,
        loc="upper right",
        ncol=2,
    )

    fig.suptitle(
        "H001: Syracuse Fuse-Drop Dynamics vs. Cramer-Tilted Z_2 Model (odd m in [3, 199,999])",
        color=TEXT_PRIMARY,
        fontsize=12,
        fontweight="bold",
        y=1.01,
    )
    fig.text(
        0.5,
        -0.02,
        "Primary sample: regenerated interior glide cycles (i >= 2, excluding censored exit cycle). Error bars show +/-2 SE.",
        ha="center",
        color=TEXT_MUTED,
        fontsize=8.2,
    )
    fig.subplots_adjust(wspace=0.24)
    _ = canvas
    return save_figure(fig, output_path)


# ---------------------------------------------------------------------------
# Full Experiment Runner
# ---------------------------------------------------------------------------


def _format_p(p: float | None) -> str:
    if p is None:
        return "N/A"
    if p < 1e-300:
        return "<1e-300"
    return f"{p:.3e}"


def run_full_experiment(
    *,
    max_odd: int = MAX_ODD_START,
    max_bits_track1: int = 16,
    mc_walks: int = MC_NONTRIVIAL_WALKS,
    generate_plot: bool = True,
    figure_path: Path = DEFAULT_FIGURE_PATH,
) -> dict[str, Any]:
    """Run Track 1, Track 2, MC finite-walk control, and optionally render the figure."""
    t0 = time.perf_counter()
    track1 = run_track1_verification(max_bits=max_bits_track1)
    t1 = time.perf_counter()

    records: list[GlideRecord] = [
        decompose_glide_cycles(m) for m in range(3, max_odd + 1, 2)
    ]
    t2 = time.perf_counter()

    total_odd = len(records)
    one_step_drop = sum(1 for r in records if r.syracuse_steps == 1)
    nontrivial_count = total_odd - one_step_drop
    has_regen_count = sum(1 for r in records if len(r.cycles) >= 3)

    # Strict records (ascending m)
    strict_glide_records: list[GlideRecord] = []
    best_glide = -1
    strict_peak_records: list[GlideRecord] = []
    best_peak_num, best_peak_den = -1, 1
    for rec in records:
        if rec.syracuse_steps > best_glide:
            best_glide = rec.syracuse_steps
            strict_glide_records.append(rec)
        if rec.glide_peak * best_peak_den > best_peak_num * rec.start:
            best_peak_num, best_peak_den = rec.glide_peak, rec.start
            strict_peak_records.append(rec)

    top1_count = max(1, total_odd // 100)
    top01_count = max(1, total_odd // 1000)

    by_glide = sorted(records, key=lambda r: (-r.syracuse_steps, r.start))
    # Exact peak-ratio sort via Fraction (zero float)
    by_peak = sorted(records, key=lambda r: (-r.peak_ratio, r.start))

    cohorts: dict[str, list[GlideRecord]] = {
        "typical": [r for r in records if len(r.cycles) >= 3],
        "typical_bits_10_13": [
            r for r in records if 10 <= r.bit_length <= 13 and len(r.cycles) >= 3
        ],
        "typical_bits_14_15": [
            r for r in records if 14 <= r.bit_length <= 15 and len(r.cycles) >= 3
        ],
        "typical_bits_16_17": [
            r for r in records if 16 <= r.bit_length <= 17 and len(r.cycles) >= 3
        ],
        "typical_bits_18": [
            r for r in records if r.bit_length == 18 and len(r.cycles) >= 3
        ],
        "glide_top1pct": by_glide[:top1_count],
        "glide_top01pct": by_glide[:top01_count],
        "peak_top1pct": by_peak[:top1_count],
        "peak_top01pct": by_peak[:top01_count],
    }

    collatz_primary: dict[str, SliceStats] = {}
    for name, recs in cohorts.items():
        sl, bsl = _extract_slice(recs, "regenerated_interior")
        if any(len(item) > 0 for item in sl):
            collatz_primary[name] = analyze_slice(
                name, "regenerated_interior", sl, orbit_bit_slices=bsl
            )

    # Secondary diagnostic slices for key cohorts
    collatz_secondary: dict[tuple[str, str], SliceStats] = {}
    for cname in ("typical", "glide_top1pct", "peak_top1pct"):
        for sname in ("all_interior", "initial_cycle", "exit_cycle"):
            sl, bsl = _extract_slice(cohorts[cname], sname)
            collatz_secondary[(cname, sname)] = analyze_slice(
                cname, sname, sl, orbit_bit_slices=bsl
            )

    # Finite-walk barrier MC control (200k m == 3 mod 4 walks represent 2 * mc_walks odd starts)
    mc_list, mc_cap_hits = run_mc_barrier_control(num_walks=mc_walks, seed=MC_SEED)
    t3 = time.perf_counter()

    mc_total_odd_equiv = 2 * mc_walks
    mc_top1_count = max(1, mc_total_odd_equiv // 100)
    mc_top01_count = max(1, mc_total_odd_equiv // 1000)
    max_div = max(w.peak_div for w in mc_list)

    mc_by_glide = sorted(mc_list, key=lambda w: -w.syracuse_steps)
    mc_by_peak = sorted(
        mc_list,
        key=lambda w: -(w.peak_p3 << (max_div - w.peak_div)),
    )
    mc_cohorts = {
        "mc_typical": [w for w in mc_list if len(w.cycles) >= 3],
        "mc_glide_top1pct": mc_by_glide[:mc_top1_count],
        "mc_glide_top01pct": mc_by_glide[:mc_top01_count],
        "mc_peak_top1pct": mc_by_peak[:mc_top1_count],
        "mc_peak_top01pct": mc_by_peak[:mc_top01_count],
    }
    mc_primary: dict[str, SliceStats] = {}
    for name, walks in mc_cohorts.items():
        mc_primary[name] = analyze_slice(
            name,
            "regenerated_interior",
            [w.cycles[1:-1] for w in walks],
            orbit_bit_slices=None,
        )

    saved_fig: Path | None = None
    if generate_plot:
        saved_fig = render_figure(collatz_primary, mc_primary, figure_path)
    t4 = time.perf_counter()

    # Pseudoreplication deduplication & Collatz-vs-MC 2-sample comparisons
    dedup_summary: dict[str, dict[str, Any]] = {}
    collatz_vs_mc: dict[str, dict[str, Any]] = {}
    for cname, mc_name in (
        ("typical", "mc_typical"),
        ("glide_top1pct", "mc_glide_top1pct"),
        ("glide_top01pct", "mc_glide_top01pct"),
        ("peak_top1pct", "mc_peak_top1pct"),
        ("peak_top01pct", "mc_peak_top01pct"),
    ):
        dd = deduplicate_regenerated_interior(cohorts[cname])
        dedup_summary[cname] = dd
        mc_st = mc_primary[mc_name]
        raw_st = collatz_primary[cname]
        collatz_vs_mc[cname] = {
            "raw_t": two_sample_chi2(raw_st.t_counts, mc_st.t_counts),
            "raw_u": two_sample_chi2(raw_st.u_counts, mc_st.u_counts),
            "dedup_t": two_sample_chi2(dd["t_counts"], mc_st.t_counts),
            "dedup_u": two_sample_chi2(dd["u_counts"], mc_st.u_counts),
        }

    peak_simpson = pre_post_peak_correlations(cohorts["peak_top1pct"])

    return {
        "timings": {
            "track1_s": t1 - t0,
            "track2_decompose_s": t2 - t1,
            "mc_s": t3 - t2,
            "plot_s": t4 - t3,
            "total_s": t4 - t0,
        },
        "counts": {
            "total_odd": total_odd,
            "one_step_drop": one_step_drop,
            "nontrivial_m3mod4": nontrivial_count,
            "has_regenerated_interior": has_regen_count,
            "top1_count": top1_count,
            "top01_count": top01_count,
            "mc_cap_hits": mc_cap_hits,
        },
        "track1": track1,
        "collatz_primary": collatz_primary,
        "collatz_secondary": collatz_secondary,
        "mc_primary": mc_primary,
        "dedup_summary": dedup_summary,
        "collatz_vs_mc": collatz_vs_mc,
        "peak_simpson": peak_simpson,
        "strict_glide_records": strict_glide_records,
        "strict_peak_records": strict_peak_records,
        "figure_path": saved_fig,
    }


def _print_summary(out: dict[str, Any]) -> None:
    tr1: Track1Summary = out["track1"]
    cnt = out["counts"]
    tm = out["timings"]
    print("=== H001 Fuse-Chain Dynamics & Glide Large Deviations ===")
    print(
        f"Timings: track1={tm['track1_s']:.2f}s, track2={tm['track2_decompose_s']:.2f}s, "
        f"mc={tm['mc_s']:.2f}s, plot={tm['plot_s']:.2f}s, total={tm['total_s']:.2f}s"
    )
    print(
        f"[Track 1] B <= {tr1.max_bits}: total={tr1.total_chains}, "
        f"verified={tr1.verified_chains}, failures={tr1.failures}, "
        f"mod3={tr1.mod3_residue_counts}, classic_27={tr1.classic_27_witness}"
    )
    print(
        f"[Track 2 Domain] odd_total={cnt['total_odd']}, one_step_drop={cnt['one_step_drop']}, "
        f"nontrivial={cnt['nontrivial_m3mod4']}, regen_ge_3cycles={cnt['has_regenerated_interior']}, "
        f"mc_cap_hits={cnt['mc_cap_hits']}"
    )
    print("\n--- Primary Sample: Regenerated Interior Cycles (i >= 2, excluding exit) ---")
    header = (
        f"{'Cohort':<20} {'N_orb':>6} {'N_cyc':>7} {'E[t]+/-SE':>15} "
        f"{'E[u]+/-SE':>15} {'lam*':>7} {'chi2_t(p)':>18} {'chi2_u(p)':>18} "
        f"{'r(t,t+) z':>12} {'r(u,t+) z':>12}"
    )
    print(header)
    for label, mapping in (("Collatz", out["collatz_primary"]), ("MC", out["mc_primary"])):
        _ = label
        for name, st in mapping.items():
            c = st.corr_all
            print(
                f"{name:<20} {st.n_orbits:>4}/{st.total_cohort_orbits:<4} {st.n_cycles:>6} "
                f"{st.mean_t:>6.4f}+/-{st.se_t:<6.4f} "
                f"{st.mean_u:>6.4f}+/-{st.se_u:<6.4f} "
                f"{st.cramer_lambda:>7.4f} "
                f"{st.gof_t_cramer.chi2_stat:>7.2f}({_format_p(st.gof_t_cramer.p_value):>9}) "
                f"{st.gof_u_cramer.chi2_stat:>7.2f}({_format_p(st.gof_u_cramer.p_value):>9}) "
                f"{c.pearson_tt:>6.3f}({c.z_tt:>4.1f}) "
                f"{c.pearson_ut:>6.3f}({c.z_ut:>4.1f})"
            )

    print("\n--- Upward Orbit-Merging Deduplication & 2-Sample Collatz-vs-MC Test ---")
    for name, dd in out["dedup_summary"].items():
        cmp_mc = out["collatz_vs_mc"][name]
        dt_chi, dt_df, dt_p = cmp_mc["dedup_t"]
        du_chi, du_df, du_p = cmp_mc["dedup_u"]
        print(
            f"{name:<15} raw={dd['raw_cycles']:>5} uniq={dd['unique_cycles']:>5} "
            f"shared={dd['shared_fraction']*100:>5.1f}% "
            f"uniq_E[t]={dd['mean_t']:.4f}+/-{dd['se_t']:.4f} "
            f"uniq_E[u]={dd['mean_u']:.4f}+/-{dd['se_u']:.4f} | "
            f"dedup_vs_MC: t_chi2={dt_chi:.2f}(df={dt_df},p={_format_p(dt_p)}) "
            f"u_chi2={du_chi:.2f}(df={du_df},p={_format_p(du_p)})"
        )

    ps = out["peak_simpson"]
    print(
        f"\n--- Simpson Split (peak_top1pct) ---\n"
        f"pre_peak : pairs={ps['pre_peak'].n_pairs:>5} r(u,t+)={ps['pre_peak'].pearson_ut:+.4f} (z={ps['pre_peak'].z_ut:+.2f})\n"
        f"post_peak: pairs={ps['post_peak'].n_pairs:>5} r(u,t+)={ps['post_peak'].pearson_ut:+.4f} (z={ps['post_peak'].z_ut:+.2f})"
    )

    print("\n--- Truncated-Safe Lag-1 Control (t_i <= bits//2, Collatz) ---")
    for name in ("typical", "glide_top1pct", "glide_top01pct", "peak_top1pct", "peak_top01pct"):
        st = out["collatz_primary"][name]
        cs = st.corr_truncated_safe
        if cs is not None:
            print(
                f"{name:<18} pairs={cs.n_pairs:>6} "
                f"r(t,t+)={cs.pearson_tt:>+.4f} (z={cs.z_tt:>+.2f}, rho={cs.spearman_tt:>+.4f}) "
                f"r(u,t+)={cs.pearson_ut:>+.4f} (z={cs.z_ut:>+.2f}, rho={cs.spearman_ut:>+.4f}) "
                f"r(t,u)={cs.pearson_tu:>+.4f} (z={cs.z_tu:>+.2f})"
            )

    print("\n--- Secondary Slices (initial_cycle vs exit_cycle vs all_interior) ---")
    for (cname, sname), st in out["collatz_secondary"].items():
        print(
            f"{cname:<14} {sname:<14} N_cyc={st.n_cycles:>6} "
            f"E[t]={st.mean_t:.4f} E[u]={st.mean_u:.4f} drift={st.mean_drift:+.4f}"
        )

    print("\n--- Strict Glide Records (last 5) ---")
    for rec in out["strict_glide_records"][-5:]:
        print(
            f"m={rec.start} syr_steps={rec.syracuse_steps} cycles={len(rec.cycles)} "
            f"peak/m={float(rec.peak_ratio):.2f}"
        )
    print("--- Strict Peak/m Records (last 5) ---")
    for rec in out["strict_peak_records"][-5:]:
        print(
            f"m={rec.start} peak/m={float(rec.peak_ratio):.4f} "
            f"({rec.glide_peak}/{rec.start}) syr_steps={rec.syracuse_steps}"
        )
    if out["figure_path"] is not None:
        print(f"\nFigure saved to: {out['figure_path']}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Run H001 fuse-chain experiment.")
    parser.add_argument(
        "--no-plot", action="store_true", help="Skip generating the dark-mode PNG figure."
    )
    args = parser.parse_args()
    out = run_full_experiment(generate_plot=not args.no_plot)
    _print_summary(out)


if __name__ == "__main__":
    main()
