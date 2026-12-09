"""H003: Joint modular sieving (mod 2^k * 3^r) with algebraic coalescence and Pareto analysis."""

from __future__ import annotations

from collections import deque
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
import math
from pathlib import Path
import sys
import time
from typing import Any

_REPO_ROOT = Path(__file__).resolve().parents[2]
_SRC_DIR = _REPO_ROOT / "src"
if str(_SRC_DIR) not in sys.path:
    sys.path.insert(0, str(_SRC_DIR))

from collatz_lab.core.maps import step_terras
from collatz_lab.parity.sieve import SieveResult, sieve_mod_2k
from collatz_lab.tree.inverse import is_dead_leaf
from collatz_lab.viz._style import (
    ACCENT_AMBER,
    ACCENT_CORAL,
    ACCENT_CYAN,
    ACCENT_EMERALD,
    ACCENT_SLATE,
    BG_DARK,
    GRID_COLOR,
    PANEL_DARK,
    TEXT_MUTED,
    TEXT_PRIMARY,
    create_figure,
    save_figure,
    style_axes,
)

DEFAULT_FIG_PATH = Path(__file__).resolve().parent / "figures" / "h003_joint_sieve_pareto.png"

_INV2_CACHE: dict[tuple[int, int], int] = {}
_POW3_CACHE: dict[int, int] = {0: 1}


def _pow3(e: int) -> int:
    val = _POW3_CACHE.get(e)
    if val is None:
        val = 3**e
        _POW3_CACHE[e] = val
    return val


def _inv2_pow_mod_3_pow(j: int, e: int) -> int:
    """Return (2^j)^(-1) mod 3^e cleanly for e >= 0."""
    if e <= 0:
        return 0
    key = (j, e)
    val = _INV2_CACHE.get(key)
    if val is None:
        val = pow(1 << j, -1, _pow3(e))
        _INV2_CACHE[key] = val
    return val


@dataclass(frozen=True, slots=True)
class CoalescenceCertificate:
    """Exact affine certificate showing T^j(n) = T^L(n') with 1 <= n' < n."""

    kind: str  # "descent" | "preimage" | "contraction" | "slope1"
    j: int
    m: int
    constant_c: int
    word: tuple[int, ...]  # 0 for U_0(y) = 2y, 1 for U_1(y) = (2y - 1) // 3
    a: int
    b: int
    constant_d: int
    coeff_a: int
    coeff_b: int
    coeff_q: int
    cutoff: int


@dataclass(frozen=True, slots=True)
class PreimageSieveResult:
    """Exact result of pure j=0 inverse preimage sieving mod 3^r."""

    r: int
    modulus: int
    eliminated_count: int
    surviving_residues: tuple[int, ...]
    threshold: int
    certificates: dict[int, CoalescenceCertificate] | None = None

    @property
    def surviving_fraction_exact(self) -> Fraction:
        return Fraction(len(self.surviving_residues), self.modulus)

    @property
    def eliminated_fraction_exact(self) -> Fraction:
        return Fraction(self.eliminated_count, self.modulus)


@dataclass(frozen=True, slots=True)
class Mod2kCoalescenceResult:
    """Exact result of Regime B(k): mod 2^k descent plus free mod 2^k coalescence."""

    k: int
    modulus: int
    eliminated_count: int
    surviving_residues: tuple[int, ...]
    threshold: int
    descent_count: int
    contraction_count: int
    slope1_count: int
    certificates: dict[int, CoalescenceCertificate] | None = None

    @property
    def surviving_fraction_exact(self) -> Fraction:
        return Fraction(len(self.surviving_residues), self.modulus)

    @property
    def eliminated_fraction_exact(self) -> Fraction:
        return Fraction(self.eliminated_count, self.modulus)


@dataclass(frozen=True, slots=True)
class JointSieveResult:
    """Exact result of Regime D(k, r): coupled modular sieve mod 2^k * 3^r."""

    k: int
    r: int
    modulus: int
    eliminated_count: int
    surviving_count: int
    threshold: int
    descent_classes: int
    free_mod2k_contraction_classes: int
    free_mod2k_slope1_classes: int
    preimage_j0_classes: int
    tree_coupled_classes: int
    coupled_extra_vs_bc: int
    rescued_dead_leaves_vs_bc: int
    surviving_pairs: tuple[tuple[int, int], ...] | None = None
    certificates: dict[tuple[int, int], CoalescenceCertificate] | None = None

    @property
    def surviving_fraction_exact(self) -> Fraction:
        return Fraction(self.surviving_count, self.modulus)

    @property
    def eliminated_fraction_exact(self) -> Fraction:
        return Fraction(self.eliminated_count, self.modulus)


@dataclass(frozen=True, slots=True)
class ParetoPoint:
    """Single candidate point on a sieve efficiency vs. memory budget trade-off."""

    regime: str
    k: int
    r: int
    budget: int
    surviving_fraction: Fraction
    threshold: int


def crt_combine(res_2: int, k: int, res_3: int, r: int) -> int:
    """Return the unique residue x mod (2^k * 3^r) with x == res_2 (mod 2^k), x == res_3 (mod 3^r)."""
    if k < 0 or r < 0:
        raise ValueError(f"k and r must be non-negative, got k={k}, r={r}.")
    if k == 0 and r == 0:
        return 0
    if r == 0:
        return res_2 & ((1 << k) - 1)
    if k == 0:
        return res_3 % _pow3(r)
    mod2 = 1 << k
    mod3 = _pow3(r)
    inv_mod2 = pow(mod2, -1, mod3)
    t = ((res_3 - res_2) * inv_mod2) % mod3
    return (res_2 + mod2 * t) % (mod2 * mod3)


def _build_certificate(
    *,
    kind: str,
    j: int,
    m: int,
    constant_c: int,
    word: tuple[int, ...],
    a: int,
    b: int,
    constant_d: int,
    raw_a: int,
    raw_b: int,
    raw_q: int,
    cutoff: int,
) -> CoalescenceCertificate:
    g = math.gcd(math.gcd(raw_a, abs(raw_b)), raw_q)
    return CoalescenceCertificate(
        kind=kind,
        j=j,
        m=m,
        constant_c=constant_c,
        word=word,
        a=a,
        b=b,
        constant_d=constant_d,
        coeff_a=raw_a // g,
        coeff_b=raw_b // g,
        coeff_q=raw_q // g,
        cutoff=cutoff,
    )


def find_coalescence_certificate(
    y_mod: int,
    j: int,
    m: int,
    constant_c: int,
    r: int,
    *,
    forbid_first: int | None = None,
    b_min: int = 1,
    use_double_u0_skip: bool = True,
) -> CoalescenceCertificate | None:
    """Exhaustively search all uniform affine backward paths U_w(T^j(n)) < n.

    Uses the exact necessary-and-sufficient bound ``b <= m + r`` and exact integer
    branch-and-bound ``2^(a + m + r) <= 2^j * 3^r``.
    """
    b_max = m + r
    if b_max <= 0:
        return None
    if y_mod % 3 == 0:
        return None

    p3_r = _pow3(r)
    rhs = p3_r << j
    if (1 << (m + r)) > rhs:
        return None

    p3_m = _pow3(m)
    mod_init = _pow3(b_max)
    effective_b_min = max(1, b_min)

    # State: (rem mod 3^(b_max - b), mod_cur, b, a, 3^b, D_w, word)
    queue: deque[tuple[int, int, int, int, int, int, tuple[int, ...]]] = deque(
        [(y_mod % mod_init, mod_init, 0, 0, 1, 0, ())]
    )

    while queue:
        rem, mod_cur, b, a, p3_b, const_d, word = queue.popleft()
        is_root = a == 0 and b == 0

        # Branch 1: odd inverse U_1(y) = (2y - 1) / 3, valid iff rem == 2 (mod 3).
        if b < b_max and (rem % 3 == 2) and not (is_root and forbid_first == 1):
            nb = b + 1
            nl = a + nb
            np3_b = p3_b * 3
            nd = 2 * const_d + p3_b
            nword = word + (1,)

            if nb >= effective_b_min:
                raw_a = p3_m << nl
                raw_q = np3_b << j
                raw_b = (constant_c << nl) - (nd << j)
                if raw_a < raw_q:
                    cutoff = 0 if raw_b <= 0 else raw_b // (raw_q - raw_a)
                    kind = "preimage" if j == 0 else "contraction"
                    return _build_certificate(
                        kind=kind,
                        j=j,
                        m=m,
                        constant_c=constant_c,
                        word=nword,
                        a=a,
                        b=nb,
                        constant_d=nd,
                        raw_a=raw_a,
                        raw_b=raw_b,
                        raw_q=raw_q,
                        cutoff=cutoff,
                    )
                if raw_a == raw_q and raw_b < 0:
                    return _build_certificate(
                        kind="slope1",
                        j=j,
                        m=m,
                        constant_c=constant_c,
                        word=nword,
                        a=a,
                        b=nb,
                        constant_d=nd,
                        raw_a=raw_a,
                        raw_b=raw_b,
                        raw_q=raw_q,
                        cutoff=0,
                    )

            if nb < b_max:
                nmod = mod_cur // 3
                nrem = ((2 * rem - 1) // 3) % nmod
                if nrem % 3 != 0:
                    queue.append((nrem, nmod, nb, a, np3_b, nd, nword))

        # Branch 0: even inverse U_0(y) = 2y.
        if not (is_root and forbid_first == 0):
            na = a + 1
            req_a = na + 1 if (use_double_u0_skip and rem % 3 == 2) else na
            if (1 << (req_a + m + r)) <= rhs:
                nrem = (2 * rem) % mod_cur
                queue.append((nrem, mod_cur, b, na, p3_b, 2 * const_d, word + (0,)))

    return None


def preimage_sieve_mod_3r(r: int, *, store_certificates: bool = False) -> PreimageSieveResult:
    """Run Regime pre(r): pure j=0 inverse preimage sieving mod 3^r."""
    if r < 0:
        raise ValueError(f"Exponent r must be non-negative, got {r}.")
    if r == 0:
        return PreimageSieveResult(
            r=0,
            modulus=1,
            eliminated_count=0,
            surviving_residues=(0,),
            threshold=0,
            certificates={} if store_certificates else None,
        )

    modulus = _pow3(r)
    survivors: list[int] = []
    certs: dict[int, CoalescenceCertificate] | None = {} if store_certificates else None
    max_cutoff = 0

    for s in range(modulus):
        if is_dead_leaf(s):
            survivors.append(s)
            continue
        cert = find_coalescence_certificate(s, j=0, m=0, constant_c=0, r=r, forbid_first=None)
        if cert is None:
            survivors.append(s)
        else:
            if cert.cutoff > max_cutoff:
                max_cutoff = cert.cutoff
            if certs is not None:
                certs[s] = cert

    return PreimageSieveResult(
        r=r,
        modulus=modulus,
        eliminated_count=modulus - len(survivors),
        surviving_residues=tuple(survivors),
        threshold=max_cutoff,
        certificates=certs,
    )


def coalescence_sieve_mod_2k(
    k: int,
    *,
    store_certificates: bool = False,
    use_non_backtrack: bool = True,
    use_double_u0_skip: bool = True,
) -> Mod2kCoalescenceResult:
    """Run Regime B(k): mod 2^k descent plus free mod 2^k coalescence."""
    if k < 1:
        raise ValueError(f"Bit width k must be at least 1, got {k}.")

    # Frontier tuples: (res_2 mod 2^(j-1), T^(j-1)(res_2), m, 3^m, C)
    frontier: list[tuple[int, int, int, int, int]] = [(0, 0, 0, 1, 0)]
    max_cutoff = 0
    descent_count = 0
    contraction_count = 0
    slope1_count = 0
    certs: dict[int, CoalescenceCertificate] | None = {} if store_certificates else None

    for j in range(1, k + 1):
        step_bit = 1 << (j - 1)
        denom = 1 << j
        branch_weight = 1 << (k - j)
        next_frontier: list[tuple[int, int, int, int, int]] = []

        for res_2, current_val, m, p3_m, constant_c in frontier:
            for offset in (0, step_bit):
                child_res = res_2 + offset
                child_val = current_val if offset == 0 else current_val + p3_m
                last_bit = child_val & 1

                if last_bit == 0:
                    next_val = child_val >> 1
                    next_m = m
                    next_p3 = p3_m
                    next_c = constant_c
                else:
                    next_val = (3 * child_val + 1) >> 1
                    next_m = m + 1
                    next_p3 = 3 * p3_m
                    next_c = 3 * constant_c + step_bit

                if next_p3 < denom:
                    cutoff = next_c // (denom - next_p3)
                    if cutoff > max_cutoff:
                        max_cutoff = cutoff
                    descent_count += branch_weight
                    if certs is not None:
                        cert = _build_certificate(
                            kind="descent",
                            j=j,
                            m=next_m,
                            constant_c=next_c,
                            word=(),
                            a=0,
                            b=0,
                            constant_d=0,
                            raw_a=next_p3,
                            raw_b=next_c,
                            raw_q=denom,
                            cutoff=cutoff,
                        )
                        for t in range(branch_weight):
                            certs[child_res + (t << j)] = cert
                    continue

                cert: CoalescenceCertificate | None = None
                if next_m >= 1:
                    y_mod = (next_c * _inv2_pow_mod_3_pow(j, next_m)) % next_p3
                    cert = find_coalescence_certificate(
                        y_mod,
                        j=j,
                        m=next_m,
                        constant_c=next_c,
                        r=0,
                        forbid_first=last_bit if use_non_backtrack else None,
                        use_double_u0_skip=use_double_u0_skip,
                    )

                if cert is not None:
                    if cert.cutoff > max_cutoff:
                        max_cutoff = cert.cutoff
                    if cert.kind == "slope1":
                        slope1_count += branch_weight
                    else:
                        contraction_count += branch_weight
                    if certs is not None:
                        for t in range(branch_weight):
                            certs[child_res + (t << j)] = cert
                    continue

                next_frontier.append((child_res, next_val, next_m, next_p3, next_c))

        frontier = next_frontier

    modulus = 1 << k
    survivors = tuple(sorted(node[0] for node in frontier))
    eliminated = modulus - len(survivors)
    return Mod2kCoalescenceResult(
        k=k,
        modulus=modulus,
        eliminated_count=eliminated,
        surviving_residues=survivors,
        threshold=max_cutoff,
        descent_count=descent_count,
        contraction_count=contraction_count,
        slope1_count=slope1_count,
        certificates=certs,
    )


def _expand_b_survivor_set(k: int, *, use_non_backtrack: bool = True) -> set[int]:
    if k == 0:
        return {0}
    return set(coalescence_sieve_mod_2k(k, use_non_backtrack=use_non_backtrack).surviving_residues)


def joint_sieve_mod_2k_3r(
    k: int,
    r: int,
    *,
    store_survivors: bool = False,
    store_certificates: bool = False,
    use_non_backtrack: bool = True,
    use_double_u0_skip: bool = True,
    b_res: Mod2kCoalescenceResult | None = None,
    pre_res: PreimageSieveResult | None = None,
) -> JointSieveResult:
    """Run Regime D(k, r): full coupled modular sieve mod 2^k * 3^r."""
    if k < 0 or r < 0:
        raise ValueError(f"k and r must be non-negative, got k={k}, r={r}.")
    if b_res is not None and b_res.k != k:
        raise ValueError(f"Precomputed b_res.k={b_res.k} does not match k={k}.")
    if pre_res is not None and pre_res.r != r:
        raise ValueError(f"Precomputed pre_res.r={pre_res.r} does not match r={r}.")

    pre = pre_res if pre_res is not None else preimage_sieve_mod_3r(r, store_certificates=store_certificates)
    p3_r = pre.modulus
    mod2 = 1 << k
    modulus = mod2 * p3_r

    if k == 0:
        certs_k0: dict[tuple[int, int], CoalescenceCertificate] | None = None
        if store_certificates:
            certs_k0 = {
                (0, s): cert
                for s, cert in (pre.certificates or {}).items()
            }
        return JointSieveResult(
            k=0,
            r=r,
            modulus=modulus,
            eliminated_count=pre.eliminated_count,
            surviving_count=len(pre.surviving_residues),
            threshold=pre.threshold,
            descent_classes=0,
            free_mod2k_contraction_classes=0,
            free_mod2k_slope1_classes=0,
            preimage_j0_classes=pre.eliminated_count,
            tree_coupled_classes=0,
            coupled_extra_vs_bc=0,
            rescued_dead_leaves_vs_bc=0,
            surviving_pairs=tuple((0, s) for s in pre.surviving_residues) if store_survivors else None,
            certificates=certs_k0,
        )

    b_result = (
        b_res
        if b_res is not None
        else coalescence_sieve_mod_2k(
            k,
            use_non_backtrack=use_non_backtrack,
            use_double_u0_skip=use_double_u0_skip,
        )
    )
    surv_b_set = set(b_result.surviving_residues)
    surv_pre_set = set(pre.surviving_residues)

    init_mask = 0
    for s in pre.surviving_residues:
        init_mask |= 1 << s

    max_cutoff = pre.threshold
    preimage_j0_classes = pre.eliminated_count * mod2
    descent_classes = 0
    free_contr_classes = 0
    free_slope1_classes = 0
    tree_coupled_classes = 0
    coupled_extra_vs_bc = 0
    rescued_dead_leaves_vs_bc = 0

    certs: dict[tuple[int, int], CoalescenceCertificate] | None = {} if store_certificates else None
    if certs is not None and pre.certificates is not None:
        for s, cert in pre.certificates.items():
            for r2 in range(mod2):
                certs[(r2, s)] = cert

    # Frontier tuples: (res_2 mod 2^(j-1), T^(j-1)(res_2), m, 3^m, C, alive_res3_mask)
    frontier: list[tuple[int, int, int, int, int, int]] = [(0, 0, 0, 1, 0, init_mask)]

    for j in range(1, k + 1):
        step_bit = 1 << (j - 1)
        denom = 1 << j
        branch_weight = 1 << (k - j)
        next_frontier: list[tuple[int, int, int, int, int, int]] = []

        for res_2, current_val, m, p3_m, constant_c, mask in frontier:
            if mask == 0:
                continue
            for offset in (0, step_bit):
                child_res = res_2 + offset
                child_val = current_val if offset == 0 else current_val + p3_m
                last_bit = child_val & 1

                if last_bit == 0:
                    next_val = child_val >> 1
                    next_m = m
                    next_p3 = p3_m
                    next_c = constant_c
                else:
                    next_val = (3 * child_val + 1) >> 1
                    next_m = m + 1
                    next_p3 = 3 * p3_m
                    next_c = 3 * constant_c + step_bit

                if next_p3 < denom:
                    cutoff = next_c // (denom - next_p3)
                    if cutoff > max_cutoff:
                        max_cutoff = cutoff
                    descent_classes += mask.bit_count() * branch_weight
                    if certs is not None:
                        cert = _build_certificate(
                            kind="descent",
                            j=j,
                            m=next_m,
                            constant_c=next_c,
                            word=(),
                            a=0,
                            b=0,
                            constant_d=0,
                            raw_a=next_p3,
                            raw_b=next_c,
                            raw_q=denom,
                            cutoff=cutoff,
                        )
                        rem_m = mask
                        while rem_m:
                            lsb = rem_m & -rem_m
                            s = lsb.bit_length() - 1
                            rem_m ^= lsb
                            for t in range(branch_weight):
                                certs[(child_res + (t << j), s)] = cert
                    continue

                b_cert: CoalescenceCertificate | None = None
                if next_m >= 1:
                    y_mod_b = (next_c * _inv2_pow_mod_3_pow(j, next_m)) % next_p3
                    b_cert = find_coalescence_certificate(
                        y_mod_b,
                        j=j,
                        m=next_m,
                        constant_c=next_c,
                        r=0,
                        forbid_first=last_bit if use_non_backtrack else None,
                        use_double_u0_skip=use_double_u0_skip,
                    )

                if b_cert is not None:
                    if b_cert.cutoff > max_cutoff:
                        max_cutoff = b_cert.cutoff
                    killed = mask.bit_count() * branch_weight
                    if b_cert.kind == "slope1":
                        free_slope1_classes += killed
                    else:
                        free_contr_classes += killed
                    if certs is not None:
                        rem_m = mask
                        while rem_m:
                            lsb = rem_m & -rem_m
                            s = lsb.bit_length() - 1
                            rem_m ^= lsb
                            for t in range(branch_weight):
                                certs[(child_res + (t << j), s)] = b_cert
                    continue

                new_mask = mask
                if r >= 1:
                    e_tot = next_m + r
                    mod_tot = next_p3 * p3_r
                    inv2 = _inv2_pow_mod_3_pow(j, e_tot)
                    rem_m = mask
                    # Only search b >= m + 1 because any b <= m path is independent of s
                    # and would have pruned the whole node in Regime B above.
                    b_min_coupled = next_m + 1

                    while rem_m:
                        lsb = rem_m & -rem_m
                        s = lsb.bit_length() - 1
                        rem_m ^= lsb

                        y_mod = ((next_p3 * s + next_c) * inv2) % mod_tot
                        d_cert = find_coalescence_certificate(
                            y_mod,
                            j=j,
                            m=next_m,
                            constant_c=next_c,
                            r=r,
                            forbid_first=last_bit if use_non_backtrack else None,
                            b_min=b_min_coupled,
                            use_double_u0_skip=use_double_u0_skip,
                        )
                        if d_cert is not None:
                            new_mask &= ~lsb
                            tree_coupled_classes += branch_weight
                            if d_cert.cutoff > max_cutoff:
                                max_cutoff = d_cert.cutoff
                            for t in range(branch_weight):
                                r2_full = child_res + (t << j)
                                if r2_full in surv_b_set and s in surv_pre_set:
                                    coupled_extra_vs_bc += 1
                                    if s % 3 == 0:
                                        rescued_dead_leaves_vs_bc += 1
                                if certs is not None:
                                    certs[(r2_full, s)] = d_cert

                if new_mask != 0:
                    next_frontier.append((child_res, next_val, next_m, next_p3, next_c, new_mask))

        frontier = next_frontier

    surviving_count = 0
    surviving_pairs_list: list[tuple[int, int]] | None = [] if store_survivors else None
    for res_2, _, _, _, _, mask in frontier:
        surviving_count += mask.bit_count()
        if surviving_pairs_list is not None:
            rem_m = mask
            while rem_m:
                lsb = rem_m & -rem_m
                s = lsb.bit_length() - 1
                rem_m ^= lsb
                surviving_pairs_list.append((res_2, s))

    if surviving_pairs_list is not None:
        surviving_pairs_list.sort()

    eliminated_count = modulus - surviving_count
    return JointSieveResult(
        k=k,
        r=r,
        modulus=modulus,
        eliminated_count=eliminated_count,
        surviving_count=surviving_count,
        threshold=max_cutoff,
        descent_classes=descent_classes,
        free_mod2k_contraction_classes=free_contr_classes,
        free_mod2k_slope1_classes=free_slope1_classes,
        preimage_j0_classes=preimage_j0_classes,
        tree_coupled_classes=tree_coupled_classes,
        coupled_extra_vs_bc=coupled_extra_vs_bc,
        rescued_dead_leaves_vs_bc=rescued_dead_leaves_vs_bc,
        surviving_pairs=tuple(surviving_pairs_list) if surviving_pairs_list is not None else None,
        certificates=certs,
    )


def verify_certificate_on_integer(n: int, cert: CoalescenceCertificate) -> tuple[bool, int]:
    """Replay step_terras on n and n' to verify a certificate on a concrete positive integer."""
    if n <= cert.cutoff or n < 1:
        return False, -1
    if (cert.coeff_a * n + cert.coeff_b) % cert.coeff_q != 0:
        return False, -1

    n_prime = (cert.coeff_a * n + cert.coeff_b) // cert.coeff_q
    if n_prime < 1 or n_prime >= n:
        return False, n_prime

    y_n = n
    for _ in range(cert.j):
        y_n = step_terras(y_n)

    if cert.kind == "descent":
        return y_n == n_prime, n_prime

    y_prime = n_prime
    for _ in range(len(cert.word)):
        y_prime = step_terras(y_prime)
    return y_n == y_prime, n_prime


def compute_pareto_frontier(points: Sequence[ParetoPoint]) -> list[ParetoPoint]:
    """Return strictly non-dominated Pareto points ordered by exact (budget, surviving_fraction)."""
    regime_rank = {"A": 0, "B": 1, "C": 2, "BC": 3, "D": 4}
    ordered = sorted(
        points,
        key=lambda p: (
            p.budget,
            p.surviving_fraction,
            p.threshold,
            regime_rank.get(p.regime, 99),
            p.k,
            p.r,
        ),
    )
    frontier: list[ParetoPoint] = []
    best_fraction: Fraction | None = None
    for pt in ordered:
        if best_fraction is None or pt.surviving_fraction < best_fraction:
            frontier.append(pt)
            best_fraction = pt.surviving_fraction
    return frontier


def _plot_pareto_figure(
    pre_results: list[PreimageSieveResult],
    a_results: list[SieveResult],
    b_results: list[Mod2kCoalescenceResult],
    joint_results: list[JointSieveResult],
    single_points: list[ParetoPoint],
    single_frontier: list[ParetoPoint],
    factored_points: list[ParetoPoint],
    factored_frontier: list[ParetoPoint],
    output_path: Path,
) -> Path:
    fig, _ = create_figure((18.5, 5.8), dpi=180)
    ax1, ax2, ax3 = fig.subplots(1, 3)
    for ax in (ax1, ax2, ax3):
        style_axes(ax)
        ax.grid(True, color=GRID_COLOR, linewidth=0.5, alpha=0.45)

    # Panel 1: Exact Decomposition — A(k), B(k), and pre(r) vs 1/3 floor
    k_vals = [res.bits for res in a_results]
    sa_pct = [100.0 * float(Fraction(len(res.surviving_residues), res.modulus)) for res in a_results]
    sb_pct = [100.0 * float(res.surviving_fraction_exact) for res in b_results]
    ax1.plot(k_vals, sa_pct, marker="o", ms=4.5, lw=2.0, color=ACCENT_CYAN, label="A(k): pure descent mod 2^k")
    ax1.plot(k_vals, sb_pct, marker="s", ms=4.5, lw=2.0, color=ACCENT_EMERALD, label="B(k): + free mod 2^k coalescence")
    ax1.set_yscale("log")
    ax1.set_xlabel("Binary bit width k (for A, B)  |  Ternary depth r (inset)", color=TEXT_PRIMARY, fontsize=9)
    ax1.set_ylabel("Surviving fraction (%)", color=TEXT_PRIMARY, fontsize=9)
    ax1.set_title("1. Exact Elimination Decomposition", color=TEXT_PRIMARY, fontsize=11, pad=8)
    ax1.set_xticks(range(2, max(k_vals) + 1, 2))
    ax1.legend(loc="lower left", fontsize=7.8, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Clean inset for pre(r) vs 1/3 dead-leaf floor
    ax_in = ax1.inset_axes([0.50, 0.50, 0.46, 0.43])
    style_axes(ax_in)
    ax_in.grid(True, color=GRID_COLOR, linewidth=0.4, alpha=0.4)
    r_vals = [res.r for res in pre_results]
    spre_pct = [100.0 * float(res.surviving_fraction_exact) for res in pre_results]
    ax_in.plot(r_vals, spre_pct, marker="^", ms=4.5, lw=1.8, color=ACCENT_AMBER, label="pre(r) mod 3^r")
    ax_in.axhline(100.0 / 3.0, color=ACCENT_CORAL, ls="--", lw=1.2, label="Dead-leaf floor 1/3")
    ax_in.set_title("Pure preimage S_pre(r)", color=TEXT_PRIMARY, fontsize=8.2, pad=3)
    ax_in.set_xticks(r_vals)
    ax_in.set_ylim(25, 108)
    ax_in.tick_params(labelsize=7)
    ax_in.legend(loc="upper right", fontsize=6.8, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel 2: Single-Modulus Pareto Frontier M = 2^k * 3^r
    regime_styles = {
        "A": (ACCENT_CYAN, "o", "A(k): descent only", 0.55, 22),
        "B": (ACCENT_EMERALD, "s", "B(k): + free coalescence", 0.70, 26),
        "C": ("#60a5fa", "^", "C(k,r): A x pre(r)", 0.40, 18),
        "BC": (ACCENT_AMBER, "D", "BC(k,r): B x pre(r)", 0.55, 22),
        "D": (ACCENT_CORAL, "*", "D(k,r): coupled 2^k*3^r", 0.85, 58),
    }
    for reg in ("A", "C", "B", "BC", "D"):
        pts = [p for p in single_points if p.regime == reg]
        if not pts:
            continue
        color, marker, label, alpha, size = regime_styles[reg]
        xs = [math.log2(p.budget) for p in pts]
        ys = [100.0 * float(p.surviving_fraction) for p in pts]
        ax2.scatter(xs, ys, color=color, marker=marker, s=size, alpha=alpha, label=label, zorder=3 if reg != "D" else 4)

    fx = [math.log2(p.budget) for p in single_frontier]
    fy = [100.0 * float(p.surviving_fraction) for p in single_frontier]
    ax2.plot(fx, fy, color=TEXT_PRIMARY, lw=1.6, ls="-", alpha=0.9, label="Exact Pareto frontier", zorder=5)

    # Annotate select frontier milestones without crowding
    last_x = -99.0
    for idx, pt in enumerate(single_frontier):
        x_pt = math.log2(pt.budget)
        is_last = idx == len(single_frontier) - 1
        if x_pt - last_x >= 2.2 or is_last:
            y_pt = 100.0 * float(pt.surviving_fraction)
            if is_last:
                offset = (-42, -13)
            elif pt.regime in ("B", "A"):
                offset = (-12, -13)
            else:
                offset = (4, 7)
            ax2.annotate(
                f"{pt.regime}({pt.k},{pt.r})",
                xy=(x_pt, y_pt),
                xytext=offset,
                textcoords="offset points",
                color=TEXT_PRIMARY,
                fontsize=7.2,
            )
            last_x = x_pt

    ax2.set_yscale("log")
    ax2.set_xlabel("Single-table log2(M) = k + r*log2(3)  [M <= 65,536]", color=TEXT_PRIMARY, fontsize=9)
    ax2.set_ylabel("Surviving fraction (%)", color=TEXT_PRIMARY, fontsize=9)
    ax2.set_title("2. Single-Modulus Pareto Frontier (M = 2^k * 3^r)", color=TEXT_PRIMARY, fontsize=11, pad=8)
    ax2.legend(loc="lower left", fontsize=7.3, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Panel 3: Factored Two-Bitset Pareto (2^k + 3^r) + Coupling Gain D vs BC inset
    for reg in ("A", "B", "C", "BC"):
        pts = [p for p in factored_points if p.regime == reg]
        if not pts:
            continue
        color, marker, label, alpha, size = regime_styles[reg]
        xs = [math.log2(p.budget) for p in pts]
        ys = [100.0 * float(p.surviving_fraction) for p in pts]
        if reg in ("A", "B"):
            pairs = sorted(zip(xs, ys))
            ax3.plot([u for u, _ in pairs], [v for _, v in pairs], color=color, lw=1.6, alpha=0.85, label=label)
        else:
            ax3.scatter(xs, ys, color=color, marker=marker, s=size, alpha=alpha, label=label)

    ffx = [math.log2(p.budget) for p in factored_frontier]
    ffy = [100.0 * float(p.surviving_fraction) for p in factored_frontier]
    ax3.plot(ffx, ffy, color=TEXT_PRIMARY, lw=1.6, ls="--", alpha=0.9, label="Factored Pareto frontier", zorder=5)
    ax3.set_yscale("log")
    ax3.set_xlabel("Factored bitset memory log2(2^k + 3^r)", color=TEXT_PRIMARY, fontsize=9)
    ax3.set_ylabel("Surviving fraction (%)", color=TEXT_PRIMARY, fontsize=9)
    ax3.set_title("3. Factored Lookup (2^k + 3^r) & Pure Coupling Gain", color=TEXT_PRIMARY, fontsize=11, pad=8)
    ax3.legend(loc="lower left", fontsize=7.3, facecolor=PANEL_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    # Inset showing pure coupling relative reduction (S_BC - S_D) / S_BC by r
    ax_c = ax3.inset_axes([0.52, 0.54, 0.45, 0.40])
    style_axes(ax_c)
    ax_c.grid(True, color=GRID_COLOR, linewidth=0.4, alpha=0.4)
    b_map = {res.k: res for res in b_results}
    pre_map = {res.r: res for res in pre_results}
    for r_plot, col in ((1, ACCENT_CYAN), (2, ACCENT_EMERALD), (3, ACCENT_AMBER), (4, ACCENT_CORAL)):
        sub = sorted((jr for jr in joint_results if jr.r == r_plot), key=lambda z: z.k)
        if not sub:
            continue
        ks = [jr.k for jr in sub]
        gains = []
        for jr in sub:
            bc_surv = len(b_map[jr.k].surviving_residues) * len(pre_map[jr.r].surviving_residues)
            gains.append(100.0 * jr.coupled_extra_vs_bc / bc_surv if bc_surv > 0 else 0.0)
        ax_c.plot(ks, gains, marker="o", ms=3.0, lw=1.3, color=col, label=f"r={r_plot}")
    ax_c.set_title("Coupling gain vs BC (%)", color=TEXT_PRIMARY, fontsize=8.0, pad=3)
    ax_c.set_xlabel("k", color=TEXT_MUTED, fontsize=7.2, labelpad=1)
    ax_c.tick_params(labelsize=6.8)
    ax_c.legend(loc="upper right", fontsize=6.4, ncol=2, facecolor=BG_DARK, edgecolor=GRID_COLOR, labelcolor=TEXT_PRIMARY)

    fig.subplots_adjust(wspace=0.25, left=0.055, right=0.985, top=0.90, bottom=0.13)
    return save_figure(fig, output_path)


def run_full_experiment(
    *,
    max_k: int = 16,
    max_r_pre: int = 8,
    max_joint_modulus: int = 1 << 16,
    output_fig: Path | None = DEFAULT_FIG_PATH,
    print_summary: bool = True,
) -> dict[str, Any]:
    """Run all H003 exact sieving comparisons, Pareto frontiers, and figure generation."""
    t0 = time.perf_counter()

    pre_results = [preimage_sieve_mod_3r(r) for r in range(max_r_pre + 1)]
    pre_map = {res.r: res for res in pre_results}

    a_results = [sieve_mod_2k(k) for k in range(1, max_k + 1)]
    a_map = {res.bits: res for res in a_results}

    b_results = [coalescence_sieve_mod_2k(k) for k in range(1, max_k + 1)]
    b_map = {res.k: res for res in b_results}

    joint_results: list[JointSieveResult] = []
    for k in range(1, max_k + 1):
        mod2 = 1 << k
        for r in range(1, max_r_pre + 1):
            if mod2 * _pow3(r) > max_joint_modulus:
                break
            jr = joint_sieve_mod_2k_3r(k, r, b_res=b_map[k], pre_res=pre_map[r])
            joint_results.append(jr)

    # Single-modulus Pareto candidate points (budget = 2^k * 3^r <= max_joint_modulus)
    single_points: list[ParetoPoint] = []
    for res in a_results:
        if res.modulus <= max_joint_modulus:
            single_points.append(
                ParetoPoint(
                    regime="A",
                    k=res.bits,
                    r=0,
                    budget=res.modulus,
                    surviving_fraction=Fraction(len(res.surviving_residues), res.modulus),
                    threshold=res.threshold,
                )
            )
    for res in b_results:
        if res.modulus <= max_joint_modulus:
            single_points.append(
                ParetoPoint(
                    regime="B",
                    k=res.k,
                    r=0,
                    budget=res.modulus,
                    surviving_fraction=res.surviving_fraction_exact,
                    threshold=res.threshold,
                )
            )
    for r in range(1, max_r_pre + 1):
        pr = pre_map[r]
        for k in range(1, max_k + 1):
            budget = (1 << k) * pr.modulus
            if budget > max_joint_modulus:
                break
            ar = a_map[k]
            br = b_map[k]
            single_points.append(
                ParetoPoint(
                    regime="C",
                    k=k,
                    r=r,
                    budget=budget,
                    surviving_fraction=Fraction(len(ar.surviving_residues), ar.modulus) * pr.surviving_fraction_exact,
                    threshold=max(ar.threshold, pr.threshold),
                )
            )
            single_points.append(
                ParetoPoint(
                    regime="BC",
                    k=k,
                    r=r,
                    budget=budget,
                    surviving_fraction=br.surviving_fraction_exact * pr.surviving_fraction_exact,
                    threshold=max(br.threshold, pr.threshold),
                )
            )
    for jr in joint_results:
        single_points.append(
            ParetoPoint(
                regime="D",
                k=jr.k,
                r=jr.r,
                budget=jr.modulus,
                surviving_fraction=jr.surviving_fraction_exact,
                threshold=jr.threshold,
            )
        )
    single_frontier = compute_pareto_frontier(single_points)

    # Factored two-bitset Pareto candidate points (budget = 2^k + 3^r across full computed grid)
    factored_points: list[ParetoPoint] = [
        p for p in single_points if p.regime in ("A", "B")
    ]
    for r in range(1, max_r_pre + 1):
        pr = pre_map[r]
        for k in range(1, max_k + 1):
            budget = (1 << k) + pr.modulus
            ar = a_map[k]
            br = b_map[k]
            factored_points.append(
                ParetoPoint(
                    regime="C",
                    k=k,
                    r=r,
                    budget=budget,
                    surviving_fraction=Fraction(len(ar.surviving_residues), ar.modulus) * pr.surviving_fraction_exact,
                    threshold=max(ar.threshold, pr.threshold),
                )
            )
            factored_points.append(
                ParetoPoint(
                    regime="BC",
                    k=k,
                    r=r,
                    budget=budget,
                    surviving_fraction=br.surviving_fraction_exact * pr.surviving_fraction_exact,
                    threshold=max(br.threshold, pr.threshold),
                )
            )
    factored_frontier = compute_pareto_frontier(factored_points)

    fig_path: Path | None = None
    if output_fig is not None:
        fig_path = _plot_pareto_figure(
            pre_results,
            a_results,
            b_results,
            joint_results,
            single_points,
            single_frontier,
            factored_points,
            factored_frontier,
            output_fig,
        )

    elapsed_sec = time.perf_counter() - t0

    if print_summary:
        print("=== H003 Preimage Sieve pre(r) mod 3^r ===")
        for pr in pre_results:
            print(
                f"r={pr.r} (M={pr.modulus:5d}): surv={len(pr.surviving_residues):4d}, "
                f"frac={pr.surviving_fraction_exact} ({100.0*float(pr.surviving_fraction_exact):.4f}%), "
                f"thr={pr.threshold}"
            )
        print("\n=== H003 Binary Sieve A(k) vs B(k) mod 2^k ===")
        for ar, br in zip(a_results, b_results):
            sa = Fraction(len(ar.surviving_residues), ar.modulus)
            sb = br.surviving_fraction_exact
            rel = float((sa - sb) / sa) * 100.0 if sa > 0 else 0.0
            print(
                f"k={br.k:2d} (M={br.modulus:5d}): A_surv={len(ar.surviving_residues):4d} ({100*float(sa):.4f}%, thr={ar.threshold:2d}) | "
                f"B_surv={len(br.surviving_residues):4d} ({100*float(sb):.4f}%, thr={br.threshold:2d}, "
                f"contr={br.contraction_count:4d}, slope1={br.slope1_count:3d}, rel_gain={rel:.2f}%)"
            )
        print(f"\n=== H003 Coupled D(k, r) count={len(joint_results)} (M <= {max_joint_modulus}) ===")
        by_gain = sorted(joint_results, key=lambda jr: jr.coupled_extra_vs_bc, reverse=True)
        for jr in joint_results:
            if jr.k in (4, 6, 8, 10, 12, 14) or jr in by_gain[:5]:
                bc_surv = len(b_map[jr.k].surviving_residues) * len(pre_map[jr.r].surviving_residues)
                gain_pct = 100.0 * jr.coupled_extra_vs_bc / bc_surv if bc_surv > 0 else 0.0
                print(
                    f"({jr.k:2d},{jr.r}) M={jr.modulus:5d}: D_surv={jr.surviving_count:4d} ({100*float(jr.surviving_fraction_exact):.4f}%), "
                    f"BC_surv={bc_surv:4d}, extra_vs_BC={jr.coupled_extra_vs_bc:3d} ({gain_pct:.2f}%), "
                    f"rescued_3|n={jr.rescued_dead_leaves_vs_bc:3d}, thr={jr.threshold}"
                )
        print("\n=== Single-Modulus Pareto Frontier (M = 2^k * 3^r) ===")
        for pt in single_frontier:
            print(
                f"M={pt.budget:5d} (bits={math.log2(pt.budget):5.2f}): {pt.regime:2s}({pt.k:2d},{pt.r}) -> "
                f"surv={100*float(pt.surviving_fraction):.5f}% ({pt.surviving_fraction}), thr={pt.threshold}"
            )
        print("\n=== Factored-Bitset Pareto Frontier (2^k + 3^r) [tail] ===")
        for pt in factored_frontier[-12:]:
            print(
                f"budget={pt.budget:5d} (bits={math.log2(pt.budget):5.2f}): {pt.regime:2s}({pt.k:2d},{pt.r}) -> "
                f"surv={100*float(pt.surviving_fraction):.5f}%, thr={pt.threshold}"
            )
        print(f"\nCompleted in {elapsed_sec:.3f}s (figure: {fig_path})")

    return {
        "pre_results": pre_results,
        "a_results": a_results,
        "b_results": b_results,
        "joint_results": joint_results,
        "single_points": single_points,
        "single_frontier": single_frontier,
        "factored_points": factored_points,
        "factored_frontier": factored_frontier,
        "figure_path": fig_path,
        "elapsed_sec": elapsed_sec,
    }


if __name__ == "__main__":
    run_full_experiment()
