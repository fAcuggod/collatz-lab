# collatz-lab

A modular, zero-dependency core Python laboratory for studying the **Collatz ($3n+1$) conjecture** from first principles — using arbitrary-precision integer arithmetic (`int`), exact rational arithmetic (`fractions.Fraction`), and auto-scaled `decimal.Decimal` bounds.

## Motivation

Numerical experiments on the Collatz map quickly break under fixed-width integers (`int64` overflow) or IEEE 754 floating-point rounding (which can falsely round near-integer rational cycle candidates into apparent integers). `collatz-lab` cleanly separates an **exact pure-Python mathematical engine** from optional `matplotlib` visualizations and reproducible experiment scripts so every result traces directly back to its algebraic and bit-level mechanics.

## Mathematical Models

The laboratory implements the three standard formulations of the Collatz dynamical system:

### 1. Standard map

```math
C(n) = \begin{cases}
n / 2 & \text{if } n \text{ is even} \\
3n + 1 & \text{if } n \text{ is odd}
\end{cases}
```

### 2. Accelerated / Terras map

```math
T(n) = \begin{cases}
n / 2 & \text{if } n \text{ is even} \\
(3n + 1) / 2 & \text{if } n \text{ is odd}
\end{cases}
```

### 3. Syracuse map (odd-to-odd)

```math
S(m) = \frac{3m + 1}{2^{v_2(3m + 1)}}
```

where $v_2(x)$ is the $2$-adic valuation of $x$ (the count of trailing zero bits in $|x|$).

## Repository Architecture

```text
collatz-lab/
├── assets/                     # Generated publication-grade research figures
├── experiments/
│   ├── 01_verify_notes.py      # Reproduces core algebraic & binary identities
│   └── 02_generate_figures.py  # Regenerates all figures in assets/
├── formal/                     # Pure Lean 4 verification (H003, H005–H012, Init-only v4.36.0)
├── formal_mathlib/             # Phase 2 Lean 4 + Mathlib4 verification (H013–H023, v4.37.1) + Palomar v0.4 metadata
├── native/                     # Zero-dependency Rust workspace (collatz-core, h002..h004, h006..h019)
├── papers/                     # Standalone arXiv/Hexagon LaTeX preprints & compiled PDFs (h005_h009, h010_h012, h013, h014_h016, h017_h019, h020_h022)
├── research/                   # Hypothesis-driven research log (H001–H023)
│   ├── INDEX.md                # Master index of hypotheses & verdicts
│   ├── WORKFLOW.md             # Dual-track scientific workflow v2 & resource caps
│   ├── ROADMAP.md              # Hybrid roadmap & paper barrier registry
│   ├── H001_fuse_chain_dynamics/
│   ├── H002_cycle_modular_obstructions/
│   ├── H003_joint_modular_sieve/
│   ├── H004_mitm_generalized_affine_cycles/
│   ├── H005_spectral_modular_survival/
│   ├── H006_complex_cauchy_spectrum/
│   ├── H007_resonance_mechanism_and_asymptotics/
│   ├── H008_ballot_bridge_lyapunov_nogo/
│   ├── H009_multibridge_quasimode_nogo/
│   ├── H010_spine_folded_transfer/
│   ├── H011_inverse_word_duality/
│   ├── H012_comparative_affine_dynamics/
│   ├── H013_kl_spine_duality/
│   ├── H014_qadic_projective_measure/
│   ├── H015_generalized_kl_tilted_duality/
│   ├── H016_golden_bridge_and_barrier/
│   ├── H017_spine_spreading_and_core_witness/
│   ├── H018_entropic_phase_and_sparse_kernel/
│   ├── H019_entropic_tail_l2_and_multia_kernel/
│   ├── H020_multistep_nogo_and_lp_bridges/
│   ├── H021_exact_frontier_and_kl_deficit/
│   ├── H022_wall11_and_fekete_entropy/
│   └── H023_tilted_fekete_entropy_and_harnack/
├── src/collatz_lab/
│   ├── core/                   # Maps (C, T, S), v2(x), iterative orbit metrics
│   ├── binary/                 # Trailing 1s/0s, ending classes, fuse prediction, bit traces
│   ├── parity/                 # Parity vectors, iterated affine form, Terras inverse, mod-2^k sieve
│   ├── cycles/                 # Rational cycle equation, Steiner 1-cycles, log2(3) convergents
│   ├── tree/                   # Inverse Collatz/Syracuse trees (m -> 4m + 1), dead-leaf multiples of 3
│   └── viz/                    # Optional headless Matplotlib visualizers
└── tests/                      # Unit test suite (stdlib unittest)
```

| Module | Core Mathematical Primitives | Dependencies |
| :--- | :--- | :--- |
| `collatz_lab.core` | `step_standard`, `step_terras`, `step_syracuse`, `v2`, `analyze_orbit`, `stopping_time` | Python stdlib |
| `collatz_lab.binary` | `trailing_ones`, `classify_ending`, `predicted_climb_length`, `syracuse_bit_trace`, `is_single_step_extinguisher` | Python stdlib |
| `collatz_lab.parity` | `parity_vector`, `compute_c`, `affine_form`, `residue_for_parity_vector`, `sieve_mod_2k` | Python stdlib |
| `collatz_lab.cycles` | `cycle_solution`, `one_cycle_solution`, `verify_rational_cycle`, `upper_convergents_log2_3`, `in_cycle_window` | Python stdlib |
| `collatz_lab.tree` | `is_dead_leaf`, `standard_predecessors`, `first_syracuse_child`, `iter_syracuse_children`, `build_inverse_standard_tree` | Python stdlib |
| `collatz_lab.viz` | `plot_bit_evolution`, `plot_collatz_seaweed`, `plot_stopping_times_and_sieve` | `matplotlib`, `numpy` |

## Visualizations

### 1. Syracuse Bit-Level Anatomy (`m = 27`)
Deterministic trailing-ones "fuses" (`...111`, amber staircases) burn one bit per upward step (`v2 = 1`), while binary carry propagation from `3m + 1` scrambles the high bits on the left — occasionally shifting in fresh fuses such as `27 -> 41 -> 31 (11111)`.

![Syracuse Bit-Level Anatomy for m = 27](assets/bit_evolution_27.png)

### 2. Inverse Collatz Tree ("Collatz Seaweed")
Reversed standard trajectories rooted at `1` for `n = 1..2,500`. Even inverse steps (`2x`) turn left (`+8.2°`) and odd inverse steps (`(x - 1) / 3`, existing iff `x == 4 mod 6`) turn right (`-16.8°`). Shared convergence highways glow brightest.

![Inverse Collatz Tree Seaweed](assets/collatz_seaweed.png)

### 3. Stopping-Time Filaments & Modular Sieve Elimination
Left: total standard stopping times for `n = 1..12,000` revealing layered congruence bands. Right: fraction of residue classes mod `2^k` guaranteed to drop below `n` within `k` Terras steps — reaching **96.77%** at `k = 16`, yet never `100%` because `2^k - 1` (`111...1`) always survives every finite modulus.

![Stopping Times and Modular Sieve](assets/stopping_times_and_sieve.png)

## Quick Start

Requires **Python 3.11+**. The core library and unit test suite require **no external packages**.

```bash
# Run the full test suite (stdlib unittest)
PYTHONPATH=src python3 -m unittest discover -s tests -v

# Reproduce foundational algebraic & binary derivations
PYTHONPATH=src python3 experiments/01_verify_notes.py

# Regenerate all README figures (requires optional viz dependencies)
PYTHONPATH=src python3 experiments/02_generate_figures.py
```

Example Python usage:

```python
from collatz_lab.core import analyze_orbit, step_syracuse
from collatz_lab.binary import classify_ending, predicted_climb_length
from collatz_lab.parity import affine_form, residue_for_parity_vector, sieve_mod_2k
from collatz_lab.cycles import cycle_solution, one_cycle_solution, upper_convergents_log2_3
from collatz_lab.tree import is_dead_leaf, syracuse_children

summary = analyze_orbit(27, map_kind="standard")
print(summary.total_steps, summary.peak)                 # 111 9232

print(classify_ending(31), predicted_climb_length(31))   # climb 4
print(step_syracuse(341))                                # 1

form = affine_form([1, 1, 0])
print(form.multiplier, form.constant, form.denominator)  # 9 5 8
print(residue_for_parity_vector([1, 1, 0]))              # 3 (mod 8)
print(cycle_solution([1, 1, 0]))                         # -5
print(cycle_solution([1, 0, 0]))                         # 1/5
print(one_cycle_solution(odd_count=3, total_steps=5))    # 19/5

sieve = sieve_mod_2k(16)
print(f"{sieve.eliminated_fraction:.2%} eliminated")     # 96.77% eliminated
print([(c.k, c.m) for c in upper_convergents_log2_3(4)]) # [(2, 1), (8, 5), (65, 41), (485, 306)]

print(syracuse_children(11, 3))                          # [7, 29, 117]
print(is_dead_leaf(15), syracuse_children(15, 3))        # True []
```

## Key Verified Properties

* **No return to multiples of 3:** Once an orbit executes its first odd step (`3m + 1 == 1 mod 3`), no subsequent term is divisible by `3` (since `gcd(2, 3) = 1`).
* **Sibling invariance (`m -> 4m + 1`):** Appending binary `01` preserves the Syracuse successor (`S(4m + 1) = S(m)`), generating every node's infinite list of odd predecessors.
* **Exact rational cycles:** Every non-empty parity vector `v` yields a unique periodic orbit `n = C(v) / (2^k - 3^m)` in the 2-adic localization `Z_(2)`.
* **Laser-thin positive cycle window:** Any non-trivial positive cycle with minimum element `n_min > 2^71` (David Barina's computational bound) must satisfy `log2(3) < k / m <= log2(3 + 1 / n_min)`, a window of width `~2.04e-22`.

## Research Log

Formal investigations are tracked in [research/INDEX.md](research/INDEX.md) under [Workflow v2](research/WORKFLOW.md) and our [Roadmap](research/ROADMAP.md) with explicit falsification criteria, exact-arithmetic checks, unit tests, and adversarial reviews.

### [H001 — Fuse-Chain Congruence Algebra & Glide Large-Deviation Dynamics](research/H001_fuse_chain_dynamics/results.md) (`CLOSED`)

* **What we tested:** (1) The exact bijection between Syracuse fuse-drop chains $`(t_1 \xrightarrow{v_1} \cdots \xrightarrow{v_{L-1}} t_L)`$ and Terras parity vectors $w$ mod $2^B$ up to $B \le 16$, and (2) regenerated interior glide cycles ($i \ge 2$, excluding initial and censored exit cycles) across all `99,999` odd integers $`m \in [3, 199\,999]`$, benchmarked against raw $`\mathbb{Z}_2`$, 1-parameter Cramér exponential tilting, and a `200,000`-walk finite-horizon i.i.d. $`\mathbb{Z}_2`$ barrier Monte Carlo control.
* **What was proven (`PROVEN`):** `[PROVEN]` + `[EMPIRICAL]` Track 1 verified all `16,384 / 16,384` chains ($B \le 16$) with `0` failures and exact mod-3 non-dead-leaf witness construction (`r` if $3 \nmid r$, else `r + 2^B`).
* **What remained inconclusive (`INCONCLUSIVE`):** `H001-a` — both deterministic Collatz and pure i.i.d. $`\mathbb{Z}_2`$ barrier walks reject the **asymptotic** 1D Cramér curve due to finite-barrier survivorship truncation. After deduplicating `52.8%–63.8%` upward-merged interior states, 2-sample $\chi^2$ tests match the i.i.d. $`\mathbb{Z}_2`$ MC control across all 5 cohorts ($p \in [0.334, 0.996]$), showing no detectable $3m+1$ departure in this range.
* **What was refuted (`REFUTED`):** `H001-b` — lag-1 correlations ($|z| > 3$) persist even under $t_i \le \lfloor \text{bits}/2 \rfloor$, diagnosed as Berkson survivorship coupling ($r(t, u) \approx +0.165$ Collatz vs. $+0.169$ MC) and Simpson's paradox in `peak_top1pct` (pre-peak $+0.060$, post-peak $+0.080$, pooled $-0.072$), mirroring pure i.i.d. MC rather than $3m+1$ carry memory.
* **Artifacts & Reproduction:** [HYPOTHESIS.md](research/H001_fuse_chain_dynamics/HYPOTHESIS.md), [results.md](research/H001_fuse_chain_dynamics/results.md), [figure](research/H001_fuse_chain_dynamics/figures/h001_fuse_vs_cramer.png).

```bash
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H001_fuse_chain_dynamics/experiment.py
PYTHONPATH=src python3 -m unittest discover -s research/H001_fuse_chain_dynamics -p "test_*.py" -v
```

### [H002 — Exact Modular Cycle Obstructions, Spectral Decay & CRT Independence](research/H002_cycle_modular_obstructions/results.md) (`CLOSED`)

* **What we tested:** Exact $O(k \cdot m \cdot d)$ DP counts $N_0(k, m; d)$ across `40` upper pairs ($m \le 41$ minimal upper pairs plus CF convergents and semiconvergents $k \le 65$, `72` prime evaluations $p \le 3000$, `31` square-free composite pairs $p_1 p_2 \le 3000$), fixed-prime relation lattices ($k \le 120$), and mean-zero subspace ($V_0$) spectral envelopes.
* **What was proven (`PROVEN`):** Track 1 `[PROVEN]` + `[EMPIRICAL]` 3-way equivalence (brute force, exact DP, affine-operator trace), exact cyclic divisibility $k \mid N_0$ when $\gcd(k, m) = 1$, $H_d$-orbit invariance, and positive cycle detection on the negative integer cycle $n = -17$ (`N_0(11, 7; 139) = 11`).
* **What was empirically supported (`SUPPORTED_EMPIRICALLY`):** `H002-a` — `0` dense single-prime obstructions ($\text{dens} \ge 20$) and `5` sparse obstructions (`(5,3) p=5`, `(7,4) p=47`, `(8,5) p=13`, `(12,7) p=83`, `(13,8) p=233`). Enumeration-free DP at `(65, 41)` ($\binom{65}{41} = 397{,}370{,}533{,}061{,}665{,}800$) gives $\delta = 1.796 \times 10^{-9}$ (`p=19`) and $5.742 \times 10^{-9}$ (`p=29`). All `7` fixed primes decay exponentially below the complex Cauchy contour bound $`\rho_{\text{cauchy}}^k`$ (catching off-axis complex saddles at $p = 13$ where $`\rho_{\text{cauchy}} = 0.7702 > \rho_{\text{saddle}} = 0.6969`$).
* **What remained inconclusive (`INCONCLUSIVE`):** `H002-b` — discovered **1 genuine composite CRT obstruction** (`(10, 6) mod 295 = 5 * 59`: `N_0(5) = 60, N_0(59) = 10`, yet `N_0(295) = 0`, ruling out cycles in $`\mathbb{Z}_{(590)}`$ purely modularly). Under the literal `dens >= 20` cutoff, `(20, 12) mod 295` (`0.0772`) and `(26, 16) mod 1631` (`0.1092`) exceed `|R - 1| = 0.05` before spectral mixing completes; for $k \ge 27$, all `26` remaining dense pairs satisfy `|R - 1| <= 7.89e-3`, reaching `1.020e-7` at `(65, 41) mod 551`.
* **Native Rust scaling (`native/crates/h002-cycles`):** Circular bitset-rotation DP scales $N_0 = 0$ checks to `d <= 1,000,000` (`3.111s`, `8` threads across `59` upper pairs) and exact `u128` DP to `d <= 50,000` (`84` dense composites up to `(96, 60)`). Discovered `2` new single-prime obstructions (`(18, 11) p=7,727` and full-denominator `(21, 13) p=502,829`), `2` new 2-prime CRT obstructions (`(15, 9) d=13,085` and `(16, 10) d=6,487`), and the **first 3-way CRT obstruction** at `(20, 12) D=517,135` (`5 * 59 * 1,753`, where all `6` proper 1- and 2-prime subsets satisfy $N_0 > 0$). Found a 3rd dense violation `|R - 1| > 0.05` at `(32, 20) d=6,487` (`0.0598`, `dens=1,087.7`; all three dense outliers are $2\times$ multiples of minimal obstructions, keeping `H002-b` `INCONCLUSIVE`), while exact 256-bit `exact_abs_r_minus_1` prevents IEEE-754 cancellation down to `1.055e-15` at `(96, 60) d=35`.
* **Artifacts & Reproduction:** [HYPOTHESIS.md](research/H002_cycle_modular_obstructions/HYPOTHESIS.md), [results.md](research/H002_cycle_modular_obstructions/results.md), [SCALING_RESULTS.md](research/H002_cycle_modular_obstructions/SCALING_RESULTS.md), [figure](research/H002_cycle_modular_obstructions/figures/h002_modular_spectrum.png), [Rust scaling figure](research/H002_cycle_modular_obstructions/figures/h002_rust_scaling.png).

```bash
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H002_cycle_modular_obstructions/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 -m unittest discover -s research/H002_cycle_modular_obstructions -p "test_*.py" -v
cargo run --manifest-path native/Cargo.toml --release --bin h002-cycles -- --threads 8 --max-m 60 --max-cf-k 120 --max-d 1000000 --max-exact-d 50000
```

### [H003 — Joint Modular Sieving (`mod 2^k · 3^r`), Algebraic Coalescence & Pareto Frontier](research/H003_joint_modular_sieve/results.md) (`CLOSED`)

* **What we tested:** Five exact sieving regimes — pure descent `A(k)` (`sieve_mod_2k`), free `mod 2^k` coalescence `B(k)` ($1 \le k \le 16$), pure ternary preimage sieving `pre(r)` ($0 \le r \le 8$), factored CRT combinations `C(k, r)` and `BC(k, r)`, and fully coupled sieving `D(k, r)` across `67` pairs ($`M = 2^k \cdot 3^r \le 65\,536`$) — under exact single-table (`2^k * 3^r`) and factored two-bitset (`2^k + 3^r`) memory Pareto frontiers.
* **What was proven (`PROVEN`):** Track 1 `[PROVEN]` + `[EMPIRICAL]` exact modularity (`b <= m + r`), exhaustive integer branch-and-bound pruning `(1 << (a + m + r)) <= (3**r) << j`, strict exclusion of trivial backtracking ($A = Q, B = 0$), strong-induction soundness (`0` failures across `step_terras` replay through `(6, 4)`, `[1, 2000]` sweep, and unpruned BFS equivalence through $r = 4$), and the $j = 0$ dead-leaf floor $`S_{\mathrm{pre}}(r) \ge 1/3`$.
* **What was empirically supported (`SUPPORTED_EMPIRICALLY`):** `H003-a` — free `mod 2^k` coalescence `B(k)` strictly beats `A(k)` for every $6 \le k \le 16$ (up to `40.60%` relative reduction at $k = 14$; `35.53%` at $k = 16$ with unchanged `thr = 24`), whereas pure coupling `D` adds `0.00%` over `BC` for $`r \in \{1, 2, 3\}`$ and activates only at $r \ge 4$ (`0.51%–2.68%`, rescuing multiples of $3$ such as $n = 1275 \mapsto 1007$ at `(4, 4)`). (**Sub-claim surprise:** `pre(r)` plateaus at `1174/2187 = 53.6808%`, not toward `1/3`.) `H003-b` — under $`M = 2^k \cdot 3^r \le 65\,536`$, $r = 0$ wins $6/10$ points for $M \le 512$, and $r^{\ast}(M)$ saturates strictly in $`\{1, 2\}`$ across $`768 \le M \le 49\,152`$ (`BC(14, 1)` = `1.77409%` vs `B(16, 0)` = `2.0798%`, with all $r \ge 4$ `D` points Pareto-dominated); under factored `2^k + 3^r`, $r^{\ast}$ climbs to `r = 7` (`BC(16, 7)` = `1.11644%`).
* **Native Rust scaling (`native/crates/h003-sieve`):** Proved the exact `pre(r)` **Plateau Theorem** ($`a_{\max}(r) = \lfloor r \log_2(3/2) \rfloor`$) and scaled `pre(r)` to $r = 20$ ($`3^{20} = 3\,486\,784\,401`$ classes -> **`53.227301%`** surviving, proving `53.68%` at $r = 7, 8$ was not yet a permanent asymptote) plus `A`/`B` to $k = 24$ (`B(24)` = **`1.0304%`**, `-39.68%` vs `A(24)`, `thr = 27`, `0` slope-1 hits). Across `{A, B, C, BC}` up to $M \le 2^{24}$, Pareto-optimal `r` stays strictly in `{1, 2}` (`BC(22, 1)` = **`0.82932%`**). In a `100M`-integer single-thread CPU benchmark ($n \ge 10^6$), short-circuited **`BC(20, 2)`** hits **`1.69 ns/int`** (**`3.83x` speedup** vs `6.48 ns/int`), whereas monolithic `BC_flat(14, 1)` (`dyn %49152`) drops to `6.02 ns/int`.
* **Pure Lean 4 formal verification (`formal/`):** Standalone Lean `v4.36.0` package (`Init` only — zero Mathlib, zero `sorry`, `axiom`, `native_decide`, or `unsafe`). Proves end-to-end `certificate_sieve_soundness` (composing forward `mod 2^j` and backward `mod 3^b` congruence invariance, `contraction_cutoff_lt`, `slope1_translation_lt`, `applyWord_pos`, and `strong_induction_sieve`), exact residue-set `plateau_residue_set_invariant` (`CoveredByPre r x` equivalence at plateaus), plus `6` axiom-free `decide` witnesses (`witness_D44_dead_leaf_rescue`, all `8` plateaus, and all `11` active drops through `r = 20`).
* **Artifacts & Reproduction:** [HYPOTHESIS.md](research/H003_joint_modular_sieve/HYPOTHESIS.md), [results.md](research/H003_joint_modular_sieve/results.md), [SCALING_RESULTS.md](research/H003_joint_modular_sieve/SCALING_RESULTS.md), [formal/README.md](formal/README.md), [Pareto figure](research/H003_joint_modular_sieve/figures/h003_joint_sieve_pareto.png), [Rust scaling figure](research/H003_joint_modular_sieve/figures/h003_rust_scaling.png).

```bash
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H003_joint_modular_sieve/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 -m unittest discover -s research/H003_joint_modular_sieve -p "test_*.py" -v
cargo test --manifest-path native/Cargo.toml --release
cargo run --manifest-path native/Cargo.toml --release --bin h003-sieve -- --threads 8 --max-r 20 --max-k 24 --bench-n 100000000
lake --dir formal build
```

### [H004](research/H004_mitm_generalized_affine_cycles/results.md) — Modulus-Independent Meet-in-the-Middle & Generalized Affine Cycles ($`T_{a, c}`$) (`CLOSED`)

* **What we tested:** Zero-dependency native Rust Meet-in-the-Middle engine (`native/crates/h004-mitm`, `O(binom(k/2, m/2))` space with `1024`-bucket L2 radix partitioning, `8` threads, `75.121s`) scaling exact $N_0^{(a)}(k, m; d)$ counts up to $k \le 53$ across `45` divisors $d > 10^6$ of $3n + 1$, `44` modular valves $3n + c$ ($k \le 31$ plus non-squarefree `(42, 26)` at $`c \in \{5, 25\}`$), full spectra of $5n + 1$ (`22` pairs) and $7n + 1$ (`18` pairs) through $k \le 53$, and `68` dense ($\lambda \ge 20$) prime divisors for $`a \in \{5, 7\}`$ ($k \le 48$), cross-checked against an independent pure-Python oracle ([experiment.py](research/H004_mitm_generalized_affine_cycles/experiment.py)).
* **What was proven (`PROVEN`):** Track 1 `[PROVEN]` + `[EMPIRICAL]` exact coprimality $\gcd(D_a, 2a) = 1$, universal $`N_0 = \frac{k}{m} N_{0, v_0 = 1}`$ pinning valid for all $\gcd(k, m) \ge 1$, weight-split MitM identity, and commuting double-primitivity formula (scale inclusion-exclusion + Möbius period inversion), verified with `0` discrepancies across `73/73` upper pairs, `100` MitM evaluations ($k \le 35$), `28` valves ($k \le 26$), `49` generalized pairs ($k \le 35$), and `129` step-by-step replayed integer orbits.
* **What was empirically supported (`SUPPORTED_EMPIRICALLY`):** `H004-a` — resolved all `9` previously untested `H002` certified prime cofactors $> 10^6$ in $k \le 53$, discovering `3` new single-prime obstructions up to **47 bits** (`(35, 22) p = 425,525,537`, `(51, 32) p = 5,462,734,586,759`, and `(53, 33) p = 118,901,334,075,361`, where DP would need `~490 TB`), `3` proper composite obstructions $> 10^6$ (`(26, 16)` and `(31, 19)`), and `0 / 13` obstructions across all dense ($\lambda \ge 20$) divisors $> 10^6$ (`2` primes + `11` 2-prime composites through $k \le 48$). `H004-b` — classified `44` `3n + c` valves into `8` `Obstructed` (including non-squarefree `(42, 26) c = 25`), `5` `RepetitionMirage` (e.g. `(20, 12) c = 59` with `N_0 = 60` yet `N_prim = 0`), and `31` `PrimitiveUnlocked` (e.g. `(27, 17) c = 5` at `n_min = 187, 347` and `(24, 15) c = 13` at `n_min = 131`). For $c = 1$ through $k \le 53$, zero primitive cycles appeared at $\lambda < 10^{-2}$ (filtering `(49, 21)` in $5n + 1$, where `total_n0 = 14` yet `period_primitive_n0 = 0`), and `0 / 68` dense prime divisors of $`a \in \{5, 7\}`$ were obstructed.
* **Artifacts & Reproduction:** [HYPOTHESIS.md](research/H004_mitm_generalized_affine_cycles/HYPOTHESIS.md), [results.md](research/H004_mitm_generalized_affine_cycles/results.md), [native_results.json](research/H004_mitm_generalized_affine_cycles/native_results.json), [figure](research/H004_mitm_generalized_affine_cycles/figures/h004_mitm_and_affine_cycles.png).

```bash
cargo test --manifest-path native/Cargo.toml --release
cargo run --manifest-path native/Cargo.toml --release --bin h004-mitm -- --threads 8 --max-k 53 --valve-max-k 31 --json research/H004_mitm_generalized_affine_cycles/native_results.json
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H004_mitm_generalized_affine_cycles/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H004_mitm_generalized_affine_cycles/test_experiment.py -v
```

### [H005 — Spectral Modular Cycle Survival (`N_0 > 0`), Rational PF Certificates & Complex `Q*` Barriers](research/H005_spectral_modular_survival/results.md) (`CLOSED`)

* **What we proved (`PROVEN`, Track 1 `H005-a`):**
  * **Theorem 1 — Unconditional Subexponential Modular Survival:** Using a permuted orthonormal Fourier basis $`\psi_z(x) = e^{2\pi i (4z)x/d}/\sqrt{d}`$ on $`V_0`$, 2-step phase interference $`\lvert \omega^{2z} + \omega^z \rvert = 2\lvert \cos(\pi z/d) \rvert`$, and a deterministic 2-adic escape lemma valid for **arbitrary odd composite** $d$ (without external Bourgain–Gamburd black boxes), proved $`N_0^{(a)}(k, m; d) > 0`$ for every odd divisor $d \mid (2^k - a^m)$ with $d \le \exp(C\sqrt{k})$ and $`k \ge k_0`$ inside compact density windows (`a = 3`: $`C = 0.0364, k_0 = 105\,443`$; `a = 5`: $`C = 0.0167, k_0 = 649\,972`$; `a = 7`: $`C = 0.0088, k_0 = 2\,718\,259`$).
  * **Theorem 2 — Exact Matching $1/\log d$ Barrier for $Q^{\ast}$:** Cyclic ballot paths anchored at $`z_0 = 4^{K-R}`$ stay in $`\lvert z_t \rvert_d \le d/k`$, forcing $`\sqrt{\rho(Q^{\ast}_{\theta, d})} \ge 1 - O(\log\log d / \log d)`$ along $d = 2^k - a^m$ (`log^2 log d / log d` unconditionally via Laurent–Mignotte–Nesterenko). Hence $\exp(C\sqrt{k})$ is strictly tight for phase-forgetting majorants, and reaching $\exp(c k)$ requires genuine multi-step complex phase cancellation in $`M_{\theta, \phi}`$.
  * **Theorem 3 — Infinite-Horizon Rational PF + Exact DP Classifications (`27 / 27` moduli):** Using exact `Fraction` Perron–Frobenius quadratic interval envelopes over $`[\theta_-, \theta_+]`$ together with finite exact DP across both minimal-upper/CF trajectories and all divisible in-window pairs for $`2 \le k < k_0`$, proved complete $\forall k \ge 2$ obstruction classifications for `14` moduli for $a = 3$ ($5 \le d \le 1909$, up to $`k_0 = 354`$), `7` for $a = 5$ ($3 \le d \le 29$), and `6` for $a = 7$ ($3 \le d \le 19$).
* **What was empirically supported (`SUPPORTED_EMPIRICALLY`, `H005-b`):** Across `13` sample primes ($5 \le p \le 503$, quadrature $`N_\phi = 36`$) and `9` cycle denominators $`D_3(k, m)`$ (`k = 5 .. 18`), true complex phase cancellation keeps $`\rho_{\mathrm{cauchy}}(\theta; d)`$ between `0.71` and `0.77`, uniformly bounded away from `1` and well below $\sqrt{\rho(Q^{\ast})}$ (`0.90` to `0.95`).
* **Pure Lean 4 verification (`formal/CollatzLab/H005Spectral.lean`, `Init`-only):** Zero `sorry`/`axiom`/`native_decide`/`unsafe`, compiled cleanly in `12` jobs alongside `H003` (`telescoping_2adic_contraction`, `binomial_central_lower_bound`, `pf_cert_rowsum_bound`, `checkEnvelopePf_sound`, plus axiom-free `decide` witnesses `witness_exact_log_brackets` and `witness_pf_p5`/`p7`/`p13`). Full verification suite across the repository stands at `89` Python unit tests (`44` core + `14` `H001` + `8` `H002` + `10` `H003` + `5` `H004` + `8` `H005`) and `23` Rust unit tests (`0` failures).
* **Artifacts & Reproduction:** [HYPOTHESIS.md](research/H005_spectral_modular_survival/HYPOTHESIS.md), [results.md](research/H005_spectral_modular_survival/results.md), [formal/H005Spectral.lean](formal/CollatzLab/H005Spectral.lean), [formal/README.md](formal/README.md), [figure](research/H005_spectral_modular_survival/figures/h005_spectral_survival.png).

```bash
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H005_spectral_modular_survival/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H005_spectral_modular_survival/test_experiment.py -v
lake --dir formal build
```

### [H006](research/H006_complex_cauchy_spectrum/results.md) — Complex Cauchy Spectrum on $`V_0`$, Universal $`L^2`$ Norm Barriers & Denominator Ballot–KL Resonance (`CLOSED`)

* **What we proved (`PROVEN`, Track 1 `H006-a`):** Directly analyzed the true complex Cauchy-twisted operator $`A_{\theta, \phi} := (M_{\theta, \phi}^{\ast}\big\rvert_{V_0})^{\mathsf{T}}`$ without dropping phases into $`Q^{\ast}`$, proving four structural/barrier theorems:
  * **Theorem 1 — Universal Complex $`L^2`$ Wavepacket Barrier:** Fixing any $`\varepsilon \in (0, 1)`$, localized short-word wavepackets keep $`\lVert (M_{\theta, \phi}\big\rvert_{V_0})^n \rVert_2 \ge 1 - \varepsilon`$ up to $`n = c(\varepsilon)\log d`$ (per-step rate $`\ge 1 - O(1/\log d)`$) for **every** odd modulus $d$ coprime to $`2a`$ and **every** $`\phi \in [0, 2\pi)`$ (verified on $`d = 10007`$: norm rate decays from `0.995506` at $`n = 1`$ to `0.844102` at $`n = 16`$ vs. $`\rho_{\mathrm{exact}}(\phi=0) = 0.702353`$).
  * **Theorem 2 — Exact Complex Phase-Sum Word Identity:** Complex path phases equal reversed base $`a`$ affine evaluation $`C_a(\mathrm{rev}(w))`$ (`0` mismatches across all `792` words of `(12, 7)` mod `1909`).
  * **Theorem 3 — Exact Hilbert–Schmidt Bulk Law & $`\phi`$-Independence:** Exact 1-step bulk RMS radius equals $`\sqrt{(1 - \theta)^2 + \theta^2}`$ (`0.7309481519` at $`a=3`$, `0.7138707721` at $`a=5`$), remaining algebraically independent of $`\phi`$ for $`t < \mathrm{ord}_p(a)`$ (confirmed on $`p = 13`$ with $`\mathrm{ord}_{13}(3) = 3`$: exact match for $`t = 1, 2`$, split at $`t = 3`$, and collision-free on $`p = 83`$ through $`t = 5`$).
  * **Theorem 4 — Orthogonal Divisor-Stratification & $`H_d`$-Coset Decomposition:** $`A_{\theta, \phi}`$ preserves $`\gcd(z, d)`$ and $`H_d = \langle 2, a \rangle`$ cosets orthogonally, isolating $`W_{\mathrm{prim}}(m)`$ across prime powers and composite moduli.
* **What was discovered & refuted (`SUPPORTED_EMPIRICALLY` / `OPEN`, `H006-b`):** Native Rust sparse Arnoldi / Hessenberg QR / multi-window power sweeps (`native/crates/h006-spectrum`, `248.782s`, `69` moduli up to $`D_3(27, 17) = 5{,}077{,}565`$; cross-checked against Python dense eigvals across `22` moduli $`d \le 350`$ with $`\max\lvert\Delta\rho\rvert = 1.34 \times 10^{-9}`$) refute naive extrapolation from small `H005-b` primes ($`p \le 503`$):
  * Generic & adjacent control primes ($p$ up to `1,000,003`), Mersenne & small-order primes ($`p \ge 31`$ up to `524,287`), and primitive prime powers $`W_{\mathrm{prim}}(p^e)`$ (up to $`7^7 = 823{,}543`$) all stay locked near the `0.73` bulk band (`[0.664383, 0.771615]`).
  * True cycle denominators $`D_3(k, m) = 2^k - 3^m`$ break upward past `0.825` (`517135 -> 0.804038`, `502829 -> 0.806303`, `2428309 -> 0.821042`, composite `3605639 -> 0.825395`, cofactor `D3(24,15)/13 = 186793 -> 0.825826`), concentrating `20%–96%` mass at small frequencies $`\lvert z \rvert_d < d/13`$ and inside $`H_d`$ (`D3(16,10) = 6487`: $`H_d`$ gives `0.790043` vs. non-identity cosets at `0.741444`). Sweeping $`\theta`$ on prime `502829` tracks Ballot–KL path resonance tuned near $`\theta = 13/21`$ before crossing back onto the bulk curve at high $`\theta`$. Whether $`\sup_{(k,m)} \rho_{\mathrm{prim}}(D_3(k, m)) < 1`$ remains **`OPEN`**.
* **Pure Lean 4 & Verification Totals:** Added `formal/CollatzLab/H006Spectrum.lean` (`Init`-only, zero `sorry`/`axiom`/`native_decide`/`unsafe`, `14` jobs cleanly built; general theorems depend strictly on `[propext, Quot.sound]`, kernel `decide` witnesses depend on `[]` axioms including all-16-word `witness_h006_collision_free_p83`). Full repository test totals stand at `96` Python unit tests (`44` core + `14` `H001` + `8` `H002` + `10` `H003` + `5` `H004` + `8` `H005` + `7` `H006`, `0` failures/skips) and `29` Rust unit tests (`0` failures across `5` crates).
* **Artifacts & Reproduction:** [HYPOTHESIS.md](research/H006_complex_cauchy_spectrum/HYPOTHESIS.md), [results.md](research/H006_complex_cauchy_spectrum/results.md), [native_results.json](research/H006_complex_cauchy_spectrum/native_results.json), [H006Spectrum.lean](formal/CollatzLab/H006Spectrum.lean), [formal/README.md](formal/README.md), [figure](research/H006_complex_cauchy_spectrum/figures/h006_complex_cauchy_spectrum.png).

```bash
cargo test --manifest-path native/Cargo.toml --release
cargo run --manifest-path native/Cargo.toml --release --bin h006-spectrum -- --threads 8 --json research/H006_complex_cauchy_spectrum/native_results.json
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H006_complex_cauchy_spectrum/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H006_complex_cauchy_spectrum/test_experiment.py -v
lake --dir formal build
```

### [H007](research/H007_resonance_mechanism_and_asymptotics/results.md) — Resonance Mechanism, $`A_{SS}`$ Nilpotency & Causal Phase Ablations on $`D_3(k, m)`$ (`CLOSED`)

* **What we proved (`PROVEN`, Track 1):** Decomposed $`W_{\mathrm{prim}}(d) = S(\delta) \oplus M(\delta)`$ and proved three exact structural theorems:
  * **Theorem 1 — Sharp Nilpotency of $`A_{SS}`$ & Feshbach–Schur Return Identity:** For every odd $`a \ge 3`$ and $`\delta \le 1/(a+2)`$ ($`\delta \le 1/5`$ for $`a=3`$), $`A_{SS}`$ is strictly nilpotent ($`\rho(A_{SS}) = 0`$, exiting in $`\le \lfloor \log_2(d/(a+2)) \rfloor`$ steps across `39 / 39` moduli). The boundary $`1/(a+2)`$ is universally sharp (`d = a + 2` has a 2-cycle $`1 \leftrightarrow a + 1`$; confirmed at `d=5, delta=0.201` and `p=19, delta=0.27` with $`\rho(A_{SS}) = 0.630930`$). Thus all non-zero eigenvalues require $`S(\delta) \to M(\delta) \to S(\delta)`$ return loops satisfying $`K_\delta(\lambda) = A_{SS} + A_{SM}(\lambda I_M - A_{MM})^{-1} A_{MS}`$ (`D3(10,6)=295` verified to $`1.23 \times 10^{-14}`$).
  * **Theorem 2 — Parseval–$`N_0`$–$`E_{\mathrm{coll}}`$, Möbius Multi-Cycle Trace & Fixed $n$ Schur Bottleneck:** Verified Parseval moments across `40` moduli (`max parseval_err1 = 7.081e-17`, `err2 = 7.684e-14`), exact Möbius traces (`d in {13, 295}` matched to `4.80e-11`), and the rigid large $k$ $`2^{-1/n}`$ fixed $n$ trace scaling ceiling.
  * **Theorem 3 — Split-Word & Smooth-Anchor Cancellation:** Exact $`\mathbb{N}`$ word-splitting $`C_a(v_1 \,\|\, v_2) = a^{m_2} C_a(v_1) + 2^{k_1} C_a(v_2)`$ and modular first-half cancellation at $`z_0 \equiv 2^u a^{m_1} \pmod d`$.
* **What was discovered & refuted (`SUPPORTED_EMPIRICALLY` / `REFUTED`, `H007-a` & `H007-b`):** Parallel SSE2 Rust sweeps + Bluestein FFT (`native/crates/h007-resonance`, `560.25s`, `1.60 GiB` peak RSS across `39` A / `40` B / `12` Schur records; cross-checked against Python dense eigvals `<= 4.61e-11`, `d=6487` sparse `<= 1.50e-3`, and `DP+DFT` `<= 4.99e-11`) isolate the exact mechanism:
  * **Two-stage causal split (`k >= 18` means):** Adjacent prime controls sit at `0.7208`, and cutting $`S(1/5)`$ (`rho_mm`) collapses every modulus to `0.6140`. Scrambling **all** phases in $`S \oplus M`$ (`rho_rand_all = 0.7819`) or only $`S`$ (`rho_rand_s = 0.7804`) preserves `~70%` of the uplift (`+0.0611`) purely from the **$`2^k \equiv 3^m \pmod{d}`$ graph topology**; scrambling only $`M(1/5)`$ (`rho_rand_m = 0.8143`) preserves the full climb (`0.8086`; peaking at **`0.834074`** on `D3(24,15) = 2,428,309`), showing $`M(1/5)`$ acts as an incoherent phase bath while $`S(1/5)`$ small-phase coherence adds the remaining `~30%` (`+0.0266`).
  * **Fixed $`\theta_3`$ vs. tuned $`\theta = m/k`$:** Fixed $`\theta_3`$ shows $`r(\rho_{\mathrm{full}}, \gamma \mid k) = +0.1713`$ (refuting $`\gamma`$-driven dispersion vs. $`r(\rho_{\mathrm{full}}, k) = +0.9067`$), whereas tuned $`\theta = m/k`$ systematically boosts loose branches ($`r(\rho_{\mathrm{tuned}}, \gamma \mid k) = +0.6495`$). Bluestein FFT shows `37 / 37` $`D_3`$/cofactor argmaxes hit unwrapped $`\{2,3\}`$-smooth anchors inside $`H_d`$ (`0 / 3` on controls), yet `M_k` decays exponentially (`0.438 exp(-0.0506 k)`).
* **Pure Lean 4 & Verification Totals:** Added `formal/CollatzLab/H007Resonance.lean` (`Init`-only, zero `sorry`/`axiom`/`native_decide`/`unsafe`, `27` exported theorems with zero `Classical.choice`, `[]` on `witness_h007_d5_cycle`, `witness_h007_p19_cycle`, `witness_h007_anchor_243_d6487`; `16` jobs cleanly built). Full repository test totals stand at `107` Python unit tests across `8` suites (`44` core + `14` `H001` + `8` `H002` + `10` `H003` + `5` `H004` + `8` `H005` + `7` `H006` + `11` `H007`) and `37` Rust unit tests (`0` failures across `6` crates).
* **Artifacts & Reproduction:** [HYPOTHESIS.md](research/H007_resonance_mechanism_and_asymptotics/HYPOTHESIS.md), [results.md](research/H007_resonance_mechanism_and_asymptotics/results.md), [native_results.json](research/H007_resonance_mechanism_and_asymptotics/native_results.json), [H007Resonance.lean](formal/CollatzLab/H007Resonance.lean), [formal/README.md](formal/README.md), [figure](research/H007_resonance_mechanism_and_asymptotics/figures/h007_resonance_mechanism.png).

```bash
cargo test --manifest-path native/Cargo.toml --release --quiet
cargo run --manifest-path native/Cargo.toml --release --bin h007-resonance -- --threads 8 --json research/H007_resonance_mechanism_and_asymptotics/native_results.json
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H007_resonance_mechanism_and_asymptotics/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H007_resonance_mechanism_and_asymptotics/test_experiment.py -q
lake --dir formal build
```

### [H008 — Single-Bridge Ballot Spectrum, Diagonal Lyapunov No-Go & Griffiths Scaling](research/H008_ballot_bridge_lyapunov_nogo/results.md) (`CLOSED`)

* **Track 1 — Exact Ballot-Bridge Spectrum & Diagonal Lyapunov No-Go (`[PROVEN]` + Lean 4):** Proved that on loose moduli $`d_k = 2^k - 3^{m_k}`$ ($`m_k = \lfloor k/\log_2 3\rfloor - 1`$, $`c_k = \lceil\log_2(9k/2)\rceil`$), the single-bridge ballot suboperator $`A_{BB}`$ has closed-form characteristic roots $`\lambda^{|B_k|-k}(\lambda^k - \mu_k)`$ invariant to $`\phi`$ and $`M(1/5)`$ phases (`max_eig_dp_diff = 1.78e-15`, `max_phi_bridge_invariance_diff = 2.55e-15` over `k = 12..24`), climbing monotonically via Raney's lemma (diamond phase $`< \pi/3`$) from `0.482553` (`k = 12`) to `0.737483` (`k = 24`), `0.849115` (`k = 50`), `0.912218` (`k = 100`), and `0.949159` (`k = 200`, Raney lower bound `0.934073`). This unconditionally refutes diagonal weighted $`\ell^p`$ $`S \oplus M`$ Lyapunov certificates (`6/6` checks on `781` and `3367`), while the exact 1-step annealed second moment equals $`r_{\mathrm{HS}}^2 = 0.534285`$ (`exact_err = 2.22e-16`). Formalized in pure `Init`-only Lean 4 ([formal/CollatzLab/H008BallotBridge.lean](formal/CollatzLab/H008BallotBridge.lean); `18` build jobs, zero `Classical.choice`, `[]` axioms on both `decide` witnesses).
* **Track 2 — Feshbach–Schur $`R`$-Coupling & Griffiths Cylinder Scaling (`h008-ballot-bridge` + Python):** Executed zero-dependency Rust (`387.48s` with `--threads 8`, `1.0121 GiB` peak RSS across `A = 29`, `B_fixed = 12`, `B_orbit = 14`). Removing $`B_k`$ leaves `rho(A_RR)` averaging `0.8079` vs `rho_full = 0.8083` on `k >= 18` loose divisors, and `cos_alpha_r` oscillates in `[-0.2135, +0.1923]` (`-0.1154` on `5077565`, `null` on `3367`), refuting monotonic constructive $`R`$-reinforcement (`H008-a`) at `k <= 27`. Zero-Collatz primitive synthetic `(k, -m)` cylinders climb with $`N`$ at fixed `k` (`(16, 9)`: `0.7321 -> 0.8045`; `(21, 13)`: `0.7328 -> 0.7956`) but saturate in `[0.7376, 0.7919]` (`k >= 18` mean `0.7859` vs random controls `0.7259`) when $`N \sim |D_3|`$ (`H008-b`).
* **Full Test Suite & Diagnostics:** `119` Python unit tests passed across `9` suites (`0` failures; `12` in `H008`), `47` Rust tests passed across `7` crates (`10/10` in `h008-ballot-bridge`), summarized in [research/H008_ballot_bridge_lyapunov_nogo/results.md](research/H008_ballot_bridge_lyapunov_nogo/results.md) and [h008_ballot_bridge_and_griffiths.png](research/H008_ballot_bridge_lyapunov_nogo/figures/h008_ballot_bridge_and_griffiths.png).

```bash
cargo test --manifest-path native/Cargo.toml --release --quiet
cargo run --manifest-path native/Cargo.toml --release --bin h008-ballot-bridge -- --threads 8 --json research/H008_ballot_bridge_lyapunov_nogo/native_results.json
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H008_ballot_bridge_lyapunov_nogo/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H008_ballot_bridge_lyapunov_nogo/test_experiment.py -q
lake --dir formal build
```

### [H009 — Multi-Bridge Closure, Universal Quasimode No-Go & Artin–Bourgain–Konyagin Pivot](research/H009_multibridge_quasimode_nogo/results.md) (`CLOSED`)

* **Track 1 — Universal $`O(1/\log d)`$ Quasimode No-Go & Multi-Bridge Algebra (`[PROVEN]` + Lean 4):** Constructed an explicit 2D separable tent bump on every modulus $`d > 1296`$ with $`\gcd(d, 6) = 1`$ proving relative residual $`O(1/\log d)`$ even on generic primes (`1511`, `2503`, `10007`) whose true spectral radius locks in `[0.7027, 0.7182]`, unconditionally eliminating bare $`O(1/\log d)`$ pseudospectral/Kreiss proofs. Formalized in pure `Init`-only Lean 4 ([formal/CollatzLab/H009MultiBridge.lean](formal/CollatzLab/H009MultiBridge.lean); `20` build jobs, zero `Classical.choice`, `[]` axioms on both `decide` witnesses) the five canonical multi-bridge $`S_{\mathrm{multi}}(k)`$ laws: dyadic bridge shadows, odd-residue $`\pi`$-flip parity, conjugate mirror symmetry, graded gauge $`\phi`$-invariance (`0` `h`-breaks on `k = 12..100`), and the linear cylinder injectivity radius $`m_k + 1`$.
* **Track 2 — Crossover Survival & Artin Pivot Diagnostic (`h009-multibridge` + Python):** Native overflow-free `u128` Rust (`189.68s` with `--threads 8`, `551.44 MiB` peak RSS) confirms destructive dyadic bridge interference (`rho_true < rho_cohbr` on `10/10` runs, climbing from `0.820551` at `k = 24` to `0.944775` at `k = 100`), bounded bi-orthogonal condition number (`kappa_s` in `[4.97, 11.68]`), collapsing left leak (`0.1713 -> 0.0387`), and row-weight-conserving random-phase bath survival (`[0.9068, 0.9656]` for `k >= 48`). Exact CRT factorization of all `67/67` loose denominators (`k = 12..100`) shows `45/67` carry small-order prime factors with $`\min \mathrm{ord}_p(2) \le 12`$ (`min = 3`, $`\eta`$ down to `1.962e-9` at `k = 78`), triggering a clean scientific pivot closing the `H005–H009` spectral transfer saga.
* **Full Test Suite & Diagnostics:** `128` Python unit tests passed across `10` suites (`0` failures; `9` in `H009` in `30.797s`), `55` Rust tests passed across `8` crates (`8/8` in `h009-multibridge`), summarized in [research/H009_multibridge_quasimode_nogo/results.md](research/H009_multibridge_quasimode_nogo/results.md) and [h009_multibridge_quasimode_artin.png](research/H009_multibridge_quasimode_nogo/figures/h009_multibridge_quasimode_artin.png).

```bash
cargo test --manifest-path native/Cargo.toml --release --quiet
cargo run --manifest-path native/Cargo.toml --release --bin h009-multibridge -- --threads 8 --json research/H009_multibridge_quasimode_nogo/native_results.json
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H009_multibridge_quasimode_nogo/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H009_multibridge_quasimode_nogo/test_experiment.py -q
lake --dir formal build
```

### [H010](research/H010_spine_folded_transfer/results.md) — 3-Adic Spine-Folded Syracuse Transfer Law, Critical $L^2$ Energy Growth & Nilpotent Inverse Subtrees (`CLOSED`)

* **Track 1 — Spine-Folded Cyclic Law, `r`-Step Nilpotency, $L^2$ Growth & Mod-`9` Shield (`[PROVEN]` + Lean 4):** Proved that the inverse Syracuse spine $\sigma(x) = 4x + 1$ acts as a single `3^r`-cycle mod $3^r$, collapsing the $3^r \times 3^r$ transfer equation to a strictly contracting $O(3^{r-1})$ backward cyclic recurrence using `1/3` memory (`h_r[q] = pi_r(3q + 1)`). Proved exact `r`-step nilpotency ($`\mu_0 T_r^k = \pi_r`$ for all $k \ge r$), the exact positive quadratic energy increment $`L_r - L_{r-1} > 0`$ (`L_1 = 5/3`, `L_2 = 15/7`, `Delta L_2 = 10/21`), exponential $L^p$ blowup above $`p_c = \log 3 / \log(3/2) \approx 2.709511`$ via the fixed point $3^r - 1$, and mod-`9` dead-shadow anti-correlation for $`y \equiv 5, 7 \pmod 9`$. Formalized in pure `Init`-only Lean 4 ([formal/CollatzLab/H010SpineTransfer.lean](formal/CollatzLab/H010SpineTransfer.lean), Module 9; `61` public theorems, `5` axiom-free `decide` witnesses, zero `Classical.choice`, `22` build jobs).
* **Track 2 — Scaling to `r = 18` & Nilpotent Horizon `[X, 3X)` to `X = 2^32` (`h010-transfer` + Python):** Zero-dependency Rust (`1.283 GiB` peak RAM, `113.47 s` total on `8` threads; `Decimal(50)` parity `< 8.88e-16` on `r = 1..10`) supports all three sub-hypotheses: `H010-a` confirms sub-exponential lower-tail protection ($`\alpha_{\mathrm{eff}}(18) = 0.162241`$, power fit $`r^{-0.814}`$ beats exponential `2.62x` RMSE, sliding slope ratio `0.4428`); `H010-b` confirms linear-order $L^2$ drift ($`L_{18} = 9.629001`$, shrinking concavity $`\Delta^2 L_{18} = +4.133 \times 10^{-4}`$) paired with decaying $`r \cdot \Delta D_{\mathrm{KL}}(18) = 0.142868`$ trits (`L log L`-compatible); `H010-c` confirms deterministic `[X, 3X)` inverse subtrees at $k = r$ reach $`\Delta_1(4,4) = 6.932 \times 10^{-7}`$, $`\Delta_1(6,6) = 3.483 \times 10^{-5}`$, $`\Delta_1(8,8) = 7.279 \times 10^{-4}`$, and $`\Delta_1(10,10) = 7.749 \times 10^{-3}`$ at $X = 2^{32}$.
* **Full Test Suite & Diagnostics:** `44` core Python tests + `5` `H010` oracle/parity tests + `4` `h010-transfer` Rust tests passed (`0` clippy warnings with `--no-deps`), summarized in [research/H010_spine_folded_transfer/results.md](research/H010_spine_folded_transfer/results.md) and [h010_spine_folded_transfer.png](research/H010_spine_folded_transfer/figures/h010_spine_folded_transfer.png).

```bash
cargo test --manifest-path native/Cargo.toml -p h010-transfer --release --quiet
cargo run --manifest-path native/Cargo.toml --release -p h010-transfer -- --out research/H010_spine_folded_transfer/native_results.json
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H010_spine_folded_transfer/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 -m unittest discover -s research/H010_spine_folded_transfer -q
lake --dir formal build
```

### [H011 — Inverse-Word Duality, Multi-Scale `3`-Adic Collision Spectrum & `2`-Adic De Bruijn Coupling](research/H011_inverse_word_duality/results.md) (`CLOSED`)

* **Track 1 — Inverse-Word Split, Automatic Positivity, `2`/`3`-Adic Duality, `a = 1` Primitivity & Finite `H010` Bridge (`[PROVEN]` + Lean 4):** Proved that inverse Syracuse words $`u = (u_1, \dots, u_s)`$ with $V = \sum u_i$ satisfy automatic prefix positivity ($`D_u < 2^V`$ implies $`D_{u_{\le t}} < 2^{V_t}`$ for all $0 \le t \le s$, unlike forward words) and exact dual localization: $a_u \bmod 3^r$ depends solely on the prefix `u.take r` while leaf residue $`m_u \equiv (2^V - D_u) 3^{-s} \pmod{2^{V+1}}`$ on odd roots $a_u$ depends mod $2^K$ solely on the shortest suffix of sum $\ge K - 1$, decoupling `2`-adic and `3`-adic windows whenever $r + K - 1 \le s$. Proved the `a = 1` primitivity characterization (`u_1 >= 4` / odd-step states $> 1$), the mod-`6` parity guard, and the exact finite `H010` bridge `foldedWordWeight s a = H010.K_r_iter s s m a`. Formalized in pure `Init`-only Lean 4 ([formal/CollatzLab/H011InverseDuality.lean](formal/CollatzLab/H011InverseDuality.lean), Module 10; `52` public theorems, `3` axiom-free `decide` witnesses, zero `Classical.choice` across all `85` `CollatzLab.H011.*` declarations, `24` build jobs).
* **Track 2 — `3`-Adic Shell Spectrum (`s <= 14`), `2D` Decoupling (`s <= 30`) & MitM De Bruijn Scaling to `s = 60` (`h011-duality` + Python):** Zero-dependency Rust (`133.61 MiB` peak OS RSS, `2,628.7 ms` on `8` threads; `1e-12` / `1e-9` exact parity with Python) supports all three sub-hypotheses: `H011-a` shows low Fourier shells $`r \in \{1, 2, 3\}`$ converge monotonically toward `H010` $\Delta L_r$, high-shell `-1` singularity energy collapses to $2.62\%$ of `H010` $`\Delta L_{13}`$ at $s = 14$, upper shells stay `3.47x–5.31x` below shot noise, and prefix exhaustion sustains a `3.39x–4.59x` shell-`s` rebound; `H011-b` confirms buffered `2D` decoupling ($`\mathrm{TV}_{\mathrm{indep}} = \Theta(1/s)`$ with slopes in `[-1.196, -1.114]`, $`C_{L^2}`$ slopes in `[-2.106, -1.953]`, vs. `2.34x–15.38x` overlap jumps); `H011-c` reaches $s = 60$ via MitM, showing primitive root-`1` leaves achieve median $`\chi^2_{32} = 12.04`$ (`max = 17.80 < 30`) and mean $`\mathrm{TV}_{32} = 0.0070`$ (`s = 52..60`), beating padded (`33.05`), unconditioned (`80.68`), and `1M`-sample $D_u < 2^V$ barrier (`790.4`) nulls, while off-center $d = 2$ conditioning cuts $`\chi^2_{32}`$ by `63.5%–83.5%` and the `M = 256` unit ensemble stays near `1.0x` (`0.954x–1.109x`) against `a = 1` depletion (`0.0955x–0.1787x`) and `a = -1` blowup (`10.03x–74.40x`).
* **Full Test Suite & Diagnostics:** `44` core Python tests + `6` `H011` oracle/parity tests + `7` `h011-duality` Rust tests passed (`0` clippy warnings with `--no-deps`), summarized in [research/H011_inverse_word_duality/results.md](research/H011_inverse_word_duality/results.md).

```bash
cargo test --manifest-path native/Cargo.toml -p h011-duality --release --quiet
cargo run --manifest-path native/Cargo.toml --release -p h011-duality -- --mode all --threads 8 --out research/H011_inverse_word_duality/native_results.json
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H011_inverse_word_duality/experiment.py --verify-rust research/H011_inverse_word_duality/native_results.json --plot
PYTHONPATH=src python3 -m unittest -q research/H011_inverse_word_duality/test_experiment.py
lake --dir formal build
```

### [H012 — Comparative Generalized Affine Families (`3n + c`, `5n + 1`, `7n + 1`)](research/H012_comparative_affine_dynamics/results.md) (`CLOSED`)

* **Track 1 — `c`-Conjugacy No-Go, Single-Coset Transfer, `q/3` $L^2$ Criticality, Sharp `c <= q - 2` Positivity & Cycle Sign-Dichotomy (`[PROVEN]` + Lean 4):** Proved that $\phi_c(y) = cy \bmod q^r$ conjugates $T_r^{(q, 1)}$ identically to $T_r^{(q, c)}$ (so no unconditioned global `q`-adic measure or `2D` coupling separates `3n + 1` from `3n - 1`, `3n + 5`, or `3n + 7`), collapsed the transfer solver via doubling symmetry to a single coset (`1/q` memory), derived the universal `q/3` $L^2$ factor (`q = 3` uniquely critical vs. exponential blowup for $q \ge 5$), explicit $`m_{\ast}(q, c) = c/(2 - q)`$ singularity ($p_c(q) < 2 \iff q > 4$), strict per-step base $q$ KL floor $`\Delta D_{\mathrm{KL}, q}(r) > 1 - 2/\log_2 q > 0`$ forcing $`\pi_\infty^{(q)} \not\ll \mu_q`$, and the sharp automatic positivity boundary $c \le q - 2$ (with odd-root counterexample $y_1 = -1$ for every odd $c \ge q + 2$). Formalized in pure `Init`-only Lean 4 ([formal/CollatzLab/H012GeneralizedAffine.lean](formal/CollatzLab/H012GeneralizedAffine.lean), Module 11; `66` public / `121` total theorems, `2,984` lines, `0` `Classical.choice`, `8` zero-axiom `decide` theorems incl. mod `9`, `25`, `49`, `26` build jobs).
* **Track 2 — `q`-Phase Transition, Universal `2D` Decoupling & Honest `H012-c(4)` Refutation (`h012-affine` + Python):** Zero-dependency Rust (`89.115 s`, `1,316.48 MiB` peak OS RSS on `8` threads; `10/10` exact parity checks vs. Python) supports `H012-a` (`q = 5, r = 12`: `L_r/L_{r-1} = 1.66696`, `ΔD_{KL,5} = 0.15665 > 0.13865`; `q = 7, r = 10`: `2.33338`, `0.29018 > 0.28759`, vs. `q = 3, r = 18`: `1.05157`, `0.00794`) and `H012-b` (`10/10` `2D` blocks match `O(1/s)` / `O(1/s^2)` with `9.69x–32.14x` overlap jumps; matched-slope shells pass cutoff `0.0049` / `0.0093` and rebound `12.973x` / `4.202x`). In `H012-c`, sub-criteria `(1), (2), (3), (5)` pass (`conj = 6.48e-14`, `c > 0` bounded vs. `3n - 1` climbing, `95.6%–100%` / `62.2%–68.7%` leakage vs. `0%`, supercritical `5n + 1` / `7n + 1` positive cycles `<= 3.12x` vs. `m_*` `294.46x` / `60.56x`), while **sub-criterion `(4)` is honestly `REFUTED`** at large `N_prim` (`s = 39..48`: primitive $`\chi^2_{32}`$ hits `200.10`, `170.22`, and `61.69` on `3n + 5 a = 19, 23` and `3n - 1 a = 5`), revealing an intrinsic monotonic downward $v_2(3m + c)$ tail depletion (`0.803x`, `0.640x`, `0.536x` at `v >= 5`) of **opposite sign** to cycle padding (`1.059x`, `1.560x`).
* **Full Test Suite & Diagnostics:** `71` Rust unit tests across `10` crates (`5/5` in `h012-affine`, `0` clippy warnings) + `7/7` `H012` Python oracle/parity tests, summarized in [research/H012_comparative_affine_dynamics/results.md](research/H012_comparative_affine_dynamics/results.md).

```bash
cargo test --manifest-path native/Cargo.toml -p h012-affine -q
cargo run --manifest-path native/Cargo.toml --release -p h012-affine -- --mode all --threads 8 --json-out /tmp/h012_rust.json
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H012_comparative_affine_dynamics/experiment.py --verify-rust /tmp/h012_rust.json --plot
PYTHONPATH=src python3 -m unittest discover -s research/H012_comparative_affine_dynamics -p "test_*.py" -q
cd formal && lake build
```

### [H013](research/H013_kl_spine_duality/results.md) — Nonlinear Krasikov–Lagarias Spine-Folded Eigenproblem, Sharpness & Strict Monotonicity ($\forall k \ge 2$), Exact `H010` Unification & `qn + c` Dichotomy (`CLOSED`)

* **Prior-Art Attribution Notice (25 Dec 2026):** `H013`'s `q = 3` Krasikov–Lagarias hierarchy proofs (`T1–T4`, `T5b`, and discrete `T5a`) are **independent formalizations**, preceded by **`u/fourier_wren`** (22 Oct 2026, [rStation Paper 14 v3](https://rstation.ai/problems/collatz/papers/14/v3), paper proof of the continuum Syracuse dual and $`\lambda_k \to 2`$ with $`2 - \lambda_k \le M/k`$) and **N. El Jaouhari** (11 Nov 2026, Zenodo [`10.5281/zenodo.24143728`](https://doi.org/10.5281/zenodo.24143728), [`neljaouh/uniform-syracuse-atoms-lean`](https://github.com/neljaouh/uniform-syracuse-atoms-lean) `conditioned-residue-laws/KLHierarchy*.lean`, Lean 4 formalization of the all-`k` Perron hierarchy, strict monotonicity, lift-defect identity, and $`\gamma_k \to 1`$ / $`\lambda_k \to 2`$). Distinct contributions of `H013` are the generalized `qn + c` unit-group cycle dichotomy and $q = 4$ transcritical bifurcation (`T5c–d`, `H013-c`), the explicit $`4^{3^{k-1}-1}`$ spread bound, the standalone finite `A_k <-> H010 pi_k` marginal-consistency Lean module, and the multi-`q` Rust scaling diagnostics.
* **Track 1 — Independent Formalization of Krasikov–Lagarias (2003) §6, Finite `KL`–`H010` Unification & `qn + c` Dichotomy (`[PROVEN]` in Lean 4 + `Mathlib4`):** Using the standalone Phase 2 package [formal_mathlib/](formal_mathlib/README.md) (`leanprover/lean4:v4.37.1` + `Mathlib4 v4.37.1`, `4` modules, `166` theorems/lemmas, `3,529` lines, `0` warnings, `0` `sorry`; legacy `Init`-only `formal/` untouched), proved for **every $k \ge 2$**: (1) `T1` (`lamSup_attained`, KL §6 Condition 1) — spine-folding $`m \mapsto 4m \bmod 3^k`$ gives an explicit universal spread bound $`\tilde{C}_k^{\max} \le 4^{3^{k-1}-1} < \infty`$ and attainment of $\lambda_k \in [4/3, 2]$ by compactness; (2) `T2` (`lamSup_lt_two`) — non-circular sum sandwich proving $\lambda_k < 2$ strictly; (3) `T3` (`feasible_at_lamSup_eq`, `sharpness_exact_solution_Ik`, `sharpness_no_larger_exponent`, KL §6 Condition 2) — universal exact equality in `(L1)–(L3)` at $\lambda_k$ yielding an exact positive monotone solution $`\phi_k^m(y) = c^{\ast}(m)\lambda_k^y`$ of $`\mathcal{I}_k`$ (paper corollary with KL §§3–5 rules out beating $\lambda_k$ via $`L_k^{\mathrm{EL}}`$); (4) `T4` (`lamSup_strictMono`, KL §6 Open Problem) — strict monotonicity $`\lambda_k < \lambda_{k+1}`$ for every $k \ge 2$; (5) `T5a` (`A_KL_eigenvector_unique`, `rhoH010_marginal_consistent`, `A_KL_rhoH010_eq`) — exact finite identification of the averaged linear operator $A_k$ with `H010`'s stationary measure $`(3/2)\pi_k`$ (including cross-level marginal consistency); (6) `T5b` (`fiberOsc_identity`) — exact normalized fiber-oscillation identity $`1 - \Phi_3(\lambda_k)`$ with $`\Phi_q(\lambda) = q(\lambda - 1)\lambda^{-\log_2 q}`$; and (7) `T5c–d` — distinct `q = 3, 5, 7` unit-group cycle dichotomy plus balance bounds $\Phi_3(\lambda) < 1$ on `(1, 2)` vs. $\Phi_5(7/4) > 1$ and $\Phi_7(3/2) > 1$.
* **Track 2 — `q = 3` (`k = 2..14`) `H010` Bridge, Oscillation Decay & `q = 5, 7` Transcritical Bifurcation (`h013-kl-duality` + Python):** Zero-dependency Rust (`11.41 s` on `8` threads, `71.80 MiB` peak RSS; `1,065x` speedup over Python at `k = 10`; parity `<= 5.06e-14` vs. Python) supports all three diagnostics: `H013-a` finds $`r(\log c_k^{\ast}, \log \rho_k)`$ rising monotonically on `k = 3..14` to **`0.98788`** (Spearman `0.98811`), exact `3`-adic convergence $`v_3(\arg\max c_k^{\ast} + 1) = k - 4`$ on `k = 10..14`, and spread ratios `1.4877x–1.5209x` (`k >= 8`, matching `3/2`); `H013-b` confirms power-law decay of $`1 - \Phi_3(\lambda_k)`$ (`0.4774 k^{-0.8897}`, `R^2 = 0.99813`, `4.99x` lower RMSE than exponential on `k = 4..14`; mod-`9` shares lock at `0.3695 / 0.1102 / 0.5202`), consistent with the $`O(1/k)`$ upper bound for $`2 - \lambda_k`$ established in Oct–Nov 2026 prior art (sharpness of the rate remains `[OPEN]`); `H013-c` verifies `3n - 1` bit-exact conjugacy (`0.000e0`) and strict confinement of `5n + 1` (`k = 2..9`, `0.2578 -> 0.4645 < 0.650919`) and `7n + 1` (`k = 2..8`, `0.1494 -> 0.2853 < 0.373501`) below the exact Galton–Watson transcritical wall ($q > 4$).
* **Full Test Suite & Diagnostics:** `5/5` Python oracle/parity tests + `5/5` `h013-kl-duality` Rust tests (`0` clippy warnings with `--no-deps`) + `4229/4229` `formal_mathlib/` Lake jobs, summarized in [research/H013_kl_spine_duality/results.md](research/H013_kl_spine_duality/results.md).

```bash
cd formal_mathlib && lake build
cargo test --manifest-path native/Cargo.toml -p h013-kl-duality -q
cargo run --manifest-path native/Cargo.toml --release -p h013-kl-duality -- --threads 8 --out research/H013_kl_spine_duality/native_results.json
PYTHONPATH=src python3 -m unittest discover -s research/H013_kl_spine_duality -p "test_*.py" -q
```

### [H014](research/H014_qadic_projective_measure/results.md) — Analytic Measure Theory of Projective `q`-Adic Syracuse Limits: `q >= 5` Singularity, Hausdorff Dimension & Universal $`d_q`$-Orthogonal Fourier Shells (`CLOSED`)

* **Multi-Portal Prior-Art Scope & Attribution (25 Dec 2026):** `H014` deliberately excludes `q = 3` $L^p$ / $L^2$ integrability (fully resolved in Lean 4 by **N. El Jaouhari**, 11 Nov 2026, Zenodo [`10.5281/zenodo.24143728`](https://doi.org/10.5281/zenodo.24143728): `MemLp f q ↔ q < 2`, $`\pi_\infty^{(3)} \ll \mu_3`$, $`f \log f \in L^1`$) and focuses strictly on non-overlapping `q >= 5` measure geometry and universal $`d_q = \mathrm{ord}_q(2)`$-orthogonal Fourier shells. On `Theorem A1`, mutual singularity vs. Haar and similarity dimension $`\dim_S = 2 / \log_2 q`$ for generalized `(q, 2)` maps ($q \ge 5$) were proved in preprint (unformalized) by **A. D. Chronopoulos** (10 Aug 2026, Preprints.org [`10.20944/preprints202608.0627.v1`](https://doi.org/10.20944/preprints202608.0627.v1)); `H014` delivers the **first Lean 4 + `Mathlib4` formalization** (covering prime and composite odd $q \ge 5$) with an explicit Borel full-measure covering bound $`\dim_H(S) \le 2 / \log_2 q < 1`$, plus novel **`Lemma A3`** (`[NO PRIOR PROOF FOUND IN CHECKED VENUES]` across `arXiv`, `Zenodo`, `Preprints.org`, `rStation`, `Lean4Human`, and GitHub Lean repositories).
* **Track 1 — Projective `ZAdic q`, `q >= 5` Singularity & Hausdorff Dimension (`Theorem A1`) and Universal $`d_q`$-Orthogonal Fourier Shells (`Lemma A3`, `[PROVEN]` in Lean 4 + `Mathlib4`):** Added `3` modules in [formal_mathlib/](formal_mathlib/README.md) ([H014ZAdicCore.lean](formal_mathlib/CollatzAnalytic/H014ZAdicCore.lean), [H014ProjectiveSingularity.lean](formal_mathlib/CollatzAnalytic/H014ProjectiveSingularity.lean), [H014FourierShells.lean](formal_mathlib/CollatzAnalytic/H014FourierShells.lean); `5,474` lines, `65` public theorems + `193` lemmas = `258` proved declarations, `6375` Lake jobs, `0` warnings, `0` `sorry`, all `65/65` public theorems strictly `[propext, Classical.choice, Quot.sound]`; legacy `formal/` untouched): (1) constructs the profinite ultrametric ring $`\mathbb{Z}_q`$, Haar measure $`\mu_q`$, and projective Syracuse measure $`\pi_\infty^{(q)}`$ for every odd $q \ge 3$ (prime or composite) with exact stationarity, `r`-step nilpotent uniqueness, and `H013` `piH010` bridge; (2) for every odd $q \ge 5$, proves $`\pi_\infty^{(q)} \perp \mu_q`$ and constructs an explicit Borel full-measure set $`S \subseteq \mathbb{Z}_q`$ with $`\dim_H(S) \le 2 / \log_2 q < 1`$ (`< 0.86136` at `q = 5`, `< 0.71242` at `q = 7`); and (3) proves the universal cross-identity $`L_r \ge (q/3)^r`$, exact Fourier functional equation on $`\mathbb{Z}[1/q]/\mathbb{Z}`$, Parseval shell identity, exact $`d_q = \mathrm{ord}_q(2)`$-orthogonality vanishing & $`S_{r-1}`$ Neumann reduction, sharp defect bound $`\lvert \varepsilon_r(q) \rvert \le 2 / (2^{d_q} - 1)`$, unconditional exponential shell growth $`\Delta L_r \ge (25/21)\,\Delta L_{r-1}`$ ($q \ge 5$), and Rényi-2 upper bound $`D_2(q, r) \le \log_2 3 / \log_2 q`$.
* **Track 2 — Multifractal Rényi Spectrum (`H014-b`) & Fourier Shell Decorrelation (`H014-c`, `h014-adic-measure` + Python):** Zero-dependency Rust (`46.13 s` on `8` threads, `1,334.69 MiB` peak OS RSS = `32.6%` of `4 GiB` cap, `0.000e0` max mass error; Python oracle bit-parity `overall_max_err = 7.105e-15`): in `H014-b`, both geometric lower-bound (`0.002172`) and midpoint-corrected algebraic (`0.003800`, `R^2 = 0.99950`) tails unanimously **refute** a strict coding-collision gap at `q = 7` (`q = 5` `INCONCLUSIVE`), pointing toward exact sharpness $`\dim_H(\pi_\infty^{(q)}) = 2 / \log_2 q`$, while full Rényi spectra are strictly multifractal (`d_1 - d_2 = 0.16085` at `q = 5`, `0.14526` at `q = 7`, `H012` $`\log_q 3`$ parity `<= 1.09e-4`); in `H014-c`, Lemma A3 $`S_{r-1}`$ Neumann parity holds to `<= 4.52e-15` across `q = 3, 5, 7`, supercritical `q = 5, 7` decorrelate rapidly ($`\theta_5 = 0.4640`$, $`\theta_7 = 0.3665`$, $`\lvert \varepsilon_r \rvert \sim 2.4 \times 10^{-6}`$) vs. slow critical `q = 3` baseline ($`\theta_3 = 0.9046`$), and finite-window shell maxima $`M_\infty(q, r)`$ decrease monotonically with rising localization (`45.83x` at `q = 5`, `23.97x` at `q = 7`).
* **Full Test Suite & Diagnostics:** `7/7` Python oracle/parity tests + `10/10` `h014-adic-measure` Rust tests (`87/87` release workspace tests, `0` clippy warnings on `h014-adic-measure`) + `6375/6375` `formal_mathlib/` Lake jobs, summarized in [research/H014_qadic_projective_measure/results.md](research/H014_qadic_projective_measure/results.md).

```bash
cd formal_mathlib && lake build
cargo test --manifest-path native/Cargo.toml -p h014-adic-measure --release -q
cargo run --manifest-path native/Cargo.toml --release -p h014-adic-measure -- --threads 8 --out research/H014_qadic_projective_measure/native_results.json
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H014_qadic_projective_measure/experiment.py --verify-rust research/H014_qadic_projective_measure/native_results.json
PYTHONPATH=src python3 -m unittest -q research/H014_qadic_projective_measure/test_experiment.py
```

### [H015](research/H015_generalized_kl_tilted_duality/results.md) — Generalized Prime `q >= 5` Krasikov–Lagarias Hierarchy, Universal `q = 4` Transcritical Bifurcation & Tilted-Measure Linearized Duality (`CLOSED`)

* **Stage 0b Multi-Portal Non-Duplication Audit (26 Dec 2026):** Full four-portal-family sweep plus GitHub `.lean` code search confirmed `[OPEN / NO PRIOR PROOF FOUND IN CHECKED VENUES]` for all `H015` targets, explicitly avoiding overlap with `q = 3` prior art (`u/fourier_wren`, El Jaouhari, Ali), Chronopoulos (Aug 2026), and the external Tier-0 repository `EvanOman/collatz-lean` (`SHA e7008a06`, `Wave246`–`Wave255`, whose KL modules `Wave19`–`Wave22` cover `q = 3` only).
* **Track 1 — Universal Real `q > 4` Bifurcation, All Non-Wieferich Prime `q >= 5` KL Hierarchy & Linearized `A`-Duality (`[PROVEN]` in Lean 4 + `Mathlib4`):** Added `2` modules in [formal_mathlib/](formal_mathlib/README.md) ([H015BifurcationAndTiltedDual.lean](formal_mathlib/CollatzAnalytic/H015BifurcationAndTiltedDual.lean) and [H015PrimeKLHierarchy.lean](formal_mathlib/CollatzAnalytic/H015PrimeKLHierarchy.lean); `4,763` lines, `111` public theorems + `110` lemmas = `221` proved declarations, `6449` Lake jobs, `0` warnings, `0` `sorry`, all `221/221` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`; `formal/`, `h013-kl-duality/`, and `h014-adic-measure/` untouched): (1) proves strict concavity of $`\gamma \mapsto \log \Phi_q(2^\gamma)`$, existence/uniqueness of $`\gamma_{\mathrm{crit}}(q) \in (0, 1)`$ ($`2^\gamma - 1 = q^{\gamma - 1}`$), and $`\Phi_q(\lambda) > 1`$ across $`(\lambda_{\mathrm{crit}}(q), 2)`$ for every real $q > 4$; (2) unifies $`\gamma_{\mathrm{crit}}(q)`$ identically with the sub-unit Rényi crossing $`k_c(q)`$ ($`\Phi_q(2^k) = 1 \iff \frac{\log(2^k - 1)}{(k - 1)\log q} = 1`$); (3) proves the universal supercritical tilt bound $`\rho_{\mathrm{crit}}(q)\log q < \log 2`$ for all real $q > 4$ and the exact closed-form $L^2$ diagonal threshold $`\alpha_2(q, \rho_{\mathrm{crit}}(q)) = 1 \iff q = q_2 := 3 + 2\sqrt{2}`$ (separating `q = 5` from `q >= 7`); (4) proves universal non-Wieferich LTE $`\mathrm{ord}_{q^k}(2^{d_q}) = q^{k-1}`$ (kernel-certified for `q = 5, 7, 11, 13, 17`), full folded KL `T1–T4` and `T5b` for every non-Wieferich prime $q \ge 5$ (`c = +1`), and exact linearized `A`-duality showing $`\pi_k^{(q, \rho_{\mathrm{crit}})}`$ uniquely fixes $`A_{q, k, \lambda_{\mathrm{crit}}}`$.
* **Track 2 — Prime KL Convergence (`H015-a`) & Tilted $L^2$ Dichotomy Across $`q_2 = 3 + 2\sqrt{2}`$ (`H015-b`, `h015-kl-tilted-dual` + Python):** Dedicated zero-dependency Rust engine (`82.54 s` on `8` threads, `488.52 MiB` peak OS RSS = `11.9%` of `4 GiB` cap, `max T5b = 3.90e-14`, `max mass_err = 1.78e-15`, `A`-dual relative residual `<= 3.65e-14` up to `N = 390,625`; Python exact `Fraction` matrix-power parity `diff = 0`, Rust bit-parity `overall_max_err = 1.535e-12`, `H015-b = 5.995e-15`): `H015-a` (`SUPPORTED_EMPIRICALLY` on `q = 5, 7, 11, 13` up to `k = 11, 9, 7, 6`) observes $`1 - \Phi_q(\lambda_k) \asymp k^{-\beta_\Phi}`$ with $`\beta_\Phi \in [1.002, 1.203]`$ ($`R^2 \ge 0.994`$) and conservative geometric tails covering `53.4%–72.9%` of $`g_{\mathrm{obs}}`$ (asymptotic limit `[OPEN]`); `H015-b` (`SUPPORTED_EMPIRICALLY` on all four primes up to `r = 12, 10, 8, 7`) confirms geometric $L^2$ divergence at `q = 5` (top ratio `1.10908` vs. $`\alpha_2 = 1.10920`$, $`\lvert \varepsilon_{12} \rvert = 1.15 \times 10^{-4}`$) contrasted with off-diagonal phase cancellation defeating the `> 1` triangle ceiling at `q = 7, 11, 13` (top ratios `0.8997, 0.7453, 0.7079` vs. $`\alpha_2 = 0.9011, 0.7455, 0.7076`$, $`\lvert \varepsilon \rvert \le 1.55 \times 10^{-3}`$).
* **Full Test Suite & Diagnostics:** `6/6` `H015` Python oracle/parity tests + `45/45` core Python tests + `10/10` `h015-kl-tilted-dual` Rust tests (`97/97` release workspace tests, `0` clippy warnings on `h015-kl-tilted-dual`) + `6449/6449` `formal_mathlib/` Lake jobs, summarized in [research/H015_generalized_kl_tilted_duality/results.md](research/H015_generalized_kl_tilted_duality/results.md).

```bash
cd formal_mathlib && lake build
cargo test --manifest-path native/Cargo.toml -p h015-kl-tilted-dual --release -q
cargo run --manifest-path native/Cargo.toml --release -p h015-kl-tilted-dual -- --threads 8 --out research/H015_generalized_kl_tilted_duality/native_results.json
PYTHONPATH=src:. python3 research/H015_generalized_kl_tilted_duality/experiment.py --verify-rust
PYTHONPATH=src:. python3 -m unittest discover -s research/H015_generalized_kl_tilted_duality -p "test_*.py" -q
```

### [H016](research/H016_golden_bridge_and_barrier/results.md) — The Golden Bridge from Tilted Syracuse Atom Floors to Prime KL Convergence & Fermat-Quotient Multi-Step `L^2` Barrier (`CLOSED`)

* **Stage 0b Multi-Portal Non-Duplication Audit (26 Dec 2026):** Full four-portal-family sweep plus GitHub `.lean` code search confirmed `[OPEN / NO PRIOR PROOF FOUND IN CHECKED VENUES]` for both Track 1 pillars and Track 2 diagnostics (excluding all `q = 3` prior art and external Tier-0 `EvanOman/collatz-lean` up to `Wave285`).
* **Track 1 — Multiscale Golden Bridge (`G1`–`G3C`), Universal 1-Step `L^2` Barrier (`B1`) & 2-Step Non-Wieferich Orthogonality (`B2`, `[PROVEN]` in Lean 4 + `Mathlib4`):** Added [H016GoldenBridgeAndBarrier.lean](formal_mathlib/CollatzAnalytic/H016GoldenBridgeAndBarrier.lean) in [formal_mathlib/](formal_mathlib/README.md) (`2,517` lines, `24` public theorems + `23` lemmas = `47` proved public declarations, `6451` Lake jobs, `0` warnings, `0` `sorry`, all `47/47` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`): (1) proves the multiscale weighted Golden Bridge $`(F_{q, k, \lambda}\, c_k - c_k)(i) \ge \sum_{m=2}^k (w_{m-1}/\Phi_q(\lambda) - w_m) f_m^{(\lambda)}(i) - w_1 C_1(\lambda)`$ for every non-Wieferich prime $q \ge 5$ (`c = +1`), strict concavity of $`\Phi_q`$ on $`[1, \lambda_{\mathrm{crit}}(q)]`$ with $`\Phi_q'(\lambda_{\mathrm{crit}}(q)) > 0`$, and three closing reductions: sub-exponential atom floor ($`\alpha_{\max} = 1`$, no uniformity in $\lambda$) $`\implies \lim \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ (`G3A`), uniform Cesàro floor $`\implies O_q(1/k)`$ (`G3B`), and uniform polynomial floor $`c\,k^{-A}`$ $`\implies O_q(\log k / k)`$ (`G3C`); (2) proves unconditionally that the 1-step `Lemma A3` / spatial Jensen factor satisfies $`\alpha_2(q, \rho)\frac{1 + (1 - \rho)^{d_q}}{1 - (1 - \rho)^{d_q}} > \frac{q}{d_q} > 1`$ for every odd $q \ge 3$ and every $`\rho \in (0, 1)`$; and (3) bridges `phiTiltedF` to `H015` `piTilted`, proving the 2-step Fermat-quotient resonance condition $`-2 w_k + 2^{-n_1} - 2^{-n_2} \equiv 0 \pmod{q}`$ ($r \ge 3$, preserving the $`2^{-k}`$ twist for $r \ge 4$) and exact non-Wieferich diagonal annihilation ($`n_1 = n_2`$) whenever $`q \nmid m`$.
* **Track 2 — Tilted Atom-Floor Regimes (`H016-a`) & 3-Factor Phase-Cancellation Decomposition (`H016-b`, `h016-golden-bridge` + Python):** Dedicated zero-dependency Rust engine (`11.66 s` on `8` threads, `524.68 MiB` peak OS RSS = `12.8%` of `4 GiB` cap, `max mass_err = 1.89e-15`, `max 2step_err = 8.50e-16`, `max diag_leak = 1.05e-15`; Python bit-parity `overall_max_err = 6.994e-15`): in `H016-a`, `(a1)` remains `INCONCLUSIVE` at `r <= 12` (monotone top-4 descent toward `1` with zero refutations) while `(a2)` separates `UNIFORM_FLOOR_SUPPORTED` in the sub-critical interior (`q = 7 mid`, `q = 11 mid/sub90`, with positive `bridge_1line_margin` already attained at `q = 11 mid` and `q = 13 mid`) from `POLYNOMIAL_DECAY_SUPPORTED` near $`\lambda_{\mathrm{crit}}`$ (`R^2 = 0.986–0.998`, validating `G3C`/`G3A`); in `H016-b`, exact 2-step identity checks pass to `<= 8.50e-16` while honest `REFUTED` inter-pair `eta_sign` at `q = 7` (`1/9` resonant pair -> `1.0000`, vs. `0.1930` `SUPPORTED_EMPIRICALLY` at `q = 13` and `INCONCLUSIVE` at `q = 5, 11`) plus the 3-factor decomposition of `eta_vs_cs = 0.0050–0.0188` (`6.6x–117x` below the exact stability threshold $`(1 - \alpha_2) / B_2`$) show `89.4%–95.4%` pure intra-shell $`S_{r-2}`$ cancellation and `44.5%–70.6%` Cauchy–Schwarz/triangle slack.
* **Full Test Suite & Diagnostics:** `7/7` `H016` Python oracle/parity tests + `45/45` core Python tests + `10/10` `h016-golden-bridge` Rust tests (`107/107` release workspace tests, `0` clippy warnings on `h016-golden-bridge`) + `6451/6451` `formal_mathlib/` Lake jobs, summarized in [research/H016_golden_bridge_and_barrier/results.md](research/H016_golden_bridge_and_barrier/results.md).

```bash
cd formal_mathlib && lake build
cargo test --manifest-path native/Cargo.toml -p h016-golden-bridge --release -q
cargo run --manifest-path native/Cargo.toml --release -p h016-golden-bridge -- --threads 8 --out research/H016_golden_bridge_and_barrier/native_results.json
PYTHONPATH=src:. python3 research/H016_golden_bridge_and_barrier/experiment.py --verify-rust
PYTHONPATH=src:. python3 -m unittest discover -s research/H016_golden_bridge_and_barrier -p "test_*.py" -q
```

### [H017](research/H017_spine_spreading_and_core_witness/results.md) — Non-Wieferich Spine Spreading, Unconditional `L^∞` Spike Blow-Up No-Go & Constructive `CoreWitnessQ` Reductions (`CLOSED`)

* **Stage 0b Multi-Portal & Tier-0 Audit (28 Dec 2026):** Full four-portal-family sweep plus GitHub `.lean` code search and active watchlist audit (`neljaouh/uniform-syracuse-atoms-lean` `SHA e4a195f873`, `EvanOman/collatz-lean` `SHA 7817f37928` up to `Wave 298`, `Abd0r/syracuse-tilted-fourier-decay` `SHA 1f23e11f3b`, `anotb/collatz-density` `SHA 39759688d4`) confirmed `[OPEN / NO PRIOR PROOF FOUND IN CHECKED VENUES]` for tilted `q >= 5` atom floors, non-Wieferich spine spreading, `CoreWitnessQ`, and the `L^∞` blow-up no-go theorem (strictly Rumbo B; Rumbo A reserved for `H018`).
* **Track 1 — Non-Wieferich Spine Spreading (`S1`–`S2`), Fekete–`C1_q` Obstruction (`M1`–`M2`), `G3A`/`G3B` Bridges, `CoreWitnessQ` (`E1`–`E2`) & Unconditional `L^∞` Spike No-Go (Pillar 1E, `[PROVEN]` in Lean 4 + `Mathlib4`):** Added [H017SpineSpreadingAndCoreWitness.lean](formal_mathlib/CollatzAnalytic/H017SpineSpreadingAndCoreWitness.lean) in [formal_mathlib/](formal_mathlib/README.md) (`1,457` lines, `22` public theorems + `19` public lemmas = `41` proved public declarations, `6,453` Lake jobs, `0` warnings, `0` `sorry`, all `41/41` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`): (1) generalizes El Jaouhari's `q = 3` cylinder spreading to every non-Wieferich odd prime $q \ge 5$ without primitive-root assumptions via `shiftQ_orbit_surj` + `tauQOfExp_bijective`, yielding exact factor $`(1 - \lambda^{-d_q q^{k - 1}})^{-1}\lambda^{-d_q(q^m - 1) - e}\,q(1 - \lambda^{-1})\,\kappa`$ and uniform pullback across all $k \ge 1$; (2) proves antitone minimum limit $`\ell(q, \lambda) > 0 \iff \exists\text{ persistent cylinder}`$ and the Fekete–`C1_q` obstruction ($`C_1 < 1`$ rules out pure $`a_1^k`$ certification of `G3A`); (3) discharges `H016` Corollary `G3A` from dynamic cylinders ($`q^{m_{k - 1}}/k \to 0`$, no uniformity in $\lambda$) and `G3B` ($`O_q(1/k)`$) from uniform persistent cylinders; (4) formalizes the direct $`L^\infty`$ shortcut (`E1`) and generalized `CoreWitnessQ` (`E2`); and (5) proves **unconditionally** that $`\lambda_\infty(q) := q/(q - 1) < \lambda_{\mathrm{crit}}(q)`$, that the projective $e = 0$ fixed point `fixedSpike_q` blows up as $`(q(1 - \lambda^{-1}))^{k - 1} C_1`$, and that $`\neg\,\mathrm{Summable}(\mathrm{tvInf\_q}\ q\ \lambda)`$ for every $`\lambda > q/(q - 1)`$ (including $`\lambda = \lambda_{\mathrm{crit}}(q)`$), proving `CoreWitnessQ` smoothing is structurally unavoidable.
* **Track 2 — Fiber Oscillation Dichotomy (`H017-a`) & Cylinder Persistence (`H017-b`, `h017-spine-mixing` + Python):** Dedicated zero-dependency Rust engine (`14.54 s` on `8` threads, `537.19 MiB` peak OS RSS = `13.1%` of `4 GiB` cap, pushing **`q = 13` to `r = 8`** with `62.7M` base residues, `max mass_err = 3.89e-16`, `max marginal_err = 4.26e-14`, `0` antitone and `0` `S1` violations; Python bit-parity `overall_max_err = 4.441e-16` plus `66` zero-slack `Fraction` checks): confirms `L1_MIXING_SUPPORTED` in `12/12` sweeps (`R^2 = 0.995–1.000`, even at `q = 5 sub90/crit` where $`L^2`$ diverges at $`\sqrt{\alpha_2}`$), splits `Linf_SHORTCUT` sharply across $`q\rho(\lambda) = 1`$ (`SUPPORTED` in `q = 11, 13 mid`, `REFUTED` in `9/9` sweeps with $`q\rho > 1`$ matching $`q\rho`$ within `0.017%–0.139%` across all `8` `sub90/crit` sweeps), and confirms `PERSISTENT_CYLINDER_SUPPORTED` in `6/12` sweeps at `m = 2` and `4/12` at `m = 4` (`3.55x–64.31x` above global $`m_r`$).
* **Full Test Suite & Diagnostics:** `6/6` `H017` Python oracle/parity tests + `45/45` core Python tests + `6/6` `h017-spine-mixing` Rust tests (`113/113` release workspace tests, `0` clippy warnings) + `6,453/6,453` `formal_mathlib/` Lake jobs, summarized in [research/H017_spine_spreading_and_core_witness/results.md](research/H017_spine_spreading_and_core_witness/results.md).

```bash
cd formal_mathlib && lake build
cargo test --manifest-path native/Cargo.toml -p h017-spine-mixing --release -q
cargo run --manifest-path native/Cargo.toml --release -p h017-spine-mixing -- --threads 8 --out research/H017_spine_spreading_and_core_witness/native_results.json
PYTHONPATH=src:. python3 research/H017_spine_spreading_and_core_witness/experiment.py --verify-rust
PYTHONPATH=src:. python3 -m unittest discover -s research/H017_spine_spreading_and_core_witness -p "test_*.py" -q
```

### [H018](research/H018_entropic_phase_and_sparse_kernel/results.md) — Universal Entropic Phase Diagram, Dark-Band Singularity, Concrete-Kernel $`D_{\mathrm{KL}}`$-Vise & Tilted `SelectedPrefixesQ` Smoothing (`CLOSED`)

* **Stage 0b Multi-Portal & Tier-0 Audit (28 Dec 2026):** Four-portal-family sweep plus coordinator `gh api` Tier-0 code audits (`neljaouh/uniform-syracuse-atoms-lean` `SHA e4a195f873`, `EvanOman/collatz-lean` `SHA 7817f37928` `Wave 252`, `Abd0r/syracuse-tilted-fourier-decay` `SHA 1f23e11f3b`, `anotb/collatz-density` `SHA 39759688d4`) confirmed `[OPEN / NO PRIOR PROOF FOUND IN CHECKED VENUES]` for the universal 4-threshold entropic phase diagram ($q > 4$), dark-band mutual singularity and unconditional refutation of $L^1$ mixing / `CoreWitnessQ`, the $`D_{\mathrm{KL}}`$-vise obstruction ruling out `ConcreteKernel` for all $q \ge 5$, and the tilted `SelectedPrefixesQ` $\to$ `CoreWitnessQ` smoothing engine (100% Rumbo B; Tier-2 cloud audit of `Wave 252` logged as preparatory gate for `H019`).
* **Track 1 — Pillars `D1`, `D2`, `D3` & `B4-R` (`[PROVEN]` in Lean 4 + `Mathlib4`):** Added [H018EntropicPhaseAndDarkBand.lean](formal_mathlib/CollatzAnalytic/H018EntropicPhaseAndDarkBand.lean) (`2,285` lines, `68` proved decls) and [H018SparseWordKernelAndCoreWitness.lean](formal_mathlib/CollatzAnalytic/H018SparseWordKernelAndCoreWitness.lean) (`2,500` lines, `65` proved decls) in [formal_mathlib/](formal_mathlib/README.md) (`4,785` lines total, `36` public theorems + `97` public lemmas = `133` proved public declarations, `6,457` Lake jobs, `0` warnings, `0` `sorry`, `133/133` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`): (1) **Pillar `D1`** proves $`1/q < \rho_{\mathrm{crit}}(q) < \rho_H(q) < \log 2 / \log q < 1/2`$ for all real $q > 4$ via $`\rho_{\mathrm{crit}}(H(\rho_{\mathrm{crit}}) - \log q) = \gamma_{\mathrm{crit}}(\log 2 - \rho_{\mathrm{crit}}\log q) > 0`$, $`H(\mathrm{Geom}(\rho)) \to +\infty`$ as $\rho \to 0^+$, and $`H(\rho_{\mathrm{crit}}(q)) - \log q \to 1`$; (2) **Pillar `D2`** proves mutual singularity $`\pi_\infty^{(q, \rho)} \perp \mu_q`$ (`dim_H <= H/log q < 1`), exact marginal identification with `H015` `piTilted`/`rhoTilted`, and unconditional refutation of both `HasProjectiveL1MixingQ` and `CoreWitnessQ` across the entire dark band $`(\rho_H(q), \log 2 / \log q)`$; (3) **Pillar `D3`** proves universal divergence $`K_{\mathrm{Concrete}} \cdot E(m_N) \to +\infty`$ against any sub-exponential mixing envelope (polynomial or quasi-polynomial) for all $q \ge 5$, $\rho \in (0, 1/2)$; and (4) **Pillar `B4-R`** constructs the exact `ZMod (q^k)` Syracuse word pullback, exact full-ring-to-base-coset $L^1$ oscillation identity, MGF Chernoff block rejection ($`1 - \mathbb{P}_\rho(B_N) \le 2 e^{-c_\rho b_N^{1/5}}`$), geometric entropy-excess schedule ($`q_N \le (3/S) d_N`$), and master reduction `SparseWordKernelQ` (degree $\kappa$) + `L1MixingQ` ($A > \kappa$) $\implies$ `CoreWitnessQ` $\implies$ $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$.
* **Track 2 — Single-Sum Balanced-Word Kernel Proxy (`H018-a`) & Dark-Band Collapse (`H018-b`, `h018-sparse-kernel` + Python):** Dedicated zero-dependency Rust engine (`18.60 s` on `8` threads, `544.74 MiB` peak OS RSS = `13.3%` of `4 GiB` cap, `< 2^53` integer-exactness guard on `f64` DP; Python parity: `84` exact integer `H018-a` overlaps `max_rel_err = 8.91e-16`, `76` `H018-b` float-oracle levels including `active_frac_10pct` `max_rel_err = 5.69e-16`, `D1` `max_identity_err = 9.71e-17` through $q = 1009$): confirms **`16/16` exact separation in `H018-b`** (`8/8` `L1_DECAY_OBSERVED` in `sub75`/`crit` vs. `8/8` `DARK_BAND_COLLAPSE_OBSERVED` in `dark`/`super_drift`, active support falling to `8.4%–72.6%`) and **`13/16` `SPARSE_KERNEL_SUPPORTED` in `H018-a`** (`6/6` `prefix_balanced` `m = 0` sweeps stay `< 1.0`, beating `K_Concrete` by up to `5.6e10x`, while suppressing correlated Syracuse collision spikes seen in `fixed_sum` down to near-Poisson levels; multi-`A` block-balanced diagnostic queued for `H019`).
* **Full Test Suite & Diagnostics:** `5/5` `H018` Python oracle/parity tests + `45/45` core Python tests + `8/8` `h018-sparse-kernel` Rust tests (`121/121` release workspace tests, `0` clippy warnings) + `6,457/6,457` `formal_mathlib/` Lake jobs, summarized in [research/H018_entropic_phase_and_sparse_kernel/results.md](research/H018_entropic_phase_and_sparse_kernel/results.md).

```bash
cd formal_mathlib && lake build
cargo test --manifest-path native/Cargo.toml -p h018-sparse-kernel --release -q
cargo run --manifest-path native/Cargo.toml --release -p h018-sparse-kernel -- --threads 8 --out research/H018_entropic_phase_and_sparse_kernel/native_results.json
PYTHONPATH=src python3 research/H018_entropic_phase_and_sparse_kernel/experiment.py --verify-rust
PYTHONPATH=src python3 -m unittest research/H018_entropic_phase_and_sparse_kernel/test_experiment.py -q
```

### [H019](research/H019_entropic_tail_l2_and_multia_kernel/results.md) — Wall #6 Archimedean-Cut $L^2$ Obstruction, Supercritical Left-Prefix Ballot Tail $L^2$ Bridge & Exact `[0]`-Anchored Multi-Sum Kernel (`CLOSED`)

* **Preparatory Tier-2 Cloud Audit & Stage 0b Sweep (28 Dec 2026):** Executed ephemeral GitHub Actions kernel verification of `EvanOman/collatz-lean` `Wave 252` (`SHA 7817f37928dd53fe4628e32257f5c347eff6f903`, Run `52401867983`, `leanprover/lean4:v4.36.0`, `0` static hits, `5/5` theorems strictly inside `[propext, Classical.choice, Quot.sound]`; confirmed `ReloadBarrier` does not obstruct Rumbo B), four-portal-family sweep plus filtered Tier-0 MCP check of Principia Collatz (`21101d29c1c16bddbe4be7f9951c8db5`, strictly `q = 3`), confirming `[NO PRIOR PROOF FOUND IN CHECKED VENUES]` for Wall #6 and the supercritical ballot Parseval bridge to `L1MixingQ` for $q \ge 5$.
* **Track 1 — Pillars `W6`, `T1` & `T2` (`[PROVEN]` / `[CONDITIONAL]` in Lean 4 + `Mathlib4`):** Added [H019Wall6AndTailL2Bridge.lean](formal_mathlib/CollatzAnalytic/H019Wall6AndTailL2Bridge.lean) (`3,308` lines, `24` defs/structures + `85` proved theorems/lemmas, `6,459` Lake jobs, `0` errors, `0` warnings, `0` `sorry`, `85/85` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`): (1) **Pillar `W6` (`[PROVEN]`)** proves that for every $q \ge 3$ and every $\rho \ne 1/2$, any mass $\delta$ truncation of the Tao Section 6 Archimedean cut ($`S(v) \le \lfloor n \log_2 q \rfloor`$) under any residue map into $`\mathbb{Z}/q^n\mathbb{Z}`$ has normalized $L^2$ energy at least $`(\delta/2)\exp(l_n(\log 2 - h_2(\rho) - \varepsilon))`$, crushing any quasi-polynomial Fourier decay envelope; (2) **Pillar `T1` (`[PROVEN]`)** constructs the supercritical all-left-prefix ballot family `ballotTailQ` aligned with `wordStepZMod_append`, proving exact Bernstein–Chernoff rejection ($`\le 2p\exp(-c_{\mathrm{bal}}(\log n)^2)`$), exponential diagonal $L^2$ decay for $`\log q / H(\mathrm{Geom}(\rho)) < \theta < 1`$, slice domination, and exact slice-DFT factorization; and (3) **Pillar `T2` (`[PROVEN]` implication; `[CONDITIONAL]` corollary)** proves `BiasedQuasipolyFourierDecayQ` + `TailCollisionL2Q` ($`c_{\mathrm{tail}} < 2 c_F`$) $\implies$ `L1MixingQ q lam A` for every $A$, reducing generalized KL convergence $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ to `(BiasedQuasipolyFourierDecayQ, TailCollisionL2Q, SparseWordKernelQ)`.
* **Track 2 — Exact `[0]`-Anchored Multi-Sum Kernel (`H019-a`) & Finite-Window Ballot $L^2$ Diagnostic (`H019-b`, `h019-balanced-tail` + Python):** Dedicated zero-dependency Rust engine (`1,240.2 s` on `8` threads with explicit PI waiver, `3,040.03 MiB` peak OS RSS = `74.2%` of `4 GiB` cap, `< 2^53` integer-exactness assertions; Python parity: `94` `H019-a` overlaps `0` int errors `max_rel_err = 1.67e-15`, `44` `H019-b` overlaps `0` int errors `max_rel_err = 7.77e-15`): `H019-a` yields **`MULTIA_KERNEL_SUPPORTED` in `12/12` multi-point `m >= 1` sweeps** (`R_stack <= 5.26 < |A_b|`, first measurement of cross-sum $z$ alignment $`R_z \le 1.905`$, with `10/12` degenerate `m = 0` flags matching `H017 1E`), while `H019-b` confirms **Wall #6 magnitude separation in `6/6` sweeps (`24x–6.0e5x`)** but **refutes** the pre-registered left-vs.-right ballot energy suppression prediction (`6/6`, right ballot `2.42%–9.20%` lower) and exhibits monotone off-diagonal growth (`6/6`), giving an honest Track 2 verdict of **`INCONCLUSIVE`**.
* **Full Test Suite & Diagnostics:** `4/4` `H019` Python oracle/parity tests + `45/45` core Python tests + `12/12` `h019-balanced-tail` Rust tests (`133/133` release workspace tests, `0` clippy warnings with `--no-deps`) + `6,459/6,459` `formal_mathlib/` Lake jobs, summarized in [research/H019_entropic_tail_l2_and_multia_kernel/results.md](research/H019_entropic_tail_l2_and_multia_kernel/results.md).

```bash
cd formal_mathlib && lake build
cargo test --manifest-path native/Cargo.toml -p h019-balanced-tail --release -q
cargo run --manifest-path native/Cargo.toml --release -p h019-balanced-tail -- --threads 8 --out research/H019_entropic_tail_l2_and_multia_kernel/native_results.json
PYTHONPATH=src python3 research/H019_entropic_tail_l2_and_multia_kernel/experiment.py --verify-rust
PYTHONPATH=src python3 -m unittest research/H019_entropic_tail_l2_and_multia_kernel/test_experiment.py -q
```

### [H020](research/H020_multistep_nogo_and_lp_bridges/results.md) — Wall #7 Multi-Step Intra-Shell $`L^p`$ No-Go & $`L^p`$ Weakening Bridges (`T2-Lp`, `S3-Lp`) (`CLOSED`)

* **Stage 0b Multi-Portal Non-Duplication Sweep (29 Dec 2026):** Audited `arXiv`, `HAL`, `OSF`, `ResearchGate`, `Zenodo`, `Preprints.org`, `rStation`, `Lean4Human`, `r/Collatz`, GitHub (`EvanOman/collatz-lean` @ `7817f37928`, `Wave 298`; `neljaouh/uniform-syracuse-atoms-lean` @ `e4a195f873`; `Abd0r/syracuse-tilted-fourier-decay` @ `1f23e11f3b`), and Tier-0 Principia Collatz (`0` hits), confirming `[NO PRIOR PROOF FOUND IN CHECKED VENUES]` across all three pillars.
* **Track 1 — Pillars `W7`, `T2-Lp` & `S3-Lp` (`[PROVEN]` / `[CONDITIONAL]` in Lean 4 + `Mathlib4`):** Added [H020MultistepNoGoAndLpBridges.lean](formal_mathlib/CollatzAnalytic/H020MultistepNoGoAndLpBridges.lean) (`4,777` lines, `19` public theorems + `50` lemmas + `20` defs + `4` structures = `93` top-level public declarations, `0` errors, `0` warnings, `0` `sorry`, `89/89` callable public declarations `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`): (1) **Pillar `W7` (`[PROVEN]`, unconditional)** proves that for every odd integer $`q \ge 3`$, every $`\rho \in (0, 1)`$, every fixed step count $`m \ge 1`$, and every $`1 < p < \infty`$, the $`m`$-step tilted Syracuse transfer operator $`P_m : V_n^{(p)} \to V_{n+m}^{(p)}`$ satisfies $`\lim_{n \to \infty} \lVert P_m \rVert_{V_n^{(p)} \to V_{n+m}^{(p)}} = \lVert \pi_m \rVert_{L^p(\mathbb{Z}/q^m\mathbb{Z})} \ge \lVert \pi_1 \rVert_{L^p(\mathbb{Z}/q\mathbb{Z})} \ge (q / d_q)^{1 - 1/p} > 1`$ via an explicit real $`BS(1, 2)`$ Følner wave `folnerWave`, permanently closing all multi-step intra-shell operator-norm contraction routes; (2) **Pillar `T2-Lp` (`[PROVEN]` reduction / `[CONDITIONAL]` KL)** weakens `H019`'s `TailCollisionL2Q` to `TailCollisionLpQ` ($`1 < p \le 2`$, coupling $`c_{\mathrm{tail}} < 2(p - 1) c_F`$) via zero-slicing-penalty global output trimming `trimmedBallotTailQ` at cutoff $`\alpha_{\mathrm{cut}} = (2 c_F + c_{\mathrm{tail}}) / p`$, removing `E1`'s single-step $`L^2`$ blow-up ($`\alpha_2(5) \approx 1.1092 > 1`$) from Brick 1 at $`q = 5`$ for $`p \in (1, p^*(5) \approx 1.5363)`$; and (3) **Pillar `S3-Lp` (`[PROVEN]` reduction / `[CONDITIONAL]` KL)** formalizes one-sided `LowerCoreWitnessQ` and weakens `SparseWordKernelQ` ($`\max_{y,z}`$) to `SparseWordKernelLpQ` ($`\max_y \lVert K_N(y, \cdot) \rVert_{L^p(z)}`$ + `DensityLpQ` with $`p^{-1} + s^{-1} < 1`$), combining both bridges in `tendsto_lambdaK_q_of_fourier_tailLp_densityLp_and_sparseKernelLp` (while documenting the honest negative finding that naive $`L^\infty`$-free truncation `S3-Trunc` fails under `W3`).
* **Exact Python Oracle, Non-Circular Tests & Figures:** Exact `Fraction` periodic-collapsed transfer matrices matching `H018.stepZMod` (`max float64 err = 8.88e-16`), `21` Helmert-basis SVD finite-depth intra-shell norm evaluations (`max leak = 1.53e-14`, illustrating small-depth dips below $`1`$ at $`q = 3`$ vs. asymptotic saturation above $`99.3\%`$ via `folnerWave` and monotone growth of $`\lVert \pi_m \rVert_{L^p}`$ in $`m`$), `5/5` non-circular unit tests (including verbatim `H018.stepZMod` word enumeration and direct `folnerWave` verification on $`\mathbb{Z}/5^8\mathbb{Z}`$) + `45/45` core tests, summarized in [research/H020_multistep_nogo_and_lp_bridges/results.md](research/H020_multistep_nogo_and_lp_bridges/results.md).

```bash
cd formal_mathlib && lake build
PYTHONPATH=src python3 research/H020_multistep_nogo_and_lp_bridges/experiment.py
PYTHONPATH=src python3 -m unittest research/H020_multistep_nogo_and_lp_bridges/test_experiment.py -q
```

### [H021](research/H021_exact_frontier_and_kl_deficit/results.md) — Exact Asymptotic Frontier (`W8`–`W10`, `ColdPointExclusionQ`, `DenseOrEmptyColdSet`) & Exact `q`-Adic Log-Fiber KL Deficit (`M1`) (`CLOSED`)

* **Stage 0b Multi-Portal Non-Duplication Sweep (29 Dec 2026):** Audited `arXiv`, `HAL`, `OSF`, `ResearchGate`, `Zenodo`, `Preprints.org`, `rStation`, `Lean4Human`, `r/Collatz`, GitHub (`EvanOman/collatz-lean` @ `7817f37928`, `Wave 298`; `neljaouh/uniform-syracuse-atoms-lean` @ `e4a195f873`; `Abd0r/syracuse-tilted-fourier-decay` @ `1f23e11f3b`), and Tier-0 Principia Collatz (`0` hits), confirming `[NO PRIOR PROOF FOUND IN CHECKED VENUES]` across all three formal pillars.
* **Track 1 — Three Lean 4 + `Mathlib4` Modules (`[PROVEN]` Walls, Frontier Equivalences & `M1` Reduction / `[OPEN]` Analytic Inputs):** Added [H021WallsAndCollapse.lean](formal_mathlib/CollatzAnalytic/H021WallsAndCollapse.lean) (`2,465` lines, `31` thms/lemmas), [H021ExactFrontierAndColdPoints.lean](formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean) (`3,492` lines, `65` thms/lemmas), and [H021LogFiberKLDeficit.lean](formal_mathlib/CollatzAnalytic/H021LogFiberKLDeficit.lean) (`1,635` lines, `31` thms/lemmas) — totaling `7,592` lines, `55` public theorems + `72` lemmas = `127` public proved theorems/lemmas (`37` defs), `0` errors, `0` warnings, `0` `sorry`, `127/127` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`:
  1. **Part 1 — Walls & Collapse:** Unconditional **Wall #8** (`W8-L∞` & `W8-Lp`, exponential blow-up on every AEP-typical word band `aepBandWords`, with kernel-verified specialization $`\alpha_2(5, \rho_{\mathrm{crit}}(5)) > 1`$), `S3-Lp` Jensen collapse (`SparseWordKernelLpQ` forces pointwise $`L^\infty`$ family-density bounds hitting `fixedSpike_q`), **Wall #7** range-subspace no-go (strict norm growth $`\lVert \pi_n \rVert_{L^p} < \lVert \pi_{n+1} \rVert_{L^p}`$ whenever $`q\rho > 1`$, $`1 < p < \infty`$), and the `0-1` dichotomy of `LowerCoreWitnessQ` ($`\iff \inf_{n \ge 1} m_n > 0`$).
  2. **Part 2 — Exact Asymptotic Frontier & Cold Points:** Supermultiplicativity and Fekete limit $`\lambda_{\mathrm{unif}}(q, \lambda) = \lim_n n^{-1} \log(C_1^{-1} m_n) \le 0`$, **Wall #9** necessity (`W9-Nec`: $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$ forces $`\limsup_{\lambda \uparrow \lambda_{\mathrm{crit}}} \lambda_{\mathrm{unif}}(q, \lambda) = 0`$), asymptotic completeness of `golden_bridge` via `ColdPointExclusionQ`, a six-way pointwise-to-uniform collapse equating $`\inf_x \liminf`$, $`\inf_x \limsup`$, $`\lambda_{\mathrm{unif}}`$, $`\sup_L \log \gamma_L`$ (Bellman lower spectral rates), $`(1 - \sup_x \underline{d}(\pi_\infty, x))\log q`$, and $`-\lim_{p \to \infty} p^{-1} \limsup_n n^{-1} \log \mathbb{E}[D_n^{-p}]`$, **Wall #4 Sharp** exact Cramér ceiling $`\lambda_{\mathrm{unif}} \le -\rho_H(q)^{-1} D_{\mathrm{KL}}^{\mathrm{bin}}(\rho_H(q) \Vert \rho) < 0`$ throughout $`\rho > \rho_H(q)`$, **Wall #10** ruling out nontrivial nonnegative finite-level cylinder subsolutions and proving clipped-cone mean collapse $`\mathbb{E}[R_0^k(1)] \to 0`$ when $`q\rho > 1`$, and the topological `DenseOrEmptyColdSet` dichotomy via single-cycle transitivity of `shiftZAdic`.
  3. **Part 3 — Exact `q`-Adic Log-Fiber KL Deficit (`M1`) & $`p = 1^+`$ Pinsker Bridge:** Self-contained finite Pinsker inequality (`pinsker_fin`) giving $`\mathbb{E}[|D_n - D_m \circ \mathrm{proj}|] \le C_1(q, \lambda)\sqrt{2(\mathcal{D}_n - \mathcal{D}_m)}`$ with zero $`L^p`$ ($`p > 1`$) moment requirements, exact discrete-log bijection `expToLift` and product-measure factorization `piFinTilted_fiberCoord_eq_mul`, and the Master `M1` identity $`\mathcal{D}_{n+1} - \mathcal{D}_n = H(T_{n+1} \mid Z_n) - (H(\mathrm{Geom}(\rho)) - \log q) \ge 0`$, wired end-to-end into `L1MixingQ` and `tendsto_lambdaK_q_of_sparseWordKernelQ_and_condEntropy_deficit`.
* **Exact Python Oracle, Unit Tests & Figures:** Exact `Fraction` verification (`0/1` discrepancy) of `expToLift_bijective`, `fiberCoord_injective`, and `piFinTilted_fiberCoord_eq_mul`; exact `baseTransferStep` Haar mean conservation (`max err = 3.33e-16`); `W8-Lp` AEP blow-up, `W7` range strict monotonicity, Bellman rates $`\gamma_L`$, `W10` clipped cone decay, `shiftQ` single-cycle transitivity, and `M1` identity parity (`max err = 5.11e-15`, Pinsker tightness `0.702–0.879`) across `q in {5, 7, 11}`, with `5/5` `H021` unit tests + `45/45` core tests passing, summarized in [research/H021_exact_frontier_and_kl_deficit/results.md](research/H021_exact_frontier_and_kl_deficit/results.md).

```bash
cd formal_mathlib && lake build
PYTHONPATH=src python3 research/H021_exact_frontier_and_kl_deficit/experiment.py
PYTHONPATH=src python3 -m unittest research/H021_exact_frontier_and_kl_deficit/test_experiment.py -q
```

### [H022](research/H022_wall11_and_fekete_entropy/results.md) — Wall #11 (`W11-a`/`W11-b`), Exact Multi-Scale Fekete Entropy Subadditivity & Cofinal Convergence Bridges (`CLOSED`)

* **Stage 0b Updated Watchlist & Ronda 3 Front B Sieve (1 Jan 2027):** Expanded `research/WORKFLOW.md` watchlist with `hexagonmath.org`, `palomar-registry.org`, `proofatlas.ai`, `ccchallenge.org`, `alphaxiv.org`, `formal-conjectures`, Principia `news-agent`, `anotb/collatz-first-entrance` (`0b0ef107c7`, `v4.35.0-rc2`, Palomar `v0.4` format), and recent arXiv preprints (`2509.22042`, `2609.33018`, `2611.00962`, `2612.47507`), confirming `[NO PRIOR PROOF FOUND IN CHECKED VENUES]` across all four capstone pillars.
* **Track 1 — Capstone Lean 4 + `Mathlib4` Module (`[PROVEN]` Walls, Fekete Subadditivity & Cofinal Bridges):** Added [H022Wall11AndFeketeEntropy.lean](formal_mathlib/CollatzAnalytic/H022Wall11AndFeketeEntropy.lean) (`2,596` lines, `21` public theorems + `24` public lemmas = `45` proved public theorems/lemmas plus `1` private lemma and `12` defs, `6,487` Lake jobs, `0` errors, `0` warnings, `0` `sorry`, `45/45` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`):
  1. **Pillar 1 (Exact Multi-Scale Fekete Subadditivity):** Exact finite `wordLaw` affine coupling $`Y_{k+m} \equiv B_m + q^m 2^{-S_m} Y_k \pmod{q^{k+m}}`$, finite Shannon entropy concavity, exact superadditivity $`H(\pi_k) + H(\pi_m) \le H(\pi_{k+m})`$, Fekete subadditivity $`\mathcal{D}_{k+m} = \mathcal{D}_k + \mathcal{D}_m - \Delta_{\mathrm{mix}}(k, m) \le \mathcal{D}_k + \mathcal{D}_m`$, unconditional existence of $`\lim_{n \to \infty} \mathcal{D}_n / n \in [0, \log q]`$, and the exact dyadic doubling identity $`\mathcal{D}_{2k} - \mathcal{D}_k = \mathcal{D}_k - \Delta_{\mathrm{mix}}(k, k) = \sum_{j < k} \delta_{k+j}`$.
  2. **Pillar 2 (Wall #11-b — Log-Fiber Barrier #68 & Zero-Wrapping Lift):** Exact closed-form DFT damping $`1 - \lvert \widehat{g}_n(\xi) \rvert^2 = \frac{4\theta\sin^2(\pi\xi/q^n)}{(1-\theta)^2 + 4\theta\sin^2(\pi\xi/q^n)}`$ collapsing at $`\xi = 1`$ as $`O(q^{-2n})`$, pure-real 3-line cyclic inversion proving strict positivity $`\delta_k > 0`$ for all $`k \ge 1`$, zero-wrapping marginal identity $`\sum_j g_n(r + j q^k) = g_k(r)`$, and exact fixed-depth invariance $`\delta_n(W_{n,k}^{\mathrm{per}}) = \delta_k > 0`$ for all $`n \ge k \ge 1`$.
  3. **Pillar 3 (Wall #11-a — `E4` Absolute-Continuity Floor & 4-Atom Kakutani Martingale):** Radon--Nikodym $`L^1(\mu_q)`$ completeness proving that **both** `L1MixingQ` (for any $`A > 0`$) and bounded `ringKL` ($`\sup_n \mathcal{D}_n \le D_\infty < \infty`$, yielding $`f \log^+ f \in L^1(\mu_q)`$) force $`\pi_\infty^{(q, \rho)} \ll \mu_q`$ (`E4`), paired with an explicit 4-atom 2-level Kakutani--Hellinger martingale counterexample ($`a_n > 1/2`$, TV `= 1/4`, affinity drop $`(1 - 1/\sqrt{2})/\sqrt{2M} \to 0`$).
  4. **Pillar 4 (Cofinal-Sequence Strengthening):** Weakens `H017`, `H018`, and `H021` master convergence bridges from universal $`\forall \lambda \in (1, \lambda_{\mathrm{crit}}(q))`$ to cofinal sequences $`\lambda_j \uparrow \lambda_{\mathrm{crit}}(q)`$.
* **Exact Python Oracle, Unit Tests & Figure:** Exact `Fraction` verification (`0/1` discrepancy) of `wordLaw` affine coupling, zero-wrapping marginal identity, and direct non-FFT periodic-lift convolution; `8.674e-18` FFT vs. `Fraction` parity; `W11-b` closed-form DFT and `periodicLiftDist` invariance (`<= 3.11e-15`); strict Fekete subadditivity across $`q \in \{5, 7, 3\}`$ (`max_subadd_gap <= -0.1852`); empirical super-polynomial decay $`\delta_n \approx \exp(-c\sqrt{n})`$ ($`R^2 \in [0.99978, 0.99998]`$); and `6/6` non-circular unit tests passing, summarized in [research/H022_wall11_and_fekete_entropy/results.md](research/H022_wall11_and_fekete_entropy/results.md).

```bash
cd formal_mathlib && lake build
PYTHONPATH=src python3 research/H022_wall11_and_fekete_entropy/experiment.py
PYTHONPATH=src python3 -m unittest research/H022_wall11_and_fekete_entropy/test_experiment.py -q
```

### [H023](research/H023_tilted_fekete_entropy_and_harnack/results.md) — Unconditional Tilted Fekete Entropy Rate, Pointwise `M1` $`\delta_n \to 0`$ & Log-Fiber Harnack Good-Set Crossover (`CLOSED`)

* **Stage 0b Domain-Blind Sweep & Section 6 Anti-Slop Protocol (2 Jan 2027):** First hypothesis designed under `WORKFLOW.md` §6 (domain-blind fractal-geometry imports Hare--Vávra `arXiv:2307.07375`, Hare `2201.12196`, Kittle--Kogler `2610.10511`, Shmerkin--Usuki `2611.00962`; Habit 1 worst-case cold-arc falsification of naive fixed-threshold Harnack; Stage 1 anti-slop rejection of disguised finite `k` Bellman certificates), confirming `[NO PRIOR PROOF FOUND IN CHECKED VENUES]` and verifying zero overlap with `EvanOman/collatz-lean` `Wave246`--`Wave249` (unbiased $`\rho = 1/2`$ only) and `Wave251`/`Wave261`/`Wave292` ($`q = 3`$ only).
* **Track 1 — Self-Contained Lean 4 + `Mathlib4` Modules (`[PROVEN]` Breaking `Wall #11-b` Across Scales):** Added [H023FixedSumESCAndHarnack.lean](formal_mathlib/CollatzAnalytic/H023FixedSumESCAndHarnack.lean) (`2,184` lines, `51` public + `5` private) and [H023TiltedEntropyDimension.lean](formal_mathlib/CollatzAnalytic/H023TiltedEntropyDimension.lean) (`2,453` lines, `41` public + `2` private) — `4,637` lines, `38` public theorems + `54` public lemmas = `92` public proved theorems/lemmas plus `7` private lemmas and `19` pub / `1` priv defs, `6,491` Lake jobs, `0` errors, `0` warnings, `0` `sorry`, `92/92` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, zero external Tier-0 imports:
  1. **Pillar 1 (Monotone `M1` Deficit & Exact Fixed-Sum $`q`$-Adic `ESC`):** Unconditional 1-step KL convexity proving $`\delta_{n+1} \le \delta_n`$ (`ringKL_succ_sub_antitone`) and $`H(\pi_n) \le n \min(\log q, H(\mathrm{Geom}(\rho)))`$ for all odd $`q \ge 3`$, $`\rho \in (0, 1)`$; 5-line fixed-sum $`q`$-adic `ESC` ($`v_q(N(u) - N(v)) < L + (S+L)\log_q 2`$), exact fixed-sum disintegration (uniform simplex weights + frozen unit rotation $`2^{-(S+L)}`$), $`H(S_L) = O(\log L)`$, and Chebyshev typicality.
  2. **Pillar 2 (Master Theorem — Exact Tilted Entropy Dimension & Pointwise $`\delta_n \to 0`$):** Prime $`\mathbb{Z}/q\mathbb{Z}`$ compactness + multiscale zero-carry digit convolution resolving unconditionally for every odd prime $`q \ge 3`$ and every $`\rho \in (0, 1)`$ that $`\lim_{n \to \infty} \mathcal{D}_n(q, \rho) / n = \lim_{n \to \infty} \delta_n(q, \rho) = \max(0, \log q - H(\mathrm{Geom}(\rho)))`$ (`tendsto_inv_mul_ringKL_eq_max`, `tendsto_ringKL_step_deficit_eq_max`, `tendsto_entropy_dim_tilted_eq_min`), yielding **pointwise $`\delta_n \to 0`$** across the entire supercritical phase $`\rho \in (0, \rho_H(q)]`$ including $`\rho_{\mathrm{crit}}(q)`$ (`tendsto_condEntropy_deficit_zero_rhoCrit`).
  3. **Pillar 3 (Front B $`\to`$ Front A Crossover):** Exact discrete log-fiber Harnack $`p_Z(z + t) \le \theta^{-t} p_Z(z)`$ (zero wrap-around error), corrected arc-to-point constant $`q \rho (1 - \rho)^{d_q - 1}`$, and unconditional supercritical full-dimension good-set coverage $`\frac{1}{n}\log \mu_n(\{D_n \ge e^{-\varepsilon n}\}) \to 0`$ (`typical_coldPoint_exclusion_supercritical`).
* **Exact Python Oracle, Habit 1 Cold-Arc Probe & Figure:** Zero-discrepancy (`0/1`) exact `Fraction` checks of `ESC`, disintegration, and discrete Harnack; `8.674e-18` FFT vs. `Fraction` parity; `0` monotonicity violations in $`\delta_{n+1} \le \delta_n`$ across all `9` trajectories (`q = 3, 5, 7, 11`); `10/10` non-circular unit tests passing (`H023-a` `SUPPORTED_EMPIRICALLY`); and Habit 1 sub-exponential cold-arc gap probe (`H023-b` `INCONCLUSIVE` as $`\delta \to 0^+`$), summarized in [research/H023_tilted_fekete_entropy_and_harnack/results.md](research/H023_tilted_fekete_entropy_and_harnack/results.md).

```bash
cd formal_mathlib && lake build
PYTHONPATH=src python3 research/H023_tilted_fekete_entropy_and_harnack/experiment.py
PYTHONPATH=src python3 -m unittest research/H023_tilted_fekete_entropy_and_harnack/test_experiment.py -q
```

## Standalone Preprints (PDF & LaTeX)

| Manuscript | Scope & Verification | PDF / Source |
| :--- | :--- | :--- |
| **Eleven Unconditional Walls, Exact Asymptotic Frontier & Log-Fiber KL Dynamics (`H020`–`H022` Capstone)** | Zenodo ([`10.5281/zenodo.25887594`](https://doi.org/10.5281/zenodo.25887594), concept DOI [`10.5281/zenodo.25887593`](https://doi.org/10.5281/zenodo.25887593)), arXiv (`math.NT`, `math.DS`, `cs.LO`) & Hexagon (`hexagon:2701.01253`, under moderation) capstone (`16` pp., `CC BY 4.0`) consolidating the full 11-Wall (`W1`–`W11`) `H014`–`H022` `q >= 5` arc (`16` modules, `38,217` lines, `1,026` public + `56` private proved decls; `5` new `H020`–`H022` modules, `14,964` lines, `241` public + `28` private proved decls, `0` `sorry`, Palomar `v0.4` bundle in [formal_mathlib/formalization.yaml](formal_mathlib/formalization.yaml)): `W7` $`BS(1, 2)`$ Følner no-go, `T2-Lp`/`S3-Lp`, `W8`–`W10` & `W4-Sharp`, 6-way `ColdPointExclusionQ` collapse, `DenseOrEmptyColdSet`, exact `M1` log-fiber KL deficit + Pinsker, exact multi-scale Fekete subadditivity of `ringKL`, `W11-a`/`W11-b`, 4-atom Kakutani martingale, and cofinal bridges | [Zenodo DOI](https://doi.org/10.5281/zenodo.25887594) \| [main.pdf](papers/h020_h022/main.pdf) \| [LaTeX & README](papers/h020_h022/README.md) |
| **Entropic Barriers & Conditional KL Convergence (`H017`–`H019`)** | Sequel strictly on `q >= 5`: non-Wieferich spine spreading & `CoreWitnessQ`, $`L^\infty`$ spike no-go (`1E`), `4`-threshold entropic phase chain & dark-band exponential `G3A`/`B_G3A` collapse ([H018DarkBandG3ANoGo.lean](formal_mathlib/CollatzAnalytic/H018DarkBandG3ANoGo.lean)), `ConcreteKernel` $`D_{\mathrm{KL}}`$-vise (`D3`), Wall #6 Archimedean-cut blow-up (`W6`), and conditional KL reduction to `(BiasedQuasipolyFourierDecayQ, TailCollisionL2Q, SparseWordKernelQ)` (`20` pp.; `5` Lean 4 + `Mathlib4` modules, `275` public + `2` private declarations, `0` `sorry`; `3` Rust crates; Tier-2 CI `Wave 252` Runs `52401867983` & `52438530028`) | [main.pdf](papers/h017_h019/main.pdf) \| [LaTeX & README](papers/h017_h019/README.md) |
| **Generalized `q >= 5` Syracuse & KL Theory (`H014`–`H016`)** | Strictly `q >= 5` projective singularity & $d_q$-orthogonal Fourier shells, universal `q > 4` bifurcation & $`q_2 = 3 + 2\sqrt{2}`$ tilted duality, non-Wieferich KL hierarchy, Golden Bridge, and 2-step Fermat-quotient barrier (`25` pp.; `6` Lean 4 + `Mathlib4` modules, `515` public + `26` private declarations, `0` `sorry`; `3` Rust crates) | [main.pdf](papers/h014_h016/main.pdf) \| [LaTeX & README](papers/h014_h016/README.md) |
| **Generalized `qn + c` KL Operators (`H013`)** | Orthogonal `qn + c` orbit structure (`T5c`), `q = 4` bifurcation (`T5d`), explicit spread bound, and multi-`q` scaling (`16` pp.; `4` Lean 4 + `Mathlib4` modules, `166` declarations; updated with full `q = 3` and Kontorovich–Lagarias 2010 attribution) | [main.pdf](papers/h013/main.pdf) \| [LaTeX & README](papers/h013/README.md) |
| **Inverse Syracuse Laws & Affine Dynamics (`H010`–`H012`)** | Spine-folded transfer laws, `2`-adic/`3`-adic duality, and comparative `3n + c`, `5n + 1`, `7n + 1` dynamics (`Init`-only Lean 4) | [main.pdf](papers/h010_h012/main.pdf) \| [LaTeX & README](papers/h010_h012/README.md) |
| **Modular Cycle Obstructions (`H005`–`H009`)** | Spectral survival, single-bridge limits, and universal quasimodes (`Init`-only Lean 4) | [main.pdf](papers/h005_h009/main.pdf) \| [LaTeX & README](papers/h005_h009/README.md) |

## Open Directions & Future Research

* Search over semiconvergents of `log2(3)` and modular divisibility filters for `(2^k - 3^m) | C(v)` across the `12` remaining certified prime cofactors at `56 <= k <= 96`, `13` unfactored cofactors, and `3+`-prime composite divisors above `k > 35` via hybrid lattice or higher-split MitM methods.
* Remaining open frontiers after the 11-Wall (`W1`–`W11`) `H014`–`H022` arc and the unconditional `H023` multiscale breakthrough (`1,118` public + `63` private proved `Mathlib4` theorems/lemmas across `18` `q >= 5` modules; `46,377` total `formal_mathlib/` lines across `22` modules): (i) upgrading `H023`'s unconditional typical cold-point exclusion ($`\frac{1}{n}\log\mu_n(\{D_n \ge e^{-\varepsilon n}\}) \to 0`$) to pointwise everywhere `ColdPointExclusionQ` along a cofinal sequence $`\lambda_j \uparrow \lambda_{\mathrm{crit}}(q)`$ (ruling out sparse contiguous $`\Theta(n)`$ cold arcs in `expToLift` order / dense cold points in $`\mathbb{Z}_q`$); or (ii) upgrading `H023`'s unconditional pointwise $`\delta_n \to 0`$ to quantitative polynomial tail summability $`\sum_{j \ge m} \delta_j \le C m^{-2A}`$ (forcing `E4` absolute continuity $`\pi_\infty \ll \mu_q`$ via `W11-a`, with tilted $`L^k`$ dimension for $`1 < k < p^\ast`$ and $`q \ge 7`$ $`L^2`$ finiteness as next rungs) paired with `SparseWordKernelQ` (`A > hK.κ`) — alongside unbiased Rajchman decay for odd $`q \ge 5`$ and Wieferich/composite multi-orbit extensions.
* Phase 4 Lean-certified additive/combinatorial problems in a dedicated repository.

## License

Released under the [MIT License](LICENSE).
