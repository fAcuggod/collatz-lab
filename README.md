# collatz-lab

A modular, zero-dependency core Python laboratory for studying the **Collatz ($3n+1$) conjecture** from first principles — using arbitrary-precision integer arithmetic (`int`), exact rational arithmetic (`fractions.Fraction`), and auto-scaled `decimal.Decimal` bounds.

## Motivation

Numerical experiments on the Collatz map quickly break under fixed-width integers (`int64` overflow) or IEEE 754 floating-point rounding (which can falsely round near-integer rational cycle candidates into apparent integers). `collatz-lab` cleanly separates an **exact pure-Python mathematical engine** from optional `matplotlib` visualizations and reproducible experiment scripts so every result traces directly back to its algebraic and bit-level mechanics.

## Mathematical Models

The laboratory implements the three standard formulations of the Collatz dynamical system:

1. **Standard map** ($C$):

   ```math
   C(n) = \begin{cases}
   n / 2 & \text{if } n \text{ is even} \\
   3n + 1 & \text{if } n \text{ is odd}
   \end{cases}
   ```

2. **Accelerated / Terras map** ($T$):

   ```math
   T(n) = \begin{cases}
   n / 2 & \text{if } n \text{ is even} \\
   (3n + 1) / 2 & \text{if } n \text{ is odd}
   \end{cases}
   ```

3. **Syracuse map** ($S$, odd-to-odd):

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

## Open Directions & Future Research

* Search over semiconvergents of `log2(3)` and modular divisibility filters for `(2^k - 3^m) | C(v)`.
* Statistical analysis of trailing-ones fuse regeneration frequencies across large Syracuse orbits.
* Multi-agent parallel hypothesis screening under a future `research/` workspace.

## License

Released under the [MIT License](LICENSE).
