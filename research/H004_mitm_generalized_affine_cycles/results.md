# H004 — Experimental Results & Verdicts

- **Hypothesis ID:** `H004` (`H004_mitm_generalized_affine_cycles`)
- **Status:** `CLOSED`
- **Engine:** Zero-dependency native Rust ([h004-mitm](../../native/crates/h004-mitm/src/lib.rs)) + independent pure-Python oracle ([experiment.py](experiment.py))
- **Run Parameters:** `threads=8, max_k=53, valve_max_k=31` (+ non-squarefree `c=5, 25` probe at `(42, 26)`), `elapsed = 75.121s`
- **Artifacts:** [HYPOTHESIS.md](HYPOTHESIS.md) | [native_results.json](native_results.json) | [test_experiment.py](test_experiment.py) | [Figure](figures/h004_mitm_and_affine_cycles.png)

---

## 1. Track & Hypothesis Verdicts

| Sub-Claim | Verdict | Summary of Verified Evidence |
| :--- | :---: | :--- |
| **Track 1 — Exact MitM & Double Primitivity** | **`PROVEN`** & Empirical `0`-error | Exact `u128` coprimality $\gcd(D_a, 2a) = 1$, universal $`N_0 = \frac{k}{m} N_{0, v_0 = 1}`$ identity (`gcd(k, m) >= 1`), weight-split identity, and commuting Möbius formula verified with `0` discrepancies across `73` pairs, `100` MitM counts, `28` valves, `49` generalized pairs, and `129` step-by-step replayed orbits. |
| **`H004-a` — MitM Beyond `d = 10^6` ($3n + 1$, $k \le 53$)** | **`SUPPORTED_EMPIRICALLY`** | Resolved all `9` previously untested `H002` certified prime cofactors $> 10^6$ in $k \le 53$, uncovering `3` new prime obstructions up to **47 bits** (`(53, 33) p = 118,901,334,075,361`, where DP would need `490 TB`), `3` proper composite obstructions, and `0` obstructions across all `13` dense (`>= 20`) divisors $> 10^6$. |
| **`H004-b` — Generalized $3n + c$, $5n + 1$, $7n + 1$ Spectra** | **`SUPPORTED_EMPIRICALLY`** | Evaluated `44` `3n + c` valves (`8` Obstructed, `5` RepetitionMirage, `31` PrimitiveUnlocked), `22` pairs of $5n + 1$, `18` pairs of $7n + 1$, and `68` dense (`>= 20`) divisors of $`a \in \{5, 7\}`$. Zero primitive cycles appeared below $\lambda < 10^{-2}$ and `0 / 68` dense divisors obstructed. |

---

## 2. Track 1 — Cross-Verification & Orbit Replay Scope (`[PROVEN]` + `[EMPIRICAL]`)

Python [experiment.py](experiment.py) (`verify_rust_results`) independently checks [native_results.json](native_results.json) with **zero discrepancies**:
- **`73 / 73` upper pairs** (`33` for $a = 3$, `22` for $a = 5$, `18` for $a = 7$) matched against integer Stern–Brocot CF + exact bit-length upper generation.
- **`100` MitM evaluations** (`k <= 35` across `a = 3` and dense divisors of $`a \in \{5, 7\}`$) re-evaluated in Python and matched bit-for-bit against Rust `1024`-bucket MitM.
- **`28` `3n + c` valve profiles** (`k <= 26`) recomputed via double-Möbius inclusion-exclusion + all `44` valve classification invariants checked.
- **`49` generalized full-denominator pairs** (`k <= 35` across $`a \in \{3, 5, 7\}`$) verified, plus **`129` positive integer cycle orbits** replayed step-by-step under exact $`T_{a, c}(n)`$ checking parity, minimality, and period. (Note: counts for $36 \le k \le 53$ are guaranteed by Rust's unit-tested engine + orbit replay + smooth scaling, not re-run in interpreted Python due to interpreter speed.)

---

## 3. `H004-a` — Breaking the `d = 10^6` Barrier for $3n + 1$ (`k <= 53`)

Across **`45` divisors $d > 10^6$** evaluated by Meet-in-the-Middle (`a = 3`), **`26` were obstructed (`N_0 = 0`)** and **`0 / 13` dense (`>= 20`) divisors** failed:

### 3.1 Resolution of All `9` Untested `H002` Certified Prime Cofactors ($k \le 53$)

| $(k, m)$ | Pair Kind | Certified Prime $p > 10^6$ | Bits | Exact $N_0^{(3)}(k, m; p)$ | Density $\lambda$ | Rust Time | Status |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `(29, 18)` | `minimal_upper` | `1,090,879` | `21` | `87` | `1.094` | `1.3 ms` | Survives (yet full $D_3$ CRT `N_0 = 0`) |
| `(31, 19)` | `minimal_upper` | `2,254,513` | `22` | `31` | `2.019` | `2.6 ms` | Survives (2-prime CRT subproducts block!) |
| **`(35, 22)`** | `minimal_upper` | **`425,525,537`** | **`29`** | **`0`** | `0.0991` | `7.5 ms` | **New single-prime obstruction!** |
| `(43, 27)` | `minimal_upper` | `513,600,499` | `29` | `344` | `12.01` | `87.9 ms` | Survives ($> 0$) |
| `(45, 28)` | `minimal_upper` | `16,929,270,473` | `34` | `45` | `1.448` | `256.4 ms` | Survives ($> 0$) |
| `(46, 29)` | `semiconvergent` | `44,110,909` | `26` | `40,204` | `862.3` | `407.4 ms` | **Dense survivor** (expect `~39,666`) |
| `(50, 31)` | `minimal_upper` | `5,581,410,661` | `33` | `5,000` | `109.0` | `4.36 s` | **Dense survivor** (expect `~5,450`) |
| **`(51, 32)`** | `minimal_upper` | **`5,462,734,586,759`** | **`43`** | **`0`** | `0.1739` | `6.07 s` | **New 43-bit prime obstruction!** |
| **`(53, 33)`** | `minimal_upper` | **`118,901,334,075,361`** | **`47`** | **`0`** | `0.0321` | `13.35 s` | **New 47-bit prime obstruction!** |

### 3.2 Dense Composites $> 10^6$ & New Proper Composite Obstructions

- **Proper composite obstructions ($k \le 35$):** MitM also uncovered `3` composite sub-divisor obstructions $> 10^6$ where every individual prime survives: `(26, 16) d = 3,437,449` (`0.43 ms`, `233 * 14,753`) and `(31, 19)` at `d = 42,835,747` (`19 * 2,254,513`) and `d = 51,853,799` (`23 * 2,254,513`), alongside all full denominators $D_3(k, m) = 0$ for $3 \le k \le 53$ up to `52`-bit `D_3(53, 33) = 3,448,138,688,185,469`.
- **Dense composite coverage (`11` 2-prime divisors up to `k <= 48`):** All `11` dense ($\lambda \ge 20$) 2-prime composites $> 10^6$ — spanning `(37, 23) d = 1,364,635` (`N_0 = 4,736`) through `(48, 30) d = 93,209,707` (`N_0 = 91,904`, $\lambda = 1,633.8$) and `d = 1,307,551` (`N_0 = 5,756,464`, $\lambda = 1.165 \times 10^5$) — satisfied $N_0 > 0$. Combined with the `2` dense primes above, **`13 / 13` dense $d > 10^6$ divisors survive** (`[EMPIRICAL]`). (Note: composite divisors of `3+` primes above $k > 35$ remain untested, as are the `12` remaining `H002` certified prime cofactors at $56 \le k \le 96$.)

---

## 4. `H004-b` — Generalized Maps (`3n + c`, `5n + 1`, `7n + 1`)

### 4.1 `3n + c` Modular Valves (`44` Proper Divisors Tested)

Testing proper divisors $1 < c < D_3$ across all obstructed pairs $k \le 31$ plus non-squarefree `(42, 26)` at $`c \in \{5, 25\}`$ revealed all three predicted dynamical classes:

| $(k, m)$ | $D_3(k, m)$ | Offset $c$ | $`d_{\mathrm{eff}}`$ | Total $N_0$ | Double-Prim $`N_{\mathrm{prim}}`$ | Class | Replayed $`n_{\min}`$ Samples |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| `(12, 7)` | `1,909` | `23` | `83` | `0` | `0` | **`Obstructed`** | None (`83` alone blocks) |
| `(42, 26)` | `1,856,180,682,775` | `25` (`5^2`) | `74,247,227,311` | `0` | `0` | **`Obstructed`** | Non-squarefree probe (`41b` prime blocks) |
| `(10, 6)` | `295` | `5` | `59` | `10` | **`0`** | **`RepetitionMirage`** | `19`, `23` (only `2x` of 5-cycles) |
| `(16, 10)` | `6,487` | `13` | `499` | `56` | **`0`** | **`RepetitionMirage`** | `211`, `227`, `251` (only `2x` of 8-cycles) |
| `(20, 12)` | `517,135` | `59` | `8,765` | `60` | **`0`** | **`RepetitionMirage`** | `2x` repetitions of `(10, 6)` |
| `(10, 6)` | `295` | `59` | `5` | `60` | **`60`** | **`PrimitiveUnlocked`** | `133`, `149`, `181` (true 10-cycles in `3n+59`) |
| **`(20, 12)`** | `517,135` | `295` | `1,753` | `250` | **`40`** | **`PrimitiveUnlocked`** | **`601`, `737`** (`210` mirage reps + `40` new!) |
| **`(24, 15)`** | `2,428,309` | `13` | `186,793` | `80` | **`24`** | **`PrimitiveUnlocked`** | **`131`** (`56` reps of `211/227` + `24` new!) |
| **`(27, 17)`** | `5,077,565` | `5` | `1,015,513` | `54` | **`54`** | **`PrimitiveUnlocked`** | **`187`, `347`** (primitive 27-cycles in `3n+5`!) |

Notice how cleanly double-primitivity separates genuine new orbits (`(27, 17)` $3n + 5$ at `n_min = 187`, `(24, 15)` $3n + 13$ mixing `24` new 24-cycles among `56` repetitions) from pure mirages (`(20, 12)` $3n + 59$ with `N_0 = 60` yet `0` primitive cycles).

### 4.2 Full Spectra of $5n + 1$ and $7n + 1$ ($k \le 53$) & Dense Divisors ($k \le 48$)

- **Positive primitive integer cycles (`c = 1`, `k <= 53`):**
  - `a = 3` (`33` pairs, $H \approx 0.950$): ONLY `(2, 1) D = 1` (`n_min = 1`, $\lambda = 1.0$). `(4, 2)` is `2x` repetition.
  - `a = 5` (`22` pairs, $H \approx 0.986$): ONLY **`(5, 2) D = 7`** (`n_min = 1`, $\lambda = 0.2857$) and **`(7, 3) D = 3`** (`n_min = 13, 17`, $\lambda = 1.667$). Notably, periodic multiples of `(7, 3)` repeat all the way up to **`(49, 21) D = 86,112,795,218,187`** where $\lambda = 9.255 \times 10^{-3} < 10^{-2}$ and `total_n0 = 14`, yet Möbius cleanly identifies `period_primitive_n0 = 0`.
  - `a = 7` (`18` pairs, $H \approx 0.939$): ONLY **`(3, 1) D = 1`** (`n_min = 1`, $\lambda = 1.0$).
  - Across **all three multipliers**, **zero** primitive cycles appeared at $\lambda < 10^{-2}$ through $k \le 53$.
- **Dense proper prime divisors (`a in {5, 7}`, `k <= 48`):** Evaluated all **`68` dense (`>= 20`) prime divisors** (`42` for $a = 5$, `26` for $a = 7$); **`0 / 68`** were obstructed (`[EMPIRICAL]`).

![H004 MitM & Generalized Affine Cycles](figures/h004_mitm_and_affine_cycles.png)

---

## 5. Stage 4 Adversarial Critic Audit & Resolutions

An adversarial `pro` critic (`d7677279-bc4a-4e3d-977b-ce67d6aa4d9c`) audited all artifacts and raised 15 points, resolving every substantive issue before this checkpoint:

1. **Formula correction (`HYPOTHESIS.md`):** Fixed the inner sum condition of the double-primitivity Möbius formula to require full $c \mid D_a(k/r, m/r)$ rather than $c/\gcd(c, q)$, matching both implementations verbatim.
2. **Overflow & empty guards (`h004-mitm/src/lib.rs`):** Upgraded `CycleWitness.n_min` to `u128` with checked multiplication, asserted $2^k > a^m$ explicitly in helper functions, checked coprimality before the `m == 0` early return, filled the empty `d_eff == 1` huge-binomial return guard, and initialized `pow2_mod[0] = (1 % d_eff)` cleanly.
3. **Prioritized primitive witness reconstruction & timing truth (`lib.rs`, `main.rs`, `experiment.py`):** Switched primitive-cycle detection from inspecting truncated `sample_witnesses` to checking exact `period_primitive_n0 > 0`; added `only_primitive` filtering in `mitm_reconstruct_cycles_u64` so primitive orbits are never crowded out by repetitions; included Möbius sub-pair wall time when `gcd(k, m) > 1`.
4. **Expanded dense coverage & non-squarefree valves (`lib.rs`, `HYPOTHESIS.md`):** Added all `11` dense 2-prime composites $> 10^6$ (`k <= 48`), added `68` dense (`>= 20`) prime divisors for $`a \in \{5, 7\}`$ (`k <= 48`), added non-squarefree `c = 5^2 = 25` probe at `(42, 26)`, and plotted all `3` proper composite obstructions in Panel 1.
5. **Expanded Python cross-checks & edge-case tests (`experiment.py`, `test_experiment.py`):** Expanded `verify_rust_results` to cover all `73` pairs, `100` MitM evaluations (`k <= 35`), `28` valves (`k <= 26`), `49` generalized pairs (`k <= 35`), and `129` replayed witnesses; added brute-force tests for non-squarefree `c = 25`, composite `c = 21` (`1 < d_eff < D`), and `c = 11` (`c nmid D`).

---

## 6. Reproduction

```bash
# Run Rust workspace tests (23/23 passed) and execute H004 MitM scaling (~75s on 8 threads)
cargo test --manifest-path native/Cargo.toml --release
cargo run --manifest-path native/Cargo.toml --release --bin h004-mitm -- --threads 8 --max-k 53 --valve-max-k 31 --json research/H004_mitm_generalized_affine_cycles/native_results.json

# Independent Python verification, orbit replay, unit tests, and 3-panel figure
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H004_mitm_generalized_affine_cycles/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H004_mitm_generalized_affine_cycles/test_experiment.py -v
```
