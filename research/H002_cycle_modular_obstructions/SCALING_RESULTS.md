# H002 Native Rust Scaling — `SCALING_RESULTS.md`

**Hypothesis ID:** `H002` (Native Rust Scaling)
**Status:** `CLOSED` (PI-approved; Fast-Track scaling under [Workflow v2](../WORKFLOW.md))
**Engine:** Zero-dependency native Rust ([h002-cycles](../../native/crates/h002-cycles/src/lib.rs) + [collatz-core](../../native/crates/collatz-core/src/lib.rs))
**Run Parameters:** `threads=8, max_m=60, max_cf_k=120, max_d=1,000,000, max_exact_d=50,000`
**Wall-Clock Time:** `3.111s` (exporting [native_results.json](native_results.json))

---

## 1. Executive Summary

Scaling the `H002` parity-vector cycle DP from the original Python ceiling ($d \le 3,000$) to **`d <= 1,000,000`** (`333x` modulus reach for $N_0 = 0$ checks) and **`d <= 50,000`** (`16.7x` reach for exact `u128` counting and $|R - 1|$ independence checks) across `59` continued-fraction upper pairs (`m <= 60, k <= 120`):

- **Two new single-prime obstructions discovered beyond `3,000` (`[EMPIRICAL]`):** `(18, 11)` at `p = 7,727` (`full_d=false`, `density=0.2288`) and **`(21, 13)` at full denominator `D = p = 502,829`** (`full_d=true`, `density=0.01927`), bringing the single-prime obstruction total to `7 / 150`. Zero obstructions occur in the dense regime (`density >= 20`).
- **Three new CRT obstructions discovered beyond `3,000`, including the first 3-way CRT obstruction (`[EMPIRICAL]`):**
  - `(15, 9)` at `D = 5 * 2,617 = 13,085` (`N_0(5) = 840`, `N_0(2,617) = 10`, `N_0(13,085) = 0`),
  - `(16, 10)` at `D = 13 * 499 = 6,487` (`N_0(13) = 656`, `N_0(499) = 56`, `N_0(6,487) = 0`),
  - **First 3-way CRT obstruction:** `(20, 12)` at full denominator `D = 5 * 59 * 1,753 = 517,135`, where **every single 1-prime and 2-prime subset** (`5`, `59`, `1,753`, `295`, `8,765`, `103,427`) admits positive solutions $N_0 > 0$, yet their full 3-prime intersection yields **$N_0(20, 12; 517,135) = 0$**.
- **Third dense $|R - 1| > 0.05$ violation (`H002-b` remains `INCONCLUSIVE`, `[EMPIRICAL]`):** Evaluating `84` dense square-free composites (`density >= 20`, `d <= 50,000`) up to `(96, 60)` reveals a 3rd dense violation at **`(32, 20) mod 6,487`** (`density = 1,087.7`, **`|R - 1| = 0.059788 > 0.05`** at $k = 32$). All three violations (`(20, 12) d=295`, `(26, 16) d=1,631`, `(32, 20) d=6,487`) share the exact $2\times$ structural amplification of minimal obstructions (`(10, 6)`, `(13, 8)`, `(16, 10)`). For all `k >= 33`, the worst deviation is `4.777e-3` at `(40, 25) d=47,941` (`[EMPIRICAL]`).

---

## 2. Algorithm Design & Exact Precision Safeguards

### 2.1 Right-to-Left Circular Bitset-Rotation DP

For reachability ($N_0(k, m; d) > 0$), `has_zero_residue_mod_d(k, m, d)` evaluates:

```math
C(v) = \sum_{t=0}^{m-1} 3^t \cdot 2^{i_t} \pmod d
```

right-to-left ($i = k - 1, \dots, 0$) over packed `u64` word arrays (`BitSet` in `collatz-core`), rotating `dp[s - 1]` by $\text{shift} = 3^{s - 1} 2^i \bmod d$ into `dp[s]` via word-aligned shifts (`or_rotate_add_mod`). Memory scales as $O(m \cdot d / 8)$ bytes (`~0.76 MB` worst case at $m = 6, d = 10^6$), executing in microseconds-to-milliseconds per modulus without heap thrashing. Any zero hit in `dp[m]` returns `true` immediately because trailing zeros leave $C(v)$ unchanged.

### 2.2 Cancellation-Free 256-Bit `|R - 1|` (`exact_abs_r_minus_1`)

When $|R - 1| \approx 10^{-15}$ (e.g. `(96, 60) mod 35` where $\binom{96}{60} \approx 2.66 \times 10^{27}$), converting $`R = (N_{\text{comp}} \cdot T) / (N_1 \cdot N_2)`$ to 53-bit `f64` and subtracting `1.0` loses nearly all mantissa bits (`1.1102e-15` vs. exact `1.0548e-15`, a `5.25%` relative error). `exact_abs_r_minus_1` therefore multiplies `u128` pairs into exact 256-bit integers (`u128_mul_to_u256`), subtracts `|N_comp * total - N_1 * N_2|` exactly in 256 bits (`u256_abs_diff`), and only scales top 64-bit mantissas into `f64` at division time.

---

## 3. Catalog Factorization & Scope Boundaries (`59` Pairs)

Enumerating canonical continued-fraction convergents, semiconvergents, and minimal upper pairs with $m \le 60$ and CF $k \le 120$ produces **`59` pairs** spanning up to $k = 96, m = 60$:

- **`46 / 59` completely factored / 64-bit-certified:**
  - `25` `"unit"` (all prime factors found $\le 10^6$),
  - `21` `"certified_prime_64bit"` (deterministic 64-bit Miller-Rabin certified cofactor $> 10^6$, ranging from `(29, 18)` cofactor `1,090,879` up to `(81, 51)` 56-bit prime cofactor `52,024,479,480,558,217`).
- **`13 / 59` with unfactored cofactors:**
  - `6` `"unfactored_composite_64bit"` (`45` to `61` bit composite cofactors: `(58, 36)`, `(59, 37)`, `(70, 44)`, `(86, 54)`, `(91, 57)`, `(92, 58)`),
  - `7` `"unfactored_cofactor_gt_64bit"` (`65` to `87` bit cofactors: `(73, 46)`, `(75, 47)`, `(83, 52)`, `(85, 53)`, `(88, 55)`, `(89, 56)`, `(94, 59)`).

> [!NOTE]
> **Explicit Coverage Gaps (`[OPEN]`):** (1) All `21` certified prime cofactors $> 10^6$ remain **untested** for $N_0 = 0$; (2) square-free composite generation skips **prime powers** $p^e$ ($e \ge 2$: `(42, 26)` $5^2 = 25$, `(48, 30)` $7^2 = 49$, `(59, 37)` $5^3 = 125$, `(96, 60)` $7^2 = 49$); and (3) composites with $4+$ prime factors $\le 10^6$ whose full square-free product exceeds $10^6$ are skipped (e.g. `(48, 30)`, `(86, 54)`, `(96, 60)` 4-prime sub-products such as `5 * 7 * 13 * 19 = 8,645`).

---

## 4. Modular Obstructions Found (`d <= 1,000,000`)

### 4.1 Single-Prime Obstructions (`7 / 150` Primes Evaluated)

| $(k, m)$ | Pair Kind | Prime $p$ | Full $D$? | Exact $N_0(k, m; p)$ | Density $\binom{k}{m}/(kp)$ | Status |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `(5, 3)` | `semiconvergent` | `5` | Yes | `0` | `0.4000` | Python baseline (`[PROVEN]`) |
| `(7, 4)` | `minimal_upper` | `47` | Yes | `0` | `0.1064` | Python baseline (`[PROVEN]`) |
| `(8, 5)` | `convergent` | `13` | Yes | `0` | `0.5385` | Python baseline (`[PROVEN]`) |
| `(12, 7)` | `minimal_upper` | `83` | No | `0` | `0.7952` | Python baseline (`[PROVEN]`) |
| `(13, 8)` | `minimal_upper` | `233` | No | `0` | `0.4249` | Python baseline (`[PROVEN]`) |
| **`(18, 11)`** | `minimal_upper` | **`7,727`** | No | **`0`** | `0.2288` | **New beyond $3,000$** (`[EMPIRICAL]`) |
| **`(21, 13)`** | `minimal_upper` | **`502,829`** | **Yes** | **`0`** | `0.0193` | **New full-denominator prime** (`[EMPIRICAL]`) |

All `7` single-prime obstructions satisfy $\text{density} < 1.0$. Five surviving single primes also fall in $\text{density} < 1.0$: `(4, 2) p=7` (`0.2143`, $N_0=2$ due to $[1,0,1,0]$ repeated trivial cycle), `(10, 6) p=59` (`0.3559`, $N_0=10$), `(15, 9) p=2,617` (`0.1275`, $N_0=10$), `(23, 14) p=45,641` (`0.7785`, $N_0=46$), and `(24, 15) p=186,793` (`0.2917`).

### 4.2 Joint CRT Obstructions (`4 / 191` Square-Free Composites Evaluated)

Every composite in Scan 2+ is built strictly from **surviving** primes ($N_0(p_i) > 0$), isolating genuine multi-prime CRT incompatibilities:

| $(k, m)$ | Composite $d = \prod p_i$ | Full $D$? | Factor Counts $N_0(p_i)$ | $N_0(d)$ | Density | Discovery |
| :---: | :---: | :---: | :--- | :---: | :---: | :--- |
| `(10, 6)` | `5 * 59 = 295` | Yes | `[60, 10]` | `0` | `0.0712` | Python baseline |
| **`(15, 9)`** | **`5 * 2,617 = 13,085`** | **Yes** | `[840, 10]` | **`0`** | `0.0255` | **New 2-prime CRT** |
| **`(16, 10)`** | **`13 * 499 = 6,487`** | **Yes** | `[656, 56]` | **`0`** | `0.0772` | **New 2-prime CRT** |
| **`(20, 12)`** | **`5 * 59 * 1,753 = 517,135`** | **Yes** | `[26,700, 2,190, 250]` | **`0`** | `0.0122` | **First 3-way CRT** |

### 4.3 Lattice of All Proper Subsets at `(20, 12)` (`D = 517,135`)

Cross-checked independently between Rust (`count_zero_mod_d_u128`) and Python DP (`count_residues_mod_d`): because $\gcd(20, 12) = 4 > 1$, period $10$ lifts can produce orbit sizes of $10$ rather than multiples of $20$ (visible at $d = 59$, $1,753$, and $103,427$):

| Divisor $d \mid 517,135$ | Prime Factors | Exact $N_0(20, 12; d)$ | Density $\binom{20}{12}/(20d)$ | Interpretable Orbit Check |
| :---: | :--- | :---: | :---: | :--- |
| `5` | `[5]` | `26,700` | `1,259.70` | Survives ($> 0$) |
| `59` | `[59]` | `2,190` | `106.75` | Survives ($20 \nmid 2,190$ via period $10$ lifts) |
| `1,753` | `[1,753]` | `250` | `3.59` | Survives ($20 \nmid 250$) |
| `295` | `[5, 59]` | `500` | `21.35` | Survives (**2-prime CRT passes!**) |
| `8,765` | `[5, 1,753]` | `60` | `0.7186` | Survives (**2-prime CRT passes!**) |
| `103,427` | `[59, 1,753]` | `10` | `0.0609` | Survives (**single period-10 orbit!**) |
| **`517,135`** | **`[5, 59, 1,753]`** | **`0`** | **`0.0122`** | **Ruled out only by all 3 primes jointly** |

Neither any single prime nor any 2-prime pair eliminates `(20, 12)` — only the full 3-prime intersection forces $N_0 = 0$, proving no integer cycle or $`\mathbb{Z}_{(2 \cdot 517135)}`$ rational cycle of parity shape `(20, 12)` exists (`[PROVEN]`).

---

## 5. Exact CRT Independence Up to $k = 96$ (`d <= 50,000`)

Across `84` dense exact 2-prime composites (`density >= 20`, `d <= 50,000`):

- **Three structural outliers exceed `|R - 1| > 0.05` (`[EMPIRICAL]`):**
  1. `(20, 12) mod 295` (`5 * 59`, `density = 21.35`): **`|R - 1| = 0.077164`**,
  2. `(26, 16) mod 1,631` (`7 * 233`, `density = 125.26`): **`|R - 1| = 0.109248`**,
  3. **`(32, 20) mod 6,487`** (`13 * 499`, `density = 1,087.7`): **`|R - 1| = 0.059788`**.
- **Unified Mechanism:** All three are exact $2\times$ multiples of minimal obstructions (`(10, 6) mod 295`, `(13, 8) mod 1,631`, `(16, 10) mod 6,487`), because $(2^k - 3^m) \mid (2^{2k} - 3^{2m})$. Even at `density > 1,000` (`(32, 20)`), CRT correlation decays with **chain length $k$**, not sample count alone (`H002-b` remains `INCONCLUSIVE`).
- **Tail behavior ($k \ge 33$):** Maximum `|R - 1|` for all dense pairs with $k \ge 33$ drops to **`4.7767e-03`** at `(40, 25) d = 47,941` (`191 * 251`), reaching **`1.0548e-15`** at `(96, 60) d = 35` (`5 * 7`).

| $(k, m)$ | $d = p_1 \cdot p_2$ | Exact $N_0(d)$ | Exact $\lvert R - 1 \rvert$ | Density | Regime |
| :---: | :---: | :---: | :---: | :---: | :--- |
| `(20, 12)` | `5 * 59 = 295` | `500` | **`7.716382e-02`** | `21.35` | Outlier #1 (`2x` of `(10, 6)`) |
| `(26, 16)` | `7 * 233 = 1,631` | `3,536` | **`1.092476e-01`** | `125.3` | Outlier #2 (`2x` of `(13, 8)`) |
| `(27, 17)` | `5 * 71 = 355` | `22,761` | `7.887652e-03` | `880.2` | First $k \ge 27$ survivor |
| **`(32, 20)`** | **`13 * 499 = 6,487`** | **`38,176`** | **`5.978777e-02`** | **`1,088`** | **Outlier #3 (`2x` of `(16, 10)`)** |
| `(40, 25)` | `191 * 251 = 47,941` | `835,216` | `4.776670e-03` | `2.098e+04` | Max deviation for $k \ge 33$ |
| `(96, 60)` | `5 * 7 = 35` | `9,153,614,544,676,739,691,149,472` | **`1.054816e-15`** | `9.535e+22` | Deepest cancellation-free mix |
| `(96, 60)` | `13 * 19 = 247` | `1,297,070,847,490,919,269,956,376` | `5.512869e-14` | `1.351e+22` | Deep asymptotic CRT agreement |
| `(96, 60)` | `5 * 499 = 2,495` | `128,407,418,835,464,875,258,064` | `3.599754e-12` | `1.338e+21` | Mixed small/medium prime |
| `(96, 60)` | `67 * 499 = 33,433` | `9,582,643,031,768,891,912,496` | `1.317692e-08` | `9.982e+19` | Large $d$ tail mix |

![H002 Rust Scaling](figures/h002_rust_scaling.png)

---

## 6. Stage 4 Adversarial Critic Audit & Resolutions

An adversarial `pro` critic (`6b7bf267-53f5-49cd-8458-f6dc03819a4a`) audited `collatz-core`, `h002-cycles`, and `native_results.json`, driving every resolution below:

1. **Catastrophic Cancellation in `exact_abs_r_minus_1`:** Fixed `f64` subtraction error (`5.25%` at `(96, 60) d = 35`) using exact 256-bit integer multiplication and subtraction (`u128_mul_to_u256`, `u256_abs_diff`) prior to floating-point scaling; verified by unit test to `~1e-16`.
2. **Suppressed `N_0 = 0` Metadata Beyond `50,000`:** Stopped discarding known `0` counts when `d > max_exact_d`, populating `exact_n0 = Some(0)` on `(21, 13) p = 502,829` and `exact_n0_d = Some(0)`, `factor_n0s = [26700, 2190, 250]`, `abs_r_minus_1 = 1.0` on `(20, 12) d = 517,135`.
3. **Invariant & Safety Hardening (`collatz-core`, `h002-cycles`):** Tightened `BitSet::words_mut` to private, added `gcd(d, 6) == 1` assertions in DP entrypoints, added step-wise `gcd` reduction in `binomial_u128`, exported `"factored"` array in `native_results.json`, and updated `"unfactored_composite_64bit"` doc string.
4. **Honest Scope Accounting:** Explicitly separated `46` factored/certified pairs (`25` unit + `21` prime cofactors $> 10^6$ untested) from `13` unfactored cofactors, and documented skipped prime powers $p^e$ ($e \ge 2$) and 4-prime sub-products $\le 10^6$.
5. **Plot Range Fix (`plot_rust_scaling.py`):** Expanded Panel 2 y-axis floor from `1e-13` to `2e-16` so `(96, 60) d = 35` and `d = 247` render without clipping, and separated overlapping annotations.
6. **Independent Cross-Check of `(20, 12)` Subsets & `(32, 20)` Outlier:** Verified all `6` proper divisors of `517,135` independently against Python `count_residues_mod_d` and unit-tested all `18` Rust test cases (`collatz-core: 5`, `h002-cycles: 6`, `h003-sieve: 7`).

---

## 7. Reproduction

```bash
# Build and test all zero-dependency Rust crates (18/18 passed)
cargo test --manifest-path native/Cargo.toml --release

# Regenerate scaled JSON results (~3.1s on 8 threads)
native/target/release/h002-cycles --threads 8 --max-m 60 --max-cf-k 120 --max-d 1000000 --max-exact-d 50000 --json research/H002_cycle_modular_obstructions/native_results.json

# Regenerate the 3-panel Rust scaling figure
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H002_cycle_modular_obstructions/plot_rust_scaling.py
```
