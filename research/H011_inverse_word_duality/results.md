# H011 Results — Inverse-Word Duality, Multi-Scale `3`-Adic Collision Spectrum & `2`-Adic De Bruijn Coupling

- **Status:** `CLOSED` *(PI-approved)*
- **Specification:** [HYPOTHESIS.md](HYPOTHESIS.md)
- **Artifacts:**
  - Python Exact Oracle & Plotter: [experiment.py](experiment.py) | [test_experiment.py](test_experiment.py)
  - Native Rust `h011-duality` Engine: [lib.rs](../../native/crates/h011-duality/src/lib.rs) | [main.rs](../../native/crates/h011-duality/src/main.rs) | [h011a.rs](../../native/crates/h011-duality/src/h011a.rs) | [h011b.rs](../../native/crates/h011-duality/src/h011b.rs) | [h011c.rs](../../native/crates/h011-duality/src/h011c.rs) | [math.rs](../../native/crates/h011-duality/src/math.rs)
  - Pure Lean 4 Formalization (Module 10): [H011InverseDuality.lean](../../formal/CollatzLab/H011InverseDuality.lean) | [CollatzLab.lean](../../formal/CollatzLab.lean)
  - Figures: [fig1_shell_spectrum_rebound.png](figures/fig1_shell_spectrum_rebound.png) | [fig2_2d_decoupling_overlap.png](figures/fig2_2d_decoupling_overlap.png) | [fig3_debruijn_prim_vs_root_shift.png](figures/fig3_debruijn_prim_vs_root_shift.png) | [fig4_root_contrast_ensemble.png](figures/fig4_root_contrast_ensemble.png)

---

## Executive Verdict Summary

| Track / Sub-Hypothesis | Verdict | Tag | Core Finding |
| :--- | :--- | :--- | :--- |
| **Track 1 — Inverse-Word Split, Automatic Positivity, `2`/`3`-Adic Duality & Finite `H010` Bridge** | **`PROVEN`** | `[PROVEN]` | `52` public Lean 4 (`Init`-only) theorems verified (`0` errors, `0` warnings, `0` `Classical.choice` across all `85` `CollatzLab.H011` declarations); exact `Fraction` generating-function parity with `H010` $\pi_s$ (`s = 1, 2`) and `100%` Track 1 property checks (`s <= 5, V <= 11`). |
| **`H011-a` — `3`-Adic Shell Spectrum, Singularity Cutoff & Top-Shell Rebound ($V = 2s$, $s = 6..14$)** | **`SUPPORTED_EMPIRICALLY`** | `[EMPIRICAL]` | Low shells $`r \in \{1, 2, 3\}`$ converge monotonically toward `H010` $\Delta L_r$; high-shell `-1` singularity is cut off ($`E_{s-1}/\Delta L_{s-1} = 0.0696`$ at $s=10$ down to `0.0262` at $s=14$); top shells remain sub-Poisson ($`\mathrm{shot}_{s-1}/E_{s-1} = 4.306\times`$) with prefix-exhausted rebound $`E_s/E_{s-1} = 3.390\times`$ at $s=14$. |
| **`H011-b` — `2D` Disjoint $O(1/s)$ Decoupling vs. Overlap Jump on $\mathbb{Z}/3^r\mathbb{Z} \times \mathbb{Z}/2^K\mathbb{Z}$ ($s \le 30$)** | **`SUPPORTED_EMPIRICALLY`** | `[EMPIRICAL]` | Buffered disjoint tails ($s \in [r+K+6, 30]$) for `(3,4)`, `(4,5)`, `(6,5)` follow `slope_TV in [-1.196, -1.114]`, `slope_CL2 in [-2.106, -1.953]`, `s*TV` variation `10.35%–12.59%` (`<= 20%`), with overlap jumps `15.38x`, `4.83x`, `2.34x` (`>= 1.5x`). |
| **`H011-c` — Root-`1` Primitive De Bruijn Uniformity, Analytic Root Shift & Unit-Ensemble Contrast ($s \le 60$)** | **`SUPPORTED_EMPIRICALLY`** | `[EMPIRICAL]` | Over $s \in [48, 60]$, `N_prim(s, 2s; 1) mod 32` achieves median $`\chi^2_{32} = 12.04`$ (`max = 17.80 < 30`) and $s \in [52, 60]$ mean $`\mathrm{TV}_{32} = 0.0070`$, beating padded `N_mod` vs. uniform (`33.05`), `N_prim` vs. unconditioned `(s, 2s)` (`80.68` at $s=60$), and `N_prim` vs. `1M`-sample $D_u < 2^V$ barrier null (`790.4` at $s=60$); off-center analytic $d = 2$ conditioning cuts $`\chi^2_{32}`$ by `63.5%–83.5%`; `M=256` unit ensemble stays at `0.954x–1.109x` vs. `a=-1` (`10.03x–74.40x`) and `a=1` (`0.0955x–0.1787x`). |

---

## 1. Track 1 (`[PROVEN]`): Pure Lean 4 Verification & Exact Python Parity

### 1.1 Pure Lean 4 Module 10 (`formal/CollatzLab/H011InverseDuality.lean`)

- **Build & Axiom Audit:** `/home/facu/.elan/bin/lake --dir formal build` succeeded (`24` jobs, `0` errors, `0` warnings; pure `Init` only, zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`, zero `unsafe`). A full `#eval collectAxioms` sweep across all `85` `CollatzLab.H011.*` declarations (`52` public theorems, `11` public `def`s, `1,738` lines) reported `unexpected_axioms=0`: `3` axiom-free (`[]`) `decide` witnesses (`witness_h011_s1`, `witness_h011_s2`, `witness_h011_duality_and_primitivity`) and all remaining general theorems depend exclusively on `[propext, Quot.sound]` (`0` `Classical.choice`).
- **Lean-Surfaced Hypothesis Precisions:**
  1. `invWordD_odd` explicitly requires `IsPosWord u` (`u_i >= 1` for all `i`), excluding degenerate zero-entry words such as `[1, 0]` (`invWordD [1, 0] = 4`).
  2. `leaf_suffix_localization` explicitly assumes odd roots `a_u % 2 = 1, a_v % 2 = 1` (or generalized `leaf_suffix_localization_core` allowing `K <= invWordSum w` or non-empty prefixes `1 <= p.length, 1 <= q.length`), preventing the degenerate boundary `u = [1], a_u = 2, m_u = 1` vs. `v = [2, 1], a_v = 13, m_v = 11` at `K = 2 = V_u + 1`.
- **Key Formalized Theorems (`CollatzLab.H011`):**
  - *Section 1 (Concatenation & Non-Monotonicity):* `invWordD_append`, `invWordD_snoc`, `invWordD_odd`, and `forward_order_counterexample` (`[1, 1, 10]` fails prefix `< 2^U` at `k = 2` vs. inverse `[10, 1, 1]`).
  - *Section 2 (Automatic Positivity & Integrality):* `prefix_mod_pow3`, `prefix_witness_pos_odd`, `invWordD_prefix_lt`, `prefix_odd_integrality`, `invState_syracuse_step`, `root_one_strict_lt`.
  - *Section 3 (Duality, Localization, MitM & Constant Terminal Term):* `twoAdic_leaf_congruence`, `twoAdic_leaf_uniqueness`, `root_prefix_localization`, `leaf_suffix_localization`, `leaf_suffix_disjoint_root_prefix`, `mitm_split_iff`, `frozen_top_digit`.
  - *Section 4 (`a = 1` Primitivity & Mod-`6` Guard):* `primitivity_a1_iff`, `mod6_guard`, `padding_invariance_a1`.
  - *Section 5 (Finite `H010` Bridge):* `K_r_iter_eq_foldedWordWeightK`, `foldedWordWeight_eq_K_r_iter` (proving `foldedWordWeight s a = H010.K_r_iter s s m a` for all `s >= 1`, `m`, and `a < 3^s`), plus `decide` witnesses.

### 1.2 Python Exact Oracle & Bit-for-Bit Rust Parity (`experiment.py`, `test_experiment.py`)

- **Python `unittest` Suite (`test_experiment.py`):** `6/6` tests passed (`0.668 s`), verifying Track 1 theorems across all words `s <= 5, V <= 11`, exact `Fraction` generating-function convergence $`\sum_{V \ge s} N_{\mathrm{mod}}(s, V; a) 2^{-V} = \pi_s(a)`$ within `< 2^{-18}` for `s = 1, 2` (`V <= 26`), `1D` Horner DP vs. brute force (`s <= 6`), `2D` disjoint DP vs. brute force (`s <= 7`), 3-way parity (`forward_sweep_a1 == pruned_dfs_root_count == mitm_root_count` at `s = 10, 14, 16`, plus `a = -1` and seeded units at `s = 12`), brute-force validation of `exact_unconditioned_mod2k` and `analytic_root_conditioned_mod2k` (`d = 1, 2`) at `(s, V) = (6, 13)`, and `h010_shell_delta_l_float` vs. exact `Fraction` `h010_pi_exact_fraction` (`r = 1..3`).
- **Rust vs. Python Bit-Parity (`--verify-rust`):**
  - `H011-a` (`s = 6..9`, `V = 2s`, `r = 1..14`): `total_words`, `N_mod_1`, `N_mod_minus1`, all shell energies $E_r$, and `H010` `Delta_L_pi` match within `< 1e-12`.
  - `H011-b` (all 5 pairs `(3, 4)`, `(4, 5)`, `(6, 5)`, `(7, 5)`, `(8, 5)` across overlap `s <= 8` and disjoint `s <= 24`): `total_words`, $`\mathrm{TV}_{\mathrm{indep}}`$, and $`C_{L^2}`$ match within `< 1e-12`.
  - `H011-c`: exact `hist_prim`, `hist_mod`, `N_prim`, and `N_mod` match `100%` for `a = 1` (`s = 18..48`) and off-center slices `(20, 50), (24, 56), (30, 66)`; analytic `d = 1, 2` $`\chi^2_{32}`$ values match `< 1e-9`; and `DFS == MitM == Rust` holds bit-for-bit at `s = 16, 18` for `a = 1`, `a = -1`, and all `256` SplitMix64 units (`ensemble_mean_count` match `< 1e-9`).

---

## 2. Track 2 (`[EMPIRICAL]`): Quantitative Findings & Hardware Performance

### 2.1 Native Rust Scaling Benchmarks (`native/crates/h011-duality`)

- **Configuration:** `cargo run --release -p h011-duality -- --mode all --threads 8` (`std` + `collatz-core` only; `7/7` unit tests passed, including brute-force prior verification at `(10, 16)` and `U256::lt_pow2(0)`; `0` clippy warnings with `--no-deps --all-targets -- -D warnings`).
- **Measured Footprint:** Total wall-clock **`2,628.7 ms`** (`h011a`: `316.9 ms`, `h011b`: `128.0 ms`, `h011c`: `2,183.8 ms`); peak estimated DP allocation **`121.64 MiB`**; OS peak RSS **`133.61 MiB`** (`3.26%` of the `4 GiB` cap).

### 2.2 `H011-a`: `3`-Adic Fourier-Shell Spectrum & Singularity Cutoff ($V = 2s$, $s = 6..14$)

![H011-a Shell Spectrum and Rebound](figures/fig1_shell_spectrum_rebound.png)

| $s$ | $\binom{2s-1}{s-1}$ | `N(1)` | `N(-1)` | $`\lvert E_1 - \Delta L_1 \rvert`$ | $`\lvert E_2 - \Delta L_2 \rvert`$ | $`\lvert E_3 - \Delta L_3 \rvert`$ | $`\mathrm{shot}_{s-1} / E_{s-1}`$ | $`\mathrm{shot}_s / E_s`$ | $`E_s / E_{s-1}`$ | $`E_{s-1} / \Delta L_{s-1}`$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `6` | `462` | `1` | `2` | `0.04790` | `0.11267` | `0.23194` | `5.310` | `3.474` | `4.586` | `0.1418` |
| `7` | `1,716` | `1` | `2` | `0.04135` | `0.09842` | `0.20289` | `4.492` | `3.531` | `3.817` | `0.1352` |
| `8` | `6,435` | `1` | `5` | `0.03631` | `0.08695` | `0.17935` | `4.354` | `3.631` | `3.597` | `0.1118` |
| `9` | `24,310` | `1` | `7` | `0.03237` | `0.07782` | `0.16055` | `4.382` | `3.674` | `3.578` | `0.0881` |
| `10` | `92,378` | `1` | `10` | `0.02919` | `0.07042` | `0.14530` | `4.375` | `3.660` | `3.586` | `0.0696` |
| `11` | `352,716` | `1` | `14` | `0.02658` | `0.06432` | `0.13272` | `4.338` | `3.682` | `3.535` | `0.0550` |
| `12` | `1,352,078` | `1` | `22` | `0.02440` | `0.05919` | `0.12216` | `4.305` | `3.726` | `3.466` | `0.0433` |
| `13` | `5,200,300` | `1` | `36` | `0.02255` | `0.05483` | `0.11317` | `4.307` | `3.771` | `3.426` | `0.0337` |
| `14` | `20,058,300` | `1` | `54` | **`0.02096`** | **`0.05106`** | **`0.10542`** | **`4.306`** | **`3.810`** | **`3.390`** | **`0.0262`** |

All `H011-a` support criteria hold cleanly across $s \in [7, 14]$: low-frequency errors $`|E_r - \Delta L_r(\pi_r)|`$ decay monotonically for $`r \in \{1, 2, 3\}`$, high-shell singularity energy collapses to $2.62\%$ of `H010` $`\Delta L_{13}`$ at $s = 14$, both upper shells remain `3.47x–5.31x` below Poisson shot noise, and exhausting the last step $U_s = V$ (constant terminal term $3^{s-1} 2^{-V}$, leaving $a_u \bmod 3^s$ prefix-determined with zero `u_s`-averaging over $3\times$ as many shell `s` Fourier modes) sustains a `3.39x–4.59x` rebound at $r = s$.

### 2.3 `H011-b`: `2D` Disjoint-Window $O(1/s)$ Decoupling vs. Overlap Jump ($r \le 8, K \le 6, s \le 30$)

![H011-b 2D Decoupling vs Overlap](figures/fig2_2d_decoupling_overlap.png)

| `(r, K)` | Tail Window | `slope_TV` | `slope_C_L2` | `s * TV` Tail Var | Overlap `s = r+K-3` | $`s^2 C_{L^2}`$ (Overlap) | $`s^2 C_{L^2}`$ (`s = 30`) | Overlap Jump |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`(3, 4)`** *(core)* | `13..30` | `-1.1141` | `-2.1058` | `10.35%` | `4` | `57.429` | `3.734` | **`15.38x`** |
| **`(4, 5)`** *(core)* | `15..30` | `-1.1748` | `-2.0895` | `12.59%` | `6` | `49.383` | `10.222` | **`4.83x`** |
| **`(6, 5)`** *(core)* | `17..30` | `-1.1957` | `-1.9533` | `11.51%` | `8` | `63.600` | `27.126` | **`2.34x`** |
| `(7, 5)` *(ext.)* | `18..30` | `-1.2020` | `-1.8611` | `10.59%` | `9` | `67.900` | `38.315` | `1.77x` |
| `(8, 5)` *(ext.)* | `19..30` | `-1.2224` | `-1.7616` | `10.36%` | `10` | `71.850` | `50.700` | `1.42x` |

All three registered `H011-b` pairs `(3, 4)`, `(4, 5)`, and `(6, 5)` satisfy every criterion: buffered disjoint tails exhibit `slope_TV` in `[-1.196, -1.114]` (`[-1.25, -0.80]`), `slope_CL2` in `[-2.106, -1.953]` (`[-2.25, -1.75]`), `s * TV` variation `<= 12.59%` (`<= 20%`), and overlap jumps `>= 2.34x` (`>= 1.5x`). In the uncalibrated high-`r` extensions (`(7, 5)` and `(8, 5)`), disjoint slopes remain inside the `O(1/s)` / `O(1/s^2)` corridor while the relative jump ratio narrows (`1.77x` at `(7, 5)`, `1.42x` at `(8, 5)`) because the scalar `3^r`-weighted disjoint plateau grows exponentially with $r$ whereas the fixed $K$ overlap excess shrinks relative to $s = r + K - 3$.

### 2.4 `H011-c`: Root-`1` Primitive De Bruijn Uniformity, Analytic Root Shift & Unit-Ensemble Contrast

![H011-c De Bruijn Primitive vs Root Shift](figures/fig3_debruijn_prim_vs_root_shift.png)

![H011-c Root Collision Density Contrast](figures/fig4_root_contrast_ensemble.png)

1. **Primitive vs. Padded & Barrier Nulls ($V = 2s$, $s = 48..60$):**
   - Across `s = 48..60`, `N_prim(s, 2s; 1) mod 32` (`4,194` to `134,722` primitive leaves) yields **median $`\chi^2_{32}`$ = `12.04`** (`min = 5.71` at `s = 50`, `max = 17.80` at `s = 49`; zero values above `30`) and `s = 52..60` **mean $`\mathrm{TV}_{32} = 0.0070`$** (`0.0034` at `s = 60`).
   - By contrast, comparing padded `N_mod(s, 2s; 1)` against uniform gives median $`\chi^2_{32} = 33.05`$ (`60.61` at `s = 48`), comparing `N_prim` against the unconditioned `(s, 2s)` marginal gives $`\chi^2_{32} = 80.68`$ at `s = 60`, and comparing `N_prim` against the `1,000,000`-sample $D_u < 2^V$ barrier null (`pass_frac = 0.2920–0.2945`) gives $`\chi^2_{32} = 40.7`$ (`s = 48`), `188.3` (`s = 54`), and `790.4` (`s = 60`; the barrier null itself differs sharply from uniform with `chi2_barrier_vs_unif = 1,634.5` at `s = 60`). Meanwhile `N_mod(s, 2s; 1) / unit_exp` stays inside `[0.2743, 0.3162]`.

2. **Off-Center Root-Overhead Shift ($V/s \in [2.20, 2.50]$, $s = 20..30$):**

| Slice `(s, V)` | `V / s` | `N_prim` | $`\chi^2_{32}`$ vs. Uncond `(s, V)` | $`\chi^2_{32}`$ vs. Analytic $d=1$ | $`\chi^2_{32}`$ vs. Analytic $d=2$ | $d=2$ $`\chi^2`$ Reduction |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `(20, 48)` | `2.40` | `507` | `30.27` | `15.68` | `9.50` | **`68.6%`** |
| `(20, 50)` | `2.50` | `1,587` | `53.61` | `22.33` | `12.24` | **`77.2%`** |
| `(22, 52)` | `2.36` | `828` | `50.57` | `28.08` | `18.47` | **`63.5%`** |
| `(24, 56)` | `2.33` | `1,464` | `77.72` | `37.13` | `18.28` | **`76.5%`** |
| `(26, 60)` | `2.31` | `2,465` | `87.71` | `36.33` | `14.50` | **`83.5%`** |
| `(28, 64)` | `2.29` | `4,260` | `143.70` | `61.34` | `25.36` | **`82.4%`** |
| `(30, 66)` | `2.20` | `1,932` | `71.38` | `33.63` | `17.12` | **`76.0%`** |

3. **Root-Collision Density Contrast ($V = 2s$, $s = 16..30$, $M = 256$ SplitMix64 Units):**
   - `a = 1` stays strictly suppressed in `[0.0955x, 0.1787x]`; `a = -1` diverges exponentially from `10.03x` (`s = 16`) through `32.95x` (`s = 24`) to **`74.40x`** (`s = 30`); and the $M = 256$ random-unit ensemble mean tracks `1.00` within `[0.9540 +/- 0.0843, 1.1094 +/- 0.1000]` (`<= 1.10 SE`), while the median sits at `0.4774–0.7400` (`39.1%–50.8%` of draws `< 0.5x`), confirming `H010` `3`-adic intermittency inside fixed $V$ slices.

---

## 3. Exit-Gate Synthesis & Stage 4 Adversarial Critic Summary

`H011` cleanly quantifies the operational boundary of Tao's `2`-adic $\times$ `3`-adic obstruction at finite length $s$:
- **Why `2`-adic and `3`-adic coordinates decouple at scale:** Because $a_u \bmod 3^r$ reads only the root prefix `u.take r` while $m_u \bmod 2^K$ reads only the leaf suffix of sum $\ge K - 1$, any fixed `(s, V)` slice with $r + K - 1 \le s$ communicates solely through the scalar sum constraint $\sum u_i = V$, driving $`\mathrm{TV}_{\mathrm{indep}} = \Theta(1/s)`$ (`slope ~ -1.15`).
- **Where the obstruction concentrates:** Genuine `2D` coupling spikes only in the overlap zone $r + K - 1 > s$, while `3`-adic collision counts exhibit extreme Archimedean/intermittency asymmetry (`a = 1` depleted to `0.10x–0.32x` vs. `a = -1` exploding to `74.4x` at `s = 30`). This closes the inverse-word duality line cleanly without circular heuristics and motivates pivoting toward generalized affine maps (`3n + c`, `5n + 1`) or Phase 4 open problems.

**Stage 4 `adversarial-critic` (`Model: "pro"`) Audit Summary:** Returned `4 BLOCKER`, `3 MAJOR`, and `7 MINOR` items across docs, Python, Rust, and Lean 4; all `14/14` were resolved and re-verified (`HYPOTHESIS.md` Theorem 2(4) corrected from "frozen top digit" to constant terminal additive term + prefix-determined shell `s` rebound; Theorem 2(2) updated to `0 <= t <= s`; all MathJax Rules 1, 2, 5, 6 violations fixed; Rust `U256::lt_pow2(0)`, `h011a` `u32` guard, `mitm_count_mod3s` `v <= 90` guard, brute-force prior verification at `(10, 16)`, Python brute-force prior & `h010_shell_delta_l_float` checks, and expanded `--verify-rust` parity across `Delta_L_pi` and all 5 `(r, K)` pairs).
