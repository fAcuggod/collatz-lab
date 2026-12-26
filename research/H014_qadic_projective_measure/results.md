# H014 Results — Analytic Measure Theory of Projective `q`-Adic Syracuse Limits: `q >= 5` Mutual Singularity, Hausdorff Dimension & Universal `d_q`-Orthogonal Fourier Shells

- **Status:** `CLOSED` *(Pruned after Stage 0b multi-portal prior-art audit to exclude `q = 3` `L^p` / `L^2` divergence subsumed by N. El Jaouhari Nov 2026; Track 1 `PROVEN` in `Mathlib4 v4.37.1` across `3` modules; `H014-b (b1)` `REFUTED` at `q = 7` / `INCONCLUSIVE` at `q = 5`, `(b2)` `SUPPORTED_EMPIRICALLY`; `H014-c (c1)` `SUPPORTED_EMPIRICALLY` at `q = 5, 7` / `INCONCLUSIVE` at `q = 3`, `(c2)` `SUPPORTED_EMPIRICALLY` at `q = 5` / `INCONCLUSIVE` at `q = 3, 7`)*
- **Specification:** [HYPOTHESIS.md](HYPOTHESIS.md)
- **Prior-Art Scope Attribution:**
  - **`q = 3` Integrability Excluded (El Jaouhari, 11 Nov 2026):** N. El Jaouhari (Zenodo [`10.5281/zenodo.24143728`](https://doi.org/10.5281/zenodo.24143728), [`neljaouh/uniform-syracuse-atoms-lean`](https://github.com/neljaouh/uniform-syracuse-atoms-lean)) already proved strictly stronger `q = 3` results in Lean 4 + `Mathlib4` (`MemLp f q unitHaar <-> q < 2`, $`\pi_\infty^{(3)} \ll \mu_3`$, and $`f \log f \in L^1`$). Accordingly, `H014` excludes `q = 3` $L^2$ divergence and $L^p$ moment sub-hypotheses, retaining `q = 3` solely as the critical baseline for `Lemma A3` / `H014-c`.
  - **`q >= 5` Singularity Preprint Attribution (Chronopoulos, 10 Aug 2026):** Pure mutual singularity vs. Haar and similarity dimension $`\dim_S = H(\nu_2) / \log q = 2 / \log_2 q`$ for generalized `(q, 2)` maps ($q \ge 5$) were proved in preprint (unformalized, no Lean) by A. D. Chronopoulos (Preprints.org [`10.20944/preprints202608.0627.v1`](https://doi.org/10.20944/preprints202608.0627.v1)). `Theorem A1` contributes the **first Lean 4 + `Mathlib4` formalization** (covering both prime and composite odd $q \ge 5$) with an explicit Borel full-measure covering set certifying Hausdorff dimension $`\dim_H(S) \le 2 / \log_2 q < 1`$.
  - **Novel Core (`Lemma A3`):** Universal `L_r >= (q/3)^r` cross-identity, exact Fourier functional equation on $`\mathbb{Z}[1/q]/\mathbb{Z}`$, Parseval shell decomposition, $`d_q = \mathrm{ord}_q(2)`$-orthogonality vanishing & $`S_{r-1}`$ Neumann reduction, sharp defect bound $`\lvert \varepsilon_r(q) \rvert \le 2 / (2^{d_q} - 1)`$, and unconditional exponential shell growth $`\Delta L_r \ge (25/21)\,\Delta L_{r-1}`$ (`[NO PRIOR PROOF FOUND IN CHECKED VENUES]` across `arXiv`, `HAL`, `OSF`, `ResearchGate`, `Zenodo`, `Preprints.org`, `rStation`, `Lean4Human`, and GitHub Lean repositories).
- **Artifacts:**
  - Exact Python Oracle, Parity Auditor & Plotter: [experiment.py](experiment.py) | [test_experiment.py](test_experiment.py) | [results_summary.json](results_summary.json)
  - Zero-Dependency Rust `h014-adic-measure` Engine: [lib.rs](../../native/crates/h014-adic-measure/src/lib.rs) | [math.rs](../../native/crates/h014-adic-measure/src/math.rs) | [spine.rs](../../native/crates/h014-adic-measure/src/spine.rs) | [fft.rs](../../native/crates/h014-adic-measure/src/fft.rs) | [json.rs](../../native/crates/h014-adic-measure/src/json.rs) | [main.rs](../../native/crates/h014-adic-measure/src/main.rs) | [native_results.json](native_results.json)
  - Phase 2 Lean 4 (`Mathlib4 v4.37.1`) Formalization: [H014ZAdicCore.lean](../../formal_mathlib/CollatzAnalytic/H014ZAdicCore.lean) | [H014ProjectiveSingularity.lean](../../formal_mathlib/CollatzAnalytic/H014ProjectiveSingularity.lean) | [H014FourierShells.lean](../../formal_mathlib/CollatzAnalytic/H014FourierShells.lean) | [CollatzAnalytic.lean](../../formal_mathlib/CollatzAnalytic.lean)
  - Figures: [fig1_h014b_renyi_spectrum.png](figures/fig1_h014b_renyi_spectrum.png) | [fig2_h014c_fourier_shells.png](figures/fig2_h014c_fourier_shells.png)

---

## Executive Verdict Summary

| Track / Sub-Hypothesis | Verdict | Tag | Core Finding |
| :--- | :--- | :--- | :--- |
| **Track 1 — Theorem A1 & Lemma A3 (`Mathlib4 v4.37.1`)** | **`PROVEN`** | `[PROVEN]` | `3` Lean 4 modules (`5,474` lines, `65` public theorems, `182` public + `11` private = `193` lemmas, `258` proved declarations total; `6375` Lake jobs, `0` errors, `0` warnings, `0 sorry`, all `65/65` public theorems strictly `[propext, Classical.choice, Quot.sound]`; `formal/` `Init`-only `v4.36.0` untouched). Exact `Fraction` parity `diff = 0` on prime and composite odd $`q \in \{3, 5, 7, 9\}`$ (`A1` & `A3` cross-identity) plus IEEE `f64` verification of `A3` across $`q \in \{3, 5, 7, 9, 15\}`$ (`<= 3.55e-15`). |
| **`H014-b` — `(b1)` Coding-Collision Gap & `(b2)` Rényi Spectrum (`q = 5: r <= 12`, `q = 7: r <= 10`)** | **`(b1)` `REFUTED` (`q = 7`) / `INCONCLUSIVE` (`q = 5`); `(b2)` `SUPPORTED_EMPIRICALLY`** | `[EMPIRICAL]` | **Key empirical reversal in `(b1)`:** At `q = 7`, $`\lambda_r`$ climbs (`0.639 -> 0.686`) and **both** the geometric lower tail (`0.002172`, `83.9%` of `g_obs = 0.002590`, leaving `4.18e-4 <= 5e-4`) and midpoint-corrected algebraic tail (`0.003800`, `R^2 = 0.99950`) unanimously refute a strict gap; at `q = 5`, $`\lambda_r`$ dips then rises (`0.863 -> 0.842 -> 0.853 -> 0.861`, `tail_geo = 0.012232 < g_obs = 0.018005`, `beta_alg = 0.6687 < 1`, `INCONCLUSIVE`), jointly pointing toward **sharpness** of Theorem A1 ($`\dim_H(\pi_\infty^{(q)}) = D_1(q) = 2 / \log_2 q`$). In `(b2)`, full Rényi spectra are strictly multifractal (`d_0 = 1 > ... > d_2`) with `d_1 - d_2 = 0.16085` (`q = 5`) and `0.14526` (`q = 7`) and `H012` $`d_2 = \log_q 3`$ consistency (`1.09e-4`, `1.03e-5`). |
| **`H014-c` — `(c1)` Phase Decorrelation & `(c2)` Finite-Window Fourier Shell Decay (`q = 5, 7` vs. `q = 3` baseline)** | **`(c1)` `SUPPORTED_EMPIRICALLY` (`q = 5, 7`) / `INCONCLUSIVE` (`q = 3`); `(c2)` `SUPPORTED_EMPIRICALLY` (`q = 5`) / `INCONCLUSIVE` (`q = 3, 7`)** | `[EMPIRICAL]` | Lemma A3 $`S_{r-1}`$ Neumann parity holds to `7.63e-16` (`q = 5, r <= 12`), `2.56e-16` (`q = 7, r <= 10`), and `4.52e-15` (`q = 3` baseline, `r <= 17`). Supercritical `q = 5, 7` decorrelate rapidly ($`\theta_5 = 0.4640`$, $`\theta_7 = 0.3665`$, $`\lvert \varepsilon_r \rvert \sim 2.4 \times 10^{-6}`$), whereas critical `q = 3` decays slowly ($`\theta_3 = 0.9046`$, dropping below `1e-3` at `r = 17, 18`). In `(c2)`, $`M_\infty(q, r)`$ decreases monotonically on all three families (`q = 5 r = 11: 0.08508`, `beta = 0.8803`, localization `45.83x`; `q = 7 r = 9: 0.16307`, `beta = 0.8902`, `23.97x`; `q = 3` baseline `r = 16: 0.01441`, `beta = 0.8527`, `112.43x`). |

---

## 1. Track 1 (`[PROVEN]`): `Mathlib4 v4.37.1` Formalization & Exact Parity

### 1.1 Lean 4 Formalization Audit (`formal_mathlib/CollatzAnalytic/`)

- **Build & Hygiene:** `~/.elan/bin/lake --dir formal_mathlib build` succeeded (`6375` jobs, `0` errors, `0` warnings; `Lean v4.37.1`, `Mathlib4 v4.37.1`). `git status -s formal/` confirms `formal/` (`Init`-only `v4.36.0`) is `100%` untouched.
- **Forbidden-Axiom Sweep:** Static regex grep for `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, and `admit` across all three `H014*.lean` modules returned `0` matches. Independent `#print axioms` verification across all **`65/65` public theorems** reported strictly `[propext, Classical.choice, Quot.sound]`. (The `193` helper lemmas comprise `182` public and `11` private lemmas inside `H014FourierShells.lean`.)

| Module | Lines | Public Theorems | Lemmas | Core Formalized Results |
| :--- | :---: | :---: | :---: | :--- |
| [H014ZAdicCore.lean](../../formal_mathlib/CollatzAnalytic/H014ZAdicCore.lean) | `1,186` | `19` | `80` | Projective ring `ZAdic q` ($\forall$ odd $q \ge 3$, prime or composite), `inv2`, `toDigits` / `ofDigits`, ultrametric `IsUltrametricDist`, `CompactSpace` / `BorelSpace`, `ediam_cylinder_le`, Haar `haarZAdic` via `Measure.infinitePi`, `measurePreserving_spine`, `haarZAdic_map_psi`, `haarZAdic_map_two_psi`. |
| [H014ProjectiveSingularity.lean](../../formal_mathlib/CollatzAnalytic/H014ProjectiveSingularity.lean) | `1,981` | `19` | `52` | **Theorem A1:** `geomPMF_mean`, `geomPMF_var`, `Phi_hasSum`, `piInf_stationary`, `syracuseFixedPoint_unique` ($\forall$ odd $q \ge 3$), `piFin_three_eq_piH010` bridge to `H013`, `card_typicalPrefixes_le`, `geomProd_chebyshev` on $`r_n = (n + 1)^2`$, `piInf_mutuallySingular_haar` ($`\pi_\infty^{(q)} \perp \mu_q`$, formalizing Chronopoulos Aug 2026), `exists_full_measure_dimH_le` ($`\dim_H(S) \le 2 / \log_2 q < 1`$), `dimH_bound_five` (`< 0.86136`), `dimH_bound_seven` (`< 0.71242`). |
| [H014FourierShells.lean](../../formal_mathlib/CollatzAnalytic/H014FourierShells.lean) | `2,307` | `27` | `61` | **Lemma A3:** `fLevel_recurrence`, `L_energy_cross_identity`, `L_energy_ge_pow_third` ($`L_r \ge (q/3)^r`$), `phiQ_compat`, `fourier_functional_eq`, `parseval_L_energy`, `parseval_shell_deltaL`, `shell_bounds_triangle_one`, `shell_bounds_triangle`, `deltaL_pos`, `shellIP_eq_zero_of_not_dvd_ord`, `shellIP_eq_prev_shell_of_dvd_ord`, `shell_neumann_expansion`, `abs_epsDefect_le`, `shell_bounds_sharp`, `shell_bounds_three` (`[1/3, 5/3]`), `shell_bounds_five` (`[13/9, 17/9]`), `shell_bounds_seven` (`[5/3, 3]`), `shell_exponential_growth_ge_five` ($\ge 25/21$), `renyi2_upper_bound_ge_five` ($`D_2 \le \log_2 3 / \log_2 q`$). |
| **Total (`H014` Phase 2)** | **`5,474`** | **`65`** | **`193`** | **`258` proved declarations (`0` errors, `0` warnings, `0 sorry`).** |

### 1.2 Exact Python Oracle Verification & Rust Bit-Parity

- **Python Unit Tests (`test_experiment.py`):** `7/7` tests passed (`0.139 s`), confirming `diff = 0` exact `Fraction` equality between orbit solving and `(T_r)^r` matrix power (`q = 3, 5, 7, 9`), exact `Fraction` universal cross-identity and $`L_r \ge (q/3)^r`$ (`diff = 0`), subset-injection cardinality `C(M, r) <= 2^M`, Fourier functional equation (`< 1e-13`), $`d_q`$-orthogonality vanishing (`< 1e-13`), and sharpened shell bounds across `q in {3, 5, 7, 9, 15}`.
- **Rust Bit-Parity (`experiment.py --verify-rust`):** Comparing Python `f64` oracle against Rust `h014-adic-measure` across overlapping ranges (`q = 5: r <= 5`, `q = 7: r <= 4` for `H014-b`; `q = 3: r <= 8`, `q = 5: r <= 5`, `q = 7: r <= 4` for `H014-c`):
  - `h014b_max_err = 8.882e-16`
  - `h014c_max_err = 7.105e-15`
  - **`overall_max_err = 7.105e-15`** (`< 1e-12` requirement by `> 140x`).

---

## 2. Track 2 (`[EMPIRICAL]`): Quantitative Findings & Hardware Performance

### 2.1 Native Rust Engine Benchmarks (`native/crates/h014-adic-measure`)

- **Configuration:** `native/target/release/h014-adic-measure --threads 8 --out research/H014_qadic_projective_measure/native_results.json` (`#![forbid(unsafe_code)]`, `std` + `collatz-core` only; `10/10` crate tests, `87/87` release workspace tests, `0` clippy warnings on `h014-adic-measure` with `--all-targets --no-deps -- -D warnings`).
- **Measured Footprint:** Total wall-clock **`46,132.0 ms`** (`46.13 s`: `h014b = 3,311.8 ms`, `h014c = 42,820.2 ms` including lightweight `q = 3` spatial $\Delta L_r$ baseline + radix-`q` FFT across `q = 3, 5, 7`); estimated peak vector allocation **`1,313.68 MiB`**; OS peak RSS (`VmHWM`) **`1,334.69 MiB`** (`1.303 GiB`, `32.6%` of the `4 GiB` cap); `max mass_err = 0.000e0` across all levels.

### 2.2 `H014-b`: Dual-Tail Coding-Collision Gap & Full Rényi Spectrum (`q = 5, 7`)

![H014-b Differential Renyi Spectrum and Coding-Collision Gap](figures/fig1_h014b_renyi_spectrum.png)

- **`(b1)` Dual-Tail Extrapolation of $`g_{\mathrm{obs}}(q) = 2 / \log_2 q - d_1(q, r_{\max})`$:**

| `q` | $`r_{\max}`$ | $`2 / \log_2 q`$ | $`d_1(q, r_{\max})`$ | $`g_{\mathrm{obs}}`$ | Top-4 $`\lambda_r`$ | $`\mathrm{tail}_{\mathrm{geo}}`$ | $`\beta_{\mathrm{alg}}`$ (`R^2`) | $`\mathrm{tail}_{\mathrm{alg}}`$ *(midpt)* | Geo / Alg Gap | `(b1)` Verdict |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `5` | `12` | `0.861353` | `0.843348` | `0.018005` | `0.863, 0.842, 0.853, 0.861` | `0.012232` | `0.6687` (`0.99986`) | `0.034561` | `+0.005773` / `-0.016556` | **`INCONCLUSIVE`** |
| `7` | `10` | `0.712414` | `0.709824` | `0.002590` | `0.639, 0.649, 0.676, 0.686` | `0.002172` | `2.3562` (`0.99950`) | `0.003800` | `+0.000418` / `-0.001210` | **`REFUTED`** |

- **Scientific Interpretation of `(b1)`:** At `q = 7`, $`\lambda_r`$ climbs steadily (`0.639 -> 0.686`), and **both** the conservative geometric lower-bound tail (`0.002172`, `83.9%` of `g_obs`, leaving `+4.18e-4 <= 5e-4`) and the midpoint-corrected algebraic tail (`0.003800`, `R^2 = 0.99950`) unanimously refute a persistent strict gap under `(b1)` (the negative algebraic extrapolation `-0.001210` is a pure power-law overshoot — local $`\beta(r)`$ accelerates `1.80 -> 2.57` — and does not imply $`d_1 > 2 / \log_2 7`$, which is barred by the Data Processing Inequality). At `q = 5`, $`\lambda_r`$ dips at `r = 10` before climbing (`0.863 -> 0.842 -> 0.853 -> 0.861`), `tail_geo = 0.012232 < g_obs = 0.018005` (`67.9%` of `g_obs`), and the algebraic exponent `beta_alg = 0.6687 < 1` routes `(b1)` to `INCONCLUSIVE`. Together, these results indicate that the finite-`r` offset observed in `H012` is a finite-level transient and point toward **exact sharpness** of Theorem A1 ($`\dim_H(\pi_\infty^{(q)}) = D_1(q) = 2 / \log_2 q`$).
- **`(b2)` Full Differential Rényi Spectrum $`d_\alpha(q, r_{\max})`$ (`SUPPORTED_EMPIRICALLY`):**

| `q` | $`r_{\max}`$ | $`d_0`$ | $`d_{0.25}`$ | $`d_{0.5}`$ | $`d_{0.75}`$ | $`d_1`$ | $`d_{1.25}`$ | $`d_{1.5}`$ | $`d_{1.75}`$ | $`d_2`$ | $`\log_q 3`$ (`H012` err) | $`d_1 - d_2`$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `5` | `12` | `1.00000` | `0.97452` | `0.93981` | `0.89487` | `0.84335` | `0.79274` | `0.74866` | `0.71228` | `0.68250` | `0.68261` (`1.09e-4`) | `0.16085` |
| `7` | `10` | `1.00000` | `0.93336` | `0.85375` | `0.77530` | `0.70982` | `0.65915` | `0.62010` | `0.58936` | `0.56456` | `0.56458` (`1.03e-5`) | `0.14526` |

### 2.3 `H014-c`: Phase-Correlation Defect & Finite-Window Fourier Shell Decay (`q = 5, 7` vs. `q = 3` Baseline)

![H014-c Phase-Correlation Defect and Fourier Shell Supremum](figures/fig2_h014c_fourier_shells.png)

| `q` | Spatial `r` | FFT `r` | Neumann Parity `r` | Max Parity Err | $`\theta_q`$ | Target $`\lvert \varepsilon_r \rvert`$ | `(c1)` Verdict | $`M_\infty(r_{\max})`$ | Parseval `RMS` | $`R_r`$ | $`\beta_q`$ | $`\kappa_q`$ | `(c2)` Verdict |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `5` | `1..12` | `1..11` | `2..12` | `7.63e-16` | `0.4640` | `r=10: 3.22e-5` *(r=12: `2.38e-6`)* | **`SUPPORTED_EMPIRICALLY`** | `0.08508` | `1.86e-3` | `45.83` | `0.8803` | `1.0603` | **`SUPPORTED_EMPIRICALLY`** |
| `7` | `1..10` | `1..9` | `2..10` | `2.56e-16` | `0.3665` | `r=8: 2.03e-5` *(r=10: `3.00e-6`)* | **`SUPPORTED_EMPIRICALLY`** | `0.16307` | `6.80e-3` | `23.97` | `0.8902` | `0.7161` | **`INCONCLUSIVE`** |
| `3` *(baseline)* | `1..18` | `1..16` | `2..17` | `4.52e-15` | `0.9046` | `r=14: 1.36e-3` *(r=18: `8.76e-4`)* | **`INCONCLUSIVE`** | `0.01441` | `1.28e-4` | `112.43` | `0.8527` | `2.1333` | **`INCONCLUSIVE`** |

- **Critical vs. Supercritical Dichotomy in `(c1)` & `(c2)`:** Lemma A3's $`S_{r-1}`$ Neumann reduction matches the spatial shell ratio to `<= 4.52e-15` across every checked level. In supercritical `q = 5, 7`, phase correlations collapse rapidly ($`\theta_5 = 0.4640`$, noting a sign-change zero crossing at `r = 9` with `R^2 = 0.8609` while top ratios `r = 10..12` are `0.333, 0.222`; $`\theta_7 = 0.3665`$), explaining the crisp lock-in of `H012`'s `q / 3` growth factor (`< 3e-6` defect by `r = 12 / 10`). At critical `q = 3`, $`\varepsilon_r(3)`$ decays much more slowly ($`\theta_3 = 0.9046`$, crossing `1e-3` at `r = 17, 18`). In `(c2)`, recall that for `q = 3` the asymptotic Rajchman property ($`M_\infty(3, r) \ll_A r^{-A} \to 0`$) is **already `[PROVEN]` by Tao (2022, Prop. 1.17)** (with tilted `3`-adic polynomial decay formalized by Ali, Nov 2026); our `q = 3` finite-window check (`r <= 16`) serves solely as a critical reference, whereas `q = 5, 7` remain `[OPEN]` asymptotically and exhibit strictly monotone finite-window decay over their top `4` FFT shells (`SUPPORTED_EMPIRICALLY` at `q = 5`, `INCONCLUSIVE` at `q = 7`). Growing localization ratios $`R_r = M_\infty / \mathrm{RMS}`$ (`45.83x` at `q = 5`, `23.97x` at `q = 7`, `112.43x` at `q = 3`) show Fourier energy concentrating progressively above the $`O(1) \cdot 3^{-r/2}`$ Parseval RMS scaling (`rms / 3^{-r/2} = 0.7813, 0.9543, 0.8408` for `q = 5, 7, 3`).

---

## 3. Research Queue & Scientific Takeaways

- **What `H014` Established Unconditionally (`[PROVEN]`):** For every odd $q \ge 5$ (prime or composite), `H014` delivers the first machine-checked Lean 4 + `Mathlib4` proof that $`\pi_\infty^{(q)}`$ is purely singular to Haar measure with explicit Hausdorff dimension bound $`\dim_H(S) \le 2 / \log_2 q < 1`$ (formalizing and sharpening Chronopoulos, Aug 2026); and for every odd $q \ge 3$, novel `Lemma A3` establishes exact $`d_q = \mathrm{ord}_q(2)`$-orthogonality governing Fourier shell energy growth, pinning $`\lvert \varepsilon_r(q) \rvert \le 2 / (2^{d_q} - 1)`$, unconditional exponential shell growth $`\Delta L_r \ge (25/21)\,\Delta L_{r-1}`$ ($q \ge 5$), and $`D_2(q, r) \le \log_2 3 / \log_2 q`$.
- **Queued Low-Saturation `q >= 5` Frontier (`H015` — Rumbo X, `[OPEN]`):**
  1. **Exact Hausdorff dimension sharpness (`q >= 5`):** Proving the matching lower bound $`\dim_H(\pi_\infty^{(q)}) \ge 2 / \log_2 q`$ motivated by `H014-b (b1)`'s refutation of a strict coding-collision gap at `q = 7`.
  2. **Asymptotic Rajchman / Fourier shell decay (`q >= 5`):** Proving $`M_\infty(q, r) \to 0`$ for odd $q \ge 5$ (extending beyond the `q = 3` literature of Tao 2022 and Ali Nov 2026 via `Lemma A3`'s functional equation).

---

## 4. Stage 4 Adversarial Audit & Post-Audit Scope Pruning

The Stage 4 adversarial audit (`adversarial-critic`, `Model: "pro"`) verified `0 BLOCKERs`, confirmed anti-vacuity and `[propext, Classical.choice, Quot.sound]`, verified `#![forbid(unsafe_code)]` / zero-dependency Rust parity, and resolved `2 MAJOR` and `6 MINOR` items (adding `_ols_fit` `R^2 >= 0.95` + midpoint-corrected `tail_alg` guards in `evaluate_h014b_for_q`, separating exact `Fraction` `q in {3, 5, 7, 9}` from IEEE `f64` `q in {3, 5, 7, 9, 15}`, clarifying `q = 5` `lambda_r` dip and `q = 7` power-law overshoot, and documenting Tao 2022 Prop. 1.17 + `O(1)` RMS prefactors).

Following the subsequent multi-portal Stage 0b upgrade (`arXiv/HAL/OSF/RG`, `Zenodo/Preprints.org`, `rStation/Lean4Human/r/Collatz`, `GitHub` code search), `H014` was pruned to remove all `q = 3` $L^p$ / $L^2$ divergence material (`H014L2Divergence.lean` and `H014-a`, subsumed by El Jaouhari, 11 Nov 2026), add explicit preprint attribution to Chronopoulos (10 Aug 2026) on `Theorem A1`, and re-verify the pruned Lean (`65/65` `#print axioms`, `6375` Lake jobs), Rust (`87/87` release workspace tests, `0` clippy warnings on `h014-adic-measure`), and Python (`7/7` unit tests, `overall_max_err = 7.105e-15`) deliverables cleanly.
