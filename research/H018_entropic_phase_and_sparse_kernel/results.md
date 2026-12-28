# H018 Results — Universal Entropic Phase Diagram, Dark-Band Singularity, Concrete-Kernel $`D_{\mathrm{KL}}`$-Vise Obstruction, and Tilted `SelectedPrefixesQ` Smoothing for Non-Wieferich Primes $q \ge 5$

- **Status:** `CLOSED` *(Track 1 `PROVEN` in `Mathlib4 v4.37.1` — `2` Lean 4 modules totaling `4,785` lines, `36` public theorems + `97` public lemmas = `133` proved public declarations, `6,457` Lake jobs, `0` errors, `0` warnings, `0` `sorry`, `133/133` `#print axioms` strictly inside `[propext, Classical.choice, Quot.sound]`; Track 2 `H018-a` single-sum fiber-kernel proxy `SPARSE_KERNEL_SUPPORTED` in `13/16` multi-point sweeps inside the entropy-excess window — `10/10` `sub75` and `3/6` `crit`, with `prefix_balanced` keeping `K_true < 1.0` across all `6/6` `prefix_balanced` `m = 0` sweeps (`36/36` points; `11/12` across all `m = 0` sweeps) and beating `K_Concrete` by up to `5.6e10x`, while `3/16` small-`d` `crit` sweeps raise `EXPONENTIAL_GROWTH_FLAG` with correlated Syracuse spikes above i.i.d. Poisson tails in `fixed_sum` that `prefix_balanced` suppresses to near-Poisson levels; `H018-b` `16/16` exact separation across `rho = rho_H(q)` with `8/8` `L1_DECAY_OBSERVED` in `sub75`/`crit` and `8/8` `DARK_BAND_COLLAPSE_OBSERVED` in `dark`/`super_drift`)*
- **Specification:** [HYPOTHESIS.md](HYPOTHESIS.md)
- **Prior-Art Non-Duplication Boundary (`2026-12-28`):**
  - Stage 0b four-portal-family sweep (`arXiv`/`HAL`/`OSF`/`ResearchGate`, `Zenodo`/`Preprints.org`, `rStation`/`Lean4Human`/`r/Collatz`, and `GitHub`) plus coordinator `gh api` Tier-0 code audits confirmed **`[OPEN / NO PRIOR PROOF FOUND IN CHECKED VENUES: arXiv, HAL, OSF, ResearchGate, Zenodo, Preprints.org, rStation, Lean4Human, r/Collatz, GitHub]`** for (i) the universal 4-threshold entropic phase diagram ($q > 4$), (ii) dark-band mutual singularity and unconditional refutation of fine-scale $L^1$ mixing and `CoreWitnessQ` across $`(\rho_H(q), \log 2 / \log q)`$, (iii) the exact $`D_{\mathrm{KL}}`$-vise obstruction ruling out `ConcreteKernel` for all $q \ge 5$, and (iv) the tilted $q \ge 5$ `SelectedPrefixesQ` $\to$ `CoreWitnessQ` smoothing reduction.
  - Explicitly distinguished and not duplicated: `q = 3` works (`neljaouh/uniform-syracuse-atoms-lean` `SHA e4a195f873`, `Abd0r/syracuse-tilted-fourier-decay` `SHA 1f23e11f3b`, `anotb/collatz-density` `SHA 39759688d4`) and Tier-0 unverified `EvanOman/collatz-lean` `Wave 252` (`SHA 7817f37928`, biased Fourier decay only; zero dark-band singularity, zero `ConcreteKernel` obstruction, zero `SelectedPrefixesQ`/`CoreWitnessQ`, zero $q \ge 5$ KL convergence; Tier-2 cloud audit gate logged for `H019`). Rumbo A ($`L^2(\mathbb{Z}_q)`$ multi-step intra-shell $`S_{r-2}`$ cancellation for $q \ge 7$) remains cleanly separated.
- **Artifacts:**
  - Exact Python Oracle, Parity Auditor & Plotter: [experiment.py](experiment.py) | [test_experiment.py](test_experiment.py) | [results_summary.json](results_summary.json)
  - Dedicated Zero-Dependency Rust Engine (`h018-sparse-kernel`): [lib.rs](../../native/crates/h018-sparse-kernel/src/lib.rs) | [math.rs](../../native/crates/h018-sparse-kernel/src/math.rs) | [sparse_kernel.rs](../../native/crates/h018-sparse-kernel/src/sparse_kernel.rs) | [dark_band.rs](../../native/crates/h018-sparse-kernel/src/dark_band.rs) | [json.rs](../../native/crates/h018-sparse-kernel/src/json.rs) | [main.rs](../../native/crates/h018-sparse-kernel/src/main.rs) | [native_results.json](native_results.json)
  - Phase 2 Lean 4 (`Mathlib4 v4.37.1`) Formalization: [H018EntropicPhaseAndDarkBand.lean](../../formal_mathlib/CollatzAnalytic/H018EntropicPhaseAndDarkBand.lean) | [H018SparseWordKernelAndCoreWitness.lean](../../formal_mathlib/CollatzAnalytic/H018SparseWordKernelAndCoreWitness.lean) | [CollatzAnalytic.lean](../../formal_mathlib/CollatzAnalytic.lean)
  - Figures: [fig1_h018_phase_diagram_and_dark_band.png](figures/fig1_h018_phase_diagram_and_dark_band.png) | [fig2_h018_sparse_kernel_vs_concrete_vise.png](figures/fig2_h018_sparse_kernel_vs_concrete_vise.png)

---

## Executive Verdict Summary

| Track / Sub-Hypothesis | Verdict | Tag | Core Finding |
| :--- | :--- | :--- | :--- |
| **Track 1 — Pillars `D1`, `D2`, `D3`, and `B4-R`** | **`PROVEN`** | `[PROVEN]` | `2` Lean 4 modules (`4,785` lines, `36` public theorems + `97` public lemmas = `133` proved public declarations; `6,457` Lake jobs, `0` errors, `0` warnings, `0` `sorry`, `133/133` `#print axioms` strictly inside `[propext, Classical.choice, Quot.sound]`; `formal/`, `src/collatz_lab/`, and `h013`–`h017` crates untouched). Proves unconditionally (i) the universal 4-threshold entropic chain $`1/q < \rho_{\mathrm{crit}}(q) < \rho_H(q) < \log 2 / \log q < 1/2`$ for all real $q > 4$ with $`H(\mathrm{Geom}(\rho)) \to +\infty`$ as $\rho \to 0^{+}$ and $`H(\mathrm{Geom}(\rho_{\mathrm{crit}}(q))) - \log q \to 1`$, (ii) dark-band mutual singularity $`\pi_\infty^{(q, \rho)} \perp \mu_q`$ (`dimH <= H/log q < 1`) refuting both projective $L^1$ mixing and `CoreWitnessQ` across $`(\rho_H(q), \log 2 / \log q)`$, (iii) universal divergence of El Jaouhari's `ConcreteKernel` against any sub-exponential mixing envelope for all $q \ge 5$, and (iv) the exact `ZMod` Syracuse word-smoothing engine `SparseWordKernelQ` + `L1MixingQ` ($A > \kappa$) $\implies$ `CoreWitnessQ` $\implies$ $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$. |
| **`H018-a` — Single-Sum Balanced-Word Kernel Proxy vs. `ConcreteKernel` Vise** | **`SPARSE_KERNEL_SUPPORTED` (`13/16` multi-point sweeps); `EXPONENTIAL_GROWTH_FLAG` (`3/16`); `SINGLE_POINT_IN_WINDOW` (`6` small `m = 1` sweeps)** | `[EMPIRICAL]` | Exact `u128` + `f64` DP across `132` single-sum (`A = round(d/rho)`) `(q, regime, mode, d, m)` configurations (`q = 5, 7, 11`; `sub75`/`crit`; `fixed_sum` vs. `prefix_balanced`) confirms that $`K_{\mathrm{Concrete}}`$ explodes exponentially (reaching `138.2` at `q = 7 crit d = 7`, `1.79e5` at `q = 11 crit d = 5`, and `5.78e8` at `q = 11 sub75 d = 5`), whereas the single-sum fiber kernel $`K_{\mathrm{true}}`$ stays `O(1)`: **`prefix_balanced` keeps $`K_{\mathrm{true}} < 1.0`$ in all `6/6` `prefix_balanced` `m = 0` sweeps (`36/36` points; `11/12` across all `m = 0` sweeps)** (`0.942` at `q = 5 crit d = 9`, `0.318` at `q = 7 crit d = 7`, `0.053` at `q = 11 crit d = 5`) and achieves top-`d` reductions of `1.8x–10.0x` in $`K_{\mathrm{true}}`$ and `3.9x–672x` in collision energy $`E_2`$ relative to `fixed_sum` (global minimums across all `d >= 2`: `1.0x` and `1.24x`). Note carefully that `H018-a` evaluates a single total-sum slice $S_d = A$, whereas Lean's `SparseWordKernelQ` sums over all typical sums in `selectedPrefixesQ` (`O(d^(3/5))` multi-`A` width; multi-`A` diagnostic queued for `H019`). |
| **`H018-b` — Dark-Band $L^1$ Mixing Phase Transition Across $\rho = \rho_H(q)$** | **`16/16` Exact Separation (`8/8` `L1_DECAY_OBSERVED` in `sub75`/`crit`; `8/8` `DARK_BAND_COLLAPSE_OBSERVED` in `dark`/`super_drift`)** | `[EMPIRICAL]` | Exact backward base-coset sweeps (`q = 5: r <= 12`, `q = 7: r <= 10`, `q = 11, 13: r <= 8`) cleanly separate the entropy-supercritical regime ($`H > \log q`$: tail log-slopes `[-0.3236, -0.0717]`, active support `90.8%–100.0%`) from the dark band and super-drift regime ($`H < \log q`$: tail log-slopes stalling in `[-0.0453, -0.0007]`, active support collapsing to `50.1%` at `q = 7 dark`, `24.5%` at `q = 7 super_drift`, and `8.4%` at `q = 13 super_drift`), directly matching Pillar `D2`'s proven no-go theorem (with explicit finite-window transient caveat near $\rho_H(5)$ where `H - log 5 = -0.0112`). |

---

## 1. Track 1 (`[PROVEN]`): `Mathlib4 v4.37.1` Formalization & Exact Parity

### 1.1 Lean 4 Formalization Audit (`formal_mathlib/CollatzAnalytic/H018*.lean`)

- **Build & Hygiene:** `~/.elan/bin/lake --dir formal_mathlib build` succeeded (`6,457` jobs, `0` errors, `0` warnings; `Lean v4.37.1`, `Mathlib4 v4.37.1`). `formal/` (`Init`-only `v4.36.0`), `src/collatz_lab/`, and native crates `h013`–`h017` remain `100%` untouched.
- **Forbidden-Axiom Sweep:** Regex grep for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, and `implemented_by` returned `0` matches across both modules. Independent `#print axioms` verification across all **`133/133` public theorems and lemmas** (`68` in Module 1 + `65` in Module 2) returned **`BAD = 0`**, strictly inside `[propext, Classical.choice, Quot.sound]`.

| Pillar & Module | Key Verified Declarations (`CollatzAnalytic.*`) | Exact Proven Statement |
| :--- | :--- | :--- |
| **Pillar `D1`** (`H018EntropicPhaseAndDarkBand.lean`, lines `1–547`) | `geomEntropy`, `binaryEntropy`, `geomKLHalf`, `geomEntropy_strictAntiOn`, `tendsto_geomEntropy_nhdsGT_zero`, `geomKLHalf_pos`, `rhoCrit_mul_geomEntropy_sub_log`, `log_lt_geomEntropy_rhoCrit`, `existsUnique_rhoH`, `rhoH`, `four_threshold_chain`, `tendsto_gammaCrit_atTop_zero`, `tendsto_geomEntropy_rhoCrit_sub_log` | Proves strict antitonicity of $`H(\mathrm{Geom}(\rho))`$ on $(0, 1)$, zero-tilt blow-up $`H(\mathrm{Geom}(\rho)) \to +\infty`$ as $\rho \to 0^{+}$, strict positivity of $`D_{\mathrm{KL}}(\mathrm{Geom}(\rho) \,\Vert\, \mathrm{Geom}(1/2))`$ for $\rho \ne 1/2$, the exact algebraic identity $`\rho_{\mathrm{crit}}(q)(H(\mathrm{Geom}(\rho_{\mathrm{crit}}(q))) - \log q) = \gamma_{\mathrm{crit}}(q)(\log 2 - \rho_{\mathrm{crit}}(q)\log q) > 0`$, the universal 4-threshold chain $`1/q < \rho_{\mathrm{crit}}(q) < \rho_H(q) < \log 2 / \log q < 1/2`$ for all real $q > 4$, and the asymptotic limit $`H(\mathrm{Geom}(\rho_{\mathrm{crit}}(q))) - \log q \to 1`$ as $q \to \infty$. |
| **Pillar `D2`** (`H018EntropicPhaseAndDarkBand.lean`, lines `548–2004`) | `geomPMFTilted`, `geomProdTilted`, `piInfTilted`, `piFinTilted`, `geomProdTilted_chebyshev`, `card_typicalPrefixes_le_tilted`, `piInfTilted_mutuallySingular_haar`, `exists_full_measure_tilted_dimH_le`, `piInfTilted_stationary`, `piFinTilted_recurrence`, `piFinTilted_eq_piTilted`, `piFinTilted_resQ_eq_rhoTilted`, `HasProjectiveL1MixingQ`, `not_l1Mixing_of_entropy_lt_log`, `not_coreWitnessQ_of_entropy_lt_log`, `dark_band_no_go` | Generalizes `H014` to arbitrary tilts $\rho \in (0, 1)$, proves Borel mutual singularity $`\pi_\infty^{(q, \rho)} \perp \mu_q`$ with full-measure set of Hausdorff dimension $`\le H(\mathrm{Geom}(\rho)) / \log q < 1`$ whenever $H(\mathrm{Geom}(\rho)) < \log q$, identifies all finite marginals with `H015`'s `piTilted` / `rhoTilted` / `tiltedDensity_q`, and proves unconditionally that **both** `HasProjectiveL1MixingQ` and `CoreWitnessQ` are **false** across the entire nonempty dark band $`(\rho_H(q), \log 2 / \log q)`$. |
| **Pillar `D3`** (`H018EntropicPhaseAndDarkBand.lean`, lines `2005–2285`) | `concreteKernelBound`, `concreteKernel_term1_log`, `concreteKernel_term2_log`, `concreteKernel_dkl_vise_divergence`, `subexp_poly_envelope`, `subexp_quasipoly_envelope` | Proves that for every integer $q \ge 5$, every $\rho \in (0, 1/2)$, every $B > 0$, any schedules $d_N, m_N \to \infty$ with $A_N / d_N \to 1/\rho$, and any sub-exponential mixing envelope $E(m)$ ($\log(1/E(m))/m \to 0$, including both polynomial $C m^{-p}$ and quasi-polynomial $C e^{-c(\log m)^2}$), $`K_{\mathrm{Concrete}}(q, \rho, B, d_N, m_N, A_N) \cdot E(m_N) \to +\infty`$. |
| **Pillar `B4-R`** (`H018SparseWordKernelAndCoreWitness.lean`, `2,500` lines, `65` proved decls) | `stepZMod`, `invStepZMod`, `stepZMod_eq_some_iff`, `piFinTilted_one_step_tsum`, `ringMeanQ_ringDensityQ`, `ringMeanQ_abs_diff_eq`, `wordStepZMod`, `familyTransportZMod_le_ringDensityQ`, `familyTransportZMod_concat`, `familyKernelMassZMod`, `abs_familyTransportZMod_le`, `geom_cumulant_quadratic_bound`, `balancedBlockQ`, `geom_block_chernoff_rejection`, `blockLenQ`, `nextBlockDepth_le_ratio_prefixDepthQ`, `exists_schedule_prefixProb_ge_half`, `SparseWordKernelQ`, `L1MixingQ`, `coreWitnessQ_of_sparseWordKernelQ_and_l1MixingQ`, `tendsto_lambdaK_q_of_sparseWordKernelQ_and_l1MixingQ` | Constructs the exact `ZMod (q^k)` Syracuse word-pullback algebra and multi-sum fiber kernel `familyKernelMassZMod` ($`q^{m + d} \sum_{w \in s,\, \psi_w(z) = y} P_\rho(w)`$, summed over all total gaps in the `[0]`-anchored block-balanced family `selectedPrefixesQ`), proves the exact full-ring-to-base-coset $L^1$ oscillation identity $`\mathrm{ringMeanQ}\lvert D_n - D_m \circ \mathrm{proj}\rvert = C_1(q, \lambda)^{-1} \mathrm{baseMeanQ}\lvert f_n - f_m \circ \mathrm{proj}\rvert`$, proves the MGF Chernoff rejection bound $`1 - \mathbb{P}_\rho(B_N) \le 2 e^{-c_\rho b_N^{1/5}}`$ and uniform base-coset prefix mass $`\ge \rho / 2 > 0`$ along the geometric schedule $`q_N \le (3/S) d_N`$, and proves that supplying only `(S >= 4)` with `SparseWordKernelQ` (degree $\kappa$) + `L1MixingQ` ($A > \kappa$) automatically invokes `exists_schedule_prefixProb_ge_half`, builds an explicit `CoreWitnessQ` (`H017`), and proves $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$ via `H016` Corollary `G3A`. |

### 1.2 Exact `D1` Phase-Diagram Verification & Python–Rust Bit-Parity Audit

| `q` | $`\rho_\infty = 1/q`$ | $`\rho_{\mathrm{crit}}(q)`$ | $`\rho_H(q)`$ | $`\rho_{\mathrm{drift}} = \log 2 / \log q`$ | $`H(\rho_{\mathrm{crit}}) - \log q`$ | $`D_{\mathrm{KL}}(\rho_{\mathrm{crit}} \,\Vert\, 1/2)`$ | Dark-Band Width $`\rho_{\mathrm{drift}} - \rho_H`$ | Identity Error |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `5` | `0.20000` | `0.36313` | `0.42335` | `0.43068` | `+0.19488` | `0.10451` | `0.00733` | `2.78e-17` |
| `7` | `0.14286` | `0.22809` | `0.32348` | `0.35621` | `+0.40823` | `0.68474` | `0.03273` | `8.33e-17` |
| `11` | `0.09091` | `0.12694` | `0.21944` | `0.28906` | `+0.59978` | `2.46262` | `0.06962` | `5.55e-17` |
| `13` | `0.07692` | `0.10324` | `0.18899` | `0.27024` | `+0.65224` | `3.49667` | `0.08124` | `2.78e-17` |
| `17` | `0.05882` | `0.07478` | `0.14792` | `0.24465` | `+0.72169` | `5.71474` | `0.09674` | `6.25e-17` |
| `101` | `0.00990` | `0.01051` | `0.02656` | `0.15019` | `+0.93494` | `60.39483` | `0.12363` | `9.71e-17` |

- **Python Unit Tests (`test_experiment.py`):** `5/5` tests passed (`0.143 s`), verifying the `D1` 4-threshold chain and algebraic identity across `q <= 101` (`max_identity_err = 9.71e-17` in `results_summary.json`) and extended to `q = 1009` ($`H(\rho_{\mathrm{crit}}(1009)) - \log 1009 = +0.99052`$, `identity_err = 1.78e-17`, overall `q <= 1009` max `9.71e-17`), exact brute-force vs. DP word counts (`fixed_sum` and `prefix_balanced`), zero-float exact `fractions.Fraction` conservation on `H018-b` (`q = 5 r <= 4`, `q = 7 r <= 3` at $\rho = 3/10$: `mass_err < 1e-15`, `marginal_err < 1e-15`), `D3` exponential growth of `K_Concrete`, and full Rust parity.
- **Rust Bit-Parity (`experiment.py --verify-rust`):**
  - **`H018-a` (`84` overlapping exact integer DP configurations):** `0` exact integer mismatches across `total_words_exact`, `max_cnt_exact`, and `sum_sq_cnt_exact`; floating-point derived metrics (`K_true`, `M_ratio`, `E2_collision`, `K_concrete_B1`) match with **`max_rel_err = 8.91e-16`**.
  - **`H018-b` (`76` overlapping projective levels across `q = 5, 7, 11, 13`):** independent pure-Python `f64` Horner solver (`float_dark_band_metrics`, stored under `h018b_float_oracle_levels`) matches Rust across `min_f`, `max_f`, `l2_energy`, `active_frac_10pct`, `tv1`, `tv2`, and `tv_inf` with **`max_rel_err = 5.69e-16`** (while exact rational `Fraction` conservation is verified separately in `test_h018b_exact_fraction_conservation`).

---

## 2. Track 2 (`[EMPIRICAL]`): Quantitative Findings & Hardware Performance

### 2.1 Native Rust Engine Benchmarks (`native/crates/h018-sparse-kernel`)

- **Configuration:** `native/target/release/h018-sparse-kernel --threads 8 --out research/H018_entropic_phase_and_sparse_kernel/native_results.json` (`#![forbid(unsafe_code)]`, strictly `std` + `collatz-core`, explicit `< 2^53` integer-exactness assertion on `f64` DP summaries; `8/8` crate tests including brute-force vs. `u128` DP, `u128` vs. `f64` parity, 1-vs.-4-vs.-8-thread 0-ULP determinism, and `D1` identity; `121/121` workspace tests; `0` clippy warnings; `0` fmt diffs).
- **Measured Footprint:** Total wall-clock **`18,602.5 ms`** (`18.60 s`) across `132` `H018-a` DP configurations and `16` `H018-b` sweeps (`q = 5 r <= 12`, `q = 7 r <= 10`, `q = 11, 13 r <= 8`); peak vector allocation **`515.56 MiB`** (`540,602,608 B`); OS peak RSS (`VmHWM`) **`544.74 MiB`** (`571,199,488 B`, **`13.3%`** of the `4 GiB` cap); `H018-b` `max_mass_err = 7.216e-16`, `max_marginal_err = 1.819e-12`.

### 2.2 `H018-b` & `D1`/`D2`: Universal Entropic Phase Diagram and Dark-Band $L^1$ Collapse

![H018 Universal 4-Threshold Entropic Phase Diagram and Dark-Band L1 Mixing Collapse](figures/fig1_h018_phase_diagram_and_dark_band.png)

| `q` | Regime | $\rho$ | $`H(\rho) - \log q`$ | $`r_{\max}`$ | $`\mathrm{TV}_1^{(1)}(r_{\max})`$ | Tail Slope ($`r \ge 4`$) | $`\mathrm{TV}_1^{(2)}(r_{\max})`$ | $`\mathrm{TV}_1^{(\infty)}(r_{\max})`$ | Active Support (`>= 10%` mean) | Verdict |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `5` | `sub75` | `0.27234` | `+0.5407` | `12` | `2.0103e-02` | `-0.1697` | `4.2475e-02` | `5.36e+00` | `99.8%` | **`L1_DECAY_OBSERVED`** |
| `5` | `crit` | `0.36313` | `+0.1949` | `12` | `9.3776e-02` | `-0.0717` | `3.9805e-01` | `1.60e+02` | `92.7%` | **`L1_DECAY_OBSERVED`** |
| `5` | `dark` | `0.42701` | `-0.0112` | `12` | `1.8895e-01` | `-0.0348` | `1.5064e+00` | `1.13e+03` | `72.6%` | **`DARK_BAND_COLLAPSE_OBSERVED`** |
| `5` | `super_drift` | `0.46534` | `-0.1251` | `12` | `2.5837e-01` | `-0.0213` | `3.1210e+00` | `3.23e+03` | `56.4%` | **`DARK_BAND_COLLAPSE_OBSERVED`** |
| `7` | `sub75` | `0.17107` | `+0.7289` | `10` | `1.7983e-02` | `-0.2570` | `3.3351e-02` | `1.27e+00` | `99.9%` | **`L1_DECAY_OBSERVED`** |
| `7` | `crit` | `0.22809` | `+0.4082` | `10` | `6.0142e-02` | `-0.1477` | `1.6619e-01` | `1.53e+01` | `90.8%` | **`L1_DECAY_OBSERVED`** |
| `7` | `dark` | `0.33984` | `-0.0600` | `10` | `2.2256e-01` | `-0.0453` | `1.6941e+00` | `6.80e+02` | `50.1%` | **`DARK_BAND_COLLAPSE_OBSERVED`** |
| `7` | `super_drift` | `0.42810` | `-0.3510` | `10` | `3.7971e-01` | `-0.0157` | `7.1662e+00` | `6.84e+03` | `24.5%` | **`DARK_BAND_COLLAPSE_OBSERVED`** |
| `11` | `sub75` | `0.09521` | `+0.9046` | `8` | `3.9793e-03` | `-0.3112` | `5.9022e-03` | `1.33e-01` | `100.0%` | **`L1_DECAY_OBSERVED`** |
| `11` | `crit` | `0.12694` | `+0.5998` | `8` | `1.3517e-02` | `-0.1974` | `2.3940e-02` | `9.44e-01` | `99.7%` | **`L1_DECAY_OBSERVED`** |
| `11` | `dark` | `0.25425` | `-0.1680` | `8` | `1.5300e-01` | `-0.0248` | `9.0277e-01` | `2.31e+02` | `60.3%` | **`DARK_BAND_COLLAPSE_OBSERVED`** |
| `11` | `super_drift` | `0.39453` | `-0.6978` | `8` | `3.9552e-01` | `-0.0015` | `1.0252e+01` | `8.86e+03` | `14.9%` | **`DARK_BAND_COLLAPSE_OBSERVED`** |
| `13` | `sub75` | `0.07743` | `+0.9537` | `8` | `2.7065e-03` | `-0.3236` | `3.9978e-03` | `8.40e-02` | `100.0%` | **`L1_DECAY_OBSERVED`** |
| `13` | `crit` | `0.10324` | `+0.6522` | `8` | `9.2793e-03` | `-0.2082` | `1.6370e-02` | `6.40e-01` | `99.8%` | **`L1_DECAY_OBSERVED`** |
| `13` | `dark` | `0.22962` | `-0.2184` | `8` | `1.4636e-01` | `-0.0207` | `1.0053e+00` | `3.49e+02` | `53.6%` | **`DARK_BAND_COLLAPSE_OBSERVED`** |
| `13` | `super_drift` | `0.38512` | `-0.8343` | `8` | `4.2183e-01` | `-0.0007` | `1.6705e+01` | `2.44e+04` | `8.4%` | **`DARK_BAND_COLLAPSE_OBSERVED`** |

- **Scientific Takeaway (`H018-b`):** Every `dark` sweep lies strictly inside the Fourier-decay drift regime $`\rho \log q < \log 2`$, yet its base-coset support rapidly evacuates (`72.6%` at `q = 5`, `50.1%` at `q = 7`, `60.3%` at `q = 11`, `53.6%` at `q = 13`) and $`\mathrm{TV}_1^{(1)}(r)`$ stalls on a plateau (`0.146–0.223`), confirming Pillar `D2` (`dark_band_no_go`). As noted transparently in `HYPOTHESIS.md`, the narrowest dark band occurs at `q = 5` (`width = 0.00733`, $`H - \log 5 = -0.0112`$), where finite depths $`r \le 12`$ still exhibit a gentle pre-asymptotic drift (`-0.0348`) before asymptotic total-variation saturation.

### 2.3 `H018-a` & `D3`: Single-Sum Balanced-Word Kernel Proxy vs. `ConcreteKernel` $`D_{\mathrm{KL}}`$-Vise

![H018-a ConcreteKernel D_KL Explosion vs Flat True Balanced-Word Kernel](figures/fig2_h018_sparse_kernel_vs_concrete_vise.png)

*Complete `22`-group summary inside the entropy-excess window (`16` multi-point groups + `6` small-window `m = 1` groups):*

| `q` | Regime | Mode | $m$ | $d$ Range (`n`) | $`K_{\mathrm{true}}^{\mathrm{top}}`$ | $`K_{\mathrm{Concrete}}^{\mathrm{top}}`$ | $`M_{\mathrm{ratio}}^{\mathrm{top}}`$ | $`E_2^{\mathrm{top}}`$ | Slope $`\log K_{\mathrm{true}}`$ | Slope $`\log(K_{\mathrm{true}} / K_{\mathrm{Concrete}})`$ | Verdict |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `5` | `crit` | `fixed_sum` | `0` | `[2, 9]` (`8`) | `1.7278` | `2.86e+00` | `7.991` | `1.69e-02` | `+0.155` | `+0.101` | `EXPONENTIAL_GROWTH_FLAG` |
| `5` | `crit` | `prefix_balanced` | `0` | `[2, 9]` (`8`) | `0.9424` | `2.86e+00` | `5.290` | `4.32e-03` | `+0.063` | `+0.009` | `EXPONENTIAL_GROWTH_FLAG` |
| `5` | `sub75` | `fixed_sum` | `0` | `[2, 9]` (`8`) | `0.3361` | `3.44e+01` | `6.734` | `3.31e-03` | `-0.010` | `-0.389` | **`SPARSE_KERNEL_SUPPORTED`** |
| `5` | `sub75` | `fixed_sum` | `1` | `[3, 8]` (`6`) | `0.7449` | `2.06e+01` | `6.226` | `6.43e-03` | `-0.084` | `-0.417` | **`SPARSE_KERNEL_SUPPORTED`** |
| `5` | `sub75` | `prefix_balanced` | `0` | `[2, 9]` (`8`) | `0.0703` | `3.44e+01` | `5.767` | `7.58e-05` | `-0.206` | `-0.585` | **`SPARSE_KERNEL_SUPPORTED`** |
| `5` | `sub75` | `prefix_balanced` | `1` | `[3, 8]` (`6`) | `0.2980` | `2.06e+01` | `3.707` | `4.84e-04` | `-0.215` | `-0.548` | **`SPARSE_KERNEL_SUPPORTED`** |
| `7` | `crit` | `fixed_sum` | `0` | `[2, 7]` (`6`) | `0.8475` | `1.38e+02` | `9.297` | `7.91e-03` | `+0.091` | `-0.572` | `EXPONENTIAL_GROWTH_FLAG` |
| `7` | `crit` | `fixed_sum` | `1` | `[5, 6]` (`2`) | `2.6165` | `5.40e+01` | `3.758` | `3.16e-02` | `-0.021` | `-0.524` | `SINGLE_POINT_IN_WINDOW` |
| `7` | `crit` | `prefix_balanced` | `0` | `[2, 7]` (`6`) | `0.3178` | `1.38e+02` | `5.699` | `2.19e-04` | `-0.019` | `-0.681` | **`SPARSE_KERNEL_SUPPORTED`** |
| `7` | `crit` | `prefix_balanced` | `1` | `[5, 6]` (`2`) | `1.3082` | `5.40e+01` | `1.985` | `3.22e-03` | `-0.309` | `-0.811` | `SINGLE_POINT_IN_WINDOW` |
| `7` | `sub75` | `fixed_sum` | `0` | `[2, 7]` (`6`) | `0.2996` | `1.60e+04` | `8.833` | `2.61e-03` | `+0.042` | `-1.296` | **`SPARSE_KERNEL_SUPPORTED`** |
| `7` | `sub75` | `fixed_sum` | `1` | `[3, 6]` (`4`) | `0.7159` | `3.73e+03` | `5.980` | `5.06e-03` | `-0.049` | `-1.350` | **`SPARSE_KERNEL_SUPPORTED`** |
| `7` | `sub75` | `prefix_balanced` | `0` | `[2, 7]` (`6`) | `0.0419` | `1.60e+04` | `6.485` | `4.87e-06` | `-0.358` | `-1.696` | **`SPARSE_KERNEL_SUPPORTED`** |
| `7` | `sub75` | `prefix_balanced` | `1` | `[3, 6]` (`4`) | `0.1790` | `3.73e+03` | `1.979` | `8.54e-05` | `-0.424` | `-1.725` | **`SPARSE_KERNEL_SUPPORTED`** |
| `11` | `crit` | `fixed_sum` | `0` | `[2, 5]` (`4`) | `0.2627` | `1.79e+05` | `3.429` | `1.84e-03` | `-0.024` | `-2.387` | **`SPARSE_KERNEL_SUPPORTED`** |
| `11` | `crit` | `fixed_sum` | `1` | `[4, 4]` (`1`) | `1.8691` | `2.49e+04` | `1.946` | `2.51e-02` | `+0.000` | `+0.000` | `SINGLE_POINT_IN_WINDOW` |
| `11` | `crit` | `prefix_balanced` | `0` | `[2, 5]` (`4`) | `0.0525` | `1.79e+05` | `0.993` | `1.97e-05` | `-0.576` | `-2.939` | **`SPARSE_KERNEL_SUPPORTED`** |
| `11` | `crit` | `prefix_balanced` | `1` | `[4, 4]` (`1`) | `0.9345` | `2.49e+04` | `0.999` | `7.81e-04` | `+0.000` | `+0.000` | `SINGLE_POINT_IN_WINDOW` |
| `11` | `sub75` | `fixed_sum` | `0` | `[2, 5]` (`4`) | `0.1034` | `5.78e+08` | `3.730` | `5.14e-04` | `-0.172` | `-4.208` | **`SPARSE_KERNEL_SUPPORTED`** |
| `11` | `sub75` | `fixed_sum` | `1` | `[3, 4]` (`2`) | `0.8864` | `8.07e+06` | `2.814` | `6.25e-03` | `-0.449` | `-4.128` | `SINGLE_POINT_IN_WINDOW` |
| `11` | `sub75` | `prefix_balanced` | `0` | `[2, 5]` (`4`) | `0.0103` | `5.78e+08` | `0.993` | `7.65e-07` | `-0.914` | `-4.949` | **`SPARSE_KERNEL_SUPPORTED`** |
| `11` | `sub75` | `prefix_balanced` | `1` | `[3, 4]` (`2`) | `0.2955` | `8.07e+06` | `0.999` | `7.81e-05` | `-0.854` | `-4.534` | `SINGLE_POINT_IN_WINDOW` |

- **Honest Mechanistic Diagnosis & Track 1/Track 2 Scope Disclosure:**
  1. **Single-Sum Proxy vs. Lean `SparseWordKernelQ`:** Track 2 `H018-a` measures the exact fiber kernel on a **single** fixed total-sum slice $S_d = A = \mathrm{round}(d/\rho)$ without the `[0]` base-coset anchor and with step-by-step prefix balance $`\lvert S_j - j/\rho \rvert \le \lceil j^{0.6} \rceil + 1`$. By contrast, Track 1 Lean `SparseWordKernelQ` bounds `familyKernelMassZMod` summed over **all** total gaps $A$ inside the `[0]`-anchored block-balanced family `selectedPrefixesQ` (`|totalGap(v_j) - b_j/rho| <= b_j^(3/5)`, total mass `>= rho / 2`), where up to $`O(d^{3/5})`$ distinct total sums can contribute to the same target residue. Thus `H018-a` provides strong finite-depth evidence for single-slice fiber sparsity rather than a direct multi-sum evaluation of `selectedPrefixesQ`; a direct multi-`A` block-balanced diagnostic is queued for `H019`.
  2. **Correlated Syracuse Collision Spikes vs. I.i.d. Poisson Tails (`3/16` Flags):** Across all `m = 0` `crit` sweeps up to `d <= 9`, the expected load per residue is strictly below `1` ($`\lvert W_d \rvert / q^d \in [0.11, 0.38]`$ at `q = 5`, `[0.05, 0.72]` at `q = 7`, `[0.007, 0.46]` at `q = 11`). Comparing observed `max_cnt` against the exact union-bounded i.i.d. Poisson tail $`B \cdot \mathbb{P}(\mathrm{Pois}(\lambda) \ge k)`$ (`B = q^d`, $\lambda = \lvert W_d \rvert / q^d$) reveals a sharp structural contrast between the two modes:
     - **`fixed_sum` exhibits genuine correlated Syracuse collision spikes far above i.i.d. balls-into-bins:** at `q = 5 crit d = 9` (`max_cnt` sequence `1, 1, 2, 3, 4, 5, 6, 11`), $`B \cdot \mathbb{P}(\mathrm{Pois}(0.3766) \ge 11) = 7.48 \times 10^{-7}`$; at `q = 7 crit d = 7` (`max_cnt = 16`), $`B \cdot \mathbb{P}(\mathrm{Pois}(0.7210) \ge 16) = 1.07 \times 10^{-10}`$.
     - **`prefix_balanced` dramatically suppresses those spikes:** at `q = 5 crit d = 9` (`max_cnt` sequence `1, 1, 2, 2, 3, 3, 4, 6`), $`B \cdot \mathbb{P}(\mathrm{Pois}(0.1342) \ge 6) = 1.41 \times 10^{-2}`$ (near-Poisson, keeping $`K_{\mathrm{true}} = 0.9424 < 1`$); at `q = 7 crit d = 7` (`max_cnt = 6`), $`B \cdot \mathbb{P}(\mathrm{Pois}(0.0528) \ge 6) = 2.36 \times 10^{-5}`$ (orders of magnitude weaker than `fixed_sum`, with $`K_{\mathrm{true}}`$ starting at `0.416` at `d = 2`, dipping to `0.306` at `d = 3`, reaching a local maximum `0.382` at `d = 5`, and declining to `0.318` at `d = 7`, overall slope `-0.019`); at `q = 11 crit`, `max_cnt = 1` identically across all `d = 2..5` ($`K_{\mathrm{true}}: 0.292 \to 0.053`$).
  3. **Finite-Depth Ratio Transient at `q = 5 crit` vs. Pillar `D3` Explosion:** At `q = 5 crit`, $`D_{\mathrm{KL}}(\rho_{\mathrm{crit}}(5) \,\Vert\, 1/2) = 0.1045`$ is small, so $`K_{\mathrm{Concrete}}`$ grows slowly across `d = 2..9` (`1.93 -> 2.86`), leaving a positive finite-depth slope for $`\log(K_{\mathrm{true}} / K_{\mathrm{Concrete}})`$ (`+0.009` in `prefix_balanced`, `+0.101` in `fixed_sum`) before the proven asymptotic $`e^{d D_{\mathrm{KL}}}`$ divergence dominates. Across every higher $`D_{\mathrm{KL}}`$ regime (`q = 5 sub75`, all `q = 7`, all `q = 11`), the ratio slope is steeply negative (`-0.389` to `-4.949`), with $`K_{\mathrm{Concrete}}`$ exceeding $`K_{\mathrm{true}}`$ by up to **`5.6 × 10^{10}x`** at `q = 11 sub75 d = 5` (`5.78e8` vs. `0.0103`).

---

## 3. Open Frontiers & Research Synthesis (Path to Unconditional $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$)

1. **What `H018` Closed Unconditionally (`[PROVEN]`):**
   - **Sharp Entropic Phase Boundary (`D1`–`D2`):** Every KL-critical prime $q \ge 5$ sits safely inside the entropy-supercritical window $`1/q < \rho_{\mathrm{crit}}(q) < \rho_H(q) < \log 2 / \log q`$, with excess entropy converging to `1` nat as $q \to \infty$; conversely, the nonempty dark band $`(\rho_H(q), \log 2 / \log q)`$ is unconditionally singular and refutes both fine-scale $L^1$ mixing and `CoreWitnessQ`.
   - **Exact `ConcreteKernel` Elimination (`D3`):** El Jaouhari's `ConcreteKernel` interval-count mechanism cannot survive at **any** prime $q \ge 5$, even under quasi-polynomial mixing.
   - **Complete Tilted Smoothing Reduction (`B4-R`):** Unconditional convergence $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ for every non-Wieferich odd prime $q \ge 5$ (`c = +1`) is now formally reduced in Lean 4 to **two clean, non-circular open analytical bricks** inside the entropy-supercritical window $`\rho < \rho_{\mathrm{crit}}(q) < \rho_H(q)`$:
2. **Remaining `[OPEN]` Analytical Bricks (Queued for `H019+`):**
   - **Open Brick 1 (`L1MixingQ` — Tilted $q \ge 5$ Tao Section 6 Bridge):** Prove polynomial projective base-coset $L^1$ mixing $`\mathrm{baseMeanQ}\lvert f_n - f_m \circ \mathrm{proj}\rvert \le C m^{-A}`$ (for $A > \kappa$) using **both** biased primitive Fourier decay (`rho * log q < log 2`) **and** the entropy-supercritical condition $`H(\mathrm{Geom}(\rho)) > \log q`$ (which Pillar `D2` proved is strictly necessary).
     - **Preparatory Gate for `H019`:** Before importing or building on `EvanOman/collatz-lean` `Wave 252` (`SHA 7817f37928`), execute the Tier-2 ephemeral cloud sandbox audit via `.github/workflows/external-lean-audit.yml` on `Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier` (`theorem_universal_biased_quasipoly_fourier_decay` and `theorem_universal_biased_superpoly_fourier_decay`).
   - **Open Brick 2 (`SparseWordKernelQ` — Multi-Sum Entropy-Excess Balanced-Word Fiber Kernel):** Prove a polynomial bound $`\mathrm{familyKernelMassZMod} \le C (d_N + 1)^\kappa`$ on `[0]`-anchored `selectedPrefixesQ` inside the entropy-excess window $`q_N \le (3/S) d_N`$ (bypassing `2^A` interval counting via $q$-adic Fourier/Parseval or balanced-word additive energy bounds), accompanied by a direct multi-`A` block-balanced numerical diagnostic in `H019`.
   - **Separately Queued (Rumbo A):** Uniform 2-step intra-shell $`S_{r-2}`$ Fourier cancellation for $`L^2(\mathbb{Z}_q)`$ finiteness at $q \ge 7$ remains cleanly decoupled from Rumbo B.

---

## 4. Reproducibility Commands

```bash
# Phase 2 Lean 4 + Mathlib4 build (6,457 jobs, 0 errors, 0 warnings, 0 sorry, 133/133 axioms clean)
~/.elan/bin/lake --dir formal_mathlib build

# Python exact oracle, unit tests (5/5), Rust parity audit, and dark-mode figures
PYTHONPATH=src python3 -m unittest research/H018_entropic_phase_and_sparse_kernel/test_experiment.py -q
PYTHONPATH=src python3 research/H018_entropic_phase_and_sparse_kernel/experiment.py --verify-rust --plot

# Dedicated zero-dependency Rust engine (<= 8 threads, <= 4 GiB RAM)
cargo fmt --manifest-path native/Cargo.toml -p h018-sparse-kernel -- --check
cargo clippy --manifest-path native/Cargo.toml -p h018-sparse-kernel --all-targets --no-deps -- -D warnings
cargo test --manifest-path native/Cargo.toml -p h018-sparse-kernel --release -q
native/target/release/h018-sparse-kernel --threads 8 --out research/H018_entropic_phase_and_sparse_kernel/native_results.json

# GitHub MathJax / CommonMark audit (0 static, 0 live GitHub issues)
python3 tests/test_markdown_mathjax.py --live-github research/H018_entropic_phase_and_sparse_kernel/HYPOTHESIS.md research/H018_entropic_phase_and_sparse_kernel/results.md
```
