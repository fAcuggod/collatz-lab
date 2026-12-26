# H015 Results — Generalized Prime `q >= 5` Krasikov–Lagarias Hierarchy, Universal `q = 4` Transcritical Bifurcation, and Tilted-Measure Linearized Duality

- **Status:** `CLOSED` *(Track 1 `PROVEN` in `Mathlib4 v4.37.1` across `2` modules / `221` proved declarations; `H015-a` `SUPPORTED_EMPIRICALLY` across `q = 5, 7, 11, 13`; `H015-b` `SUPPORTED_EMPIRICALLY` across `q = 5` divergence and `q = 7, 11, 13` off-diagonal cancellation / effective `L^2` finiteness)*
- **Specification:** [HYPOTHESIS.md](HYPOTHESIS.md)
- **Prior-Art Non-Duplication Boundary (`2026-12-26`):**
  - Stage 0b multi-portal sweep (`arXiv`/`HAL`/`OSF`/`ResearchGate`, `Zenodo`/`Preprints.org`, `rStation`/`Lean4Human`/`r/Collatz`, and GitHub `.lean` code search) verified **`[OPEN / NO PRIOR PROOF FOUND IN CHECKED VENUES]`** for all Track 1 and Track 2 targets of `H015`.
  - Explicitly excluded and not duplicated: `q = 3` KL hierarchy & $L^p$ integrability (`u/fourier_wren` Oct 2026, N. El Jaouhari Nov 2026, S. A. R. Ali Nov 2026), unbiased `q >= 5` singularity (A. D. Chronopoulos Aug 2026; formalized in [H014](../H014_qadic_projective_measure/results.md)), and the external unverified Tier-0 repository `EvanOman/collatz-lean` (`SHA e7008a06`, pushed `2026-12-26`, `Wave246`–`Wave255`: entropy and $L^k$ dimensions, slow unbiased Fourier bound, biased Fourier decay for $`\rho \log q < \log 2`$, and generic non-`L^p` divergence for $`\alpha_p \ge 1`$; its KL modules `Wave19`–`Wave22` cover `q = 3` only).
- **Artifacts:**
  - Exact Python Oracle, Parity Auditor & Plotter: [experiment.py](experiment.py) | [test_experiment.py](test_experiment.py) | [results_summary.json](results_summary.json)
  - Dedicated Zero-Dependency Rust Engine (`h015-kl-tilted-dual`): [lib.rs](../../native/crates/h015-kl-tilted-dual/src/lib.rs) | [math.rs](../../native/crates/h015-kl-tilted-dual/src/math.rs) | [kl_prime.rs](../../native/crates/h015-kl-tilted-dual/src/kl_prime.rs) | [tilted_measure.rs](../../native/crates/h015-kl-tilted-dual/src/tilted_measure.rs) | [json.rs](../../native/crates/h015-kl-tilted-dual/src/json.rs) | [main.rs](../../native/crates/h015-kl-tilted-dual/src/main.rs) | [native_results.json](native_results.json)
  - Phase 2 Lean 4 (`Mathlib4 v4.37.1`) Formalization: [H015BifurcationAndTiltedDual.lean](../../formal_mathlib/CollatzAnalytic/H015BifurcationAndTiltedDual.lean) | [H015PrimeKLHierarchy.lean](../../formal_mathlib/CollatzAnalytic/H015PrimeKLHierarchy.lean) | [CollatzAnalytic.lean](../../formal_mathlib/CollatzAnalytic.lean)
  - Figures: [fig1_h015_bifurcation_phase_diagram.png](figures/fig1_h015_bifurcation_phase_diagram.png) | [fig2_h015a_kl_convergence.png](figures/fig2_h015a_kl_convergence.png) | [fig3_h015b_tilted_l2_transition.png](figures/fig3_h015b_tilted_l2_transition.png)

---

## Executive Verdict Summary

| Track / Sub-Hypothesis | Verdict | Tag | Core Finding |
| :--- | :--- | :--- | :--- |
| **Track 1 — Universal `q > 4` Bifurcation, Prime KL Hierarchy & `A`-Dual (`Mathlib4 v4.37.1`)** | **`PROVEN`** | `[PROVEN]` | `2` Lean 4 modules (`4,763` lines, `111` public theorems + `110` lemmas = `221` proved public declarations; `6449` Lake jobs, `0` errors, `0` warnings, `0 sorry`, all `221/221` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`; `formal/`, `h013-kl-duality/`, and `h014-adic-measure/` untouched). Exact `Fraction` parity `diff = 0` against $`(T_{q, \rho, r})^r`$ matrix power; raw `A`-dual fixed-point residual `<= 3.47e-18` (Python) and `<= 2.78e-17` (Rust up to `N = 390,625`, relative to mean entry `<= 3.65e-14`). |
| **`H015-a` — Generalized Prime KL Convergence $`\gamma_k(q) \to \gamma_{\mathrm{crit}}(q)`$ (`q = 5, 7, 11, 13`)** | **`SUPPORTED_EMPIRICALLY`** *(all 4 primes; asymptotic limit remains `[OPEN]`)* | `[EMPIRICAL]` | Strictly increasing $`\gamma_k(q) < \gamma_{\mathrm{crit}}(q)`$ verified to `k = 11` (`q = 5`, `9.77M` states), `k = 9` (`q = 7`, `5.76M`), `k = 7` (`q = 11`, `1.77M`), and `k = 6` (`q = 13`, `371k`) with `max T5b err = 3.90e-14`. Normalized fiber oscillation $`1 - \Phi_q(\lambda_k)`$ decays as $`O(k^{-\beta_\Phi})`$ with $`\beta_\Phi \in [1.002, 1.203]`$ ($`R^2 \ge 0.994`$), while conservative geometric tails cover `53.4%–72.9%` of $`g_{\mathrm{obs}}`$ and guarded algebraic tails overshoot across all four primes (`189%–628%` of $`g_{\mathrm{obs}}`$; see Section 2.2). |
| **`H015-b` — Tilted $`\pi_\infty^{(q, \rho_{\mathrm{crit}})}`$ Phase Cancellation & $L^2$ Dichotomy Across $`q_2 = 3 + 2\sqrt{2}`$** | **`SUPPORTED_EMPIRICALLY`** *(all 4 primes; asymptotic `L^2` finiteness for `q >= 7` remains `[OPEN]`)* | `[EMPIRICAL]` | Sharp empirical dichotomy across $`q_2 \approx 5.8284`$: at `q = 5` ($`\alpha_2 = 1.1092 > 1`$, `r <= 12`, `48.8M` base states), shell ratios lock to `1.109076` ($`\lvert \varepsilon_{12} \rvert = 1.15 \times 10^{-4}`$, geometric $L^2$ divergence to `L_12 = 10.538`). At `q = 7, 11, 13` ($`\alpha_2 = 0.9011, 0.7455, 0.7076 < 1`$), off-diagonal phase cancellation crushes the `> 1` triangle ceiling (`2.436`, `1.262`, `1.232`), locking top shell ratios to `0.8997`, `0.7453`, `0.7079` ($`\lvert \varepsilon \rvert \le 1.55 \times 10^{-3}`$) with converging $L^2$ energies (`7.869`, `1.755`, `1.632`). |

---

## 1. Track 1 (`[PROVEN]`): `Mathlib4 v4.37.1` Formalization & Exact Parity

### 1.1 Lean 4 Formalization Audit (`formal_mathlib/CollatzAnalytic/`)

- **Build & Hygiene:** `~/.elan/bin/lake --dir formal_mathlib build` succeeded (`6449` jobs, `0` errors, `0` warnings; `Lean v4.37.1`, `Mathlib4 v4.37.1`). `formal/` (`Init`-only `v4.36.0`) remains `100%` untouched.
- **Forbidden-Axiom Sweep:** Static regex grep for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, and `implemented_by` across both `H015*.lean` modules and `CollatzAnalytic.lean` returned `0` matches. Independent `#print axioms` verification across all **`221/221` public theorems and lemmas** returned `bad = 0`, strictly inside `[propext, Classical.choice, Quot.sound]`.

| Module | Lines | Public Theorems | Lemmas | Core Formalized Results |
| :--- | :---: | :---: | :---: | :--- |
| [H015BifurcationAndTiltedDual.lean](../../formal_mathlib/CollatzAnalytic/H015BifurcationAndTiltedDual.lean) | `955` | `25` | `27` | **Theorems B1–B4:** `logPhi_strictConcaveOn`, `existsUnique_gammaCrit`, `phiBalance_gt_one_of_mem_Ioo` ($\forall q > 4$, $`\lambda \in (\lambda_{\mathrm{crit}}(q), 2)`$), `phiBalance_lt_one_of_mem_Ioo`, `phiBalance_eq_one_iff_renyiUb_eq_one` / `gammaCrit_renyiUb_eq_one` ($`\gamma_{\mathrm{crit}}(q) = k_c(q)`$), `rhoCrit_mul_log_lt_log_two` ($`\rho_{\mathrm{crit}}(q)\log q < \log 2`$ for all real $q > 4$), `gammaCrit_q2Threshold` ($`1/2`$), `rhoCrit_q2Threshold` ($`1 - 1/\sqrt{2}`$), `alpha2_rhoCrit_eq_one_iff` ($`q = q_2 = 3 + 2\sqrt{2}`$), sign split `alpha2_rhoCrit_gt_one_of_lt` / `lt_one_of_gt`, and explicit instantiations for `q = 5, 7, 11` (with `q = 13` covered by `alpha2_rhoCrit_lt_one_of_gt`). |
| [H015PrimeKLHierarchy.lean](../../formal_mathlib/CollatzAnalytic/H015PrimeKLHierarchy.lean) | `3,808` | `86` | `83` | **Theorems K1–K3:** Universal non-Wieferich prime-power LTE `orderOf_two_pow_dq_zmod_prime_pow` ($\forall$ prime $q \ge 5$ with $`q^2 \nmid (2^{d_q} - 1)`$, $k \ge 2$), kernel-certified witnesses `q = 5, 7, 11, 13, 17`, single-cycle transitivity & fiber stride $`q^{k-2}`$ (`projQ_shiftQ_iter_eq_iff`, `shiftQ_fiber_stride`) + dead-leaf counts (`q7_dead_leaves`, `q17_dead_leaves`), general `T5b` (`fiberOsc_q_identity`), full `T1–T4` (`lambdaK_q_attained`, `lambdaK_q_lt_lamCrit`, `existsUnique_lambdaK_q`, `sharpness_exact_solution_Ik_q`, `lambdaK_q_strictMono`), and exact linearized `A`-duality (`A_KL_q_sum_preserve`, `A_KL_q_eigenvector_unique`, `rhoTilted_pos`, `rhoTilted_sum`, `A_KL_q_rhoTilted_fixed`, `piTilted_sum_one`, `piTilted_transfer_eq`). |
| **Total (`H015` Phase 2)** | **`4,763`** | **`111`** | **`110`** | **`221` proved public declarations (`0` errors, `0` warnings, `0 sorry`).** |

![H015 Unified Continuous Phase Diagram](figures/fig1_h015_bifurcation_phase_diagram.png)

### 1.2 Exact Python Oracle & Rust Bit-Parity Audit

- **Python Unit Tests (`test_experiment.py`):** `6/6` tests passed (`0.921 s`), verifying: non-Wieferich classification (certifying `5, 7, 11, 13, 17`, rejecting composites and Wieferich primes `1093, 3511`), exact $`q_2 = 3 + 2\sqrt{2}`$ crossing (`q2_err = 1.110e-16`), universal supercritical tilt margin, exact `Fraction` equality (`diff = 0`) between cycle elimination and $`(T_{q, \rho, r})^r`$ matrix power plus base-coset mass and $L^2$ formulas across `(5, 3, 1/3)`, `(5, 3, 2/5)`, `(7, 3, 1/4)`, `(11, 2, 1/5)`, single-cycle spine vs. brute-force $\mathbb{Z}/q^k\mathbb{Z}$, `T5b` (`<= 1.443e-15`), and exact linearized `A`-dual fixed point (`<= 3.469e-18`).
- **Rust Bit-Parity (`experiment.py --verify-rust`):** Comparing pure-Python reference solvers against `native/crates/h015-kl-tilted-dual` on overlapping ranges (`q = 5: k <= 5, r <= 5`; `q = 7: k <= 4, r <= 4`; `q = 11: k <= 3, r <= 3`; `q = 13: k <= 3, r <= 3`):
  - `h015a_max_err = 1.535e-12` (dominated by eigenvector amplitude `c_max` sensitivity under `1e-14` bisection tolerance)
  - `h015b_max_err = 5.995e-15`
  - **`overall_max_err = 1.535e-12`** (`< 1e-11` audit threshold).

---

## 2. Track 2 (`[EMPIRICAL]`): Quantitative Findings & Hardware Performance

### 2.1 Native Rust Engine Benchmarks (`native/crates/h015-kl-tilted-dual`)

- **Configuration:** `native/target/release/h015-kl-tilted-dual --threads 8 --out research/H015_generalized_kl_tilted_duality/native_results.json` (`#![forbid(unsafe_code)]`, `std` + `collatz-core` only; `10/10` release crate tests including 1-thread vs. 4-thread bit-parity, `0` clippy warnings, `0` fmt diffs).
- **Measured Footprint:** Total wall-clock **`82,539.8 ms`** (`82.54 s`: `H015-a = 78,251.1 ms`, `H015-b = 4,288.7 ms`); peak vector allocation **`447.03 MiB`**; OS peak RSS (`VmHWM`) **`488.52 MiB`** (`11.9%` of the `4 GiB` cap); `max T5b err = 3.902e-14`; `max mass_err = 1.776e-15`; raw `max a_dual_fixed_err = 2.776e-17` (verified across `r = 2..9` for `q = 5`, `r = 2..7` for `q = 7`, and `r = 2..6` for `q = 11, 13`; because mean base-coset entries scale as $`O(q^{-(r-1)})`$, raw residuals drop to `4.1e-20` at `q = 5, r = 9` and `1.7e-21` at `q = 13, r = 6`, corresponding to relative residuals vs. mean entry of `3.65e-14` and `4.45e-15` — still at IEEE-754 machine precision).

### 2.2 `H015-a`: Generalized Prime KL Hierarchy Convergence (`q = 5, 7, 11, 13`)

![H015-a Generalized Prime KL Convergence and Fiber Oscillation Decay](figures/fig2_h015a_kl_convergence.png)

| `q` | $`d_q`$ | $`2^{d_q} \bmod q^2`$ | $`k_{\max}`$ | $`N_{k_{\max}}`$ | $`\gamma_{\mathrm{crit}}(q)`$ | $`\gamma_{k_{\max}}(q)`$ | $`g_{\mathrm{obs}}`$ | Top-3 $`r_k`$ | $`\mathrm{tail}_{\mathrm{geo}}`$ | $`\alpha_{\mathrm{alg}}`$ (`R^2`) | $`\mathrm{tail}_{\mathrm{alg}}`$ | $`\beta_\Phi`$ (`R^2`) | Max `T5b` | Verdict |
| :---: | :---: | :---: | :---: | ---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `5` | `4` | `16` | `11` | `9,765,625` | `0.650919` | `0.488850` | `0.162069` | `0.899, 0.863, 0.883` | `0.086482` (`53.4%`) | `1.203` (`0.991`) | `0.617965` (`381%`) | `1.002` (`0.997`) | `2.84e-14` | **`SUPPORTED_EMPIRICALLY`** |
| `7` | `3` | `8` | `9` | `5,764,801` | `0.373501` | `0.295631` | `0.077870` | `0.821, 0.889, 0.833` | `0.051671` (`66.4%`) | `1.192` (`0.991`) | `0.488790` (`628%`) | `1.029` (`0.995`) | `1.83e-14` | **`SUPPORTED_EMPIRICALLY`** |
| `11` | `10` | `56` | `7` | `1,771,561` | `0.195852` | `0.164017` | `0.031836` | `0.636, 0.758, 0.769` | `0.023197` (`72.9%`) | `1.757` (`0.996`) | `0.060232` (`189%`) | `1.203` (`0.998`) | `3.90e-14` | **`SUPPORTED_EMPIRICALLY`** |
| `13` | `12` | `40` | `6` | `371,293` | `0.157208` | `0.128568` | `0.028640` | `0.529, 0.776, 0.734` | `0.020453` (`71.4%`) | `1.687` (`0.982`) | `0.059674` (`208%`) | `1.163` (`0.994`) | `2.51e-14` | **`SUPPORTED_EMPIRICALLY`** |

- **Scientific & Epistemic Interpretation of `H015-a`:**
  - Across all four non-Wieferich primes, $`\gamma_k(q)`$ climbs strictly toward $`\gamma_{\mathrm{crit}}(q)`$ with no premature plateau: the normalized fiber-oscillation gap $`1 - \Phi_q(\lambda_k(q))`$ follows a crisp $`O(k^{-\beta_\Phi})`$ law with $`\beta_\Phi \approx 1.002\text{--}1.203`$ ($`R^2 \in [0.994, 0.998]`$), directly paralleling the $`O(1/k)`$ regime known for `q = 3`.
  - **Honest disclosure on pre-asymptotic power-law tail overshoot and verdict triggers:** All four primes exhibit pre-asymptotic power-law overshoot in the guarded midpoint integral $`\mathrm{tail}_{\mathrm{alg}}`$ (`381%` at `q = 5`, `628%` at `q = 7`, `189%` at `q = 11`, and `208%` at `q = 13` of $`g_{\mathrm{obs}}`$) because the local log-log increment exponent $`\alpha_{\mathrm{alg}} \in [1.19, 1.76]`$ is still steepening toward the asymptotic `O(1/k^2)` increment slope `2` (the same pre-asymptotic phenomenon documented in [H014](../H014_qadic_projective_measure/results.md)). Furthermore, only `q = 11` has strictly increasing top-3 ratios `r_k` (`0.636 -> 0.758 -> 0.769`), so for `q = 5, 7, 13` the `SUPPORTED_EMPIRICALLY` verdict triggers via the pre-registered `tail_alg >= 0.50 * g_obs` branch (alongside strict monotonicity, `max T5b < 1e-11`, and `R^2 >= 0.994` on $`1 - \Phi_q`$). Crucially, even the **conservative geometric lower-bound tail** independently covers **`53.4%`–`72.9%`** of $`g_{\mathrm{obs}}`$ across all four primes while step ratios oscillate around `0.73–0.89`, ruling out geometric stalling under our falsification rules. Proving $`\lim_{k \to \infty} \gamma_k(q) = \gamma_{\mathrm{crit}}(q)`$ unconditionally remains **`[OPEN]`**.

### 2.3 `H015-b`: Tilted $`\pi_\infty^{(q, \rho_{\mathrm{crit}})}`$ Off-Diagonal Phase Cancellation & $L^2$ Dichotomy Across $`q_2 = 3 + 2\sqrt{2}`$

![H015-b Tilted L2 Dichotomy and Phase-Defect Collapse](figures/fig3_h015b_tilted_l2_transition.png)

| `q` | $`r_{\max}`$ | $`\rho_{\mathrm{crit}}(q)`$ | $`\alpha_2(q, \rho_{\mathrm{crit}})`$ | Triangle Ceiling | $`L_{r_{\max}}`$ | Top-3 $`\Delta L_r / \Delta L_{r-1}`$ | $`\lvert \varepsilon_{r_{\max}} \rvert`$ | $`L^{1.5}`$ / $`L^{2.5}`$ / $`L^3`$ at $`r_{\max}`$ | Max `A`-Dual Err | Verdict |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `5` | `12` | `0.363125` | `1.109203` | `1.5460` | `10.53840` | `1.10901, 1.10905, 1.10908` | `1.152e-4` | `2.385 / 84.14 / 1066.9` | `1.39e-17` | **`SUPPORTED_EMPIRICALLY`** *(diverges)* |
| `7` | `10` | `0.228093` | `0.901092` | `2.4359` | `7.86911` | `0.89798, 0.89915, 0.89970` | `1.545e-3` | `2.454 / 32.03 / 161.2` | `2.78e-17` | **`SUPPORTED_EMPIRICALLY`** *(finite `L^2`)* |
| `11` | `8` | `0.126943` | `0.745506` | `1.2620` | `1.75516` | `0.74534, 0.74560, 0.74535` | `2.150e-4` | `1.255 / 2.720 / 4.649` | `2.08e-17` | **`SUPPORTED_EMPIRICALLY`** *(finite `L^2`)* |
| `13` | `7` | `0.103241` | `0.707595` | `1.2323` | `1.63220` | `0.70529, 0.70633, 0.70794` | `4.941e-4` | `1.219 / 2.388 / 3.800` | `6.94e-18` | **`SUPPORTED_EMPIRICALLY`** *(finite `L^2`)* |

- **Scientific Interpretation of `H015-b`:**
  - **Crisp phase transition across $`q_2 = 3 + 2\sqrt{2} \approx 5.8284`$:** Although Track 1's generalized triangle bound satisfies $`\alpha_2(1 + \varepsilon_{\mathrm{tri}}) > 1`$ for every odd prime — bounded below asymptotically by $`(e + 1) / (2(e - 1)) \approx 1.082`$ along maximal-order primes with $`d_q / q \to 1`$, and diverging as $`O(q / d_q) \to \infty`$ along small-order primes (already `2.4359` at `q = 7, d_7 = 3`) — exact off-diagonal phase cancellation collapses $`\lvert \varepsilon_r(q, \rho_{\mathrm{crit}}) \rvert`$ by `3` orders of magnitude down to `1.15e-4`–`1.55e-3`, locking the shell ratio $`\Delta L_r / \Delta L_{r-1}`$ directly onto the diagonal multiplier $`\alpha_2(q, \rho_{\mathrm{crit}})`$.
  - **Two qualitatively distinct critical regimes for the KL `A`-dual:**
    - At **`q = 5`** ($`4 < 5 < q_2`$), $`\pi_\infty^{(5, \rho_{\mathrm{crit}})}`$ mirrors `3n + 1`: it lies inside the supercritical smooth regime ($`\rho_{\mathrm{crit}}\log 5 = 0.5844 < \log 2 = 0.6931`$) with contracting $`\Delta L_{1.5}`$ increments (`0.899..0.978` heading toward $`\alpha_{1.5} = 0.9950 < 1`$ as $`L_{1.5}`$ grows mildly to `2.385`), yet diverges geometrically in $L^2$ at rate `1.1091` per level.
    - At **`q = 7, 11, 13`** ($`q > q_2`$), after a brief low-level transient (`r = 3` at `q = 7` peaks at `0.9621`), the $L^2$ shell increments contract geometrically at rate $`\alpha_2(q, \rho_{\mathrm{crit}}) < 1`$, pointing to genuine $`L^2(\mathbb{Z}_q)`$ integrability of the critical KL `A`-dual (with `q = 7` finite in $L^2$ yet diverging in $L^3$, whereas `q = 11, 13` exhibit contracting $`\Delta L_3`$ shell increments — top ratios `0.825` and `0.778` toward $`\alpha_3 = 0.740`$ and `0.667` — as $`L_3`$ climbs monotonically toward finite limits past `4.649` and `3.800`).

---

## 3. Open Frontiers & Takeaways

1. **What `H015` Proved Unconditionally (`[PROVEN]`):** For every real $q > 4$, the transcritical KL bifurcation occurs at the unique root $`\gamma_{\mathrm{crit}}(q) \in (0, 1)`$ identical to the sub-unit Rényi crossing $`k_c(q)`$, its critical tilt parameter always satisfies $`\rho_{\mathrm{crit}}(q)\log q < \log 2`$, and its diagonal $L^2$ multiplier crosses `1` at the exact algebraic threshold $`q_2 = 3 + 2\sqrt{2}`$. For every non-Wieferich prime $q \ge 5$ (`c = +1`), the full folded KL hierarchy (`T1–T4`, `T5b`) holds unconditionally in Lean 4 (`221` proved declarations) and its linearized fiber-average operator $`A_{q, k, \lambda_{\mathrm{crit}}}`$ is fixed uniquely by the tilted finite Syracuse distribution $`\pi_k^{(q, \rho_{\mathrm{crit}})}`$.
2. **Remaining `[OPEN]` Questions:**
   - **Asymptotic prime KL convergence (`q >= 5`):** Proving $`\lim_{k \to \infty} \gamma_k(q) = \gamma_{\mathrm{crit}}(q)`$ rigorously (bridging the linearized `A`-dual $`\pi_\infty^{(q, \rho_{\mathrm{crit}})}`$, which is smooth despite the unbiased $`\rho = 1/2`$ measure being singular, back to the nonlinear `min`-operator $`G_{q, k, \lambda}`$ via Radon–Nikodym / uniform-atom control of the tilted density).
   - **Proving $`\varepsilon_r(q, \rho_{\mathrm{crit}}) \to 0`$ and unconditional $`L^2(\mathbb{Z}_q)`$ finiteness for $`q \ge 7`$:** Replacing the `> 1` triangle bound with a cancellation bound on the off-diagonal inner products of `Lemma A3` under $`\mathrm{Geom}(\rho_{\mathrm{crit}})`$.
   - **Wieferich primes and composite odd moduli:** Extending the single-cycle `[q^k]` theory to multi-orbit spine decompositions when $`q^2 \mid (2^{d_q} - 1)`$ or $q$ is composite.

---

## 4. Reproducibility Commands

```bash
# Phase 2 Lean 4 + Mathlib4 build (0 errors, 0 warnings, 0 sorry)
~/.elan/bin/lake --dir formal_mathlib build

# Python exact Fraction oracle, unit tests, Rust parity audit, and dark-mode figures
PYTHONPATH=src:. python3 -m unittest discover -s research/H015_generalized_kl_tilted_duality -p "test_*.py" -q
PYTHONPATH=src:. python3 research/H015_generalized_kl_tilted_duality/experiment.py --verify-rust

# Dedicated zero-dependency Rust engine (<= 8 threads, <= 4 GiB RAM)
cargo fmt --manifest-path native/Cargo.toml -p h015-kl-tilted-dual -- --check
cargo clippy --manifest-path native/Cargo.toml -p h015-kl-tilted-dual --all-targets --no-deps -- -D warnings
cargo test --manifest-path native/Cargo.toml -p h015-kl-tilted-dual --release -q
native/target/release/h015-kl-tilted-dual --threads 8 --out research/H015_generalized_kl_tilted_duality/native_results.json
```
