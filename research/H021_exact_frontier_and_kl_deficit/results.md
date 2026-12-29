# Results — Hypothesis H021: Exact Asymptotic Frontier (`W8`–`W10`, `ColdPointExclusionQ`, `DenseOrEmptyColdSet`) and Exact `q`-Adic Log-Fiber KL Deficit (`M1`)

> **Verdict:** All three Lean 4 modules (`H021WallsAndCollapse.lean`, `H021ExactFrontierAndColdPoints.lean`, `H021LogFiberKLDeficit.lean`) are **100% kernel-verified** (`127/127` public theorems/lemmas, `7,592` lines, `0 sorry`, `0` warnings, `0` custom axioms) and cross-checked to machine precision (`<= 5.11e-15`) by `experiment.py` and `test_experiment.py` (`5/5` tests OK).
> **Epistemic Split:** Every wall (`W8`, `S3-Lp` Jensen collapse, `W7` range no-go, `0-1` dichotomy, `W9-Nec`, `W4-Sharp`, `W10`), the six-way exact frontier equivalence, `DenseOrEmptyColdSet`, and the exact `M1` log-fiber KL identity + $`p = 1^+`$ Pinsker bridge are `[PROVEN]` unconditionally in Lean 4. Proving the remaining input (`ColdPointExclusionQ` along a sequence $`\lambda_j \uparrow \lambda_{\mathrm{crit}}(q)`$, or for every $`\lambda \in (1, \lambda_{\mathrm{crit}}(q))`$ a step denominator $`S \ge 4`$ with `SparseWordKernelQ` witness $`h_K`$ for all $`b_0 \ge 4S`$ paired with polynomial tail decay of the `M1` deficit $`\delta_k`$ at exponent $`A > h_K.\kappa`$) remains `[OPEN]`.

## 1. Lean 4 Formalization & Axiom Audit Summary

Built via `lake --dir formal_mathlib build CollatzAnalytic` (`6,471` jobs, `0` errors, `0` warnings, default `200,000` heartbeats). Static forbidden-token grep (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`) returned `0` hits across all three modules. Exhaustive `#print axioms` verification over all `127/127` public `theorem`/`lemma` declarations confirmed standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

| Lean 4 Module (`formal_mathlib/CollatzAnalytic/`) | Lines | Public Thms/Lemmas | Public Defs/Structs | Axioms Used |
| :--- | ---: | ---: | ---: | :--- |
| [H021WallsAndCollapse.lean](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021WallsAndCollapse.lean) | `2,465` | `31` | `8` | `propext`, `Classical.choice`, `Quot.sound` |
| [H021ExactFrontierAndColdPoints.lean](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean) | `3,492` | `65` | `17` | `propext`, `Classical.choice`, `Quot.sound` |
| [H021LogFiberKLDeficit.lean](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021LogFiberKLDeficit.lean) | `1,635` | `31` | `12` | `propext`, `Classical.choice`, `Quot.sound` |
| **`H021` Subtotal (3 new modules)** | **`7,592`** | **`127`** | **`37`** | **Standard only (`0` custom)** |
| **`CollatzAnalytic` Total (19 modules)** | — | **`1,147`** | — | **Standard only (`0` sorry)** |

### Key Flagship Lean 4 Theorems (`H021`)

| Pillar / Result | Exact Lean 4 Theorem | Location | Status |
| :--- | :--- | :--- | :--- |
| `W8-L∞` AEP blowup | `wall8_aep_linf_exponential_blowup` | [H021WallsAndCollapse.lean:966](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021WallsAndCollapse.lean#L966) | `[PROVEN]` |
| `W8-Lp` AEP blowup & $`q=5, p=2`$ | `wall8_aep_lp_exponential_blowup`, `one_lt_alphaP_five_two` | [H021WallsAndCollapse.lean:1372](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021WallsAndCollapse.lean#L1372), [L1707](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021WallsAndCollapse.lean#L1707) | `[PROVEN]` |
| `S3-Lp` Jensen collapse & spike | `sparseWordKernelLpQ_implies_familyDensity_linf_bound`, `ringDensityQ_fixedSpike_ge` | [H021WallsAndCollapse.lean:1927](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021WallsAndCollapse.lean#L1927), [L1959](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021WallsAndCollapse.lean#L1959) | `[PROVEN]` |
| `W7` range-subspace no-go | `ringLpNorm_ringDensityQ_strict_mono`, `wall7_range_subspace_nogo` | [H021WallsAndCollapse.lean:2284](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021WallsAndCollapse.lean#L2284), [L2310](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021WallsAndCollapse.lean#L2310) | `[PROVEN]` |
| `LowerCoreWitnessQ` `0-1` law | `lowerCoreWitnessQ_iff_uniform_density_floor`, `lowerCoreWitnessQ_iff_inf_minTiltedDensity_pos` | [H021WallsAndCollapse.lean:2418](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021WallsAndCollapse.lean#L2418), [L2453](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021WallsAndCollapse.lean#L2453) | `[PROVEN]` |
| Fekete `lambdaUnif` & `W9-Nec` | `tendsto_inv_mul_log_normMinDens`, `wall9_necessity_of_tendsto_lambdaK_q` | [H021ExactFrontierAndColdPoints.lean:328](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean#L328), [L540](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean#L540) | `[PROVEN]` |
| `ColdPointExclusionQ` bridge | `tendsto_lambdaK_q_of_coldPointExclusion` | [H021ExactFrontierAndColdPoints.lean:926](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean#L926) | `[PROVEN]` |
| 6-way exact frontier collapse | `lambdaPt_eq_lambdaUnif`, `lambdaUnif_eq_one_sub_sup_lowerLocalDim`, `sSup_log_bellmanRate_eq_lambdaUnif`, `tendsto_inv_mul_limsup_log_negMomentMean` | [H021ExactFrontierAndColdPoints.lean:734](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean#L734), [L961](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean#L961), [L1363](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean#L1363), [L1723](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean#L1723) | `[PROVEN]` |
| `W4-Sharp` Cramér ceiling | `wall4_sharp_lambdaUnif_le_neg_cramer` | [H021ExactFrontierAndColdPoints.lean:2311](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean#L2311) | `[PROVEN]` |
| `W10` clipped cone collapse | `wall10_no_bounded_subsolution`, `wall10_clippedIter_mean_tendsto_zero` | [H021ExactFrontierAndColdPoints.lean:2862](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean#L2862), [L3061](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean#L3061) | `[PROVEN]` |
| `DenseOrEmptyColdSet` | `dense_shiftZAdic_orbit`, `coldSet_empty_or_dense`, `coldSetLt_empty_or_dense`, `coldSetLiminf_empty_or_dense` | [H021ExactFrontierAndColdPoints.lean:3265](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean#L3265), [L3472](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021ExactFrontierAndColdPoints.lean#L3472) | `[PROVEN]` |
| Finite Pinsker & $`p = 1^+`$ bridge | `pinsker_fin`, `baseMeanQ_abs_diff_le_sqrt_two_ringKL_diff`, `l1MixingQ_of_ringKL_tail_decay` | [H021LogFiberKLDeficit.lean:520](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021LogFiberKLDeficit.lean#L520), [L588](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021LogFiberKLDeficit.lean#L588), [L712](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021LogFiberKLDeficit.lean#L712) | `[PROVEN]` |
| Exact `q`-adic log-fiber product | `piFinTilted_fiberCoord_eq_mul` | [H021LogFiberKLDeficit.lean:1216](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021LogFiberKLDeficit.lean#L1216) | `[PROVEN]` |
| Master `M1` KL deficit & KL bridge | `ringKL_succ_sub_ringKL_eq_condEntropy_sub_excess`, `condEntropyTGivenZ_ge_excess`, `tendsto_lambdaK_q_of_sparseWordKernelQ_and_condEntropy_deficit` | [H021LogFiberKLDeficit.lean:1454](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021LogFiberKLDeficit.lean#L1454), [L1553](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021LogFiberKLDeficit.lean#L1553), [L1612](file:///home/facu/.gemini/antigravity/scratch/collatz-lab/formal_mathlib/CollatzAnalytic/H021LogFiberKLDeficit.lean#L1612) | `[PROVEN]` |

## 2. Numerical Oracle Verification (`experiment.py`, `results_summary.json`)

### 2.1 Part 1 — Prime Critical Thresholds, `W8-Lp` AEP Blowup, and `W7` Range No-Go

| $`q`$ | $`d_q`$ | $`\lambda_{\mathrm{crit}}(q)`$ | $`\rho_{\mathrm{crit}}(q)`$ | $`\rho_H(q)`$ | $`\Delta_H(\rho_{\mathrm{crit}})`$ | $`\alpha_2(q, \rho_{\mathrm{crit}})`$ | $`p^*(q)`$ | $`q\rho_{\mathrm{crit}}`$ (`W3` base) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `5` | `4` | `1.570168` | `0.363125` | `0.423346` | `+0.19488` | `1.10920` (`> 1`) | `1.53629` | `1.81563` |
| `7` | `3` | `1.295493` | `0.228093` | `0.323481` | `+0.40823` | `0.90109` (`< 1`) | `2.67737` | `1.59665` |
| `11` | `10` | `1.145401` | `0.126943` | `0.219444` | `+0.59978` | `0.74551` (`< 1`) | `5.10588` | `1.39637` |
| `13` | `12` | `1.115127` | `0.103241` | `0.188995` | `+0.65224` | `0.70759` (`< 1`) | `6.36099` | `1.34214` |
| `17` | `8` | `1.080819` | `0.074776` | `0.147916` | `+0.72169` | `0.66028` (`< 1`) | `8.91858` | `1.27119` |

- **`W8-Lp` exact-sum AEP slice blowup at $`q = 5, p = 2`$:** Along the optimal slice $`A = \mathrm{round}(s^* n)`$ ($`s^* = (1-\rho)^2 / (1-(1-\rho)^2)`$), the diagonal $`L^2`$ floor climbs exponentially from `0.566` ($`n = 10`$) and `0.995` ($`n = 25`$) to `3.06` ($`n = 50`$), `34.37` ($`n = 100`$), `414.48` ($`n = 150`$), and `5,147.3` ($`n = 200`$), with normalized log-rate converging to $`\tfrac{1}{2}\log \alpha_2(5, \rho_{\mathrm{crit}}) = +0.05182 > 0`$.
- **`W7` Range-Subspace Strict Monotonicity & `fixedSpike_q` Floor:** Across every tested $`(q, p)`$ (all satisfying $`q\rho_{\mathrm{crit}} > 1`$), the stationary norms $`\lVert \pi_n \rVert_{L^p}`$ grow strictly at every step (`q = 5, p = 1.45`: norms `1.12737 -> 1.20401 -> 1.27000 -> 1.32838`, ratios `1.06798, 1.05481, 1.04596 > 1`; `q = 5, p = 2.0`: norms `1.24340 -> 1.42371 -> 1.59679 -> 1.76442`, ratios `1.14501, 1.12157, 1.10498 > 1`; `q = 7, p = 2.0`: norms `1.56073 -> 1.81612 -> 2.03177`, ratios `1.16364, 1.11874 > 1`), and `fixedSpike_q` density exceeds $`(q\rho_{\mathrm{crit}})^n`$ at every depth (at $`q = 5, n = 4`$: `14.616 >= 10.867`; at $`q = 7, n = 3`$: `8.124 >= 4.070`).

### 2.2 Part 2 — Exact Frontier, `W4-Sharp`, `W10` Clipped Cone, and `shiftQ` Transitivity

- **`baseTransferStep` exact Haar mean conservation:** Verified across `q = 5` ($`n = 1\dots 4`$) and `q = 7` ($`n = 1\dots 3`$) with maximum mean error `3.331e-16`.
- **Supermultiplicativity & Bellman rates $`\gamma_L`$:** Verified across all `10` tested $`(q, \lambda)`$ points (`supermul_ok = True`, `w4_sharp_holds_at_max_n = True`). For $`q = 5, \lambda_{\mathrm{crit}}`$, $`\gamma_1 = 0.34453 < \gamma_2 = 0.41258 < \gamma_3 = 0.54574`$; for $`q = 5, \lambda = 1.30`$, $`\gamma_1 = 0.60461 < \gamma_2 = 0.70439 < \gamma_3 = 0.82075`$, rising steadily toward $`1`$ as $`L`$ grows.
- **`W10` Clipped Cone Collapse (`R_0^k(1)`):** Monotone collapse of $`\mathbb{E}[R_0^k(1)]`$ verified at every step:
  - $`q = 5, \lambda_{\mathrm{crit}}`$ ($`q\rho = 1.8156`$): `1.00000 -> 0.75727 -> 0.62895 -> 0.54403 -> 0.48134 -> 0.43288` ($`k = 0\dots 5`$).
  - $`q = 5, \lambda = 1.45`$ ($`q\rho = 1.5517`$): `1.00000 -> 0.80233 -> 0.69294 -> 0.61878 -> 0.56462 -> 0.52182` ($`k = 0\dots 5`$).
  - $`q = 7, \lambda_{\mathrm{crit}}`$ ($`q\rho = 1.5967`$): `1.00000 -> 0.72302 -> 0.59460 -> 0.51271 -> 0.45461` ($`k = 0\dots 4`$).
- **`DenseOrEmptyColdSet` (`shiftQ` single-cycle transitivity):** Verified exact single cycle of length $`q^r`$ on `Fin (q^r)` for $`q = 5`$ ($`r = 1\dots 4`$, up to `625`), $`q = 7`$ ($`r = 1\dots 3`$, up to `343`), and $`q = 11`$ ($`r = 1, 2`$, up to `121`).

![Figure 1: Wall 4-Sharp exact Cramér ceiling and Wall 10 clipped cone mean collapse](figures/fig1_h021_exact_frontier_and_walls.png)

### 2.3 Part 3 — Exact `q`-Adic Log-Fiber Product Factorization, Master `M1` Identity, and $`p = 1^+`$ Pinsker Bridge

- **Exact `Fraction` Verification:** `expToLift_bijective`, `fiberCoord_injective`, `piFinTilted_fiberCoord_eq_mul`, and exact vanishing outside `range(fiberCoord)` all hold with **zero rational discrepancy** (`0/1`) at `(q=5, ρ=36/100, n=1, 2)` and `(q=7, ρ=23/100, n=1)`.
- **Master `M1` Identity ($`\mathcal{D}_{n+1} - \mathcal{D}_n = H(T_{n+1} \mid Z_n) - \Delta_H`$) & Pinsker Tightness:** Across all `9` regime sweeps (`38` depth transitions), the maximum absolute discrepancy is `5.107e-15` (float64 machine precision) and the exact $`L^1`$ increment $`\Delta L^1_n`$ tracks the Pinsker upper bound $`\sqrt{2\delta_n}`$ tightly (`0.702`–`0.879` ratio). Note that $`\rho = 0.48 > \log_5 2 \approx 0.4307`$ and $`\rho = 0.38 > \log_7 2 \approx 0.3562`$ sit in the subcritical-entropy regime $`\rho > \rho_H(q)`$ (above the dark band $`(\rho_H(q), \log_q 2)`$), where $`\Delta_H < 0`$ forces $`\delta_n \ge -\Delta_H > 0`$ uniformly:

| Regime Sweep | $`\Delta_H = H(\mathrm{Geom}(\rho)) - \log q`$ | Cumulative $`\mathcal{D}_n`$ ($`n = 1\dots N`$) | Per-Level Deficit $`\delta_n`$ ($`n = 0\dots N-1`$) | Max `M1` Error | Pinsker Ratio $`\Delta L^1_n / \sqrt{2\delta_n}`$ |
| :--- | ---: | :--- | :--- | ---: | :--- |
| $`q=5, \rho=0.30`$ (supercrit) | `+0.42678` | `0.299, 0.396, 0.462, 0.509, 0.544` | `0.2986, 0.0978, 0.0657, 0.0465, 0.0352` | `3.3e-15` | `0.702 – 0.855` |
| $`q=5, \rho_{\mathrm{crit}}=0.363`$ | `+0.19488` | `0.340, 0.495, 0.616, 0.714, 0.799` | `0.3402, 0.1550, 0.1206, 0.0985, 0.0843` | `1.3e-15` | `0.755 – 0.872` |
| $`q=5, \rho_H=0.423`$ (entropic) | `+0.00000` | `0.391, 0.618, 0.813, 0.986, 1.145` | `0.3909, 0.2272, 0.1944, 0.1731, 0.1589` | `1.6e-15` | `0.793 – 0.879` |
| $`q=5, \rho=0.48`$ (subcrit, $`\Delta_H<0`$) | `-0.16705` | `0.449, 0.760, 1.043, 1.307, 1.560` | `0.4493, 0.3109, 0.2825, 0.2646, 0.2527` | `1.6e-15` | `0.817 – 0.878` |
| $`q=7, \rho=0.20`$ (supercrit) | `+0.55610` | `0.864, 1.020, 1.116, 1.176` | `0.8637, 0.1565, 0.0962, 0.0597` | `5.1e-15` | `0.812 – 0.871` |
| $`q=7, \rho_{\mathrm{crit}}=0.228`$ | `+0.40823` | `0.869, 1.069, 1.202, 1.292` | `0.8693, 0.1999, 0.1327, 0.0901` | `2.4e-15` | `0.819 – 0.876` |
| $`q=7, \rho_H=0.323`$ (entropic) | `+0.00000` | `0.896, 1.261, 1.549, 1.785` | `0.8963, 0.3646, 0.2879, 0.2364` | `5.0e-16` | `0.839 – 0.872` |
| $`q=7, \rho=0.38`$ (subcrit, $`\Delta_H<0`$) | `-0.19837` | `0.919, 1.387, 1.781, 2.126` | `0.9193, 0.4676, 0.3939, 0.3456` | `6.7e-16` | `0.843 – 0.862` |
| $`q=11, \rho_{\mathrm{crit}}=0.127`$ | `+0.59978` | `0.168, 0.234, 0.273` | `0.1680, 0.0657, 0.0394` | `6.7e-16` | `0.721 – 0.772` |

![Figure 2: Master M1 log-fiber KL deficit and p = 1+ Pinsker bridge tightness](figures/fig2_h021_log_fiber_kl_deficit.png)

## 3. Epistemic Summary: What Is Closed vs. What Remains Open

- **Closed Unconditionally (`[PROVEN]` in Lean 4):**
  - Ten formal walls (`W1`–`W10`) completely delimit the failure modes of operator norms, AEP-band $`L^p`$ truncations, $`L^p_z`$ kernel averaging, naive density clipping, finite-level nonnegative cylinder subsolutions, and subcritical-entropy spectral bounds.
  - The exact asymptotic threshold for $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$ is pinned down identically to a six-term equivalence: `ColdPointExclusionQ` ($`\lambda_{\mathrm{unif}}(q, \lambda) = 0`$, matching both pointwise $`\liminf`$ and $`\limsup`$ infima), Bellman lower rates $`\sup_L \gamma_L = 1`$, supremum lower local dimension $`\sup_x \underline{d}(\pi_\infty, x) = 1`$ (equivalently $`\underline{d}(\pi_\infty, x) \le 1`$ for all $`x \in \mathbb{Z}_q`$), sub-exponential negative moments, and emptiness of the dense-or-empty cold set in $`\mathbb{Z}_q`$.
  - On the information-theoretic track, `H021LogFiberKLDeficit.lean` eliminates all $`L^p`$ ($`p > 1`$) barriers from Brick 1 by proving the exact `M1` cyclic log-convolution identity $`\delta_n = H(T_{n+1} \mid Z_n) - \Delta_H`$ and wiring it directly via finite Pinsker into `L1MixingQ` and `H018`'s Krasikov–Lagarias convergence theorem.
- **Remaining Open Frontier (`[OPEN]`):**
  1. **Direct Frontier Route:** Proving `ColdPointExclusionQ` along a sequence $`\lambda_j \uparrow \lambda_{\mathrm{crit}}(q)`$ (i.e., $`\lambda_{\mathrm{unif}}(q, \lambda_j) = 0`$, or equivalently ruling out dense cold points in $`\mathbb{Z}_q`$ where $`\underline{d}(\pi_\infty, x) > 1`$).
  2. **Information-Theoretic `M1` Route:** Establishing for every $`\lambda \in (1, \lambda_{\mathrm{crit}}(q))`$ a step denominator $`S \ge 4`$ such that every $`b_0 \ge 4S`$ admits a `SparseWordKernelQ` witness $`h_K`$ (Brick 2) paired with polynomial tail summability $`\sum_{j \ge 0} \delta_{m+j} \le C m^{-2A}`$ at exponent $`A > h_K.\kappa`$ for the cyclic log-convolution deficit $`\delta_k = H(T_{k+1} \mid Z_k) - \Delta_H`$ (the $`p = 1^+`$ entropy analogue of additive smoothing on $`\mathbb{Z}/q^n\mathbb{Z}`$).
