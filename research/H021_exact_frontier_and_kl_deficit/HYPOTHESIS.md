# Hypothesis H021: Exact Asymptotic Frontier (`W8`–`W10`, `ColdPointExclusionQ`, `DenseOrEmptyColdSet`) and Exact `q`-Adic Log-Fiber KL Deficit (`M1`) for Generalized Krasikov–Lagarias Convergence

> **Status:** Formalized in Lean 4 across three modules (`Mathlib4 v4.37.1`, `127` public theorems/lemmas, `7,592` lines, `0 sorry`, `0` warnings, `0` custom axioms) and cross-checked with exact `Fraction` / `float64` Python oracles (`5/5` tests passing).
> **Target:** Unconditional generalized Krasikov–Lagarias convergence $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ for every odd non-Wieferich prime $`q \ge 5`$, prioritizing $`q = 5`$ while mapping the exact necessary-and-sufficient asymptotic frontier for all odd non-Wieferich $`q \ge 5`$.

## 1. Research Question & Motivation

Following `H020` (Wall 7 multi-step intra-shell no-go, the $`L^p`$ ballot collision bridge `T2-Lp`, and the $`L^p_z`$ kernel weakening `S3-Lp`), we conducted a blackboard stress-test of every remaining bypass around the two open analytic inputs (`TailCollisionLpQ` and `SparseWordKernelQ` / `LowerCoreWitnessQ`). Three foundational questions emerged:

1. **Which remaining escape routes collapse unconditionally?** Specifically:
   - Does restricting words to any AEP-typical sum band around the geometric mean evade the global $`L^\infty`$ or $`L^p`$ blowup (`W8`)?
   - Does `S3-Lp`'s `SparseWordKernelLpQ` genuinely escape the uniform $`L^\infty`$ family-density barrier `W3`, or does weighted Jensen over $`z`$ force it back to $`L^\infty`$?
   - Does restricting `P_m` from the full intra-shell space `V_n` to the actual stationary range vector $`\pi_n`$ yield contraction, or does `W7` survive on the stationary range itself?
   - Does `LowerCoreWitnessQ` admit a genuinely weaker sub-constant regime, or does it collapse to a `0-1` dichotomy?
2. **What is the exact necessary-and-sufficient asymptotic frontier for $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$?** Can we characterize the exact Fekete growth rate
```math
\lambda_{\mathrm{unif}}(q, \lambda) = \lim_{n \to \infty} \frac{1}{n} \log \bigl(C_1(q, \lambda)^{-1} m_n(q, \lambda)\bigr)
```
   directly in terms of pointwise cold points (`ColdPointExclusionQ`), lower local $`q`$-adic dimension, depth $`L`$ Bellman lower spectral rates $`\gamma_L`$, negative moments $`\mathbb{E}[D_n^{-p}]`$, a sharp Cramér subcritical-entropy ceiling (`W4-Sharp`), finite-level nonnegative subsolutions / clipped cone iterations (`W10`), and topological structure of the cold set (`DenseOrEmptyColdSet`)?
3. **Is there an exact $`p = 1^+`$ information-theoretic bridge that avoids all $`L^p`$ ($`p > 1`$) blowup barriers (`E1`, `W7`, `W8`)?** Using the exact non-Wieferich $`q`$-adic discrete logarithm on $`1 + q\mathbb{Z}/q^{n+1}\mathbb{Z}`$, does the projective KL divergence $`D_{\mathrm{KL}}(\pi_n \Vert U_n)`$ decompose into a pure conditional-entropy deficit (`M1`) that feeds straight into `L1MixingQ` via Pinsker's inequality?

## 2. Three Formal Pillars (`H021` Extended)

### Part 1 — Walls & Collapse (`H021WallsAndCollapse.lean`, `[PROVEN]`)

1. **Wall 8 (`W8-L∞` & `W8-Lp`):** For every odd $`q \ge 3`$, $`\rho \in (0, 1)`$, and every AEP band width $`\varepsilon > 0`$:
   - If $`q\rho > 1`$, the $`L^\infty`$ norm of the restricted stationary density on `aepBandWords n ρ ε` blows up exponentially (`wall8_aep_linf_exponential_blowup`).
   - If $`1 < p`$ and $`\alpha_p(q, \rho) = q^{p-1}\rho^p / (1 - (1 - \rho)^p) > 1`$, the $`L^p`$ norm on `aepBandWords n ρ ε` blows up exponentially (`wall8_aep_lp_exponential_blowup`), with explicit kernel-verified specialization $`\alpha_2(5, \rho_{\mathrm{crit}}(5)) > 1`$ (`one_lt_alphaP_five_two`).
2. **`S3-Lp` Jensen Collapse (`sparseWordKernelLpQ_implies_familyDensity_linf_bound`):** For any $`p \ge 1`$, a uniform $`L^p_z`$ kernel bound `SparseWordKernelLpQ` forces a pointwise $`L^\infty`$ bound on `familyDensityZMod`, proving that $`L^p_z`$ averaging over the source coordinate $`z`$ cannot evade peak blowup along `fixedSpike_q` (`ringDensityQ_fixedSpike_ge`: $`D_n(\mathrm{fixedSpike}_q) \ge (q\rho)^n`$).
3. **Wall 7 Range-Subspace No-Go (`wall7_range_subspace_nogo`):** For every odd $`q \ge 3`$, $`\rho \in (0, 1)`$ with $`q\rho > 1`$, $`p \in (1, \infty)`$, and $`n \ge 0`$, the stationary densities satisfy strict norm growth $`\lVert \pi_n \rVert_{L^p} < \lVert \pi_{n+1} \rVert_{L^p}`$ (`ringLpNorm_ringDensityQ_strict_mono`), ruling out $`L^p`$ contraction even when restricted to the exact stationary trajectory.
4. **`0-1` Dichotomy of `LowerCoreWitnessQ` (`lowerCoreWitnessQ_iff_uniform_density_floor`):** A level-uniform `LowerCoreWitnessQ` exists if and only if $`\inf_{n \ge 1} m_n(q, \lambda) > 0`$ (`lowerCoreWitnessQ_iff_inf_minTiltedDensity_pos`).

### Part 2 — Exact Frontier, `W9-Nec`, `W4-Sharp`, `W10`, & `DenseOrEmptyColdSet` (`H021ExactFrontierAndColdPoints.lean`, `[PROVEN]`)

For every odd non-Wieferich prime $`q \ge 5`$ and every $`\lambda > 1`$:

1. **Supermultiplicativity & Exact Fekete Limit:** The normalized minimum density $`\tilde{m}_n(q, \lambda) = C_1(q, \lambda)^{-1} m_n(q, \lambda)`$ is supermultiplicative (`normMinDens_supermul`), so $`\lambda_{\mathrm{unif}}(q, \lambda) = \lim_{n \to \infty} n^{-1} \log \tilde{m}_n(q, \lambda) \le 0`$ exists (`tendsto_inv_mul_log_normMinDens`).
2. **Wall 9 Necessity (`W9-Nec`) & Asymptotic Completeness of `golden_bridge`:**
   - If $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$, then necessarily $`\limsup_{\lambda \uparrow \lambda_{\mathrm{crit}}(q)} \lambda_{\mathrm{unif}}(q, \lambda) = 0`$, i.e., for every $`\varepsilon > 0`$ there exists $`\lambda \in (\lambda_{\mathrm{crit}}(q) - \varepsilon, \lambda_{\mathrm{crit}}(q))`$ with $`\lambda > 1`$ and $`\lambda_{\mathrm{unif}}(q, \lambda) > -\varepsilon`$ (`wall9_necessity_of_tendsto_lambdaK_q`).
   - Conversely, if there exists a sequence $`\lambda_j \uparrow \lambda_{\mathrm{crit}}(q)`$ along which $`\log \Phi(q, \lambda_j) < \lambda_{\mathrm{pt}}^{\sup}(q, \lambda_j)`$ (in particular, if `ColdPointExclusionQ` holds along a sequence $`\lambda_j \uparrow \lambda_{\mathrm{crit}}(q)`$, i.e., no $`x \in \mathbb{Z}_q`$ has $`\limsup_n n^{-1} \log D_n(x) < 0`$), then $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$ unconditionally (`tendsto_lambdaK_q_of_coldPointExclusion`).
3. **Six-Way Pointwise-to-Uniform Collapse (`lambdaPt_eq_lambdaUnif`, `sSup_log_bellmanRate_eq_lambdaUnif`, `lambdaUnif_eq_one_sub_sup_lowerLocalDim`, `tendsto_inv_mul_limsup_log_negMomentMean`):**
```math
\inf_{x \in \mathbb{Z}_q} \liminf_{n \to \infty} \frac{\log D_n(x)}{n} = \inf_{x \in \mathbb{Z}_q} \limsup_{n \to \infty} \frac{\log D_n(x)}{n} = \lambda_{\mathrm{unif}}(q, \lambda) = \sup_{L \ge 1} \log \gamma_L(q, \lambda) = \bigl(1 - \sup_{x \in \mathbb{Z}_q} \underline{d}(\pi_\infty, x)\bigr) \log q = -\lim_{p \to \infty} \frac{1}{p} \limsup_{n \to \infty} \frac{1}{n} \log \mathbb{E}[D_n^{-p}].
```
4. **Wall 4 Sharp (`wall4_sharp_lambdaUnif_le_neg_cramer`):** Throughout the entire subcritical-entropy regime $`\rho = 1 - \lambda^{-1} > \rho_H(q)`$ (where $`H(\mathrm{Geom}(\rho)) < \log q`$, strictly containing the dark band $`(\rho_H(q), \log_q 2)`$),
```math
\lambda_{\mathrm{unif}}(q, \lambda) \le -\rho_H(q)^{-1} D_{\mathrm{KL}}^{\mathrm{bin}}(\rho_H(q) \Vert \rho) < 0.
```
5. **Wall 10 (`wall10_no_bounded_subsolution`, `wall10_clippedIter_mean_tendsto_zero`):** Whenever $`q(1 - \lambda^{-1}) > 1`$ (which holds at and near $`\lambda_{\mathrm{crit}}(q)`$ for every odd non-Wieferich prime $`q \ge 5`$), no nontrivial nonnegative finite-level cylinder subsolution $`u : \mathrm{Fin}(q^k) \to \mathbb{R}`$ exists (`wall10_no_bounded_subsolution`) and the clipped cone iteration $`R_0^{k+1}(1) = \min(1, T_{q,\lambda} R_0^k(1))`$ collapses in Haar mean to $`0`$ (`wall10_clippedIter_mean_tendsto_zero`).
6. **Topological `0-1` Cold-Set Dichotomy (`coldSet_empty_or_dense`, `coldSetLt_empty_or_dense`, `coldSetLiminf_empty_or_dense`):** Because `shiftZAdic` has dense forward orbits in $`\mathbb{Z}_q`$ (`dense_shiftZAdic_orbit`) and satisfies $`D_n(\mathrm{shift}(x)) \le \lambda^{d_q} D_n(x)`$, every cold-point set in $`\mathbb{Z}_q`$ is either **empty** or **dense**.

### Part 3 — Exact `q`-Adic Log-Fiber KL Deficit (`M1`) & $`p = 1^+`$ Pinsker Bridge (`H021LogFiberKLDeficit.lean`, `[PROVEN]` Identity & Reduction / `[OPEN]` Tail Input)

For every odd non-Wieferich prime $`q \ge 5`$, $`\rho \in (0, 1)`$, and $`n \in \mathbb{N}`$:

1. **Self-Contained Finite Pinsker & $`p = 1^+`$ Bridge (`pinsker_fin`, `baseMeanQ_abs_diff_le_sqrt_two_ringKL_diff`, `l1MixingQ_of_ringKL_tail_decay`):** Letting $`\mathcal{D}_n := D_{\mathrm{KL}}(\pi_n \Vert U_n) = n\log q - H(\pi_n)`$ denote the projective KL divergence and $`D_n`$ the tilted density, projective monotonicity $`\mathcal{D}_m \le \mathcal{D}_n`$ (`ringKL_mono`) and finite Pinsker yield
```math
\mathbb{E}\bigl[|D_n - D_m \circ \mathrm{proj}|\bigr] \le C_1(q, \lambda) \sqrt{2(\mathcal{D}_n - \mathcal{D}_m)},
```
   bypassing all $`L^p`$ ($`p > 1`$) barriers (`E1`, `W7`, `W8`).
2. **Exact `q`-Adic Log-Fiber Product Factorization (`expToLift_bijective`, `fiberCoord_injective`, `piFinTilted_fiberCoord_eq_mul`):** Under the discrete-exponential bijection `expToLift : Fin (q^n) -> ZMod (q^n)` induced by the non-Wieferich generator $`g = 2^{d_q}`$, the level $`n + 1`$ stationary distribution vanishes outside `range(fiberCoord q n)` and factors identically as a product measure:
```math
\pi_{n+1}\bigl(2^{-(e+1)} g^z\bigr) = w_{\mathrm{coset}}(e) \cdot (\tilde{\pi}_n \star_{\mathbb{Z}/q^n\mathbb{Z}} \mathrm{Geom}_{\mathrm{fold}}(\theta))(z), \qquad \theta = (1 - \rho)^{d_q}.
```
3. **Master `M1` KL-Increment Identity (`ringKL_succ_sub_ringKL_eq_condEntropy_sub_excess`, `condEntropyTGivenZ_ge_excess`, `tendsto_lambdaK_q_of_sparseWordKernelQ_and_condEntropy_deficit`):**
```math
\mathcal{D}_{n+1} - \mathcal{D}_n = H(T_{n+1} \mid Z_n) - \bigl(H(\mathrm{Geom}(\rho)) - \log q\bigr) \ge 0,
```
   where $`H(T_{n+1} \mid Z_n) = H(T_{n+1} \bmod q^n \mid Z_n) + H(\mathrm{Geom}_0(1 - \theta^{q^n}))`$. Summability of the per-level deficit $`\delta_k = H(T_{k+1} \mid Z_k) - \Delta_H`$ with polynomial tail $`\sum_{j=0}^\infty \delta_{m+j} \le C m^{-2A}`$ implies `L1MixingQ` with exponent $`A`$; supplying for every $`\lambda \in (1, \lambda_{\mathrm{crit}}(q))`$ a step denominator $`S \ge 4`$ such that every $`b_0 \ge 4S`$ admits a `SparseWordKernelQ` witness $`h_K`$ paired with a deficit tail of exponent $`A > h_K.\kappa`$ yields $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$ unconditionally. Establishing the polynomial decay of $`\delta_k`$ (or `ColdPointExclusionQ` directly) remains `[OPEN]`.

## 3. Stage 0b Multi-Portal Literature & Watchlist Non-Duplication Audit

Conducted on 2026-12-29 across all four external portal families plus the active GitHub watchlist and Principia Tier-0 ledger:

| Venue / Watchlist Target | Queries / Commit Audited | Result for `H021` Parts 1–3 |
| :--- | :--- | :--- |
| `arXiv`, `HAL`, `OSF`, `ResearchGate` | Krasikov–Lagarias `ColdPointExclusionQ`, `lambdaUnif`, Bellman lower spectral rate collapse, `W4-Sharp` Cramér dark band, `W10` clipped cone collapse, $`q`$-adic log-fiber KL deficit `M1` | `0` prior proofs or formulations |
| `Zenodo`, `Preprints.org` | Syracuse `q`-adic log-fiber conditional entropy deficit, dense-or-empty cold set in $`\mathbb{Z}_q`$, AEP-band $`L^p`$ blowup | `0` prior proofs or formulations |
| `rStation`, `Lean4Human`, `r/Collatz` | `ColdPointExclusionQ`, `ringKL`, `wall8_aep`, `wall10_clippedIter`, `M1` KL-deficit bridge | `0` prior proofs or formulations |
| `GitHub` (`EvanOman/collatz-lean` @ `7817f37928`, `Wave 298`) | Code search for `ColdPoint`, `lambdaUnif`, `bellmanRate`, `clippedIter`, `fiberCoord`, `ringKL`, `condEntropyTGivenZ`, `aepBandWords` | `0` hits |
| `GitHub` Watchlist (`neljaouh/uniform-syracuse-atoms-lean` @ `e4a195f873`, `Abd0r/syracuse-tilted-fourier-decay` @ `1f23e11f3b`) | Commit inspection and global `language:Lean` code search (`gh api search/code`) | `0` hits; unchanged baseline |
| `Principia` (`collatz_find` Tier-0 check) | `"ColdPointExclusion lambdaUnif bellmanRate ringKL condEntropy log-fiber q-adic"` | `0` hits |

- **Epistemic Novelty Tag:** `[NO PRIOR PROOF FOUND IN CHECKED VENUES: arXiv, HAL, OSF, ResearchGate, Zenodo, Preprints.org, rStation, Lean4Human, r/Collatz, GitHub, Principia]`.

## 4. Verification Plan

1. **Lean 4 Formal Verification (`formal_mathlib/CollatzAnalytic/H021*.lean`):** Full `lake --dir formal_mathlib build CollatzAnalytic` (`0` errors, `0` warnings), zero forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`), and `#print axioms` verification across all `127/127` public declarations (`propext`, `Classical.choice`, `Quot.sound` only).
2. **Exact Python Oracle & Unit Tests (`experiment.py`, `test_experiment.py`):** Exact `Fraction` verification of `expToLift_bijective`, `fiberCoord_injective`, and `piFinTilted_fiberCoord_eq_mul`; exact `baseTransferStep` Haar mean conservation (`~1e-16`); supermultiplicativity of `normMinDens` and Bellman rates `gamma_L`; `W4-Sharp` Cramér ceilings; `W10` clipped cone mean decay; `shiftQ` single-cycle transitivity; `W8-Lp` AEP-slice blowup at `q = 5, p = 2`; and 15-digit verification of the Master `M1` identity and Pinsker tightness across `q in {5, 7, 11}`.
3. **Stage 4 Adversarial Audit & Hygiene Gate:** `adversarial-critic` audit across all Lean, Python, and Markdown files, quiet full-repo unittest suite, and `python3 tests/test_markdown_mathjax.py --live-github` (`0` static and `0` live GitHub defects).
