# Results — Hypothesis H020: Wall 7 (Multi-Step Intra-Shell $`L^p`$ No-Go) & $`L^p`$ Weakening Bridges (`T2-Lp`, `S3-Lp`)

> **Verdict:** All three formal pillars (`W7`, `T2-Lp`, `S3-Lp`) are **`[PROVEN]`** in Lean 4 (`Mathlib4 v4.37.1`, `0 sorry`, `0` warnings, `89/89` callable public declarations strictly within `[propext, Classical.choice, Quot.sound]`) and cross-verified to machine precision ($`\le 8.88 \times 10^{-16}`$ vs. exact `Fraction` matrices, plus non-circular `H018.stepZMod` word-enumeration parity) by the reproducible Python oracle.
> **Open Frontier Honesty:** Pillar 1 (`W7`) is an **unconditional** no-go theorem that permanently closes multi-step intra-shell operator-norm contraction for every odd $`q \ge 3`$, $`\rho \in (0, 1)`$, $`m \ge 1`$, and $`p \in (1, \infty)`$. Pillars 2 (`T2-Lp`) and 3 (`S3-Lp`) are **`[PROVEN]`** reduction bridges (`[CONDITIONAL]` KL convergence corollaries); their analytic inputs (`TailCollisionLpQ`, `SparseWordKernelLpQ`, and `DensityLpQ`) remain **`[OPEN]`**.

---

## 1. Lean 4 Formalization Audit (`Mathlib4 v4.37.1`)

- **Module:** `formal_mathlib/CollatzAnalytic/H020MultistepNoGoAndLpBridges.lean` (`4,777` lines), registered in `formal_mathlib/CollatzAnalytic.lean`.
- **Build & Hygiene:** `lake --dir formal_mathlib build CollatzAnalytic` exits with `0` errors and `0` warnings. Static forbidden-token sweep (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`): `0` hits.
- **Axiom Audit:** `#print axioms` verified across all **`89/89`** callable public declarations (`19` public theorems, `50` lemmas, `20` defs; plus `4` public structures = `93` top-level public declarations): `0` non-standard axioms (every declaration uses strictly a subset of `{propext, Classical.choice, Quot.sound}`).

| Pillar | Key Formalized Declarations (`H020MultistepNoGoAndLpBridges.lean`) | Epistemic Status |
| :--- | :--- | :--- |
| **0 (Discrete $`L^p`$)** | `ringLpNorm_add_le`, `sum_mul_rpow_le`, `ringMeanQ_mul_le_ringLpNorm`, `ringLpNorm_interp_l1_ls`, `ringLpPow_condExpZMod_le`, `ringLpNorm_ringDensityQ_mono` | **`[PROVEN]`** |
| **1 (`W7` No-Go)** | `syracuseTransferZMod_ringDensityQ`, `syracuseTransferZMod_isIntraShell`, `ringLpNorm_syracuseTransferZMod_le`, `ringLpNorm_ringDensityQ_ge_div_ord`, `exists_intraShell_syracuseTransferZMod_ge`, `tendsto_intraShellOpNorm_syracuseTransferZMod`, `wall7_multistep_intrashell_lp_nogo`, `ringLpNorm_two_sq_eq_primitive_fourier` | **`[PROVEN]`** (Unconditional, all odd $`q \ge 3`$) |
| **2 (`T2-Lp`)** | `TailCollisionLpQ`, `tailCollisionLpQ_of_tailCollisionL2Q`, `tendsto_ballotTailQ_diag_lp_zero`, `high_regime_ringMeanQ_decay_lp`, `l1MixingQ_of_fourierDecay_and_tailCollisionLpQ`, `tendsto_lambdaK_q_of_fourier_tailLp_and_sparseKernel` | **`[PROVEN]`** reduction / **`[CONDITIONAL]`** KL |
| **3 (`S3-Lp`)** | `LowerCoreWitnessQ`, `persistent_cylinder_of_lowerCoreWitnessQ`, `tendsto_lambdaK_q_of_lowerCoreWitnessQ`, `SparseWordKernelLpQ`, `sparseWordKernelLpQ_of_sparseWordKernelQ`, `DensityLpQ`, `abs_familyTransportZMod_le_lp_interp`, `coreWitnessQ_of_sparseWordKernelLpQ_densityLp_and_l1MixingQ`, `tendsto_lambdaK_q_of_fourier_tailLp_densityLp_and_sparseKernelLp` | **`[PROVEN]`** reduction / **`[CONDITIONAL]`** KL |

---

## 2. Pillar 1 (`W7`): Exact Verification of Multi-Step Intra-Shell $`L^p`$ No-Go

### 2.1 Exact `Fraction` Operator Verification (`[PROVEN]` + Non-Circular Oracle)

Matching `H018SparseWordKernelAndCoreWitness.lean`'s exact 1-step pullback `stepZMod` ($`2^{a+1} y \equiv 1 \pmod q`$, $`a \ge 0`$), periodicity $`d_{n+1} = \mathrm{ord}_{q^{n+1}}(2)`$ collapses the infinite geometric series algebraically with zero truncation error. Across all `5` rational test configurations (`q = 3, rho = 1/3`, `q = 5, rho = 9/25`, `q = 7, rho = 23/100`, $`m \in \{1, 2\}`$, $`n = 1`$), the exact `Fraction` oracle confirmed:
- Exact closed-form `H018` parity: $`\pi_1^{(3, 1/3)} = (0, 6/5, 9/5)`$ and non-circular direct word enumeration (`M_cut = 35`) for $`q = 5, m = 2, n = 1`$ matching within $`< 5 \times 10^{-6}`$ (truncation tail bound),
- Exact stationarity $`P_m \pi_n = \pi_{n+m}`$ (`5/5` exact rational equality),
- Exact intra-shell invariance $`\mathbb{E}[P_m g \mid \mathbb{Z}/q^{n+m-1}\mathbb{Z}] = 0`$ (`5/5` exact zero),
- Float64 periodic-collapsed matrix parity against exact `Fraction`: maximum absolute error $`8.882 \times 10^{-16}`$.

### 2.2 Finite-Level Intra-Shell $`L^2`$ Operator Norms & Small-Depth Behavior (`[EMPIRICAL]` Witness of `[PROVEN]` Limit)

Using exact analytic Helmert orthonormal bases for $`V_n`$ and $`V_{n+m}`$, every SVD check showed Frobenius intra-shell leakage $`\le 1.53 \times 10^{-14}`$ and obeyed the proven upper bound $`\lVert P_m \rVert_{V_n^{(2)} \to V_{n+m}^{(2)}} \le \lVert \pi_m \rVert_{L^2}`$ (`tendsto_intraShellOpNorm_syracuseTransferZMod` proves asymptotic convergence as $`n \to \infty`$, not monotonicity in finite $`n`$):

| $`q`$ | $`\rho`$ | $`m`$ | $`n`$ | $`\lVert P_m \rVert_{V_n^{(2)} \to V_{n+m}^{(2)}}`$ | Limit $`\lVert \pi_m \rVert_{L^2}`$ | Ratio to Limit | Floor $`\sqrt{q / d_q}`$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 0.333333 | 1 | 1 | 0.541510 | 1.249000 | 0.4336 | 1.224745 |
| 3 | 0.333333 | 1 | 2 | 0.965409 | 1.249000 | 0.7729 | 1.224745 |
| 3 | 0.333333 | 1 | 3 | 1.203171 | 1.249000 | 0.9633 | 1.224745 |
| 3 | 0.333333 | 1 | 4 | 1.243626 | 1.249000 | 0.9957 | 1.224745 |
| 3 | 0.333333 | 2 | 1 | 0.463468 | 1.313092 | 0.3530 | 1.224745 |
| 3 | 0.333333 | 2 | 2 | 0.814257 | 1.313092 | 0.6201 | 1.224745 |
| 3 | 0.333333 | 2 | 3 | 1.028976 | 1.313092 | 0.7836 | 1.224745 |
| 3 | 0.333333 | 2 | 4 | 1.026434 | 1.313092 | 0.7817 | 1.224745 |
| 3 | 0.333333 | 3 | 1 | 0.365068 | 1.338014 | 0.2728 | 1.224745 |
| 3 | 0.333333 | 3 | 2 | 0.659215 | 1.338014 | 0.4927 | 1.224745 |
| 3 | 0.333333 | 3 | 3 | 0.835974 | 1.338014 | 0.6248 | 1.224745 |
| 5 | 0.363125 | 1 | 1 | 1.079904 | 1.243399 | 0.8685 | 1.118034 |
| 5 | 0.363125 | 1 | 2 | 1.234293 | 1.243399 | 0.9927 | 1.118034 |
| 5 | 0.363125 | 1 | 3 | 1.243029 | 1.243399 | 0.9997 | 1.118034 |
| 5 | 0.363125 | 2 | 1 | 1.166717 | 1.423710 | 0.8195 | 1.118034 |
| 5 | 0.363125 | 2 | 2 | 1.318355 | 1.423710 | 0.9260 | 1.118034 |
| 5 | 0.363125 | 2 | 3 | 1.336477 | 1.423710 | 0.9387 | 1.118034 |
| 7 | 0.228093 | 1 | 1 | 1.055263 | 1.560729 | 0.6761 | 1.527525 |
| 7 | 0.228093 | 1 | 2 | 1.540907 | 1.560729 | 0.9873 | 1.527525 |
| 7 | 0.228093 | 2 | 1 | 1.011186 | 1.816123 | 0.5568 | 1.527525 |
| 7 | 0.228093 | 2 | 2 | 1.490294 | 1.816123 | 0.8206 | 1.527525 |

> **Key Diagnostic Takeaway:** At small depth $`n`$ (e.g., $`q = 3, m = 1, n \in \{1, 2\}`$ or $`q = 3, m = 3, n \in \{1, 2, 3\}`$), the finite-level intra-shell norm can sit below $`1`$ (and can exhibit mild finite $`n`$ non-monotonicity, as at $`q = 3, m = 2`$: $`1.028976`$ at $`n = 3`$ vs. $`1.026434`$ at $`n = 4`$) because $`\mathbb{Z}/q^{n-1}\mathbb{Z}`$ is still too small to embed a wide $`BS(1, 2)`$ Følner box. Asymptotically as $`n \to \infty`$, Wall 7 forces convergence to $`\lVert \pi_m \rVert_{L^p}`$, which grows **monotonically in $`m`$** above the universal floor $`(q / d_q)^{1 - 1/p} > 1`$ (e.g., at $`q = 5, p = 2`$: $`1.2434 \to 1.4237 \to 1.5968 \to 1.7644`$; at $`q = 5, p = 1.45`$: $`1.1274 \to 1.2040 \to 1.2700 \to 1.3284`$; at $`q = 7, p = 2`$: $`1.5607 \to 1.8161 \to 2.0318`$).

### 2.3 Constructive $`BS(1, 2)`$ Følner Wave Saturation (`[PROVEN]` Formula)

Evaluating Lean's exact constructive lower bound `ringLpPow_syracuseTransferRestrict_folnerWave_ge` (`B = m * (M + 1)`, `K >= 2B + 1`, `L >= 2K + B + 1`, subtracting `||pi_full - pi_box||_{L^p}`) confirms rapid saturation above $`99.3\%`$ of $`\lVert \pi_m \rVert_{L^p}`$ (and `test_experiment.py` directly verifies the inequality by applying the exact operator to `folnerWave` on $`\mathbb{Z}/5^8\mathbb{Z}`$ at $`M = 0, K = 3, L = 8`$ where $`2^{2K+L+2} = 65536 < 5^7 = 78125`$):

- $`q = 5, m = 1, p = 2.0, M = 24, K = 5000, L = 10100`$: constructive lower bound $`1.237139`$ vs. limit $`1.243399`$ (`99.50%` saturation).
- $`q = 5, m = 2, p = 2.0, M = 24, K = 10000, L = 20100`$: constructive lower bound $`1.416518`$ vs. limit $`1.423710`$ (`99.49%` saturation).
- $`q = 5, m = 2, p = 1.5, M = 24, K = 10000, L = 20100`$: constructive lower bound $`1.216782`$ vs. limit $`1.225016`$ (`99.33%` saturation, strictly above floor $`1.077217`$).
- $`q = 7, m = 1, p = 2.0, M = 40, K = 8000, L = 16100`$: constructive lower bound $`1.552635`$ vs. limit $`1.560729`$ (`99.48%` saturation).
- $`q = 7, m = 2, p = 2.0, M = 40, K = 16000, L = 32100`$: constructive lower bound $`1.806624`$ vs. limit $`1.816123`$ (`99.48%` saturation, strictly above floor $`1.527525`$).

![Wall 7 Multi-Step Intra-Shell L^p No-Go](figures/fig1_h020_wall7_intrashell_nogo.png)

---

## 3. Pillars 2 & 3 (`T2-Lp` and `S3-Lp`): Phase Diagrams & Quantitative Windows

### 3.1 Critical $`L^p`$ Moment Boundaries and Bridge Coupling Across Primes $`q \ge 5`$

| $`q`$ | $`d_q`$ | $`\lambda_{\mathrm{crit}}(q)`$ | $`\rho_{\mathrm{crit}}(q)`$ | $`\alpha_2(q, \rho_{\mathrm{crit}})`$ | $`p^*(q)`$ | `T2-Lp` $`p_{\mathrm{tail}}`$ | Coupling Cap $`2(p_{\mathrm{tail}} - 1)`$ | `S3-Lp` Witness $`(s_{\mathrm{den}}, p_{\mathrm{ker}})`$ | $`\theta`$ | Mixing Mult. $`(1 - \theta)^{-1}`$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- | ---: | ---: |
| 5 | 4 | 1.570168 | 0.363125 | **1.1092** (`> 1`) | **1.5363** | 1.45 | 0.90 | `(1.45, 4.0)` | 0.8056 | 5.143 |
| 7 | 3 | 1.295493 | 0.228093 | 0.9011 | 2.6774 | 2.00 | 2.00 | `(2.00, 2.5)` | 0.8000 | 5.000 |
| 11 | 10 | 1.145401 | 0.126943 | 0.7455 | 5.1059 | 2.00 | 2.00 | `(2.00, 2.5)` | 0.8000 | 5.000 |
| 13 | 12 | 1.115127 | 0.103241 | 0.7076 | 6.3610 | 2.00 | 2.00 | `(2.00, 2.5)` | 0.8000 | 5.000 |
| 17 | 8 | 1.080819 | 0.074776 | 0.6603 | 8.9186 | 2.00 | 2.00 | `(2.00, 2.5)` | 0.8000 | 5.000 |
| 19 | 18 | 1.070217 | 0.065610 | 0.6444 | 10.2142 | 2.00 | 2.00 | `(2.00, 2.5)` | 0.8000 | 5.000 |

- **What `T2-Lp` achieves at $`q = 5`$:** Setting $`p_{\mathrm{tail}} = 1.45 < p^*(5) \approx 1.5363`$ yields single-step affine moment factor $`\alpha_{1.45}(5, \rho_{\mathrm{crit}}(5)) \approx 0.9891 < 1`$ (avoiding the single-step diagonal blowup barrier `E1` in Brick 1) while preserving a wide coupling margin $`c_{\mathrm{tail}} < 0.90 c_F`$ with zero slicing penalty and identical decay rate $`c_{\mathrm{eff}} = (2(p - 1) c_F - c_{\mathrm{tail}}) / p`$ for both the $`L^p`$ Markov bad-mass tail and the cap-interpolated $`L^p \to L^2`$ Parseval term. Controlling overlapping preimages to prove `TailCollisionLpQ` itself remains `[OPEN]`.
- **What `S3-Lp` achieves:** Choosing $`s_{\mathrm{den}} = 1.45 < p^*(5)`$ and $`p_{\mathrm{ker}} = 4.0 > s_{\mathrm{den}} / (s_{\mathrm{den}} - 1) \approx 3.222`$ for $`q = 5`$ (or $`s_{\mathrm{den}} = 2.0, p_{\mathrm{ker}} = 2.5`$ for $`q \ge 7`$) removes the pointwise $`\max_z`$ requirement of `SparseWordKernelQ` cleanly, trading it for an $`L^{p_{\mathrm{ker}}}`$ average over $`z`$ plus a polynomial $`L^{s_{\mathrm{den}}}`$ moment bound on `ringDensityQ` (`DensityLpQ`). Because `l1MixingQ_of_fourierDecay_and_tailCollisionLpQ` produces `L1MixingQ` for *every* real exponent $`A`$, the increased mixing exponent $`A > (\kappa + \beta \theta) / (1 - \theta)`$ is absorbed automatically inside `tendsto_lambdaK_q_of_fourier_tailLp_densityLp_and_sparseKernelLp`. Note honestly that `alpha_s < 1` does not automatically prove `DensityLpQ`: at $`q = 5, s = 1.45`$, exact $`\lVert \pi_m \rVert_{L^{1.45}}`$ still increases across $`m = 1 \dots 4`$ ($`1.1274 \to 1.2040 \to 1.2700 \to 1.3284`$), so proving polynomial $`L^s`$ growth remains `[OPEN]`.

### 3.2 Honest Negative Verification: Why Naive `S3-Trunc` Fails Without `DensityLpQ`

Attempting to bypass `DensityLpQ` by truncating $`D_m`$ at a height $`L_j`$ using only `L1MixingQ` fails quantitatively for $`q = 5`$:
- At $`\rho_{\mathrm{crit}}(5) \approx 0.363125`$, the `fixedSpike_q` (`H017:1107-1109, 1257`) per-level multiplier is $`q \rho_{\mathrm{crit}}(5) \approx 1.8156 > 1`$ ($`\lambda_{\mathrm{crit}}(5) \approx 1.5702 > \lambda_\infty(5) = 1.25`$), confirming `W3` ($`D_\infty \notin L^\infty`$) and ruling out any fixed $`L`$ truncation.
- For a growing cap $`L = q^k`$ bounded via polynomial `L1MixingQ` ($`A = 10, p_{\mathrm{ker}} = 4`$), the bound $`L^{1/p} k^{-A(1 - 1/p)}`$ dips transiently to $`5.46 \times 10^{-7}`$ at $`k = 20`$ before exploding exponentially to $`2.37 \times 10^5`$ at $`k = 120`$ and $`2.68 \times 10^{11}`$ at $`k = 160`$.

![Pillar T2-Lp and S3-Lp Phase Diagram](figures/fig2_h020_lp_bridges_phase_diagram.png)

---

## 4. Updated Strategic Map Toward Unconditional Convergence

1. **Permanently Closed (`W7`):** Every operator-norm contraction strategy on intra-shell spaces $`V_n^{(p)} \to V_{n+m}^{(p)}`$ ($`1 < p < \infty`$, fixed $`m \ge 1`$, any odd $`q \ge 3`$, any $`\rho \in (0, 1)`$) is dead. Any future direct attack on $`\pi_\infty \in L^p(\mathbb{Z}_q)`$ must exploit **vector-specific alignment/cancellation** of the actual stationary Fourier vector $`\widehat{\pi_\infty}\lvert_{S_{r-m}}`$ rather than worst-case operator norms (which are saturated by $`BS(1, 2)`$ Følner waves).
2. **Sharpest Remaining Open Bricks (`[OPEN]`):**
   - **Brick 1 (`TailCollisionLpQ` at $`1 < p < p^*(q)`$):** Freed from `E1`'s single-step $`L^2`$ blowup at $`q = 5`$; still requires sub-quasipolynomial flattening of supercritical left-prefix ballot tails in $`L^p`$ ($`1 < p < 1.536`$ for $`q = 5`$, or $`p = 2`$ for $`q \ge 7`$).
   - **Brick 2 (`SparseWordKernelLpQ` + `DensityLpQ`, or direct `SparseWordKernelQ`):** Freed from pointwise $`\max_z`$ in `S3-Lp`, and also open to direct combinatorial/number-theoretic proof for `selectedPrefixesQ`.
3. **Reproducibility:** Run `PYTHONPATH=src python3 research/H020_multistep_nogo_and_lp_bridges/experiment.py` and `PYTHONPATH=src python3 -m unittest discover -s research/H020_multistep_nogo_and_lp_bridges -q` (`5/5` tests pass in `~0.28 s`).
