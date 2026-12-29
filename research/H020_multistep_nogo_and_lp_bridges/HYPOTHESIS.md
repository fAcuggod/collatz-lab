# Hypothesis H020: Universal Multi-Step Intra-Shell $`L^p`$ No-Go (Wall 7) and $`L^p`$ Weakening Bridges for Generalized Krasikov–Lagarias Convergence

> **Status:** Formalized in Lean 4 (`Mathlib4 v4.37.1`, `0 sorry`, `0` custom axioms) and cross-checked with exact `Fraction` / SVD Python oracles.
> **Target:** Unconditional generalized Krasikov–Lagarias convergence $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ for non-Wieferich odd primes $`q \ge 5`$ (prioritizing $`q = 5`$ while closing multi-step operator-norm illusions for all odd $`q \ge 3`$).

## 1. Research Question & Motivation

After `H016`–`H019`, unconditional convergence of $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$ for every odd non-Wieferich prime $`q \ge 5`$ was reduced in `formal_mathlib/CollatzAnalytic/H019Wall6AndTailL2Bridge.lean` to two open analytic inputs (given `BiasedQuasipolyFourierDecayQ`, already verified in `EvanOman/collatz-lean` `Wave 252`):

1. **Brick 1 (`TailCollisionL2Q`):** A sub-quasipolynomial $`L^2`$ collision energy bound $`e^{c_{\mathrm{tail}} (\log n)^2}`$ ($`c_{\mathrm{tail}} < 2 c_F`$) on the supercritical left-prefix ballot tail `tailProbW`. At $`q = 5`$ and critical tilt $`\rho_{\mathrm{crit}}(5) \approx 0.363125`$, the global affine second-moment factor diverges:
```math
\alpha_2(5, \rho_{\mathrm{crit}}(5)) = \frac{5 \rho_{\mathrm{crit}}(5)^2}{1 - (1 - \rho_{\mathrm{crit}}(5))^2} \approx 1.109203 > 1,
```
   creating a structural barrier (`E1`) for $`L^2`$-only arguments at $`q = 5`$, whereas $`\alpha_p(5, \rho_{\mathrm{crit}}(5)) < 1`$ holds on the strictly open window $`p \in (1, p^*(5))`$ with $`p^*(5) \approx 1.536290`$.
2. **Brick 2 (`SparseWordKernelQ`):** A uniform pointwise $`L^\infty_z`$ bound $`\max_{y,z} K_N(y, z) \le C (d_N + 1)^\kappa`$ on the sparse-prefix transport kernel in `H018SparseWordKernelAndCoreWitness.lean`.

Simultaneously, for $`q \ge 7`$ (where $`\alpha_2(q, \rho_{\mathrm{crit}}(q)) < 1`$), an attractive route around the 1-step $`L^2`$ barrier `W1` (`H016 B1`, $`\ge \sqrt{q / d_q} > 1`$) and `E2` was to ask whether **multi-step intra-shell cancellation** of the $`m`$-step tilted Syracuse transfer operator $`P_m : V_n^{(p)} \to V_{n+m}^{(p)}`$ ($`m \ge 2`$) could pull the intra-shell operator norm below $`1`$.

## 2. Three Formal Hypotheses (`H020`)

### Pillar 1 — Wall 7 (`W7`): Universal Multi-Step Intra-Shell $`L^p`$ No-Go (`[PROVEN]`)

For every odd integer $`q \ge 3`$ (no primality or non-Wieferich assumption required), every geometric tilt $`\rho \in (0, 1)`$, every fixed step count $`m \ge 1`$, and every exponent $`p \in (1, \infty)`$, let $`P_m : \mathbb{R}^{\mathbb{Z}/q^n\mathbb{Z}} \to \mathbb{R}^{\mathbb{Z}/q^{n+m}\mathbb{Z}}`$ be the $`m`$-step tilted Syracuse density transfer operator (`syracuseTransferZMod`), and let $`V_n = \{ g : \mathbb{E}[g \mid \mathbb{Z}/q^{n-1}\mathbb{Z}] = 0 \}`$ be the top-digit intra-shell subspace (`IsIntraShell`).

- **Hypothesis `H020.W7`:** $`P_m`$ preserves stationarity ($`P_m \pi_n = \pi_{n+m}`$) and top shells ($`P_m(V_n) \subseteq V_{n+m}`$), and its finite-level intra-shell $`L^p`$ operator norm obeys the exact asymptotic limit and universal strictly-above-1 lower bound:
```math
\lim_{n \to \infty} \lVert P_m \rVert_{V_n^{(p)} \to V_{n+m}^{(p)}} = \lVert \pi_m \rVert_{L^p(\mathbb{Z}/q^m\mathbb{Z})} \ge \lVert \pi_1 \rVert_{L^p(\mathbb{Z}/q\mathbb{Z})} \ge \left(\frac{q}{d_q}\right)^{1 - 1/p} > 1,
```
  where $`d_q = \mathrm{ord}_q(2) \le q - 1 < q`$.
- **Falsification criterion:** Existence of any odd $`q \ge 3`$, $`\rho \in (0,1)`$, $`m \ge 1`$, and $`p > 1`$ for which $`\limsup_{n \to \infty} \lVert P_m \rVert_{V_n^{(p)} \to V_{n+m}^{(p)}} < \lVert \pi_m \rVert_{L^p}`$ or $`\le 1`$.
- **Mechanism:** The upper bound $`\lVert P_m g \rVert_{L^p} \le \lVert \pi_m \rVert_{L^p} \lVert g \rVert_{L^p}`$ holds unconditionally for every $`g`$ and every $`n \ge 0`$ by weighted Jensen/Hölder over the word sum. The matching lower bound is realized constructively by a real mean-zero $`\langle 2 \rangle`$-invariant top-digit wave $`h(t) = q \mathbf{1}_{t=0} - 1`$ supported on an explicit Baumslag–Solitar $`BS(1, 2)`$ Følner box inside $`\mathbb{Z}/q^{n-1}\mathbb{Z}`$ (`folnerWave`), eliminating all dependence on complex exponentials or $`p`$-adic Haar theory.

### Pillar 2 — `T2-Lp`: Output-Trimmed $`L^p`$ Collision Bridge ($`1 < p \le 2`$) (`[PROVEN]` Implication / `[CONDITIONAL]` KL Corollary)

- **Hypothesis `H020.T2-Lp`:** Replacing `H019`'s `TailCollisionL2Q` with the strictly weaker $`L^p`$ collision energy interface `TailCollisionLpQ` ($`1 < p \le 2`$),
```math
(q^n)^{p-1} \sum_{y \in \mathbb{Z}/q^n\mathbb{Z}} \nu_{n, \lfloor \theta n \rfloor}(y)^p \le C_{\mathrm{tail}} \exp\bigl(c_{\mathrm{tail}} (\log n)^2\bigr),
```
  together with `BiasedQuasipolyFourierDecayQ` ($`C_F, c_F`$) under the coupling threshold
```math
c_{\mathrm{tail}} < 2(p - 1) c_F,
```
  still implies full polynomial-rate $`L^1`$ mixing `L1MixingQ` for every exponent $`A \in \mathbb{R}`$ (and hence $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$ when paired with a sparse kernel).
- **Why this matters for $`q = 5`$:** Taking any $`p \in (1, p^*(5) \approx 1.536)`$ removes the divergent affine second-moment obstruction `E1` ($`\alpha_2(5) \approx 1.1092 > 1`$) from the Fourier to $`L^1`$ bridge with zero slicing penalty, via global output-density trimming `trimmedBallotTailQ` at the single universal zero-case-split cutoff $`\alpha_{\mathrm{cut}} = (2 c_F + c_{\mathrm{tail}}) / p`$.
- **Epistemic honesty:** `T2-Lp` proves the reduction theorem unconditionally in Lean 4, while establishing `TailCollisionLpQ` itself remains `[OPEN]`.

### Pillar 3 — `S3-Lp`: One-Sided `LowerCoreWitnessQ` and Hölder-Interpolated $`L^p_z`$ Kernel Weakening (`[PROVEN]` Implication / `[CONDITIONAL]` KL Corollary)

- **Hypothesis `H020.S3-Lp`:**
  1. `H017`'s `persistent_cylinder_of_coreWitnessQ` uses only the one-sided lower drop `approx N (proj z) - approx (N + 1) z <= stepBound N` (`LowerCoreWitnessQ`).
  2. `H018`'s uniform pointwise $`L^\infty_z`$ kernel interface `SparseWordKernelQ` can be strictly weakened to a uniform in $`y`$, $`L^p`$ average over $`z`$ bound `SparseWordKernelLpQ` ($`1 < p < \infty`$), provided the stationary densities satisfy a polynomial $`L^s`$ growth bound `DensityLpQ` ($`\lVert D_m \rVert_{L^s} \le B (m + 1)^\beta`$) with strict Hölder slack $`p^{-1} + s^{-1} < 1`$ and `L1MixingQ` holds with exponent $`A > (\kappa + \beta \theta) / (1 - \theta)`$, where $`\theta = p^{-1} / (1 - s^{-1}) \in (0, 1)`$.
- **Honest Negative Result on Naive `S3-Trunc`:** We explicitly tested whether `DensityLpQ` could be eliminated entirely by capping $`D_m`$ at a fixed or growing height $`L_j`$ using only `L1MixingQ`. This fails unconditionally: a fixed cap $`L`$ leaves a non-vanishing tail $`\mathbb{E}[(D_m - L)_+] \not\to 0`$ because `W3` (`H017 1E`) forces exponential growth along `fixedSpike_q` ($`q \rho_{\mathrm{crit}}(5) \approx 1.8156 > 1`$), while a growing cap $`L_j`$ controlled only via polynomial `L1MixingQ` ($`\mathrm{mix}(k) = C k^{-A}`$) and the trivial cap $`D_k \le q^k`$ forces $`k \le \log_q L`$, causing $`L^{1/p} k^{-A(1 - 1/p)} \to +\infty`$. Thus a moment hypothesis such as `DensityLpQ` (where $`1 < s < p^*(5) \approx 1.536`$ avoids the single-step diagonal blowup barrier `E1` at $`q = 5`$, while controlling overlapping preimages remains `[OPEN]`) is structurally required for $`L^p_z`$ kernel weakening.

## 3. Stage 0b Multi-Portal Literature & Watchlist Non-Duplication Audit

Conducted on 2026-12-29 across all four required external portals plus the active GitHub watchlist and Tier-0 Principia ledger:

| Venue / Watchlist Target | Queries / Commit Audited | Result for `H020` Pillars 1–3 |
| :--- | :--- | :--- |
| `arXiv`, `HAL`, `OSF`, `ResearchGate` | Multi-step intra-shell $`L^p`$ transfer norm, Baumslag–Solitar Følner lower bound on $`\mathbb{Z}_q`$, output-trimmed $`L^p`$ ballot collision bridge, Hölder $`L^p_z`$ sparse kernel weakening | `0` prior proofs or formulations |
| `Zenodo`, `Preprints.org` | Krasikov–Lagarias $`L^p`$ collision bridge, Syracuse intra-shell operator norm | `0` prior proofs or formulations |
| `rStation`, `Lean4Human`, `r/Collatz` | Syracuse transfer operator $`L^p`$ no-go, `TailCollisionLpQ`, `SparseWordKernelLpQ` | `0` prior proofs or formulations |
| `GitHub` (`EvanOman/collatz-lean` @ `7817f37928`, `Wave 298`) | Code search for `Folner`, `TailCollision`, `SparseWordKernel`, `LowerCoreWitness`, `intraShell`, `shellOpNorm`, `Baumslag` | `0` hits |
| `GitHub` Watchlist (`neljaouh/uniform-syracuse-atoms-lean` @ `e4a195f873`, `Abd0r/syracuse-tilted-fourier-decay` @ `1f23e11f3b`) | Commit inspection and global `language:Lean` code search | `0` hits; unchanged baseline |
| `Principia` (`collatz_find` Tier-0 check) | `"Folner intra-shell TailCollision SparseWordKernel q-adic"` | `0` relevant hits (`q = 3`-only ledger declarations) |

- **Epistemic Novelty Tag:** `[NO PRIOR PROOF FOUND IN CHECKED VENUES: arXiv, HAL, OSF, ResearchGate, Zenodo, Preprints.org, rStation, Lean4Human, r/Collatz, GitHub, Principia]`.

## 4. Verification Plan

1. **Lean 4 Formal Verification (`formal_mathlib/CollatzAnalytic/H020MultistepNoGoAndLpBridges.lean`):** Full `lake --dir formal_mathlib build CollatzAnalytic` with `0` errors, `0` warnings, `0` forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`), and `#print axioms` audit across all `89/89` public declarations.
2. **Exact Python Oracle & Unit Tests (`experiment.py`, `test_experiment.py`):** Exact `Fraction` matrix verification of `P_m` stationarity and intra-shell invariance via periodic collapse $`d = \mathrm{ord}_{q^{n+1}}(2)`$, exact Helmert-basis SVD finite-level operator norms across $`q \in \{3, 5, 7\}`$, constructive $`BS(1, 2)`$ Følner saturation ratios, critical $`L^p`$ moment curves $`\alpha_p(q, \rho_{\mathrm{crit}})`$, and `S3-Lp` Hölder feasibility maps across $`q \in \{5, 7, 11, 13, 17, 19\}`$.
3. **Adversarial Audit & Hygiene Gate:** Stage 4 `adversarial-critic` audit of Lean statements, Python oracle, and documentation, plus `python3 tests/test_markdown_mathjax.py --live-github` (`0` static and `0` live GitHub defects).
