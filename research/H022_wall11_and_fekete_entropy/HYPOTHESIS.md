# Hypothesis H022: Wall #11 (`W11-a`/`W11-b`), Multi-Scale Fekete Entropy Subadditivity, and Cofinal Convergence Bridges (`q >= 5`)

**Status:** `ACTIVE` (Ronda 3 Front B Blackboard Sieve -> Lean 4 + `Mathlib4 v4.37.1` Capstone Closure)
**Parent Arc:** `H014`--`H021` (`q >= 5` non-Wieferich prime generalized Krasikov--Lagarias hierarchy)
**Epistemic Goal:** Close every remaining structural loophole of the `p = 1^+` conditional-entropy (`M1`) Front B pathway surfaced in `H021`, prove exact multi-scale Fekete entropy subadditivity of `ringKL`, formalize Wall #11 (`W11-a` and `W11-b`), and sharpen the `H017`--`H021` master convergence bridges from global `forall lam` to cofinal sequences $`\lambda_j \uparrow \lambda_{\mathrm{crit}}(q)`$.

---

## 1. Motivation & Context (Post-`H021`)

After `H021` established Walls `W1`--`W10`, the 6-way collapse of `ColdPointExclusionQ` (Front A), and the `M1` cyclic log-convolution KL-increment identity (Front B),
```math
\mathcal{D}_{n+1} - \mathcal{D}_n
= \delta_n
= H(T_{n+1} \mid Z_n) - \bigl(H(\mathrm{Geom}(\rho)) - \log q\bigr) \ge 0,
```
a focused Round 3 blackboard sieve (`F1`--`F5`) tested whether Front B admits an elementary or additive-combinatorial shortcut avoiding both `L^p` (`p > 1`) blow-ups (`E1`, `W7`, `W8`) and the fixed-parameter absolute-continuity barrier (`E4`: $`\pi_\infty^{(q,\rho)} \ll \mu_q`$ at fixed parameters $`\lambda \in (1, \lambda_{\mathrm{crit}}(q))`$).

Four sharp structural discoveries emerged, all unconditionally formalizable in Lean 4 + `Mathlib4 v4.37.1`:

1. **Exact Multi-Scale Fekete Subadditivity of `ringKL` (Pillar 1):** Under the exact Syracuse step $`y_{n+1} = 2^{-(a+1)}(1 + q y_n)`$, iterating $m$ steps couples $`Y_{k+m} \equiv B_m + q^m \cdot 2^{-S_m} Y_k \pmod{q^{k+m}}`$ with $`(B_m, S_m) \perp Y_k`$. Conditioning on the low $m$ digits $`B_m \bmod q^m \sim \pi_m`$ and applying concavity of finite Shannon entropy yields exact superadditivity $`H(\pi_k) + H(\pi_m) \le H(\pi_{k+m})`$, exact Fekete subadditivity $`\mathcal{D}_{k+m} = \mathcal{D}_k + \mathcal{D}_m - \Delta_{\mathrm{mix}}(k, m) \le \mathcal{D}_k + \mathcal{D}_m`$, unconditional existence of the per-digit entropy-deficit limit $`\lim_{n \to \infty} \mathcal{D}_n / n \in [0, \log q]`$, and the exact dyadic doubling identity $`\mathcal{D}_{2k} - \mathcal{D}_k = \mathcal{D}_k - \Delta_{\mathrm{mix}}(k, k) = \sum_{j < k} \delta_{k + j}`$.
2. **Wall #11-b (`W11-b`: Log-Fiber Barrier #68 & Zero-Wrapping Fixed-Depth Obstruction, Pillar 2):**
   - For the folded geometric log-fiber kernel $`g_n(t_0) = (1 - \theta)\theta^{t_0}/(1 - \theta^{q^n})`$ ($`\theta = (1 - \rho)^{d_q}`$), the wrapping factor $`1 - \theta^{q^n}`$ cancels identically in the discrete Fourier transform, giving exact closed-form Fourier damping $`1 - \lvert \widehat{g}_n(\xi) \rvert^2 = \frac{4\theta \sin^2(\pi \xi / q^n)}{(1 - \theta)^2 + 4\theta \sin^2(\pi \xi / q^n)}`$, which collapses exponentially at $`\xi = 1`$ as $`O(q^{-2n}) \to 0`$ (the exact multiplicative log-fiber twin of additive carry-hole Barrier #68).
   - Via a 3-line pure-real cyclic inversion identity $`(h \ast g_k)(z) - \theta (h \ast g_k)(z + 1) = (1 - \theta) h(z)`$, every single `M1` deficit is strictly positive: $`\delta_k > 0`$ for all $`k \ge 1`$.
   - Summing $`g_n`$ over the $`q^{n-k}`$ residue lifts $`r + j q^k`$ cancels $`1 - \theta^{q^n}`$ identically with **zero wrapping error** to reproduce $`g_k(r)`$. Consequently, the exact $`q^k`$-periodic lift $`W_{n, k}^{\mathrm{per}}`$ matching `logBaseProb q k ρ` mod $`q^k`$ yields single-step `M1` deficit identically equal to $`\delta_k > 0`$ for all $`n \ge k \ge 1`$, unconditionally killing every single-step or fixed-depth mod $`q^k`$ proof of $`\delta_n \to 0`$.
3. **Wall #11-a (`W11-a`: `L1MixingQ` and Bounded `ringKL` Both Force `E4` Absolute Continuity, Pillar 3):**
   - Any $`L^1(\mu_q)`$-Cauchy sequence of cylinder densities $`f_n(x) = q^n \pi_n(x \bmod q^n)`$ converges in $`L^1(\mu_q)`$ to a nonnegative Radon--Nikodym density $f$ with $`\pi_\infty^{(q,\rho)} = f\,d\mu_q \ll \mu_q`$.
   - Therefore **both** `L1MixingQ` (for any exponent $`A > 0`$, even without `SparseWordKernelQ`) and any uniform KL bound $`\sup_n \mathcal{D}_n \le D_\infty < \infty`$ (via `pinsker_fin`, $`L^1`$ completeness, and Fatou's lemma giving $`f \log^+ f \in L^1(\mu_q)`$ with $`\int f \log^+ f\,d\mu_q \le D_\infty + e^{-1}`$) require proving unconditional absolute continuity $`\pi_\infty^{(q,\rho)} \ll \mu_q`$ (`E4`) at every fixed parameter $`\lambda`$.
   - Furthermore, the $`p = 1/2`$ Kakutani--Hellinger affinity $`a_n = \mathbb{E}[\sqrt{f_n}]`$ cannot serve as a quantitative mixing shortcut: an explicit 2-level martingale transition with $`a_\infty = 1/2 > 0`$ and fixed TV jump $`1/4`$ exhibits arbitrarily small affinity drop $`a_m - a_n = (1 - 1/\sqrt{2}) / \sqrt{2 M} \to 0`$.
4. **Cofinal-Sequence Strengthening (Pillar 4):** Weakening the over-quantified `∀ lam ∈ (1, lamCrit q)` hypothesis of `H017`, `H018`, and `H021` to a cofinal sequence $`\lambda_j \uparrow \lambda_{\mathrm{crit}}(q)`$ closes the formal quantifier gap identified in adversarial review (`F5`), while noting honestly that varying $\rho$ does not vary the underlying $q$-adic IFS contractions and therefore does not create geometric Solomyak transversality.

---

## 2. Falsifiable Hypotheses & Deliverables

| ID | Target | Verification Criterion |
| :--- | :--- | :--- |
| **`H022-a` (Lean 4 `H022Wall11AndFeketeEntropy.lean`)** | Formalize Pillars 1--4 in `formal_mathlib/CollatzAnalytic/` (`Mathlib4 v4.37.1`) | `lake --dir formal_mathlib build CollatzAnalytic` passes with `0` errors, `0` warnings, `0` `sorry`, and `100%` of public declarations strictly inside `{propext, Classical.choice, Quot.sound}`. |
| **`H022-b` (Exact Python Oracle & Tests)** | Cross-check `wordLaw` (`0/1` `Fraction`), `foldedGeomProb_sum_mod_pow` (`0/1` `Fraction`), `W11-b` closed-form DFT & periodic-lift invariance (`<= 1e-13`), Fekete doubling, and Kakutani counterexample (`<= 1e-15`) | `python3 research/H022_wall11_and_fekete_entropy/experiment.py` + `6/6` non-circular unit tests in `test_experiment.py` pass with parity `<= 1e-15`. |
| **`H022-c` (Consolidation Preprint & Palomar Spec)** | Produce pure-ASCII arXiv/Hexagon LaTeX capstone preprint (`papers/h020_h022/`) and Palomar Registry v0.4 metadata bundle (`formal_mathlib/formalization.yaml` + `formal_mathlib/palomar/`) | `pdflatex` + `bibtex` compile with `0` errors and `0` undefined citations; pure-ASCII check and live GitHub MathJax audit pass with `0` defects. |

---

## 3. Epistemic Boundaries (`[PROVEN]` vs. `[EMPIRICAL]` vs. `[OPEN]`)

- **`[PROVEN]` (Lean 4 kernel):** Exact Fekete subadditivity of `ringKL` and limit existence (`ringKL_subadd`, `tendsto_inv_mul_ringKL`, `ringKL_two_mul_sub_eq`); Wall #11-b (`wall11b_foldedGeom_fourierGap_eq`, `wall11b_foldedGeom_fourierGap_one_le`, `condEntropyTGivenZ_gt_excess`, `foldedGeomProb_sum_mod_pow`, `wall11b_periodicLift_deficit_eq`); Wall #11-a (`piInfTilted_eq_withDensity_of_cauchy_ringMeanQ`, `wall11a_l1MixingQ_implies_ac`, `wall11a_bounded_ringKL_implies_ac_and_LlogL`, `wall11a_kakutani_not_controlling_tv`); and cofinal-sequence convergence bridges (`tendsto_lambdaK_q_of_cofinal_*`).
- **`[EMPIRICAL]` (Python exact/FFT oracle):** Super-polynomial stretched-exponential empirical fit $`\delta_n \approx C e^{-c\sqrt{n}}`$ ($`R^2 = 0.99978\text{--}0.99998`$, with $`q = 7`$ fitted over $`4`$ points $`n = 4\dots 7`$) across $`q \in \{3, 5, 7\}`$, increasing doubling fraction $`\Delta_{\mathrm{mix}}(k, k) / \mathcal{D}_k`$, and finite-depth Kakutani affinity remaining strictly above $`0.5`$ across all computed depths ($`a_{10} = 0.727245`$ at $`q = 5, \rho_{\mathrm{crit}}`$, $`a_8 = 0.556423`$ at $`q = 7, \rho_{\mathrm{crit}}`$, $`a_{13} = 0.689191`$ at $`q = 3, \rho = 0.5`$).
- **`[OPEN]` (Irreducible Frontier after `W1`--`W11`):** Both unconditional `ColdPointExclusionQ` (Front A, logically incomparable with `E4`) and unconditional `M1` polynomial tail summability + `SparseWordKernelQ` (Front B, requiring `E4` absolute continuity at every parameter where `L1MixingQ` or bounded `ringKL` is invoked) remain open.
