# Results — H022: Wall #11 (`W11-a`/`W11-b`), Exact Fekete Subadditivity, and Cofinal Bridges (`q >= 5`)

**Verdict:** `PROVEN` (Lean 4 + `Mathlib4 v4.37.1` capstone module `H022Wall11AndFeketeEntropy.lean`, `0` `sorry`, `0` warnings, `0` custom axioms) + `SUPPORTED_EMPIRICALLY` (exact `Fraction`/`float64` Python oracle, `6/6` non-circular unit tests, parity `8.674e-18`).

---

## 1. Exact Python Oracle & Unit-Test Verification

Reproduced via `python3 research/H022_wall11_and_fekete_entropy/experiment.py` and `python3 -m unittest -q research/H022_wall11_and_fekete_entropy/test_experiment.py` (`6/6` tests OK; machine-readable output in [results_summary.json](results_summary.json)):

| Verification Check | Scope | Observed Discrepancy / Bound | Status |
| :--- | :--- | :--- | :--- |
| **Exact `wordLaw` affine coupling (`Fraction`)** | $`q = 5, \rho = 1/3`$, $`(k, m) \in \{(1,1),(1,2),(2,1)\}`$ | Marginal err `0/1`; coupling err `0/1` | `[PROVEN]` / Exact |
| **Zero-wrapping marginal identity (`Fraction`)** | $`q = 5, \rho = 1/3`$, $`(k, n) \in \{(1,2),(1,3),(2,3)\}`$ | Max discrepancy `0/1` | `[PROVEN]` / Exact |
| **FFT vs. exact `Fraction` oracle parity** | $`q = 5, n = 3, \rho = 1/3`$ (`125` states) | Max absolute diff `8.674e-18` | Exact parity |
| **Wall #11-b closed-form DFT vs. FFT** | $`q = 5`$ ($`n \le 6`$) & $`q = 7`$ ($`n \le 5`$) at $`\rho_{\mathrm{crit}}`$ | Max err `1.126e-15` ($`q=5`$), `8.639e-16` ($`q=7`$) | `[PROVEN]` / Exact |
| **Wall #11-b `periodicLiftDist` invariance** | $`k \in \{1, 2, 3\}`$, $`k \le n \le 6`$ ($`q=5`$) / $`n \le 5`$ ($`q=7`$) | Max $`\lvert \delta_n(W_{n,k}^{\mathrm{per}}) - \delta_k \rvert \le 3.109\mathrm{e}{-15}`$ | `[PROVEN]` / Exact |
| **Kakutani--Hellinger counterexample** | $`M \in \{2, 10, 10^2, 10^4, 10^6\}`$ | Formula err `<= 8.03e-17`, TV `= 0.25`, $`a_n > 0.5`$ | `[PROVEN]` / Exact |

---

## 2. Quantitative Tables (`q = 5`, `q = 7`, and `q = 3` Reference)

### 2.1 Multi-Scale Fekete Subadditivity, Doubling Ratio, and Empirical `M1` Tail Decay

Across every tested regime, exact Fekete subadditivity $`\mathcal{D}_{k+m} \le \mathcal{D}_k + \mathcal{D}_m`$ holds strictly (`max(D_{k+m} - D_k - D_m)` equals `-0.185197` for $`q = 5`$, `-0.669411` for $`q = 7`$, and `-0.293786` for $`q = 3`$), the Pinsker step ratio $`\lVert f_{n+1} - f_n \rVert_{L^1} / \sqrt{2\delta_n}`$ lies cleanly inside `[0.6935, 0.8762] < 1`, and the step deficit $`\delta_n`$ decays super-polynomially (best fit $`\exp(-c\sqrt{n})`$ on $`n \ge 4`$, beating both pure exponential and pure power-law fits; note that the $`q = 7`$ fit spans $`4`$ points $`n = 4\dots 7`$):

| Regime | Depth $N$ ($`\delta_n, n < N`$) | $`\delta_1 \to \delta_{N-1}`$ | $`\mathcal{D}_N`$ | $`a_N`$ | $`\Delta_{\mathrm{mix}}(k,k)/\mathcal{D}_k`$ | Stretched-Exp Fit ($`n \ge 4`$) | $`R^2`$ (`RMSE`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`q = 5, rho_crit`** (`L^2` blows up: $`E_{10} = 7.0724`$) | $`N = 10`$ ($`0 \dots 9`$) | `0.155045` → `0.045390` | `1.089144` | `0.727245` | `0.54431` → `0.63639` ($`k = 1 \dots 5`$) | $`\exp(-0.6209\sqrt{n} - 1.2270)`$ | `0.999814` (`0.00288`) |
| **`q = 7, rho_crit`** (`L^2` finite) | $`N = 8`$ ($`0 \dots 7`$) | `0.199860` → `0.027695` | `1.466599` | `0.556423` | `0.77008` → `0.86486` ($`k = 1 \dots 4`$) | $`\exp(-1.2950\sqrt{n} - 0.1591)`$ | `0.999984` (`0.00126`) |
| **`q = 3, rho = 0.5`** (El Jaouhari ref.) | $`N = 13`$ ($`0 \dots 12`$) | `0.168312` → `0.016025` | `1.116845` | `0.689191` | `0.63576` → `0.82272` ($`k = 1 \dots 6`$) | $`\exp(-0.9182\sqrt{n} - 0.9585)`$ | `0.999781` (`0.00639`) |

### 2.2 Wall #11-b Log-Fiber Barrier #68 (`q = 5, rho_crit = 0.363125`, $`\mathcal{D}_1 = 0.340242`$)

While true $`\delta_n`$ drops steadily below $`\delta_1 = 0.155045`$, the worst-case Fourier damping $`1 - \lvert \widehat{g}_n(1) \rvert^2`$ collapses like $`9.3047 \cdot 25^{-n}`$, the uniform macro-interval deficit (width $`M_n = \max(1, \lfloor q^n e^{-0.8} \rfloor)`$) saturates exponentially toward $`\mathcal{D}_1 = 0.340242`$, and the exact fixed-depth lifts $`W_{n,k}^{\mathrm{per}}`$ freeze at $`\delta_k > 0`$ for every $`n \ge k`$:

| Level $n$ | $`q^n`$ | $`1 - \lvert \widehat{g}_n(1) \rvert^2`$ | Lean UB $`\frac{4\pi^2\theta}{(1-\theta)^2} q^{-2n}`$ | $`\delta_n(\text{interval})`$ | $`\delta_n(W_{n,1}^{\mathrm{per}})`$ | $`\delta_n(W_{n,2}^{\mathrm{per}})`$ | $`\delta_n(W_{n,3}^{\mathrm{per}})`$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `1` | `5` | `2.4569e-01` | `3.7219e-01` | `0.045833` | `0.155045` | --- | --- |
| `2` | `25` | `1.4593e-02` | `1.4888e-02` | `0.285010` | `0.155045` | `0.120649` | --- |
| `3` | `125` | `5.9502e-04` | `5.9550e-04` | `0.329393` | `0.155045` | `0.120649` | `0.098488` |
| `4` | `625` | `2.3819e-05` | `2.3820e-05` | `0.338072` | `0.155045` | `0.120649` | `0.098488` |
| `5` | `3125` | `9.5280e-07` | `9.5280e-07` | `0.339809` | `0.155045` | `0.120649` | `0.098488` |
| `6` | `15625` | `3.8112e-08` | `3.8112e-08` | `0.340155` | `0.155045` | `0.120649` | `0.098488` |

---

## 3. Summary Figure

![H022 Wall #11 and Multi-Scale Fekete Entropy Subadditivity](figures/fig1_h022_wall11_and_fekete_entropy.png)

---

## 4. Machine-Checked Lean 4 Summary (`H022Wall11AndFeketeEntropy.lean`)

All four pillars compile cleanly in [H022Wall11AndFeketeEntropy.lean](../../formal_mathlib/CollatzAnalytic/H022Wall11AndFeketeEntropy.lean) (`Mathlib4 v4.37.1`, `2,596` lines, `21` public theorems + `24` public lemmas = `45` proved public theorems/lemmas plus `1` private helper lemma and `12` defs, `6,487` Lake jobs, `0` errors, `0` warnings, `0` `sorry`, `45/45` `#print axioms` audited strictly inside `{propext, Classical.choice, Quot.sound}`, with `15` headline theorems also pinned in [formal_mathlib/palomar/AxiomsAudit.lean](../../formal_mathlib/palomar/AxiomsAudit.lean)):

- **Pillar 1 (Exact Fekete Subadditivity):** `sum_wordLaw_proj`, `piFinTilted_add_eq_wordLaw_avg`, `shannonEntropyFin_convex_comb_ge`, `shannonEntropy_piFinTilted_superadd`, `ringKL_subadd`, `tendsto_inv_mul_ringKL`, `ringKL_two_mul_sub_eq`.
- **Pillar 2 (Wall #11-b — Log-Fiber Barrier #68):** `foldedGeomDFT_eq`, `wall11b_foldedGeom_fourierGap_eq`, `wall11b_foldedGeom_fourierGap_one_le`, `ringKL_lt_succ`, `condEntropyTGivenZ_gt_excess`, `foldedGeomProb_sum_mod_pow`, `wall11b_periodicLift_deficit_eq`.
- **Pillar 3 (Wall #11-a — `E4` AC Floor & Kakutani Counterexample):** `piInfTilted_eq_withDensity_of_cauchy_ringMeanQ`, `wall11a_l1MixingQ_implies_ac`, `wall11a_bounded_ringKL_implies_ac_and_LlogL`, `wall11a_kakutani_not_controlling_tv`.
- **Pillar 4 (Cofinal-Sequence Bridges):** `tendsto_lambdaK_q_of_cofinal_coreWitnessQ`, `tendsto_lambdaK_q_of_cofinal_sparseWordKernelQ_and_l1MixingQ`, `tendsto_lambdaK_q_of_cofinal_sparseWordKernelQ_and_condEntropy_deficit`.
