# Collatz Lab — Phase 2 Lean 4 + Mathlib4 Verification (`H013+`)

**Status:** `ACTIVE` (`H013` + `H014` + `H015` complete — `9` modules, `13,760` lines, `645` proved theorems/lemmas total)
**Toolchain:** `leanprover/lean4:v4.37.1` + `Mathlib4 v4.37.1` (standalone Lake package; legacy `Init`-only [formal/](../formal/README.md) on `v4.36.0` remains completely untouched)
**Axiom Guarantee:** Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`, zero compiler warnings. All theorems depend strictly on Lean's standard classical foundations (`[propext, Classical.choice, Quot.sound]`).
**Prior-Art Attribution (`H013`–`H015`):**
- **`H013`:** The `q = 3` Krasikov–Lagarias hierarchy theorems below (`T1–T4`, `T5b`, and discrete `T5a`) are **independent Lean 4 formalizations**, preceded by `u/fourier_wren` (22 Oct 2026, [rStation Paper 14 v3](https://rstation.ai/problems/collatz/papers/14/v3), paper proof of the Syracuse dual and $`\lambda_k \to 2`$) and N. El Jaouhari (11 Nov 2026, Zenodo [`10.5281/zenodo.24143728`](https://doi.org/10.5281/zenodo.24143728), [`neljaouh/uniform-syracuse-atoms-lean`](https://github.com/neljaouh/uniform-syracuse-atoms-lean) `conditioned-residue-laws/KLHierarchy*.lean`, Lean 4 formalization including $`\gamma_k \to 1`$). Distinct components in `H013` are `T5c–d` (`qn + c` unit-group cycle dichotomy and $q = 4$ balance bounds), the explicit $`4^{3^{k-1} - 1}`$ spread bound, and the standalone finite `A_k <-> H010 pi_k` marginal-consistency module.
- **`H014`:** Deliberately excludes `q = 3` $L^p$ / $L^2$ integrability (fully resolved in Lean 4 by El Jaouhari, Nov 2026: `MemLp f q ↔ q < 2`, $`\pi_\infty^{(3)} \ll \mu_3`$). In `Theorem A1`, mutual singularity vs. Haar and similarity dimension $`\dim_S = 2 / \log_2 q`$ for `(q, 2)` ($q \ge 5$) were proved in preprint (unformalized) by A. D. Chronopoulos (10 Aug 2026, Preprints.org [`10.20944/preprints202608.0627.v1`](https://doi.org/10.20944/preprints202608.0627.v1)); `H014` contributes the first machine-checked Lean 4 + `Mathlib4` formalization (covering prime and composite odd $q \ge 5$) with an explicit Borel full-measure set of Hausdorff dimension $`\dim_H(S) \le 2 / \log_2 q < 1`$, plus `Lemma A3` (`[NO PRIOR PROOF FOUND IN CHECKED VENUES]`: Fourier functional equation on $`\mathbb{Z}[1/q]/\mathbb{Z}`$, $`d_q = \mathrm{ord}_q(2)`$-orthogonality vanishing, $`S_{r-1}`$ Neumann reduction, and $`\Delta L_r \ge (25/21)\,\Delta L_{r-1}`$ for all odd $q \ge 5$).
- **`H015`:** `[OPEN / NO PRIOR PROOF FOUND IN CHECKED VENUES]` (`2026-12-26`, Stage 0b multi-portal sweep + GitHub `.lean` code search including `EvanOman/collatz-lean`). Formalizes the universal real `q > 4` transcritical bifurcation, exact `gamma_crit(q) = k_c(q)` crossing duality, universal supercritical tilt $`\rho_{\mathrm{crit}}(q)\log q < \log 2`$, closed-form $L^2$ diagonal threshold $`q_2 = 3 + 2\sqrt{2}`$, universal non-Wieferich prime `q >= 5` KL hierarchy (`T1–T4`, `T5b`), and exact linearized `A`-duality with $`\pi_k^{(q, \rho_{\mathrm{crit}})}`$.

---

## 1. Directory Layout

```text
formal_mathlib/
├── lean-toolchain                             # leanprover/lean4:v4.37.1
├── lakefile.toml                              # standalone package requiring mathlib v4.37.1
├── CollatzAnalytic.lean                       # umbrella module re-exporting all H013, H014 & H015 modules
└── CollatzAnalytic/
    ├── H013SpineCore.lean                     # [3^k] = Fin (3^(k-1)), ord_{3^k}(4)=3^(k-1), tau2/tau8 bijectivity, lift coverage, T5c q=3,5,7 dichotomy (66 thms, 1,080 lines)
    ├── H013KLOperator.lean                    # alphaKL, G_KL, fiberMin/Osc, F_KL, k=2 (4/3) witness, a priori bound 4^(N-1), T1 lamSup_attained (50 thms, 788 lines)
    ├── H013Sharpness.lean                     # sum sandwich T2 lamSup_lt_two, T3 exact equality & sharpness_exact_solution_Ik, T4 lamSup_strictMono (22 thms, 563 lines)
    ├── H013H010Unification.lean               # T5b fiberOsc_identity, T5a A_KL uniqueness & H010 rhoH010/piH010 marginal consistency, T5d Phi_q wall (28 thms, 1,092 lines)
    ├── H014ZAdicCore.lean                     # Profinite ring ZAdic q (odd q >= 3, prime or composite), ultrametric d_q, Haar measure, affine maps (19 pub thms + 80 lemmas, 1,186 lines)
    ├── H014ProjectiveSingularity.lean         # Theorem A1: Phi_q, piInf stationarity & uniqueness, H013 bridge, piInf perp haarZAdic & dimH(S) <= 2/log2(q) for odd q >= 5 (19 pub thms + 52 lemmas, 1,981 lines)
    ├── H014FourierShells.lean                 # Lemma A3: universal L_r >= (q/3)^r cross-identity, Fourier functional eq, Parseval, d_q-orthogonality, Neumann expansion, Delta L_r >= (25/21) Delta L_{r-1}, D_2 bound (27 pub thms + 61 lemmas, 2,307 lines)
    ├── H015BifurcationAndTiltedDual.lean      # Theorems B1-B4: universal q > 4 concavity & Phi_q > 1, gamma_crit = k_c, rho_crit*log q < log 2, closed-form q_2 = 3 + 2*sqrt(2) (25 pub thms + 27 lemmas, 955 lines)
    └── H015PrimeKLHierarchy.lean              # Theorems K1-K3: universal non-Wieferich LTE (q=5,7,11,13,17), prime T1-T4 & T5b, exact linearized A-duality with pi_k^{(q, rho_crit)} (86 pub thms + 83 lemmas, 3,808 lines)
```

---

## 2. Verified Headline Theorems (`#print axioms`)

| Theorem Group | Lean 4 Symbols (`CollatzAnalytic.*`) | Mathematical Statement (`[PROVEN]`) | Axioms |
| :--- | :--- | :--- | :--- |
| **`T1` (KL §6 Cond. 1)** | `orderOf_four_zmod`, `shift4_orbit_surj`, `isFeasible_k2_four_thirds`, `F_KL_apriori_bound`, `lamSup_attained` | For every $k \ge 2$, $\lambda_k \in [4/3, 2]$ is attained by a feasible vector $`c^{\ast}`$ with $`1 \le c^{\ast}(m) \le 4^{3^{k-1} - 1}`$ (finite spread $`\tilde{C}_k^{\max} < \infty`$) | `[propext, Classical.choice, Quot.sound]` |
| **`T2` (Non-Circular Ceiling)** | `tau2_bijective`, `tau8_bijective`, `descent_of_fiberConst`, `lamSup_lt_two` | For every $k \ge 2$, $\lambda_k < 2$ strictly (proved by sum sandwich + fiber descent before `T3`) | `[propext, Classical.choice, Quot.sound]` |
| **`T3` (KL §6 Cond. 2 & Exact Solution)** | `F_KL_strict_pos_of_strict`, `feasible_at_lamSup_eq`, `sharpness_exact_solution_Ik`, `sharpness_no_larger_exponent` | Every feasible vector at $\lambda_k$ satisfies all `(L1)–(L3)` with exact equality, and $`\phi_k^m(y) = c^{\ast}(m)\lambda_k^y`$ solves $`\mathcal{I}_k`$ with exact equality (admitting no lower bound $\Delta \mu^y$ for $\Delta > 0, \mu > \lambda_k$; paper corollary with KL §§3–5 rules out $`L_k^{\mathrm{EL}}`$ exceeding $\lambda_k$) | `[propext, Classical.choice, Quot.sound]` |
| **`T4` (KL §6 Open Problem)** | `tau2_lift_coverage`, `tau8_lift_coverage`, `lamSup_strictMono` | For every $k \ge 2$, $`\lambda_k < \lambda_{k+1}`$ strictly | `[propext, Classical.choice, Quot.sound]` |
| **`T5a` (`KL`–`H010` Unification)** | `A_KL_sum_preserve`, `A_KL_eigenvector_unique`, `rhoH010_pos`, `rhoH010_marginal_consistent`, `A_KL_rhoH010_eq`, `rhoH010_eq_H010_full_stationary` | Column-stochastic $A_k$ has unique positive eigenvalue-`1` eigenvector (via single-cycle transitivity alone) matching `H010`'s exact stationary measure $\pi_k$ on $[3^k]$, with machine-checked cross-level marginal consistency | `[propext, Classical.choice, Quot.sound]` |
| **`T5b` (Oscillation Identity)** | `PhiKL_eq_phiBalance_three`, `fiberOsc_identity` | Exact identity $`\sum_r \mathrm{osc}_k(c^{\ast}; r) / (\frac{1}{3}\sum_m c^{\ast}(m)) = 1 - \Phi_3(\lambda_k)`$ with $`\Phi_3(\lambda) = 3(\lambda - 1)\lambda^{-\log_2 3}`$ | `[propext, Classical.choice, Quot.sound]` |
| **`T5c` (`qn + c` Dichotomy)** | `negMod3Pow_bijective_mod3`, `q5_four_disjoint_invariant_orbits`, `q7_dead_unit_classes`, `q7_three_active_disjoint_orbits` | `3n - 1` conjugates to `3n + 1`; `5n + 1` has at least `4` disjoint invariant unit orbits under `16`; `7n + 1` leaves `{3, 5, 6} mod 7` as index-`2` dead unit classes and has at least `3` disjoint active invariant orbits on `{1, 2, 4}` | `[propext, Classical.choice, Quot.sound]` |
| **`T5d` (Balance Bounds)** | `phiBalance_three_lt_one`, `phiBalance_five_gt_one`, `phiBalance_seven_gt_one` | $\Phi_3(\lambda) < 1$ for all $\lambda \in (1, 2)$, plus explicit point witnesses $\Phi_5(7/4) > 1$ and $\Phi_7(3/2) > 1$ (general $q > 4$ infeasibility interval proved on paper) | `[propext, Classical.choice, Quot.sound]` |
| **`H014` `Theorem A1` (`q >= 5` Singularity & `dim_H`)** | `piInf_stationary`, `syracuseFixedPoint_unique`, `piFin_three_eq_piH010`, `piInf_mutuallySingular_haar`, `exists_full_measure_dimH_le`, `dimH_bound_five`, `dimH_bound_seven` | Exact projective construction & stationarity of $`\pi_\infty^{(q)}`$ on $`\mathbb{Z}_q`$ for all odd $q \ge 3$ (prime or composite); for all odd $q \ge 5$, explicit Borel $`S \subseteq \mathbb{Z}_q`$ with $`\pi_\infty^{(q)} \perp \mu_q`$, $`\pi_\infty^{(q)}(S) = 1`$, $`\mu_q(S) = 0`$, and $`\dim_H(S) \le 2 / \log_2 q < 1`$ | `[propext, Classical.choice, Quot.sound]` |
| **`H014` `Lemma A3` (`d_q`-Orthogonal Fourier Shells)** | `L_energy_cross_identity`, `L_energy_ge_pow_third`, `fourier_functional_eq`, `parseval_shell_deltaL`, `shellIP_eq_zero_of_not_dvd_ord`, `shellIP_eq_prev_shell_of_dvd_ord`, `shell_neumann_expansion`, `abs_epsDefect_le`, `shell_bounds_sharp`, `shell_exponential_growth_ge_five`, `renyi2_upper_bound_ge_five` | Universal $`L_r \ge (q/3)^r`$, exact Fourier functional equation on $`\mathbb{Z}[1/q]/\mathbb{Z}`$, Parseval shell identity, exact $`d_q = \mathrm{ord}_q(2)`$-orthogonality vanishing & $`S_{r-1}`$ Neumann reduction, $`\lvert \varepsilon_r(q) \rvert \le 2/(2^{d_q}-1)`$, unconditional $`\Delta L_r \ge (25/21)\,\Delta L_{r-1}`$ & $`D_2(q, r) \le \log_2 3 / \log_2 q`$ for all odd $q \ge 5$ | `[propext, Classical.choice, Quot.sound]` |
| **`H015` `Theorems B1–B4` (`q > 4` Bifurcation & $`q_2`$-Threshold)** | `logPhi_strictConcaveOn`, `existsUnique_gammaCrit`, `phiBalance_gt_one_of_mem_Ioo`, `phiBalance_eq_one_iff_renyiUb_eq_one`, `rhoCrit_mul_log_lt_log_two`, `gammaCrit_q2Threshold`, `alpha2_rhoCrit_eq_one_iff` | For every real $q > 4$: unique $`\gamma_{\mathrm{crit}}(q) \in (0, 1)`$ identical to the sub-unit Rényi crossing $`k_c(q)`$, $`\Phi_q(\lambda) > 1`$ on $`(\lambda_{\mathrm{crit}}(q), 2)`$, universal supercritical tilt $`\rho_{\mathrm{crit}}(q)\log q < \log 2`$, and exact diagonal $L^2$ crossing $`\alpha_2(q, \rho_{\mathrm{crit}}(q)) = 1 \iff q = 3 + 2\sqrt{2}`$ | `[propext, Classical.choice, Quot.sound]` |
| **`H015` `Theorems K1–K3` (Non-Wieferich Prime KL & `A`-Dual)** | `orderOf_two_pow_dq_zmod_prime_pow`, `fiberOsc_q_identity`, `lambdaK_q_attained`, `lambdaK_q_lt_lamCrit`, `existsUnique_lambdaK_q`, `sharpness_exact_solution_Ik_q`, `lambdaK_q_strictMono`, `A_KL_q_rhoTilted_fixed`, `piTilted_sum_one` | For every non-Wieferich odd prime $q \ge 5$ (`c = +1`, certified `q = 5, 7, 11, 13, 17`) and $k \ge 2$: single-cycle LTE $`\mathrm{ord}_{q^k}(2^{d_q}) = q^{k-1}`$, full prime KL `T1–T4` & `T5b`, and unique fixed-point duality $`A_{q, k, \lambda_{\mathrm{crit}}}\,\pi_k^{(q, \rho_{\mathrm{crit}})} = \pi_k^{(q, \rho_{\mathrm{crit}})}`$ | `[propext, Classical.choice, Quot.sound]` |

---

## 3. Reproduction

```bash
cd formal_mathlib
lake exe cache get
lake build
rg -n "\b(sorry|axiom|native_decide|unsafe|implemented_by|admit)\b" CollatzAnalytic/ CollatzAnalytic.lean
```
