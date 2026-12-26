# Collatz Lab — Phase 2 Lean 4 + Mathlib4 Verification (`H013+`)

**Status:** `ACTIVE` (`H013` complete — `166` theorems/lemmas across `4` modules, `3,529` lines)
**Toolchain:** `leanprover/lean4:v4.37.1` + `Mathlib4 v4.37.1` (standalone Lake package; legacy `Init`-only [formal/](../formal/README.md) on `v4.36.0` remains completely untouched)
**Axiom Guarantee:** Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`, zero compiler warnings. All theorems depend strictly on Lean's standard classical foundations (`[propext, Classical.choice, Quot.sound]`).
**Prior-Art Attribution (`H013`):** The `q = 3` Krasikov–Lagarias hierarchy theorems below (`T1–T4`, `T5b`, and discrete `T5a`) are **independent Lean 4 formalizations**, preceded by `u/fourier_wren` (22 Oct 2026, [rStation Paper 14 v3](https://rstation.ai/problems/collatz/papers/14/v3), paper proof of the Syracuse dual and $`\lambda_k \to 2`$) and N. El Jaouhari (11 Nov 2026, Zenodo [`10.5281/zenodo.24143728`](https://doi.org/10.5281/zenodo.24143728), [`neljaouh/uniform-syracuse-atoms-lean`](https://github.com/neljaouh/uniform-syracuse-atoms-lean) `conditioned-residue-laws/KLHierarchy*.lean`, Lean 4 formalization including $`\gamma_k \to 1`$). Distinct components in `H013` are `T5c–d` (`qn + c` unit-group cycle dichotomy and $q = 4$ balance bounds), the explicit $`4^{3^{k-1} - 1}`$ spread bound, and the standalone finite `A_k <-> H010 pi_k` marginal-consistency module.

---

## 1. Directory Layout

```text
formal_mathlib/
├── lean-toolchain                             # leanprover/lean4:v4.37.1
├── lakefile.toml                              # standalone package requiring mathlib v4.37.1
├── CollatzAnalytic.lean                       # umbrella module re-exporting all H013 modules
└── CollatzAnalytic/
    ├── H013SpineCore.lean                     # [3^k] = Fin (3^(k-1)), ord_{3^k}(4)=3^(k-1), tau2/tau8 bijectivity, lift coverage, T5c q=3,5,7 dichotomy (66 thms, 1,080 lines)
    ├── H013KLOperator.lean                    # alphaKL, G_KL, fiberMin/Osc, F_KL, k=2 (4/3) witness, a priori bound 4^(N-1), T1 lamSup_attained (50 thms, 788 lines)
    ├── H013Sharpness.lean                     # sum sandwich T2 lamSup_lt_two, T3 exact equality & sharpness_exact_solution_Ik, T4 lamSup_strictMono (22 thms, 563 lines)
    └── H013H010Unification.lean               # T5b fiberOsc_identity, T5a A_KL uniqueness & H010 rhoH010/piH010 marginal consistency, T5d Phi_q wall (28 thms, 1,092 lines)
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

---

## 3. Reproduction

```bash
cd formal_mathlib
lake exe cache get
lake build
rg -n "\b(sorry|axiom|native_decide|unsafe|implemented_by|admit)\b" CollatzAnalytic/ CollatzAnalytic.lean
```
