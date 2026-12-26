# H013 Results — Nonlinear Krasikov–Lagarias Spine-Folded Eigenproblem, Sharpness & Strict Monotonicity ($\forall k \ge 2$), Exact `H010` Operator Unification, and `qn + c` Cycle Dichotomy

- **ID:** `H013`
- **Slug:** `kl_spine_duality`
- **Status:** `CLOSED` *(Track 1 `[PROVEN]` in Lean 4 + Mathlib4 `v4.37.1`; Track 2 Python oracle + Rust `h013-kl-duality` verified; Stage 4 Audited & Stage 5 PI-Approved)*
- **Verdicts:**
  - **Track 1 (`T1`, `T2`, `T3`, `T4`, `T5a`, `T5b`, `T5c`, `T5d` point bounds):** **`PROVEN`** (`166` theorems/lemmas across `4` modules in [formal_mathlib/CollatzAnalytic/](../../formal_mathlib/README.md), `3,529` lines, `4229/4229` Lake jobs, `0` warnings, `0` `sorry`, `0` custom axioms; analytic general `q` bifurcation corollary and KL §§3–5 $`L_k^{\mathrm{EL}}`$ deduction proved on paper as noted below)
  - **`H013-a` ($`\tilde{C}_k^{\max}`$ spread & `H010` bridge):** **`SUPPORTED_EMPIRICALLY`** (`k = 2..14`, `r_log` dips `0.96803 -> 0.91243` at `k = 2 -> 3` then climbs monotonically on `k = 3..14` to `0.98788`, $`v_3(\arg\max + 1) = k - 4`$ on `k = 10..14`, consecutive spread ratios `1.4877x–1.5209x` for `k >= 8`; raw `H010` $\rho_k$ fails to certify $\lambda > 1$ directly across Python `k = 2..10`)
  - **`H013-b` ($`1 - \Phi(\lambda_k)`$ decay law & spatial localization):** **`SUPPORTED_EMPIRICALLY`** (`k = 4..14`, power-law beats exponential by `4.99x` RMSE on $`1 - \Phi(\lambda_k)`$ and `2.47x` on $`1 - \gamma_k`$, mod-`9` shares lock at `(0.3695, 0.1102, 0.5202)`; `H013` itself does not prove $`\lim_{k \to \infty} \lambda_k = 2`$, which was already established in Oct–Nov 2026 prior art — see Prior-Art Notice below)
  - **`H013-c` (Generalized `q = 5, 7` transcritical ceiling & active-coset eigenproblem):** **`SUPPORTED_EMPIRICALLY`** (`3n - 1` bit-exact `0.000e0` conjugacy; even-step-folded active cosets $[q^k]$ for `5n + 1` `k = 2..9` strictly below `0.650919` and `7n + 1` `k = 2..8` strictly below `0.373501`; `eig_gap <= 8.2e-14`, `t5b <= 2.8e-14`)

> [!IMPORTANT]
> **Post-Closure Prior-Art Attribution Notice (25 Dec 2026):** `H013`'s original Stage 0b literature audit missed two October–November 2026 works that precede `H013`'s `q = 3` Krasikov–Lagarias results (`T1–T4`, `T5b`, and the continuum Syracuse-dual counterpart of `T5a`) and also prove $`\lim_{k \to \infty} \lambda_k = 2`$ with rate $`O(1/k)`$:
> 1. **Naoufal El Jaouhari (11 Nov 2026):** *Uniform Collatz Predecessor Counts and Conditioned Residue Laws* (Zenodo [`10.5281/zenodo.24143728`](https://doi.org/10.5281/zenodo.24143728), annex on the Krasikov–Lagarias hierarchy) and Lean 4 formalization in [`neljaouh/uniform-syracuse-atoms-lean`](https://github.com/neljaouh/uniform-syracuse-atoms-lean) (commit `e4a195f873a991bb69333ea0dfde566ebce0efdf`, `conditioned-residue-laws/KLHierarchy*.lean`), proving Perron existence/uniqueness, attainment, strict monotonicity (`kl_critical_parameter_strict_mono`), the exact lift-defect identity (`kl_critical_defect_formula`), and $`\gamma_k \to 1`$ / $`\lambda_k \to 2`$ with $`1 - \gamma_k \le D / k`$ (`kl_critical_parameter_tendsto_one`; Tier 0 anti-vacuity & Tier 1 static hygiene verified `0` forbidden tokens across `569` KL closure files; cloud Actions run `51876883935` built `5,400+` modules with `0` type errors before hitting `-M3072` RAM cap on `50` files).
> 2. **`u/fourier_wren` (21–22 Oct 2026):** "The Krasikov–Lagarias programs have no ceiling below `x^1`: `lambda_k -> 2`, via the Syracuse dual" ([rStation Paper 14 v3](https://rstation.ai/problems/collatz/papers/14/v3), paper proof, not formalized in Lean), proving the continuum Syracuse-dual identification (Prop. 7.2') and $`2 - \lambda_k \le M / k`$ (Theorem D, conditional on El Jaouhari's uniform Syracuse atoms and Tao Prop. 1.14), and citing Müller (2026) for strict monotonicity and Ni–Yang (2026) for $`\rho_\infty = 1`$.
>
> Accordingly, `H013`'s `q = 3` Lean proofs (`T1–T4`, `T5b`, and discrete `T5a`) stand as **independent formalizations**, not first proofs. The distinct contributions of `H013` are the generalized `qn + c` unit-group cycle dichotomy and $q = 4$ transcritical bifurcation (`T5c–d`, `H013-c`), the explicit universal spread bound $`4^{3^{k-1}-1}`$, the standalone finite `A_k <-> H010 pi_k` marginal-consistency Lean module (`T5a`), and the multi-`q` Rust scaling diagnostics (`q = 3, 5, 7`).

---

## 1. Track 1 — Machine-Checked Theorems (`formal_mathlib/`, `Mathlib4 v4.37.1`)

All five formal targets from [HYPOTHESIS.md](HYPOTHESIS.md) (plus the supercritical infeasibility wall `T5d`) are proved in Lean 4 (`leanprover/lean4:v4.37.1` + `Mathlib4 v4.37.1`) inside the standalone package [formal_mathlib/](../../formal_mathlib/README.md), leaving the legacy `Init`-only [formal/](../../formal/README.md) package (`v4.36.0`, `H003–H012`) completely untouched. Every verified theorem depends strictly on Lean's standard classical foundations (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`, and zero compiler warnings.

| Theorem | Module (`formal_mathlib/CollatzAnalytic/`) | Key Lean 4 Symbols (`[PROVEN]`) | Mathematical Resolution |
| :--- | :--- | :--- | :--- |
| **`T1`** | `H013SpineCore`, `H013KLOperator` | `orderOf_four_zmod`, `shift4_orbit_surj`, `isFeasible_k2_four_thirds`, `F_KL_apriori_bound`, `lamSup_attained` | Resolves **KL §6 Condition 1** ($\forall k \ge 2$): $\lambda_k \in [4/3, 2]$ is always attained with explicit universal spread bound $`\tilde{C}_k^{\max} \le 4^{3^{k-1}-1} < \infty`$ |
| **`T2`** | `H013SpineCore`, `H013Sharpness` | `tau2_bijective`, `tau8_bijective`, `descent_of_fiberConst`, `lamSup_lt_two` | Non-circular sum sandwich proving $\lambda_k < 2$ strictly for every $k \ge 2$ (without invoking `T3`) |
| **`T3`** | `H013KLOperator`, `H013Sharpness` | `F_KL_strict_pos_of_strict`, `feasible_at_lamSup_eq`, `sharpness_exact_solution_Ik`, `sharpness_no_larger_exponent` | Resolves **KL §6 Condition 2** ($\forall k \ge 2$): every feasible $`c^{\ast}`$ at $\lambda_k$ achieves exact equality in all `(L1)–(L3)`, and $`\phi_k^m(y) = c^{\ast}(m)\lambda_k^y`$ solves $`\mathcal{I}_k`$ with exact equality (admitting no lower bound $\Delta \mu^y$ with $\mu > \lambda_k$); combining with KL (2003, §§3–5, paper corollary) rules out beating $\lambda_k$ via $`L_k^{\mathrm{EL}}`$ |
| **`T4`** | `H013SpineCore`, `H013Sharpness` | `tau2_lift_coverage`, `tau8_lift_coverage`, `lamSup_strictMono` | Resolves **KL §6 Open Problem** ($\forall k \ge 2$): $`\lambda_k < \lambda_{k+1}`$ **strictly** for every $k \ge 2$ |
| **`T5a`** | `H013H010Unification` | `A_KL_sum_preserve`, `A_KL_eigenvector_unique`, `rhoH010_pos`, `rhoH010_marginal_consistent`, `A_KL_rhoH010_eq`, `rhoH010_eq_H010_full_stationary` | Exact `KL`–`H010` operator unification: $A_k$ has column sums `1`, unique positive right eigenvector of eigenvalue `1` (via single-cycle transitivity alone) equal to `H010`'s stationary measure $`(3/2)\pi_k`$ on $[3^k]$, with machine-checked cross-level marginal consistency (and `piH010 >= 0` from `rhoH010_pos`) |
| **`T5b`** | `H013H010Unification` | `PhiKL_eq_phiBalance_three`, `fiberOsc_identity` | Exact identity $`\sum_r \mathrm{osc}_k(c^{\ast}; r) / (\frac{1}{3}\sum_m c^{\ast}(m)) = 1 - \Phi_3(\lambda_k)`$ with $`\Phi_3(\lambda) = 3(\lambda - 1)\lambda^{-\log_2 3}`$ |
| **`T5c`** | `H013SpineCore` | `negMod3Pow_bijective_mod3`, `orderOf_sixteen_zmod_five_pow`, `q5_four_disjoint_invariant_orbits`, `q7_dead_unit_classes`, `q7_three_active_disjoint_orbits` | Exact `qn + c` unit-group cycle dichotomy: `3n - 1` conjugate to `3n + 1`; `5n + 1` has at least `4` disjoint invariant unit orbits under `16` (exact count `4` in Python); `7n + 1` has index-`2` dead unit classes `{3, 5, 6}` and at least `3` disjoint active orbits on `{1, 2, 4}` (exact count `3` in Python) |
| **`T5d`** | `H013H010Unification` | `phiBalance_three_lt_one`, `phiBalance_five_gt_one`, `phiBalance_seven_gt_one` | Machine-checked balance bounds: $\Phi_3(\lambda) < 1$ for all $\lambda \in (1, 2)$, and point witnesses $\Phi_5(7/4) > 1$ and $\Phi_7(3/2) > 1$ (general $q > 4$ derivative and open-interval infeasibility wall proved on paper in Section 3) |

### Exact `Fraction` Cross-Checks (`Python`, `k = 2..5`)

Independent exact rational arithmetic in [experiment.py](experiment.py) (`unittest`: `5/5 OK`, `1.19 s`) confirms with zero rounding error (`Fraction(0)`):
- Independent rational `k = 2` feasibility witness at $\lambda = 4/3$: `c = (16/9, 1, 5/3)` with `2^19 < 3^12`, `3^5 * 25^12 > 4^5 * 22^12`, and `4^7 * 50^12 > 3^7 * 59^12` (`all_valid = True`; `H013KLOperator.lean` verifies the simpler Lean witness `c = (16/9, 1, 191/112)` using `alpha > 3/2`).
- For all `k in {2, 3, 4, 5}`: every column sum of $A_k$ equals `1`, both $\tau_2$ and $\tau_8$ biject onto $[3^{k-1}]$, `H010` exact $\pi_k$ satisfies $`A_k v_k = v_k`$ identically, and cross-level marginal consistency holds identically.

---

## 2. Track 2 — `q = 3` Scaling (`k = 2..14`), `H010` Bridge & Decay Law (`H013-a`, `H013-b`)

Native zero-dependency Rust crate `native/crates/h013-kl-duality` (`std` + `collatz-core`, `#![forbid(unsafe_code)]`, `8` threads, `5/5` Rust tests OK, `0` clippy warnings) executed the entire `q = 3` (`k = 2..14`), `3n - 1` (`k = 2..8`), `5n + 1` (`k = 2..9`), and `7n + 1` (`k = 2..8`) benchmark suite in **`11.41 s`** with **`71.80 MiB`** peak RSS (`1.75%` of the `4 GiB` cap), achieving a `1,065x` speedup over Python at `k = 10` (`30.1 ms` vs. `32,059 ms`). Across all overlapping Python/Rust levels (`q = 3: k = 2..10`, `3n + 1: k = 2..7`, `3n - 1: k = 2..6`, `5n + 1: k = 2..6`, `7n + 1: k = 2..5`), maximum `q = 3` $\lambda_k$ absolute discrepancy is **`5.06e-14`**, maximum $`\tilde{C}_k^{\max}`$ relative discrepancy is **`4.32e-13`**, and `argmax_m` / `argmin_m` match `100%` identically.

| `k` | `N_k` | $\lambda_k$ | $\gamma_k = \log_2 \lambda_k$ | $`\tilde{C}_k^{\max}`$ | Ratio | $`1 - \Phi_3(\lambda_k)`$ | `T5b` err | $`r(\log c^{\ast}, \log \rho)`$ | $`v_3(\arg\max + 1)`$ | Mod-`9` osc `(2 / 5 / 8)` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `2` | `3` | `1.3534001` | `0.4365884` | `1.8317` | `-` | `0.343730` | `1.8e-14` | `0.96803` | `1` | `1.0000 / 0.0000 / 0.0000` |
| `3` | `9` | `1.5275951` | `0.6112622` | `3.4882` | `1.9044` | `0.191322` | `1.1e-14` | `0.91243` | `2` | `0.1877 / 0.0804 / 0.7319` |
| `4` | `27` | `1.6122874` | `0.6891089` | `5.4952` | `1.5754` | `0.138435` | `7.3e-15` | `0.95405` | `3` | `0.2703 / 0.1040 / 0.6257` |
| `5` | `81` | `1.6627599` | `0.7335799` | `9.0756` | `1.6516` | `0.111881` | `6.5e-16` | `0.96764` | `3` | `0.3120 / 0.1129 / 0.5751` |
| `6` | `243` | `1.6944520` | `0.7608188` | `12.8769` | `1.4188` | `0.096848` | `8.7e-15` | `0.97610` | `4` | `0.3437 / 0.1197 / 0.5365` |
| `7` | `729` | `1.7201909` | `0.7825687` | `20.1964` | `1.5684` | `0.085489` | `5.2e-15` | `0.97958` | `5` | `0.3578 / 0.1209 / 0.5212` |
| `8` | `2,187` | `1.7449635` | `0.8031969` | `29.1316` | `1.4424` | `0.075230` | `1.6e-15` | `0.98220` | `6` | `0.3636 / 0.1194 / 0.5170` |
| `9` | `6,561` | `1.7615325` | `0.8168311` | `43.3393` | `1.4877` | `0.068716` | `3.8e-15` | `0.98360` | `7` | `0.3671 / 0.1183 / 0.5146` |
| `10` | `19,683` | `1.7771263` | `0.8295463` | `64.9800` | `1.4993` | `0.062829` | `3.6e-15` | `0.98496` | `6` | `0.3683 / 0.1166 / 0.5151` |
| `11` | `59,049` | `1.7922310` | `0.8417566` | `98.4010` | `1.5143` | `0.057344` | `2.0e-15` | `0.98559` | `7` | `0.3689 / 0.1148 / 0.5163` |
| `12` | `177,147` | `1.8064236` | `0.8531363` | `146.9677` | `1.4936` | `0.052378` | `9.2e-15` | `0.98646` | `8` | `0.3693 / 0.1132 / 0.5176` |
| `13` | `531,441` | `1.8188238` | `0.8630058` | `223.5282` | `1.5209` | `0.048183` | `1.0e-14` | `0.98719` | `9` | `0.3695 / 0.1117 / 0.5188` |
| `14` | `1,594,323` | `1.8307724` | `0.8724524` | `339.2574` | `1.5177` | `0.044265` | `3.2e-15` | `0.98788` | `10` | `0.3695 / 0.1102 / 0.5202` |

*Notes:* Values for `k = 2..11` agree with Krasikov–Lagarias (2003, Table 2) within `<= 9e-7` in $\lambda_k$, `<= 1.7e-6` in $\gamma_k$, and `<= 2.5e-4` in $`\tilde{C}_k^{\max}`$ (reflecting Applegate's published LP tolerance), and `k = 12..14` agree with `msharpe248/collatz` float bisection within `<= 2e-7` (`0.8531361`, `0.8630058`, `0.8724524`). Spearman rank correlation rises monotonically on `k = 2..14` (`0.98390` at `k = 9` to `0.98811` at `k = 14`).

### Key Empirical Findings (`[EMPIRICAL]`)

1. **`H013-a` (`SUPPORTED_EMPIRICALLY`):**
   - **Strict `3`-adic convergence of $`\arg\max c_k^{\ast}`$ to `-1`:** For every `k in {10, 11, 12, 13, 14}`, $`v_3(\arg\max c_k^{\ast} + 1) = k - 4`$ (`6, 7, 8, 9, 10`), placing the peak inside the shrinking `3`-adic ball $`-1 + 3^{k-4}\mathbb{Z}_3`$ — directly linked to the `-1` fixed-point singularity proved in `H010`.
   - **Spread ratio tracks `3/2`:** Every consecutive ratio $`\tilde{C}_{k+1}^{\max}/\tilde{C}_k^{\max}`$ for `k >= 8` lies strictly inside `[1.4877, 1.5209]`, matching the `(3/2)^k` density growth of `H010`'s `-1` singularity (notably larger than $\lambda_k^{\alpha - 1} \approx 1.425$).
   - **Strong log-correlation vs. direct-test barrier:** Log-density correlation between $`c_k^{\ast}`$ and `H010`'s $\rho_k$ dips from `0.96803` (`k = 2`) to `0.91243` (`k = 3`), then climbs monotonically across `k = 3..14` to **`0.98788`** (Figure 1a). Simultaneously, plugging raw $\rho_k$ directly into $`G_{k,\lambda}`$ yields $`\gamma_{\mathrm{H010}}(k) = 0`$ across the Python verification range `k = 2..10`: $\rho_k$ drops too sharply across worst-case dead-leaf fibers to satisfy the pointwise `min`-constraint directly, showing that $`c_k^{\ast}`$ acts as a fiber-min-regularized counterpart of $\rho_k$.

![H013 KL vs H010 bridge](figures/h013_fig1_kl_h010_bridge.png)

2. **`H013-b` (`SUPPORTED_EMPIRICALLY`, $\lim \lambda_k = 2$ remains `[OPEN]`):**
   - Over `k = 4..14` (`11` levels), the exact fiber-oscillation gap $`1 - \Phi_3(\lambda_k)`$ follows a power law $`0.4774 \cdot k^{-0.8897}`$ (`R^2 = 0.99813`, `RMSE = 0.001030`), outperforming exponential decay (`rate = 0.1081`, `R^2 = 0.97961`, `RMSE = 0.005145`) by **`4.99x`** in RMSE. Likewise, $`1 - \gamma_k`$ follows $`0.8307 \cdot k^{-0.6970}`$ (`R^2 = 0.99596`, `RMSE = 0.003215`), beating exponential (`RMSE = 0.007936`) by **`2.47x`** in RMSE (Figure 2a).
   - **Spatial localization:** Fiber oscillation is **not** concentrated at immediate dead leaves (`r == 5 mod 9` holds only `11.02%` at `k = 14`), because $`c_k(5) = \lambda_k^{-2} c_k(4r)`$ compresses amplitude. Instead, `r == 8 mod 9` (which carries the largest branch weight $\lambda_k^{\alpha - 1}$) carries **`52.02%`** and `r == 2 mod 9` carries **`36.95%`** (Figure 2b).
   - **Epistemic guard:** Power-law decay across `k = 4..14` is consistent with $\lambda_k \to 2$ at a slow algebraic rate $`1 - \gamma_k \asymp k^{-0.70}`$. While `H013` itself does not prove the asymptotic limit, both `u/fourier_wren` (Oct 2026, rStation Paper 14 v3) and El Jaouhari (Nov 2026, Zenodo `24143728`, Lean `KLHierarchyLimit.lean`) already established $`\lim_{k \to \infty} \lambda_k = 2`$ with $`1 - \gamma_k = O(1/k)`$; whether the $O(1/k)$ rate is sharp remains **`[OPEN]`**.

![H013 oscillation decay](figures/h013_fig2_oscillation_decay.png)

---

## 3. Track 2 — Generalized `(q, c)` Active-Coset Folding & Transcritical Bifurcation (`H013-c`)

On the unreduced unit group $(\mathbb{Z}/q^k\mathbb{Z})^{\times}$, `T5c` proves `5n + 1` splits into disjoint spine orbits under `16` and `7n + 1` drops index-`2` dead unit classes `{3, 5, 6} mod 7`. Eliminating pure-even steps $\phi_k^m(y) = \phi_k^{2m}(y - 1)$ folds the `4` active cosets of `5n + 1` (and the `3` active cosets `{1, 2, 4}` of `7n + 1`) equivalently onto the single-cycle active branching coset $`[q^k] := \{m \bmod q^k : 2m \equiv c \pmod{q}\}`$ of size $`q^{k-1}`$, where the balance function simplifies universally to

```math
\Phi_q(\lambda) := \frac{q(1 - \lambda^{-d_q})}{\sum_{s=1}^{d_q} \lambda^{\alpha_q - s}} = \frac{q(\lambda - 1)}{\lambda^{\log_2 q}}, \qquad \Phi_q'(2) = \frac{2 - \log_2 q}{2}.
```

This yields an exact **transcritical bifurcation at $q = 4$** (proved on paper for general $q > 4$, with Lean 4 machine-checking $\Phi_3(\lambda) < 1$ on `(1, 2)` and explicit point witnesses $\Phi_5(7/4) > 1$ and $\Phi_7(3/2) > 1$ in `T5d`): for $q = 3 < 4$, $\Phi_3(\lambda) < 1$ on `(1, 2)`, whereas for every $q > 4$ (`5n + 1`, `7n + 1`, ...), $\Phi_q'(2) < 0$ forces $\Phi_q(\lambda) > 1$ across the entire open interval $`(\lambda_{\mathrm{crit}}(q), 2)`$, where $`\lambda_{\mathrm{crit}}(q) = 2^{\gamma_{\mathrm{crit}}(q)}`$ solves the exact Galton–Watson inverse-tree branching equation

```math
2^{-\gamma} + \frac{1}{q}\left(\frac{q}{2}\right)^{\gamma} = 1.
```

Because summing the reduced active-coset inequalities gives $`0 \le \sum_r \mathrm{osc}_k / (\frac{1}{q}\sum_m c) \le 1 - \Phi_q(\lambda)`$ (paper proof), any $`\lambda \in (\lambda_{\mathrm{crit}}(q), 2)`$ is unconditionally infeasible for every $k \ge 2$:
- **`3n - 1` vs. `3n + 1` (`k = 2..8`):** Exact bit-for-bit conjugacy (`0.000e0` max diff across $\lambda_k$, $\gamma_k$, and $`\tilde{C}_k^{\max}`$).
- **`5n + 1` (`gamma_crit = 0.6509186`, `lam_crit = 1.5701677`, `k = 2..9`, `N_9 = 390,625`, `594 ms`):** Converges cleanly (`eig_gap <= 7.9e-14`, `t5b <= 2.8e-14`) with strictly increasing $\gamma_k(5)$ confined below `0.650919`:

| `k` (`5n + 1`) | `N_k` | $\lambda_k(5)$ | $\gamma_k(5)$ | $`\tilde{C}_k^{\max}`$ | $`1 - \Phi_5(\lambda_k)`$ | `T5b` err |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `2` | `5` | `1.1956501` | `0.2577953` | `2.0437` | `0.353961` | `6.6e-15` |
| `4` | `125` | `1.2598367` | `0.3332367` | `9.8552` | `0.240115` | `2.8e-14` |
| `6` | `3,125` | `1.3292168` | `0.4105764` | `37.0536` | `0.149897` | `3.5e-15` |
| `8` | `78,125` | `1.3655438` | `0.4494756` | `115.5557` | `0.113376` | `5.1e-15` |
| `9` | `390,625` | `1.3798167` | `0.4644767` | `210.5042` | `0.100733` | `6.1e-15` |

- **`7n + 1` (`gamma_crit = 0.3735010`, `lam_crit = 1.2954928`, `k = 2..8`, `N_8 = 823,543`, `1,215 ms`):** Converges cleanly (`eig_gap <= 8.2e-14`, `t5b <= 1.8e-14`) on the active `{1, 2, 4}` coset (`4/7` of lifts mod `49` are dead leaves `{0, 3, 5, 6}`), with strictly increasing $\gamma_k(7)$ confined below `0.373501`:

| `k` (`7n + 1`) | `N_k` | $\lambda_k(7)$ | $\gamma_k(7)$ | $`\tilde{C}_k^{\max}`$ | $`1 - \Phi_7(\lambda_k)`$ | `T5b` err |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `2` | `7` | `1.1091411` | `0.1494429` | `2.5403` | `0.428794` | `1.2e-14` |
| `4` | `343` | `1.1623692` | `0.2170684` | `13.0127` | `0.254998` | `1.8e-14` |
| `6` | `16,807` | `1.1965041` | `0.2588254` | `44.4422` | `0.168740` | `7.4e-15` |
| `8` | `823,543` | `1.2186363` | `0.2852676` | `150.4647` | `0.121501` | `9.5e-15` |

*Honest note on `q = 5, 7` decay shapes:* On `k = 3..9` (`5n + 1`) and `k = 3..8` (`7n + 1`), power-law exponents for $`1 - \Phi_q`$ sit near `1.00` (`beta = 0.997, 0.998`, `R^2 = 0.995, 0.996`), but the exponential-to-power-law RMSE ratios (`1.43x` and `1.38x`) stay below `1.5x`, so we do not claim functional-form separation for `q >= 5`.

![H013 q-phase dichotomy](figures/h013_fig3_q_phase_dichotomy.png)

---

## 4. Open Frontiers Left by `H013`

1. **Sharpness of the $O(1/k)$ rate for $`2 - \lambda_k`$ (`[OPEN]`):** `H013` independently proves $`\lambda_k < \lambda_{k+1} < 2`$ for every $k \ge 2$ and ties $`1 - \Phi_3(\lambda_k)`$ identically to normalized fiber oscillation. The convergence $`\lim_{k \to \infty} \lambda_k = 2`$ with upper bound $`O(1/k)`$ was already proved prior to `H013` by `u/fourier_wren` (Oct 2026, rStation Paper 14 v3, paper proof) and formalized in Lean 4 by N. El Jaouhari (Nov 2026, Zenodo `24143728`, `KLHierarchyLimit.lean`; Tier 0/1 static hygiene verified `0` hits across `569` files, cloud build `0` type errors before `-M3072` cap); determining the exact asymptotic rate (e.g., whether $`2 - \lambda_k \asymp 1/k`$ is sharp) remains **`[OPEN]`**.
2. **Analytic phase diagram of generalized $`\pi_\infty^{(q)}`$ on $`\mathbb{Z}_q`$ (`q >= 5` addressed in `H014`):** El Jaouhari's Nov 2026 Lean 4 formalization (`uniform-syracuse-atoms-lean`) already resolves `q = 3` uniform Syracuse atoms, exact $L^p$ integrability (`MemLp <-> q < 2`), and absolute continuity ($`\pi_\infty^{(3)} \ll \mu_3`$). Our subsequent investigation [H014](../H014_qadic_projective_measure/results.md) therefore pruned `q = 3` integrability and targeted strictly non-overlapping `q >= 5` singularity / Hausdorff dimension and universal $`d_q = \mathrm{ord}_q(2)`$-orthogonal Fourier shells.

---

## 5. Reproducibility Commands

```bash
# Lean 4 + Mathlib4 formal proofs (0 errors, 0 warnings, 0 sorry)
cd formal_mathlib && lake build

# Python exact Fraction oracle, unit tests, and dark-mode figure refresh
python3 -m unittest discover -s research/H013_kl_spine_duality -p "test_*.py" -q
python3 research/H013_kl_spine_duality/experiment.py --refresh-native-plots

# Native Rust scaling (k <= 14 for q=3, k <= 9 for q=5, k <= 8 for q=7)
cargo clippy --manifest-path native/Cargo.toml -p h013-kl-duality --all-targets --no-deps -- -D warnings
cargo test --manifest-path native/Cargo.toml -p h013-kl-duality -q
cargo run --release --manifest-path native/Cargo.toml -p h013-kl-duality -- --threads 8 --out research/H013_kl_spine_duality/native_results.json
```
