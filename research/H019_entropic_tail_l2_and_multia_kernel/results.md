# H019 Results — Wall #6 Archimedean-Cut Obstruction, Supercritical Left-Prefix Ballot Tail $L^2$ Bridge to `L1MixingQ`, and Exact `[0]`-Anchored Multi-Sum Surrogate for `SparseWordKernelQ` ($q \ge 5$)

- **Status:** `CLOSED` *(Track 1 `PROVEN` in `Mathlib4 v4.37.1` — `1` new Lean 4 module of `3,308` lines with `24` definitions/structures and `85` theorems/lemmas, `6,459` Lake jobs, `0` errors, `0` warnings, `0` forbidden tokens, `85/85` `#print axioms` inside `[propext, Classical.choice, Quot.sound]`; the generalized Krasikov–Lagarias corollary is `[CONDITIONAL]` on three explicit interfaces. Track 2 `INCONCLUSIVE`: `H019-a` supports the multi-sum kernel for every multi-point `m >= 1` sweep (`12/12`) but flags growth in `10/12` degenerate `m = 0` sweeps; `H019-b` confirms Wall #6 magnitude separation in `6/6` sweeps but **refutes** the pre-registered left-vs.-right ballot suppression prediction in `6/6` sweeps)*
- **Specification:** [HYPOTHESIS.md](HYPOTHESIS.md)
- **Artifacts:**
  - Exact Python Oracle, Parity Auditor & Plotter: [experiment.py](experiment.py) | [test_experiment.py](test_experiment.py) | [results_summary.json](results_summary.json)
  - Dedicated Zero-Dependency Rust Engine (`h019-balanced-tail`): [lib.rs](../../native/crates/h019-balanced-tail/src/lib.rs) | [math.rs](../../native/crates/h019-balanced-tail/src/math.rs) | [multia_kernel.rs](../../native/crates/h019-balanced-tail/src/multia_kernel.rs) | [tail_l2.rs](../../native/crates/h019-balanced-tail/src/tail_l2.rs) | [json.rs](../../native/crates/h019-balanced-tail/src/json.rs) | [main.rs](../../native/crates/h019-balanced-tail/src/main.rs) | [native_results.json](native_results.json)
  - Phase 2 Lean 4 (`Mathlib4 v4.37.1`) Formalization: [H019Wall6AndTailL2Bridge.lean](../../formal_mathlib/CollatzAnalytic/H019Wall6AndTailL2Bridge.lean) | [CollatzAnalytic.lean](../../formal_mathlib/CollatzAnalytic.lean)
  - Figures: [fig1_h019_multia_sparse_kernel.png](figures/fig1_h019_multia_sparse_kernel.png) | [fig2_h019_wall6_and_ballot_tail_l2.png](figures/fig2_h019_wall6_and_ballot_tail_l2.png)
- **Prior-Art Boundary:** See `HYPOTHESIS.md` Section 1 (Tier-2 cloud audit of `EvanOman/collatz-lean` `Wave 252`, GitHub Actions Run `52401867983`, plus the four-portal-family Stage 0b sweep). `formal/`, `src/collatz_lab/`, and native crates `h013`–`h018` remain untouched; Rumbo A remains excluded.

---

## Executive Verdict Summary

| Track / Sub-Hypothesis | Verdict | Tag | Core Finding |
| :--- | :--- | :--- | :--- |
| **Track 1 — Pillar `W6`** | **`PROVEN`** | `[PROVEN]` | For every $q \ge 3$ and every $\rho \ne 1/2$, the raw Archimedean stopping-time diagonal $`q^n(\rho^2 + (1-\rho)^2)^{l_n}`$ diverges, and **every** truncation of probability mass at least $\delta$ (under **any** residue map into $`\mathbb{Z}/q^n\mathbb{Z}`$) has normalized $L^2$ energy at least $`(\delta/2)\exp(l_n(\log 2 - h_2(\rho) - \varepsilon))`$, so its Parseval product against any quasi-polynomial Fourier envelope diverges. |
| **Track 1 — Pillar `T1`** | **`PROVEN`** | `[PROVEN]` | Exact Bernstein–Chernoff rejection $`\le 2p\exp(-c_{\mathrm{bal}}(\log n)^2)`$ for the all-left-prefix ballot family `ballotTailQ`, exponential decay of the diagonal $L^2$ term in the supercritical window, slice domination, and the exact slice-DFT factorization of the good density. |
| **Track 1 — Pillar `T2`** | **`PROVEN`** (implication) / **`CONDITIONAL`** (instance and KL corollary) | `[PROVEN]` / `[CONDITIONAL]` | `BiasedQuasipolyFourierDecayQ` + `TailCollisionL2Q` (with $`c_{\mathrm{tail}} < 2c_F`$) $\implies$ `L1MixingQ q lam A` for **every** $A$; wiring into `H018` reduces $`\lambda_k(q) \to \lambda_{\mathrm{crit}}(q)`$ to the triple (`BiasedQuasipolyFourierDecayQ`, `TailCollisionL2Q`, `SparseWordKernelQ`). |
| **`H019-a` — Exact `[0]`-Anchored Multi-Sum Kernel** | **`MULTIA_KERNEL_SUPPORTED` (`14/30` groups, incl. `12/12` multi-point `m >= 1`); `MULTIA_GROWTH_FLAG` (`10/30`, all `m = 0`); `SINGLE_POINT_IN_WINDOW` (`6/30`)** | `[EMPIRICAL]` | Exact $`\max_{y,z}`$ over all $`(y,z)`$ in `158` sweeps; stacking ratio $`R_{\mathrm{stack}} \le 5.26`$ stays strictly below the band width $`\lvert \mathcal{A}_b \rvert \in \{6, 7\}`$ in every group; first measurement of cross-sum $z$ alignment ($`R_z \le 1.905`$ across all in-window `m >= 1` rows; $`R_z \le 1.302`$ at top $d$ per group). |
| **`H019-b` — Wall #6 Separation & Ballot Orientation** | **Pre-registered rubric NOT met in `6/6` sweeps (`LEFT_BALLOT_NO_SUPPRESSION`)** | `[EMPIRICAL]` | Wall #6 magnitude separation holds in `6/6` sweeps (`24x` to `6.0e5x` at top $n$) and left ballot beats total-only in `6/6`, but **right** ballot has strictly lower energy than **left** ballot at top $n$ in `6/6` sweeps (orientation prediction refuted in the finite window); off-diagonal tail energy grows monotonically in `6/6` sweeps. |

---

## 1. Track 1 (`[PROVEN]` / `[CONDITIONAL]`): `Mathlib4 v4.37.1` Formalization

### 1.1 Build & Kernel Audit

- **Build:** `~/.elan/bin/lake --dir formal_mathlib build CollatzAnalytic` — `Build completed successfully (6459 jobs)`, `0` errors, `0` warnings (re-verified independently by the coordinator after the `lean-prover` run).
- **Forbidden-token sweep:** `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` — `0` matches in `H019Wall6AndTailL2Bridge.lean`.
- **Kernel axioms:** `85/85` public theorems and lemmas checked with `#print axioms` (`BAD = 0`; observed sets `∅`, `[propext]`, and `[propext, Classical.choice, Quot.sound]`). The coordinator independently re-checked the `7` headline theorems below, all strictly `[propext, Classical.choice, Quot.sound]`.

| Pillar | Key Declarations (`CollatzAnalytic.*`) | Exact Statement |
| :--- | :--- | :--- |
| **`W6`** (lines `84–793`) | `wall6_raw_diagonal_blowup`, `wall6_raw_bern_diagonal_blowup`, `wall6_arbitrary_truncation_l2_lower`, `wall6_fixed_length_words_l2_lower`, `wall6_parseval_envelope_blowup`, `wall6_arbitrary_truncation_parseval_blowup` | Exponential lower bound on the normalized $L^2$ energy of every mass $\delta$ truncation of $\mathrm{Bernoulli}(\rho)^{\otimes l_n}$ under any residue map, for every $\rho \ne 1/2$, plus divergence against every envelope $`C_F e^{-c_F(\log n)^2}`$. |
| **`T1`** (lines `794–1988`) | `wordGapSum`, `wordEvalZMod`, `wordStepZMod_eq_some_iff`, `ballotBand`, `ballotTailQ`, `ballotTailQ_bernstein_rejection`, `tailProbSliceW`, `tailProbW`, `sum_tailProbSliceW_sq_le`, `tendsto_ballotTailQ_diag_l2_zero`, `ringHat`, `piFinHat`, `goodDensityZMod`, `ringHat_goodDensityZMod` | Exact word-residue algebra aligned with `H018`'s `wordStepZMod`, all $t$ ballot rejection with explicit $`c_{\mathrm{bal}} = \min(\rho^2 C^2/8,\ u_{\max}(\rho) C/2)`$, diagonal decay for $`\log q / H(\mathrm{Geom}(\rho)) < \theta < 1`$, and the slice-DFT factorization. |
| **`T2`** (lines `1989–3308`) | `BiasedQuasipolyFourierDecayQ`, `TailCollisionL2Q`, `parseval_ringHat`, `condExpZMod`, `ringHat_sub_condExpZMod`, `high_regime_ringMeanQ_decay`, `all_scale_ringMeanQ_quasipoly_decay`, `l1MixingQ_of_fourierDecay_and_tailCollisionL2Q`, `tendsto_lambdaK_q_of_fourier_tailL2_and_sparseKernel` | Discrete Parseval, conditional-expectation Fourier projection, high-regime decay, geometric telescoping, and the master implication to `L1MixingQ` for every exponent $A$, wired into `H018`'s `tendsto_lambdaK_q_of_sparseWordKernelQ_and_l1MixingQ`. |

### 1.2 Honest Scope of the `[CONDITIONAL]` Corollary

- `BiasedQuasipolyFourierDecayQ` is an **interface**, not an import: `Wave 252` is kernel-verified (Tier 2) under `leanprover/lean4:v4.36.0`, whereas `formal_mathlib/` builds on `v4.37.1`, so its decay theorem is matched definition-by-definition (anti-vacuity check in `HYPOTHESIS.md`) but not linked in-kernel.
- `TailCollisionL2Q` is `[OPEN]`: no proof is claimed, and Track 2 (`H019-b`) shows off-diagonal growth in every finite window (Section 2.3).
- `SparseWordKernelQ` (Ladrillo 2) remains `[OPEN]`.

---

## 2. Track 2 (`[EMPIRICAL]`): Quantitative Findings

### 2.1 Native Engine, Exact Parity & Resource Footprint

- **Rust engine:** `native/target/release/h019-balanced-tail --threads 8` (`#![forbid(unsafe_code)]`, `std` + `collatz-core` only, `< 2^53` integer-exactness assertions, `12/12` crate tests including brute-force parity, `u128` vs. `f64` parity, `1`-vs.-`4`-vs.-`8`-thread `0-ULP` determinism, and fast-vs.-low-RAM right-ballot engine parity; `0` clippy warnings with `--no-deps`; `0` fmt diffs in the crate).
- **Python oracle:** `4/4` tests (`11.7 s`), including zero-float `fractions.Fraction` brute force over full anchored words (no reduction shortcut) for `H019-a` with $z \ne 0$, and all four `H019-b` modes.
- **Bit-parity (`experiment.py --verify-rust`):** `H019-a` `94` overlaps, `0` integer mismatches, `max_rel_err = 1.67e-15`; `H019-b` `44` overlaps, `0` integer mismatches, `max_rel_err = 7.77e-15`.
- **Footprint:** `158` `H019-a` records + `132` `H019-b` records; peak vector allocation `3,034.75 MiB`, OS peak RSS (`VmHWM`) `3,040.03 MiB` (`74.2%` of the `4 GiB` cap); wall-clock **`1,240.2 s` (`20.7 min`)**.

> [!WARNING]
> The production run exceeded the `<= 10 min` heavy-run cap of `WORKFLOW.md` Section 3 (`20.7 min`, `2.07x` the cap; Stage 2 estimated `60–90 s`), and its peak RSS (`3.04 GiB`) exceeded the Stage 2 estimate of `<= 2.5 GiB` while staying under the `4 GiB` cap. A first attempt was cancelled after `15 min` inside the low-RAM right-ballot engine at `q = 11, n = 8`; the engine was replaced by an exact block-sum Backward Horner variant (verified against the original engine to `< 1e-13`) before the completed run. Explicit PI waiver for the `20.7 min` runtime cap overrun was granted at Stage 5 `[GATE PI]`.

### 2.2 `H019-a`: Exact `[0]`-Anchored Multi-Sum Kernel

![H019-a Exact Anchored Multi-Sum Kernel vs Concrete Vise](figures/fig1_h019_multia_sparse_kernel.png)

*Representative in-window multi-point groups (the full `30`-group list, including all `SINGLE_POINT_IN_WINDOW` groups, is in `results_summary.json`):*

| `q` | Regime | Mode | $m$ | $d$ Range | $`K_{\mathrm{multi}}^{\max}`$ (top) | $`R_z`$ (top) | $`R_{\mathrm{stack}}`$ / $`\lvert \mathcal{A}_b \rvert`$ | Slope $`\log K`$ | Slope $`\log(K/K_{\mathrm{Concrete}})`$ | Verdict |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `5` | `crit` | `block_only` | `0` | `[3, 10]` | `16.198` | `1.000` | `2.445 / 7` | `+0.284` | `+0.176` | `MULTIA_GROWTH_FLAG` |
| `5` | `crit` | `left_ballot` | `0` | `[3, 10]` | `13.214` | `1.000` | `2.394 / 7` | `+0.259` | `+0.150` | `MULTIA_GROWTH_FLAG` |
| `5` | `sub75` | `block_only` | `1` | `[3, 10]` | `3.933` | `1.035` | `2.588 / 7` | `-0.030` | `-0.453` | **`MULTIA_KERNEL_SUPPORTED`** |
| `5` | `sub75` | `left_ballot` | `1` | `[3, 10]` | `3.451` | `1.107` | `2.776 / 7` | `-0.002` | `-0.425` | **`MULTIA_KERNEL_SUPPORTED`** |
| `5` | `sub75` | `left_ballot` | `2` | `[6, 9]` | `8.599` | `1.227` | `1.633 / 7` | `-0.132` | `-0.522` | **`MULTIA_KERNEL_SUPPORTED`** |
| `7` | `crit` | `block_only` | `0` | `[3, 8]` | `7.157` | `1.000` | `3.539 / 6` | `+0.275` | `-0.514` | `MULTIA_GROWTH_FLAG` |
| `7` | `crit` | `left_ballot` | `1` | `[5, 8]` | `12.332` | `1.000` | `2.395 / 6` | `+0.067` | `-0.715` | **`MULTIA_KERNEL_SUPPORTED`** |
| `7` | `sub75` | `block_only` | `1` | `[3, 8]` | `3.029` | `1.103` | `3.435 / 7` | `-0.063` | `-1.637` | **`MULTIA_KERNEL_SUPPORTED`** |
| `7` | `sub75` | `left_ballot` | `1` | `[3, 8]` | `2.937` | `1.095` | `3.331 / 7` | `-0.043` | `-1.616` | **`MULTIA_KERNEL_SUPPORTED`** |
| `11` | `crit` | `block_only` | `0` | `[3, 6]` | `0.939` | `1.000` | `2.440 / 6` | `+0.019` | `-2.728` | **`MULTIA_KERNEL_SUPPORTED`** |
| `11` | `crit` | `left_ballot` | `1` | `[4, 6]` | `5.271` | `1.155` | `1.660 / 6` | `-0.060` | `-2.905` | **`MULTIA_KERNEL_SUPPORTED`** |
| `11` | `sub75` | `left_ballot` | `1` | `[3, 6]` | `1.315` | `1.124` | `2.043 / 6` | `-0.166` | `-4.489` | **`MULTIA_KERNEL_SUPPORTED`** |

- **Scientific takeaways:**
  1. **`m = 0` growth is the expected degenerate case** `[HEURISTIC]`: at $m = 0$ the kernel reduces to the sup-norm of the anchored word density on $`\mathbb{Z}/q^d\mathbb{Z}`$, and every tested tilt lies above $`\rho_\infty(q) = 1/q`$, where `H017` (`1E`) proved exponential $`L^\infty`$ blowup along `fixedSpike_q`. Consistently, the only flat `m = 0` groups are `q = 11` `block_only`, where `sub75` ($\rho = 0.0952$) sits barely above $`\rho_\infty(11) = 0.0909`$. At `q = 5 crit, m = 0` the multi-sum kernel reaches `16.2` against $`K_{\mathrm{Concrete}}^{\mathrm{multi}} = 18.3`$, so in this degenerate slice the finite-depth separation from the `D3` vise is lost.
  2. **Multi-sum stacking is strongly sub-linear:** $`R_{\mathrm{stack}} \le 5.26`$ in all `30` groups (`< |A_b|`), so summing over the $`O(b^{3/5})`$ band of total gaps (the gap left open by `H018-a`) costs at most a bounded constant factor in this range.
  3. **Cross-sum $z$ alignment is real and significant at small depths:** across all in-window `m >= 1` rows, the maximum over $z \ne 0$ exceeds the $z = 0$ value by up to **`90.5%`** ($`R_z = 1.905`$ at `q = 11 sub75 multiA_block_only d = 3 m = 1`, with `11` in-window rows above `1.302`); at top $d$ of each group it stays up to `30.2%` (`q = 7 sub75 left_ballot m = 2`), confirming that a pointwise bound must control all targets $z$, not only $z = 0$.
  4. **Honest limits:** all depths are tiny ($d \le 10$, $m \le 2$), $K$ grows with $m$ at fixed $d$ (e.g. `q = 5 sub75 d = 9`: `4.452` at `m = 1` vs. `10.345` at `m = 2` for `block_only`, and `3.672` vs. `8.599` for `left_ballot`), and Lean's `SparseWordKernelQ` needs $m$ proportional to $d$ along `selectedPrefixesQ`; finite data cannot confirm or refute that asymptotic polynomial bound.

### 2.3 `H019-b`: Finite-Window Wall #6 Separation & Ballot Orientation

![H019-b Wall 6 Blowup vs Supercritical Ballot Tail L2 Energy](figures/fig2_h019_wall6_and_ballot_tail_l2.png)

| `q` | Regime | $n$ Range | $p$ (top) | $`E_2^{\mathrm{arch}}`$ (top) | $`E_2^{\mathrm{total}}`$ | $`E_2^{\mathrm{right}}`$ | $`E_2^{\mathrm{left}}`$ | Left Mass | $`E_2^{\mathrm{diag}}`$ First → Top | Left Off-Diagonal First → Top | Rubric Verdict |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `5` | `sub75` | `[4, 12]` | `10` | `5.86e+02` | `3.345` | `2.791` | `2.895` | `0.825` | `1.210 → 1.491` | `0.231 → 1.403` | `LEFT_BALLOT_NO_SUPPRESSION` |
| `5` | `crit` | `[10, 12]` | `11` | `3.18e+02` | `14.992` | `12.797` | `13.298` | `0.814` | `7.590 → 9.804` | `2.257 → 3.493` | `LEFT_BALLOT_NO_SUPPRESSION` |
| `7` | `sub75` | `[4, 10]` | `9` | `2.14e+04` | `3.331` | `2.416` | `2.636` | `0.792` | `1.083 → 0.089` | `0.927 → 2.547` | `LEFT_BALLOT_NO_SUPPRESSION` |
| `7` | `crit` | `[6, 10]` | `9` | `1.27e+03` | `7.303` | `5.482` | `6.037` | `0.791` | `2.277 → 1.591` | `2.096 → 4.446` | `LEFT_BALLOT_NO_SUPPRESSION` |
| `11` | `sub75` | `[4, 8]` | `7` | `5.19e+05` | `1.150` | `0.839` | `0.866` | `0.761` | `0.902 → 0.098` | `0.260 → 0.768` | `LEFT_BALLOT_NO_SUPPRESSION` |
| `11` | `crit` | `[5, 8]` | `7` | `6.48e+04` | `2.133` | `1.668` | `1.709` | `0.758` | `1.824 → 0.835` | `0.403 → 0.874` | `LEFT_BALLOT_NO_SUPPRESSION` |

**Decomposition of the pre-registered rubric (top $n$):**

| Criterion | Result |
| :--- | :--- |
| Wall #6 magnitude separation ($`E_2^{\mathrm{arch}}`$ above every supercritical mode) | `6/6` (ratio to left ballot `24x`, `202x`, `211x`, `8.1e3x`, `3.8e4x`, `6.0e5x`) |
| `archimedean_cut` energy monotone in $n$ | `1/6` (sawtooth from the integer jumps of $`p_{\mathrm{arch}} = \lfloor \rho\, l_n \rfloor`$) |
| Left ballot below total-sum only | `6/6` |
| Left ballot below right ballot | **`0/6` (prediction refuted)** |
| Left ballot keeps at least `70%` mass | `6/6` (`75.8%–82.5%`) |
| Left-ballot diagonal monotone decreasing | `4/6` (fails in `q = 5 sub75` where $p$ stalls at `10` from $n = 11$ to $n = 12$, jumping `0.283 → 1.491`, and in `q = 5 crit` where $p$ steps `9 → 10 → 11` across $n = 10..12$ yet $`E_2^{\mathrm{diag}}`$ rises `7.590 → 8.272 → 9.804` because $p / n$ barely exceeds $`\theta_{\min} \approx 0.8920`$ and the finite $n$ band widening dominates) |
| Left-ballot off-diagonal monotone increasing | `6/6` |

- **Scientific takeaways:**
  1. **Wall #6 is unmistakable in the data:** the Archimedean cut produces normalized $L^2$ energies of $`10^2`$ to $`5 \times 10^5`$, while every supercritical family stays at $O(1)$ to $O(15)$, matching Pillar `W6`. (The column `wall6_stopping_diag_lb` in `native_results.json` is the raw Bernoulli stopping-time diagonal of Pillar `W6`, a different measure from the fixed-length `archimedean_cut` mode, and is a reference curve rather than a bound on that mode.)
  2. **Ballot orientation does not matter energetically in this window:** left and right ballots keep exactly the same probability mass (word reversal is a measure-preserving bijection between the two families), and the right ballot has `2.42%–9.20%` lower energy ($`1 - E_2^{\mathrm{right}} / E_2^{\mathrm{left}}`$) at top $n$ (`q = 11 crit`: `2.42%`, `q = 7 crit`: `9.20%`). The `H019` choice of left orientation is therefore justified **only algebraically** (it is the orientation under which `wordStepZMod_append` factorizes the DFT in Pillar `T1`), not by finite-window energy suppression.
  3. **`TailCollisionL2Q` remains genuinely open:** the diagonal decays as predicted for `q = 7, 11`, but the off-diagonal collision energy grows monotonically in all `6` sweeps (e.g. `2.10 → 4.45` for `q = 7 crit` across $n = 6..10$). Finite windows cannot distinguish polynomial growth (allowed by the interface with $`c_{\mathrm{tail}} = 0`$) from exponential growth (which would falsify the interface for that family).
  4. **Band caveat:** the empirical family uses the scale-invariant band $`0.75\,\sigma_\rho \sqrt{t}\log n`$; Lean's `ballotTailQ` uses $`C(\sqrt{t}\log n + (\log n)^2)`$. With $`C = 0.75\sigma_\rho`$ the empirical family is a strict sub-family of the Lean family, so these energies are diagnostics for, not instances of, `TailCollisionL2Q`.

---

## 3. Honest Verdict & Consequences for Rumbo B

- **`PROVEN`:** Wall #6 (no Tao Section 6 Archimedean bridge exists for any $\rho \ne 1/2$, hence for any $q \ge 5$ at $`\rho \le \rho_{\mathrm{crit}}(q)`$), the supercritical ballot tail toolkit, and the implication `BiasedQuasipolyFourierDecayQ` + `TailCollisionL2Q` $\implies$ `L1MixingQ` for every $A$.
- **`[CONDITIONAL]`:** $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ for all non-Wieferich primes $q \ge 5$ now follows from exactly three named interfaces: `BiasedQuasipolyFourierDecayQ` (externally kernel-verified in `Wave 252` under a different toolchain), `TailCollisionL2Q` (`[OPEN]`), and `SparseWordKernelQ` (`[OPEN]`).
- **`INCONCLUSIVE` (Track 2):** `H019-a` supports bounded multi-sum stacking for $m \ge 1$ but cannot reach the $m \propto d$ regime; `H019-b` refutes the left-vs.-right suppression prediction and exhibits monotone off-diagonal growth that must be explained (polynomial vs. exponential) by any future proof of `TailCollisionL2Q`.
- **Suggested next step (`H020`):** attack `TailCollisionL2Q` directly (e.g. a multi-scale collision count for supercritical ballot words using the $`2^{S(v)} \gg q^n`$ regime), together with larger $m$ diagnostics for `SparseWordKernelQ`.
