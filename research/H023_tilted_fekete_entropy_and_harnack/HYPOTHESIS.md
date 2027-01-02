# Hypothesis H023: Unconditional Tilted Fekete Entropy Rate, Pointwise `M1` Deficit Decay (`delta_n -> 0`), and Log-Fiber Harnack Good-Set Crossover (`q >= 3` Prime)

**Status:** `CLOSED` (Track 1 `PROVEN` in `formal_mathlib/` — `2` modules, `4,637` lines, `92` public + `7` private proved decls, `0` `sorry`; `H023-a` `SUPPORTED_EMPIRICALLY`; `H023-b` `INCONCLUSIVE` as $`\delta \to 0^+`$)
**Parent Arc:** `H014`--`H022` (`q >= 5` non-Wieferich prime generalized Krasikov--Lagarias hierarchy)
**Epistemic Goal:** Break the `Wall #11-b` fixed-depth obstruction across scales by proving **unconditionally** in Lean 4 + `Mathlib4 v4.37.1` (100% self-contained, zero external Tier-0 imports) that for every odd prime $`q \ge 3`$ and every geometric tilt $`\rho \in (0, 1)`$, both the `H022` Fekete entropy rate $`\mathcal{D}_n(q, \rho) / n`$ and the `H021` `M1` log-fiber conditional-entropy deficit $`\delta_n(q, \rho)`$ converge pointwise to $`\max(0, \log q - H(\mathrm{Geom}(\rho)))`$ — yielding $`\delta_n(q, \rho) \to 0`$ and full entropy dimension $`D_1 = 1`$ across the entire supercritical phase $`\rho \in (0, \rho_H(q)]`$, paired with the exact discrete log-fiber Harnack inequality and unconditional typical cold-point exclusion on Front A.

---

## 1. Motivation & Context (Post-`H022` + Section 6 Unblocking Protocol)

Following the 11-Wall consolidation (`W1`--`W11`) of `H014`--`H022`, we applied `WORKFLOW.md` Section 6 (Domain-Blind Cross-Pollination, Habit 1 Worst-Case Adversary Probing, and Stage 1 Adversarial Screening):

- **Domain-blind fractal geometry imports (Habit 3):** Hare--Hare (`arXiv:1807.08676`), Hare--Rutar (`arXiv:2101.07400`), Hare (`arXiv:2201.12196`), and Hare--Vávra (`arXiv:2307.07375`) show that on $`\mathbb{R}`$ even absolutely continuous overlapping self-similar measures can retain boundary cold points ($`\underline{d} > 1`$), whereas on $`\mathbb{Z}_q`$ ultrametric clopen balls have no Euclidean boundaries and `H021` `DenseOrEmptyColdSet` eliminates isolated cold points. Modern multiscale flattening frameworks — Shmerkin (`arXiv:1609.07802`), Varjú (`arXiv:2509.22042`), Kittle--Kogler (`arXiv:2409.18936`, `arXiv:2610.10511`), and Shmerkin--Usuki (`arXiv:2611.00962`) — establish entropy dimension, $`L^q`$ ($`q > 1`$), and absolute continuity via exponential separation, but do not yet cover negative moments ($`q < 0`$) or uniform minimal-cylinder floors.
- **Anti-slop screening (Habit 1 + `adversarial-critic`):** Before adopting `H023`, two tempting shortcuts were falsified and rejected:
  1. Finite-depth Bellman witnesses ($`\gamma_L > \Phi_q(\lambda)`$) reduce algebraically to finite `k` feasibility `IsFeasible_q q (L + 2)` (disguised finite `k` brute force via `lambdaK_q_strictMono`).
  2. Fixed-threshold log-fiber Harnack closure at $`h \ge 0.5`$ fails because the maximum cold gap $`L^\ast(h \ge 0.5) / n \approx 1.5\text{--}1.9`$ grows linearly (matching i.i.d. runs over $`q^n`$ sites), and even `ringKL = O(1)` is blind to sparse $`\Theta(n)`$ cold arcs.
- **Key positive breakthrough (Fixed-Sum Fiber Disintegration + Prime-Digit Compactness):** Under any geometric tilt $`\rho \in (0, 1)`$, the word probability $`p_\rho(a) = \rho^L (1 - \rho)^{\sum a_i}`$ depends **only** on the total sum $`S = \sum_{i < L} a_i`$. Conditioning on $`S`$ simultaneously makes the simplex law uniform (independent of $`\rho`$) and freezes the multiplicative rotation $`2^{-(S + L)} \in (\mathbb{Z}/q^m\mathbb{Z})^\times`$, eliminating non-finite rotation-group obstructions without truncating the alphabet. Because $`\mathbb{Z}/q\mathbb{Z}`$ ($`q`$ prime) has **no nontrivial proper subgroups**, elementary compactness + strict concavity on $`\Delta(\mathbb{Z}/q\mathbb{Z})`$ together with monotone decreasing $`\delta_{n+1} \le \delta_n`$ and 5-line $`q`$-adic fixed-sum `ESC` ($`v_q(N(u) - N(v)) < L + (S + L)\log_q 2`$) completely resolves both $`\mathcal{D}_n / n`$ and pointwise $`\delta_n`$ across all $`\rho \in (0, 1)`$.

---

## 2. Formal Pillars & Falsifiable Hypotheses

### Track 1 — Self-Contained Lean 4 Formalization (`formal_mathlib/CollatzAnalytic/`, `Mathlib4 v4.37.1`, `[PROVEN]` Targets)

For every odd prime $`q \ge 3`$ and every $`\rho \in (0, 1)`$:

1. **Pillar 1 — Monotone `M1` Deficit, Fixed-Sum Fiber Disintegration & Exact $`q`$-Adic `ESC`:**
   - **Monotone `M1` step deficit (`ringKL_succ_sub_antitone` / `shannonEntropy_piFinTilted_increment_mono`):** Via the 1-step affine coupling $`Y_{n+2} \equiv 2^{-(a+1)}(1 + q Y_{n+1}) \pmod{q^{n+2}}`$ and conditioning on $`(a, Y_{n+1} \bmod q^n)`$, prove unconditionally that $`\Delta H_n := H(\pi_{n+1}) - H(\pi_n)`$ is monotone increasing and $`\delta_{n+1}(q, \rho) \le \delta_n(q, \rho)`$ for all odd $`q \ge 3`$, $`\rho \in (0, 1)`$, and $`n \ge 0`$.
   - **Universal entropy upper bound (`shannonEntropy_piFinTilted_le_mul_geomEntropy`):** Prove $`H(\pi_n^{(q,\rho)}) \le n \min(\log q, H(\mathrm{Geom}(\rho)))`$, equivalently $`\mathcal{D}_n(q, \rho) / n \ge \max(0, \log q - H(\mathrm{Geom}(\rho)))`$, for all $`n \ge 1`$.
   - **Exact 5-line fixed-sum $`q`$-adic `ESC` (`syrWordNum_injective_of_same_sum`, `syrWordNum_mod_injective_of_le`):** For any two distinct length `L` words $`u \ne v`$ with equal sum $`S = \sum u_i = \sum v_i`$, prove $`N(u) \ne N(v)`$ (via minimal differing prefix $`2`$-adic valuation and odd $`q`$) and $`v_q(N(u) - N(v)) < L + (S + L)\log_q 2`$, yielding exact injectivity of $`u \mapsto y_L(u) \bmod q^K`$ at $`K = \lceil L + (S + L)\log_q 2 \rceil + 1`$.
   - **Fixed-sum disintegration & sublinear sum entropy:** Prove exact conditioning on $`S_L \sim \mathrm{NegBin}_0(L, \rho)`$, $`H(S_L) = O(\log L) = o(L)`$, and Chebyshev typicality on $`\lvert S_L - \mu L \rvert \le \varepsilon L`$ with fiber cardinality $`\binom{S + L - 1}{L - 1}`$ attaining $`H(\mathrm{Geom}(\rho)) L - o(L)`$.
2. **Pillar 2 — Prime-Digit Compactness, Multiscale Zero-Carry Convolution & Exact Tilted Entropy Dimension:**
   - **Prime-digit uniform entropy-growth lemma (`prime_conv_shannonH_gap`):** On prime $`\mathbb{Z}/q\mathbb{Z}`$ (zero proper subgroups), prove by strict concavity and compactness of $`\Delta(\mathbb{Z}/q\mathbb{Z}) \times \Delta(\mathbb{Z}/q\mathbb{Z})`$ that for every $`\alpha, \delta > 0`$ there exists $`\eta(q, \alpha, \delta) > 0`$ such that $`H(\sigma) \le \log q - \delta`$ and $`H(\tau) \ge \alpha`$ imply $`H(\sigma \star \tau) \ge H(\sigma) + \eta(q, \alpha, \delta)`$.
   - **Multiscale zero-carry digit inequality (`multiscale_zero_carry_conv_entropy_ge`):** For independent $`X, Y \in \mathbb{Z}/q^n\mathbb{Z}`$, prove $`H(X + Y) - H(Y) \ge \sum_{j < n} \mathbb{E}_{x_0, y_0}[H(\sigma_{j, y_0} \star \tau_{j, x_0}) - H(\sigma_{j, y_0})]`$.
   - **Master Theorem (`tendsto_inv_mul_ringKL_eq_max`, `tendsto_ringKL_step_deficit_eq_max`, `tendsto_entropy_dim_tilted_eq_min`, `tendsto_condEntropy_deficit_zero_supercritical`):** For every odd prime $`q \ge 3`$ and every $`\rho \in (0, 1)`$:
```math
\lim_{n \to \infty} \frac{\mathcal{D}_n(q, \rho)}{n}
= \lim_{n \to \infty} \delta_n(q, \rho)
= \max\!\bigl(0,\; \log q - H(\mathrm{Geom}(\rho))\bigr),
\qquad
\lim_{n \to \infty} \frac{H(\pi_n^{(q,\rho)})}{n \log q}
= \min\!\left(1,\; \frac{H(\mathrm{Geom}(\rho))}{\log q}\right).
```
   - **Corollaries (Supercritical Zero-Deficit & Exact `H018` Phase Transition):** For every odd prime $`q \ge 5`$ and every $`\rho \in (0, \rho_H(q)]`$ (in particular $`\rho = \rho_{\mathrm{crit}}(q)`$ and all $`\lambda \in (1, \lambda_{\mathrm{crit}}(q)]`$), $`\lim_{n \to \infty} \mathcal{D}_n(q, \rho) / n = 0`$ and **pointwise** $`\lim_{n \to \infty} \delta_n(q, \rho) = 0`$ (breaking `Wall #11-b` across scales), whereas for every $`\rho \in (\rho_H(q), 1)`$ the limit is strictly positive and equals $`\log q - H(\mathrm{Geom}(\rho))`$.
3. **Pillar 3 — Front B $`\to`$ Front A Crossover (Discrete Log-Fiber Harnack & Unconditional Typical Cold-Point Exclusion):**
   - **Exact discrete log-fiber Harnack (`logConvProb_harnack_le`):** From `H022` `logConv_diff_identity` ($`p_Z(z) - \theta p_Z(z + 1) = (1 - \theta) h(z) \ge 0`$, zero wrap-around error), prove $`p_Z(z + t) \le \theta^{-t} p_Z(z)`$ for all $`t \ge 0`$ and the corrected arc-to-point lower bound with exact constant $`q \rho (1 - \rho)^{d_q - 1}`$ for $`1 \le L \le q^n`$.
   - **Binary-KL good-set crossover & unconditional typical cold-point exclusion (`goodSet_haar_ge_of_ringKL`, `typical_coldPoint_exclusion_supercritical`):** Prove from binary-KL data processing that $`\mathcal{D}_n = o(n)`$ implies $`\forall \varepsilon > 0,\; \mu_n(\{D_n \ge e^{-\varepsilon n}\}) \ge e^{-o(n)}`$, and combine with Pillar 2 to obtain unconditional full-dimension good-set coverage for every odd prime $`q \ge 5`$ and every supercritical tilt $`\rho \in (0, \rho_H(q)]`$ (empirically contrasted in Track 2 with exponential decay in the dark band $`\rho > \rho_H(q)`$).

### Track 2 — Exact Python Oracle & Habit 1/2 Sub-Exponential Cold-Arc Diagnostic (`[EMPIRICAL]` Targets)

| ID | Target | Verification / Falsification Criterion |
| :--- | :--- | :--- |
| **`H023-a` (Exact Oracle & Lean Parity)** | Exact `Fraction` checks of fixed-sum disintegration, $`q`$-adic `ESC` injectivity, monotone $`\delta_{n+1} \le \delta_n`$, prime-digit convolution gap, and discrete Harnack + FFT phase-transition sweeps across $`q \in \{3, 5, 7, 11\}`$ on both sides of $`\rho_H(q)`$ | `0/1` exact `Fraction` discrepancy on all algebraic identities; `<= 1e-14` FFT parity; zero monotonicity violations in $`\delta_n`$ across all tested $`q, \rho, n`$. |
| **`H023-b` (Front A Sub-Exponential Cold-Arc Probe)** | Measure worst-case cyclic gaps $`L_n^\ast(\tau) = \max_z \min\{t \ge 0 : q^n p_W(z + t) \ge \tau\}`$ for fixed ($`\tau = 0.5, 0.1, 0.01`$) and decaying thresholds ($`\tau_n = e^{-\delta n}`$, $`\delta \in \{0.1, 0.25, 0.5\}`$), plus cold-site clustering factor $`L_n^\ast(\tau) / L_{\mathrm{iid}}^\ast(\tau)`$ in `expToLift` coordinates (`q = 5, n <= 9`; `q = 7, n <= 7`; `q = 11, n <= 5`) | **Supports sub-exponential Harnack viability** if for $`\rho \le \rho_{\mathrm{crit}}(q)`$ the decaying-threshold gap satisfies $`L_n^\ast(e^{-\delta n}) = o(n)`$ while exploding linearly/exponentially in the subcritical control $`\rho = 0.5`$; **falsifies** single-step sub-exponential Harnack closure if $`L_n^\ast(e^{-\delta n}) \cdot \log(1/\theta) / n`$ stays bounded away from $`0`$ as $`\delta \to 0^+`$. |

---

## 3. Stage 0b Multi-Portal, Domain-Blind & Watchlist Non-Duplication Audit (`2027-01-02`)

| Portal Family / Watchlist | Venues & Commits Audited | Result for `H023` Pillars 1--3 |
| :--- | :--- | :--- |
| **1. Traditional Preprints** | `arXiv`, `HAL`, `OSF`, `ResearchGate` (incl. `2609.33018`, `2612.47507`, `2603.11066`, `1807.08676`, `1909.08941`, `2101.07400`, `2201.12196`, `2307.07375`, `2409.18936`, `2509.22042`, `2610.10511`, `2611.00962`) | `0` prior proofs for tilted $`q \ge 5`$ Syracuse entropy dimension $`\mathcal{D}_n/n \to \max(0, \log q - H(\mathrm{Geom}(\rho)))`$, pointwise $`\delta_n \to 0`$, or log-fiber Harnack good-set crossover |
| **2. Open-Access & AI-Era** | `Zenodo`, `Preprints.org`, `Hexagon`, `alphaXiv` (`24143728`, `24605430`, `08.0627`, A. Hu Dec 2026) | `0` prior proofs (`q = 3` or unbiased `q >= 5` singularity only) |
| **3. AI / Formal Registries** | `Palomar`, `rStation`, `Lean4Human`, `ProofAtlas`, `r/Collatz`, `Principia` (`collatz_notes` + `collatz_find` Tier-0) | `0` prior proofs (`3x+1` / binary polynomials only) |
| **4. GitHub & Lean 4 Watchlist** | `EvanOman/collatz-lean` @ `7817f37928` (`Wave246`--`Wave298` inspected via `gh api`), `neljaouh` @ `e4a195f873`, `anotb` @ `0b0ef107c7`, `Abd0r` @ `1f23e11f3b`, `moreisee` @ `eac95efa14`, `IgnatiusPang` @ `862ba647bb`, `google-deepmind/formal-papers`, `ckkogler/exact-overlaps-one-dim-lean` | `EvanOman` `Wave246`--`Wave249` cover strictly **unbiased $`\rho = 1/2`$** (where $`q \ge 5`$ is subcritical/singular); `Wave251`/`Wave261`/`Wave292` cover $`q = 3`$ only. Tilted supercritical $`q \ge 5`$ exact entropy dimension, pointwise `M1` $`\delta_n \to 0`$, and log-fiber Harnack crossover have `0` overlap |

- **Novelty Classification:** `[OPEN / NO PRIOR PROOF FOUND IN CHECKED VENUES: arXiv, HAL, OSF, ResearchGate, Zenodo, Preprints.org, Hexagon, alphaXiv, Palomar, rStation, Lean4Human, ProofAtlas, r/Collatz, GitHub, Principia]`.

---

## 4. Epistemic Boundaries (`[PROVEN]` vs. `[EMPIRICAL]` vs. `[OPEN]`)

- **`[PROVEN]` (Target in Lean 4 kernel):** Monotone `M1` deficit $`\delta_{n+1} \le \delta_n`$, universal entropy upper bound, exact fixed-sum $`q`$-adic `ESC`, prime-digit compactness + zero-carry multiscale convolution inequality, exact tilted Fekete limit $`\lim_n \mathcal{D}_n/n = \lim_n \delta_n = \max(0, \log q - H(\mathrm{Geom}(\rho)))`$, exact discrete log-fiber Harnack inequality, and unconditional supercritical full-dimension good-set coverage $`\mu_n(\{D_n \ge e^{-\varepsilon n}\}) \ge e^{-o(n)}`$.
- **`[EMPIRICAL]` (Track 2 Python oracle):** Exact `Fraction`/FFT parity checks and Habit 1/2 sub-exponential cold-arc gap scaling $`L_n^\ast(e^{-\delta n})`$ in `expToLift` coordinates.
- **`[OPEN]` (Explicitly NOT claimed by `H023`):** Exact Hausdorff dimensionality $`\dim_H(\pi_\infty^{(q,\rho)}) = 1`$ (requires exact-dimensionality beyond $`D_1 = 1`$), bounded `ringKL` / `E4` absolute continuity $`\pi_\infty^{(q,\rho)} \ll \mu_q`$ (Front B full closure), `SparseWordKernelQ`, and pointwise everywhere `ColdPointExclusionQ` (Front A full closure — requires ruling out sparse contiguous cold arcs of length $`\Theta(n)`$).
