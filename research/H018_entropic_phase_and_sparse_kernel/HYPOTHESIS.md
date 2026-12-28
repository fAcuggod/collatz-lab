# Hypothesis H018 — Universal Entropic Phase Diagram, Dark-Band Singularity, Concrete-Kernel $`D_{\mathrm{KL}}`$-Vise Obstruction, and Tilted `SelectedPrefixesQ` Smoothing for Non-Wieferich Primes $q \ge 5$

**Status:** `ACTIVE` (100% Rumbo B continuation of `H016` and `H017` toward unconditional $`\lim_{k \to \infty} \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$)

**Scope Boundary:** Attacks **Open Frontier #1** of `H016` and `H017` exclusively — constructing the entropic phase theory and balanced-prefix smoothing architecture (`SelectedPrefixesQ` $\to$ `CoreWitnessQ`) for supercritical tilted Syracuse measures on non-Wieferich odd primes $q \ge 5$ (`c = +1`). Rumbo A (multi-step intra-shell $`S_{r-2}`$ Fourier cancellation for $`L^2(\mathbb{Z}_q)`$ finiteness at $q \ge 7$) remains cleanly separated for a future hypothesis. Leaves `formal/` (`Init`-only `v4.36.0`), `src/collatz_lab/`, and native crates `h013`–`h017` completely untouched.

---

## 1. Stage 0 Multi-Portal & Tier-0 Non-Duplication Record (`2026-12-28`)

Completed across all four external portal families (`arXiv`/`HAL`/`OSF`/`ResearchGate`, `Zenodo`/`Preprints.org`, `rStation`/`Lean4Human`/`r/Collatz`, and `GitHub`) plus coordinator `gh api` Tier-0 code audits:

- **`neljaouh/uniform-syracuse-atoms-lean` (`SHA e4a195f873`):** `q = 3`, $\rho = 1/2$ only. Converts $O(m^{-6})$ fine-scale $L^1$ mixing (Tao Prop. 1.14) to `CoreWitness` via `SelectedPrefixes` + `ConcreteKernel.lean`, exploiting the exact $\rho = 1/2$ identity $2^A \cdot 2^{-A} = 1$.
- **`EvanOman/collatz-lean` (`SHA 7817f37928`, `Wave 252`, Tier-0 only):** `Collatz/Wave252/UniversalBiasedFourierAndReloadBarrier.lean` (`323 KB`, `0` hits for `sorry`/`axiom`/`native_decide` in Tier-0 grep; **not yet Tier-2 kernel-verified**) claims superpolynomial primitive Fourier decay $O_A(m^{-A})$ and quasi-polynomial decay $C e^{-c(\log m)^2}$ for all odd $q \ge 3$ and all $\rho \in (0, 1)$ with $\rho \log q < \log 2$, using the matching geometric weight $\rho(1-\rho)^a$. Contains **zero** $q \ge 5$ Tao Prop. 1.14 fine-scale $L^1$ mixing, **zero** `SelectedPrefixes` / `CoreWitnessQ`, **zero** dark-band singularity analysis, and **zero** $q \ge 5$ KL hierarchy convergence.
- **`Abd0r/syracuse-tilted-fourier-decay` (`SHA 1f23e11f3b`, Zenodo `24605430`):** `q = 3` only (`<= 2 d^{-gamma}`).
- **`anotb/collatz-density` (`SHA 39759688d4`):** `q = 3` only.

**Epistemic Classification:** `[NO PRIOR PROOF FOUND IN CHECKED VENUES: arXiv, HAL, OSF, ResearchGate, Zenodo, Preprints.org, rStation, Lean4Human, r/Collatz, GitHub]` for (i) the universal 4-threshold entropic phase diagram ($q > 4$), (ii) dark-band mutual singularity and unconditional refutation of fine-scale $L^1$ mixing / `CoreWitnessQ` on $(\rho_H(q), \log 2 / \log q)$, (iii) the exact $`D_{\mathrm{KL}}`$-vise obstruction ruling out `ConcreteKernel` for all $q \ge 5$, and (iv) the tilted $q \ge 5$ `SelectedPrefixesQ` $\to$ `CoreWitnessQ` smoothing reduction.

---

## 2. Exact Mathematical Definitions & Track 1 Formal Claims (`[PROVEN]` Targets)

For any real $q > 4$ and tilt parameter $\rho \in (0, 1)$ (corresponding to $\lambda = (1 - \rho)^{-1} > 1$ via $\rho(\lambda) = 1 - \lambda^{-1}$), define the Shannon entropy of $\mathrm{Geom}(\rho)$ supported on $`\{1, 2, 3, \dots\}`$ (`P(a) = rho * (1 - rho)^(a - 1)`):

```math
H(\mathrm{Geom}(\rho)) \;:=\; -\log \rho - \frac{1 - \rho}{\rho}\log(1 - \rho), \qquad
D_{\mathrm{KL}}\big(\mathrm{Geom}(\rho) \,\|\, \mathrm{Geom}(1/2)\big) \;:=\; \frac{\log 2}{\rho} - H(\mathrm{Geom}(\rho)).
```

### Pillar `D1` — Universal 4-Threshold Entropic Phase Diagram (`formal_mathlib/`, `[PROVEN]`)
1. $H(\mathrm{Geom}(\rho))$ is strictly antitone on $(0, 1)$, satisfies $H(\mathrm{Geom}(1/2)) = 2 \log 2$, $H(\mathrm{Geom}(\rho)) \to +\infty$ as $\rho \to 0^{+}$, and $H(\mathrm{Geom}(\rho)) < (\log 2)/\rho$ for every $`\rho \in (0, 1) \setminus \{1/2\}`$.
2. For every real $q > 4$, there exists a unique entropy threshold $\rho_H(q) \in (0, 1/2)$ with $H(\mathrm{Geom}(\rho_H(q))) = \log q$.
3. **Exact 3-line algebraic identity:** at the critical KL tilt $`\rho_{\mathrm{crit}}(q) = 1 - \lambda_{\mathrm{crit}}(q)^{-1}`$ (with $`2^{\gamma_{\mathrm{crit}}(q)} - 1 = q^{\gamma_{\mathrm{crit}}(q) - 1}`$ from `H015`),

```math
\rho_{\mathrm{crit}}(q)\,\big(H(\mathrm{Geom}(\rho_{\mathrm{crit}}(q))) - \log q\big)
\;=\; \gamma_{\mathrm{crit}}(q)\,\big(\log 2 - \rho_{\mathrm{crit}}(q)\log q\big) \;>\; 0.
```

4. **Strict 4-threshold chain ($\forall q > 4$):**

```math
\frac{1}{q} \;=\; \rho_\infty(q) \;<\; \rho_{\mathrm{crit}}(q) \;<\; \rho_H(q) \;<\; \frac{\log 2}{\log q} \;=\; \rho_{\mathrm{drift}}(q) \;<\; \frac{1}{2},
```

with asymptotic excess $`H(\mathrm{Geom}(\rho_{\mathrm{crit}}(q))) - \log q \to 1`$ as $q \to \infty$.

### Pillar `D2` — Dark-Band Singularity & Unconditional No-Go (`formal_mathlib/`, `[PROVEN]`)
Generalizing `H014ProjectiveSingularity.lean` (`ZAdic q`, `Phi q`, `bcLevel`) to `geomPMFTilted ρ` and `piInfTilted q ρ`:
1. For every odd integer $q \ge 5$ and every $\rho \in (\rho_H(q), 1)$, there exists a full-measure Borel set $`S \subset \mathbb{Z}_q`$ with $`\pi_\infty^{(q, \rho)}(S^c) = 0`$ and $`\dim_H(S) \le H(\mathrm{Geom}(\rho)) / \log q < 1`$, proving mutual singularity $`\pi_\infty^{(q, \rho)} \perp \mu_q`$.
2. For every non-Wieferich prime $q \ge 5$ and $\rho \in (0, 1)$, the finite marginals of `piInfTilted q ρ` coincide with `H015`'s `piTilted q ρ k` (and slice to `rhoTilted` / `tiltedDensity_q` on the base coset `resQ q k i`).
3. **Dark-Band No-Go:** Across the nonempty dark band $`\rho \in (\rho_H(q), \log 2 / \log q)`$ (where $\rho \log q < \log 2$ holds and `Wave 252` Fourier decay applies), **both** projective fine-scale $L^1$ mixing ($`\mathrm{TV}_1^{(1)}(m, n) \to 0`$) **and** `CoreWitnessQ` are unconditionally **false**. Hence any $q \ge 5$ analogue of Tao Prop. 1.14 must genuinely invoke the entropy-supercritical condition $H(\mathrm{Geom}(\rho)) > \log q$.

### Pillar `D3` — Exact `ConcreteKernel` $`D_{\mathrm{KL}}`$-Vise Obstruction (`formal_mathlib/`, `[PROVEN]`)
Define the exact tilted interval-counting kernel bound (generalizing El Jaouhari's `ConcreteKernel.fixed_total_residue_weight`):

```math
K_{\mathrm{Concrete}}(q, \rho, B, d, m, A) \;:=\;
B \cdot (2\rho)^d \big(2(1 - \rho)\big)^{A - d} \;+\; q^{d + m}\,\rho^d (1 - \rho)^{A - d}.
```

For every integer $q \ge 5$, every $\rho \in (0, 1/2)$ (which includes every $`\lambda \in (1, \lambda_{\mathrm{crit}}(q)]`$), every $B > 0$, any depth schedules $d_N, m_N \to \infty$ with balanced sums $A_N / d_N \to 1/\rho$, and any sub-exponential mixing envelope $E(m) > 0$ satisfying $\log(1 / E(m)) / m \to 0$ (covering both polynomial $C m^{-A}$ and quasi-polynomial $C e^{-c(\log m)^2}$), the product $`K_{\mathrm{Concrete}}(q, \rho, B, d_N, m_N, A_N) \cdot E(m_N)`$ diverges to $+\infty$.

### Pillar `B4-R` — Tilted `SelectedPrefixesQ` Smoothing Engine $\to$ `CoreWitnessQ` $\to$ $`\lim \lambda_k(q) = \lambda_{\mathrm{crit}}(q)`$ (`formal_mathlib/`, `[PROVEN]`)
For every non-Wieferich prime $q \ge 5$ and every $`\lambda \in (1, \lambda_{\mathrm{crit}}(q))`$ with $`\rho = 1 - \lambda^{-1} < \rho_{\mathrm{crit}}(q) < \rho_H(q)`$:
1. Construct the nested geometric block schedule $`b_{N+1} = b_N + \lfloor b_N / S \rfloor`$, cumulative prefix depth $`d_0 = 1`$, $`d_{N+1} = d_N + b_N`$, balanced block family $B_N$ ($|S(v) - b_N/\rho| \le b_N^{3/5}$), nested prefix family $`s_0 = \{[0]\}`$, $`s_{N+1} = s_N \cdot B_N`$, and terminal depth $`m_N = \lfloor b_N / (4 S) \rfloor`$ inside the entropy-excess window $0 < c_0 < (H(\mathrm{Geom}(\rho)) - \log q) / \log q$, ensuring $`q_N := b_N + m_{N+1} \le (3/S) d_N \le c_0 d_N`$ for $N \ge N_0$.
2. Prove the MGF Chernoff block-rejection tail $`1 - \mathbb{P}_\rho(B_N) \le 2 \exp(-c_\rho b_N^{1/5})`$, guaranteeing $`\inf_N \mathbb{P}_\rho(s_N) \ge \rho / 2 > 0`$.
3. Prove the non-circular master reduction: equipping `selectedPrefixesQ` with a polynomial $L^1 \to L^\infty$ balanced-word kernel bound `SparseWordKernelQ` (degree $\kappa \ge 0$ inside the entropy-excess window $`q_N \le c_0 d_N`$) and projective base-coset fine-scale $L^1$ mixing `L1MixingQ` (exponent $A > \kappa$) constructs an explicit `CoreWitnessQ` (`H017`) and therefore proves unconditionally via `H016` Corollary `G3A`:

```math
\lim_{k \to \infty} \lambda_k(q) \;=\; \lambda_{\mathrm{crit}}(q).
```

---

## 3. Track 2 Empirical Sub-Hypotheses (`[OPEN]`, Python Exact Oracle + Native Rust `h018-sparse-kernel`)

- **`H018-a` (True Balanced-Word Kernel vs. `ConcreteKernel` Vise):** Using exact DP over $(j, S, z \bmod q^{d+m})$ in exact `u128` ($q = 5: d + m \le 8$; $q = 7: d + m \le 6$; $q = 11: d + m \le 5$) and extended `f64` ($q = 5: d + m = 9$; $q = 7: d + m = 7$) inside the entropy-excess window $m \le ((H - \log q)/\log q) d$, test whether the true balanced-word fiber kernel $`K_{\mathrm{true}}(d, m)`$, collision ratio $`M(d, m) = \max_z \mathrm{cnt}(z) / (|W|/q^{d+m} + 1)`$, and diagnostic $L^2$ collision energy $E_2(d, m)$ remain bounded/polynomial while $`K_{\mathrm{Concrete}}(d, m)`$ blows up exponentially.
  - **Honest Verdict Rubric (`[EMPIRICAL]` finite-depth evidence):** `SPARSE_KERNEL_SUPPORTED` if `n_points >= 3` in window, finite-depth log-slope of $`K_{\mathrm{true}}(d, m)`$ stays $< 0.08/\text{step}$, and $`K_{\mathrm{true}} / K_{\mathrm{Concrete}}`$ has negative log-slope; `SINGLE_POINT_IN_WINDOW` if `< 3` points; `EXPONENTIAL_GROWTH_FLAG` otherwise (acknowledging that finite $d$ cannot disprove an existential asymptotic bound $C d^\kappa$).
- **`H018-b` (Dark-Band $L^1$ Mixing Phase Transition):** Using the exact backward base-coset solver (`q = 5: r <= 12`, `q = 7: r <= 10`, `q = 11, 13: r <= 8`, `< 600 MiB` RAM) across four regimes (`sub75`, `crit`, `dark` with $`\rho \in (\rho_H, \rho_{\mathrm{drift}})`$, and `super_drift` with $`\rho > \rho_{\mathrm{drift}}`$), measure $`\mathrm{TV}_1^{(1)}(r)`$, $`\mathrm{TV}_1^{(2)}(r)`$, and $`\mathrm{TV}_1^{(\infty)}(r)`$ to observe the phase transition across $\rho = \rho_H(q)$.
  - **Honest Verdict Rubric (`[EMPIRICAL]` finite-window evidence):** `L1_DECAY_OBSERVED` for `sub75`/`crit` if tail log-slope of $`\mathrm{TV}_1^{(1)}(r)`$ (`r >= 4`) is `< -0.05`, and `DARK_BAND_COLLAPSE_OBSERVED` for `dark`/`super_drift` if tail log-slope stalls (`>= -0.05`), with explicit finite-window transient caveat near $\rho_H(5) \approx 0.42335$ (dark band width `0.00733`).

---

## 4. Preparatory Gate Logged for `H019`

Before relying on `EvanOman/collatz-lean` `Wave 252` in `H019` (to attack the tilted $q \ge 5$ Tao Section 6 bridge `Prop. 1.17` + $H(\mathrm{Geom}(\rho)) > \log q \implies$ `L1MixingQ`), execute the Tier-2 ephemeral cloud sandbox audit via `.github/workflows/external-lean-audit.yml`:

- `repo_url`: `https://github.com/EvanOman/collatz-lean`
- `commit_sha`: `7817f37928` (expand to full 40-char SHA at dispatch time)
- `target_modules`: `Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier`
- `theorems`: `Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.theorem_universal_biased_quasipoly_fourier_decay Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.theorem_universal_biased_superpoly_fourier_decay`
