# H001: Fuse-Chain Congruence Algebra and Glide Large-Deviation Dynamics

- **Status:** `CLOSED` (PI-approved verdict recorded in [results.md](results.md))
- **Research Front:** Binary Fuse Dynamics (`trailing_ones` regeneration & carry propagation)
- **Exactness Policy:** All orbit transitions, fuse lengths, 2-adic valuations, congruence witnesses, histogram counts, and peak ratios use exact integer (`int`) or rational (`fractions.Fraction`) arithmetic. Floating-point (`float`) is restricted strictly to downstream statistical diagnostics ($\chi^2$, p-values, KL divergence, correlations) and figure rendering.

---

## Stage 0 — Literature Screening & Novelty Assessment

- **Terras (1976) / Everett (1977) `[PROVEN]`:** The parity-vector map $n \bmod 2^k \mapsto v_k(n)$ is a bijection on $\mathbb{Z}/2^k\mathbb{Z}$. Under the uniform 2-adic Haar measure on $`\mathbb{Z}_2`$, parity steps are i.i.d. $\mathrm{Bernoulli}(1/2)$, and almost all positive integers have a finite stopping time.
- **Lagarias & Weiss (1992) `[PROVEN]` for stochastic models / `[HEURISTIC]` for deterministic Collatz:** *"The 3x+1 Problem: Two Stochastic Models"*, *Annals of Applied Probability* 2(1), pp. 229–261. Formulates random-walk models of the Syracuse/Terras dynamics and applies Cramér / Chernoff large-deviation theory to predict the asymptotic distribution of stopping times and maximal glide excursions.
- **Tao (2019) `[PROVEN]`:** Almost all orbits attain almost-bounded values in logarithmic density using 2-adic and large-deviation estimates.
- **Honest Novelty Statement:** Neither the Terras bijection mod $2^k$ nor the general large-deviation framework is new. The concrete, verifiable contributions of `H001` are:
  1. Formulating and exhaustively verifying the exact Syracuse run-length fuse-chain bijection (`t_1 ->[v_1] t_2 -> ... -> t_L`) with minimal non-multiple-of-3 witness construction (`mod 2^B` and `mod 3`).
  2. Isolating **regenerated interior glide cycles** (`i >= 2`, excluding the exit cycle) over all odd integers $`m \in [3, 199\,999]`$ to eliminate both shared-tail bias (e.g., orbits merging into `27`), initial-fuse bias (`t_1 >= 2`), and exit-cycle censoring, testing whether deterministic Collatz extremes follow the 1-parameter Cramér-tilted prediction and a finite-walk barrier Monte Carlo control.

---

## Track 1 — Algebraic Fuse-Chain Lemma `[PROVEN]`

### Statement
Let a finite Syracuse fuse chain of $L \ge 1$ fuses and $L - 1$ intermediate drops be denoted

```math
(t_1 \xrightarrow{v_1} t_2 \xrightarrow{v_2} \cdots \xrightarrow{v_{L-1}} t_L), \qquad t_j \ge 1,\; v_j \ge 2.
```

This chain corresponds bijectively to the Terras run-length parity vector

```math
w = 1^{t_1}\, 0^{v_1 - 1}\, 1^{t_2}\, 0^{v_2 - 1}\, \cdots\, 1^{t_{L-1}}\, 0^{v_{L-1} - 1}\, 1^{t_L}\, 0
```

of bit-length $`B = \sum_{j=1}^L t_j + \sum_{j=1}^{L-1}(v_j - 1) + 1 \ge 2`$.

### Proof Sketch
1. **Single Fuse & Drop:** An odd integer $m$ has `trailing_ones(m)` $= t_1 \ge 1$ iff $m = a \cdot 2^{t_1} - 1$ for an odd integer $a$. Applying $t_1 - 1$ upward Syracuse steps ($v_2 = 1$) yields $m' = 2 \cdot 3^{t_1 - 1} a - 1$. Then $3m' + 1 = 2(3^{t_1} a - 1)$, so $T^{t_1}(m) = 3^{t_1} a - 1$ is even with $v_2(T^{t_1}(m)) = v_1 - 1 \ge 1$. Executing $v_1 - 1$ Terras halvings reaches the odd integer $m'' = (3^{t_1} a - 1) / 2^{v_1 - 1}$, realizing $v_2(3m'+1) = v_1$.
2. **Induction & Trailing Zero:** Inducting over $j = 1, \dots, L$ matches $1^{t_j} 0^{v_j - 1}$ for each intermediate cycle. For the final fuse $t_L$, the $t_L$-th odd step requires $`v_2(3m'_L + 1) \ge 2`$, which is equivalent to $T^{t_L}(m)$ being even — locked by the single trailing `0` in $w$. Omitting that trailing `0` only requires `trailing_ones >= t_L` rather than `== t_L`.
3. **Existence, Uniqueness & Density:** By the Terras bijection mod $2^B$ (`residue_for_parity_vector(w)`), a unique residue $`r(w) \in \{0, \dots, 2^B - 1\}`$ (necessarily odd since $w_0 = 1$) realizes $w$. Its exact density among odd integers is $2^{-(B-1)}$.
4. **Minimal Non-Multiple-of-3 Witness:** Since $\gcd(2^B, 3) = 1$, the arithmetic progression $`\{r(w) + q \cdot 2^B : q \ge 0\}`$ cycles through all three residues mod $3$ evenly. Hence the minimal positive witness satisfying $m \not\equiv 0 \pmod 3$ (reachable after at least one odd Collatz step) is $r(w)$ if $3 \nmid r(w)$ and $r(w) + 2^B$ if $3 \mid r(w)$, and the density of non-dead-leaf odd integers realizing the chain is $\frac{2}{3} \cdot 2^{-(B-1)}$.

---

## Track 2 — Glide Large-Deviation Hypotheses `[OPEN]` / `[EMPIRICAL]`

**Domain:** All odd integers $`m \in [3, 199\,999]`$ (`99,999` starting values).

For each odd $m \ge 3$, we trace the exact Syracuse orbit strictly until its first descent below $m$ (the **glide**) and decompose it into fuse-drop cycles $(t_i, v_i)$ for $i = 1, \dots, K$, recording `glide_peak` as the maximum odd Syracuse iterate visited before dropping below $m$ (e.g., `3077` for $m = 27$, corresponding to standard Collatz peak `3 * 3077 + 1 = 9232`). Defining $u_i = v_i - 1 \ge 1$ and $\alpha = \log_2(3) - 1 \approx 0.5849625$, each cycle changes $\log_2 x$ by approximately

```math
\Delta_i = \alpha\, t_i - u_i.
```

### Anti-Bias Slice Protocol
- **Primary clean sample (`regenerated_interior`):** Cycles `cycles[1:-1]` ($2 \le i \le K - 1$). Excludes $i = 1$ (since every non-trivial glide has $m \equiv 3 \pmod 4$, forcing $t_1 \ge 2$ and excluding $t_1 = 1$) and excludes $i = K$ (the exit cycle, which crosses below $m$ and inflates $v_K$ by censoring).
- **Secondary diagnostic slices (reported separately):** `all_interior` (`cycles[:-1]`), `initial_cycle` (`cycles[0:1]`), and `exit_cycle` (`cycles[-1:]`).

### Dual Null References

#### 1. Raw $`\mathbb{Z}_2`$
$t \sim \mathrm{Geom}(1/2)$, $u \sim \mathrm{Geom}(1/2)$ independent ($E[t] = 2$, $E[u] = 2$, drift $\mu(0) = 2\alpha - 2 \approx -0.830075$).

#### 2. 1-Parameter Cramér-Tilted $`\mathbb{Z}_2`$
Exponential tilting with parameter $\lambda \in (-\ln 2, \ln 2 / \alpha)$ yields independent geometric laws

```math
p_t(\lambda) = 1 - \frac{1}{2} e^{\alpha \lambda}, \qquad p_u(\lambda) = 1 - \frac{1}{2} e^{-\lambda}, \qquad \mu(\lambda) = \frac{\alpha}{p_t(\lambda)} - \frac{1}{p_u(\lambda)}.
```

For any cohort with observed mean drift $\hat{\mu} = \alpha \bar{t} - \bar{u}$, $\lambda^{\ast}$ is uniquely determined by $\mu(\lambda^{\ast}) = \hat{\mu}$, fixing both marginals with a single degree of freedom consumed.

#### 3. Finite-Walk Barrier Monte Carlo Control
`200,000` simulated i.i.d. $`\mathbb{Z}_2`$ walks starting with $m \equiv 3 \pmod 4$ (`seed = 20260401`, equivalent to `400,000` odd integers) conditioned on surviving above the exact multiplicative Terras barrier ($3^M \ge 2^K$), separating finite-horizon barrier effects from genuine `3m + 1` arithmetic structure.

### Sub-Hypotheses
- **H001-a (Geometric Form & Fuse/Drop Balance):** On `regenerated_interior` cycles of extreme glide-length and extreme peak-ratio (`glide_peak / m`) cohorts (Top 1% and Top 0.1%), the empirical marginals of $t$ and $u = v_2 - 1$ follow the 1-parameter Cramér-tilted geometric pair $(p_t(\lambda^{\ast}), p_u(\lambda^{\ast}))$ (with any minor departure matched by the finite-walk MC barrier control rather than `3m + 1` arithmetic bias).
- **H001-b (Cycle-to-Cycle Independence):** Across `regenerated_interior` consecutive pairs $`(t_i, u_i) \to t_{i+1}`$ strictly within the same orbit, lag-1 correlations $`\mathrm{corr}(t_i, t_{i+1})`$ and $`\mathrm{corr}(u_i, t_{i+1})`$ are statistically indistinguishable from zero once finite bit-length boundary effects (`M3`) are controlled.

---

## Pre-Registered Falsification Criteria

1. **Track 1** is falsified if any fuse chain with total vector length $B \le 16$ produces a witness $r(w)$ or $r(w) + 2^B$ failing `verify_chain_on_start`, or if the `non_mult3` element returned by `minimal_witness` fails to be the minimal positive congruent witness coprime to $3$.
2. **H001-a** is falsified on `odd m in [3, 199_999]` if `regenerated_interior` cycles of the extreme cohorts reject the 1-parameter Cramér prediction at $p < 10^{-3}$ in goodness-of-fit $\chi^2$ (tail-binned with expected count $\ge 5$ per bin), *and* comparison against the finite-walk MC barrier control confirms the discrepancy comes from `3m + 1` arithmetic rather than finite-barrier asymptotics.
3. **H001-b** is falsified if lag-1 correlation satisfies $`|\mathrm{corr}| > 3 / \sqrt{N_{\text{pairs}}}`$ persistently across extreme/typical cohorts and persists after restricting to interior steps with $t_i \le \lfloor \text{bits}(x) / 2 \rfloor$.
