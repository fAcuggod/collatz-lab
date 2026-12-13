# H007 — Resonance Mechanism, $`A_{SS}`$ Nilpotency & Asymptotic Scaling on $`D_3(k, m)`$

- **Hypothesis ID:** `H007` (`H007_resonance_mechanism_and_asymptotics`)
- **Status:** `CLOSED`
- **Track:** Track A (Full Track) + parallel native Rust Bluestein FFT / causal ablation engine (`native/crates/h007-resonance`) + pure Lean 4 (`Init`-only) verification (`formal/CollatzLab/H007Resonance.lean`)
- **Research Front:** Exact structural decomposition ($`W_{\mathrm{prim}}(d) = S(\delta) \oplus M(\delta)`$) and smooth-anchor exponential sums $`S(z_0)`$ testing whether $`\sup_{(k, m)} \rho_{\mathrm{prim}}(A_{\theta, \phi}; D_3(k, m)) \to 1`$ or saturates strictly below $1$

---

## Stage 0 — Literature & Proof-Barrier Extraction

| Study / Front | Core Technique | Strongest Proven Bound (`[PROVEN]`) | Exact Proof Barrier on $`D_3(k, m) = 2^k - 3^m`$ |
| :--- | :--- | :--- | :--- |
| **Chung–Diaconis–Graham (1987)** ([DOI](https://doi.org/10.1214/aop/1176992088)) / **Hildebrand (2009)** ([arXiv](https://arxiv.org/abs/0801.3094)) | Fourier analysis on $`\mathbb{Z}/p\mathbb{Z}`$ for $`X_{n+1} = 2 X_n + b_n`$ | Mixing in $`1.004\log_2 p \le t_{\mathrm{mix}} \le 1.02\log_2 p`$ for almost all $p$ | Exceptional moduli ($`2^k - 1`$, small $`\mathrm{ord}_p(2)`$) collapse to $`\Theta(k \log k)`$ via low-frequency localization. |
| **Eberhard–Varjú (2021)** ([arXiv](https://arxiv.org/abs/2003.08117)) | Self-similar entropy & modular Fourier bounds for $`a X_n + b_n \bmod q`$ | Exact mixing constant $`c = 1.01136\dots`$ for almost all odd $q$ ($`\phi = 0`$) | Excludes sparse structured moduli such as $`2^k - a^m`$ and non-normal complex twists $`\phi \neq 0`$. |
| **Bourgain–Gamburd (2008)** ([DOI](https://doi.org/10.4007/annals.2008.167.625)) / **Bourgain–Varjú (2012)** ([arXiv](https://arxiv.org/abs/1006.3365)) | Sum-product + $`L^2`$-flattening on $`\mathrm{SL}_d(\mathbb{Z}/q\mathbb{Z})`$ | Uniform spectral gap for non-elementary $`\mathrm{SL}_d(\mathbb{Z})`$ projections | Requires non-abelian semisimple linear part ($`d \ge 2`$); fails on 1D abelian $`H_d = \langle 2, 3 \rangle`$ acting on $`\mathbb{Z}/d\mathbb{Z}`$. |
| **Varjú (2013/2015)** ([arXiv](https://arxiv.org/abs/1209.1745)) / **Lindenstrauss–Varjú (2016)** ([arXiv](https://arxiv.org/abs/1409.3564)) | Fourier/local-limit on $`\mathbb{F}_p^d \rtimes \mathrm{SL}_d(\mathbb{F}_p)`$ | Affine spectral gap inherited from linear-part spectral gap | Abelian $`H_d = \langle 2, 3 \rangle`$ has zero spectral gap on $`\mathbb{Z}/d\mathbb{Z}`$ alone. |
| **Tao (2019)** ([arXiv](https://arxiv.org/abs/1909.03562)) & **Simons–de Weger / Hercher (2023)** ([arXiv](https://arxiv.org/abs/2201.00406)) | 3-adic renewal walk on $`\mathbb{Z}/3^n\mathbb{Z}`$; Baker bounds + CF | Almost all orbits reach sub-bounded values; no $`m`$-cycles ($`m \le 91`$) | 3-adic walk misses coprime $`D_3(k, m)`$; Baker bounds give no spectral bound on $`A_{\theta, \phi}`$. |
| **`H005`–`H006` (`collatz-lab`)** | $`Q^{\ast}`$ 2-adic escape + complex Arnoldi/QR + Lean 4 | $`d \le \exp(0.0364\sqrt{k})`$ survival; universal $`O(\log d)`$ $`L^2`$ wavepacket barrier | Non-cycle moduli stay near $`0.7309`$, while $`D_3(k, m)`$ climbs past $`0.8258`$ with low-frequency mass inside $`H_d`$. |

**Pre-`[GATE PI]` Stage 1 Critic Screening:** Following Workflow v2, `adversarial-critic` screened initial candidate proposals before writing this specification—ruling out length $k$ non-normal Rayleigh bounds and vacuous cones, replacing a false cyclic-wrap lower bound with the sharp $`A_{SS}`$ nilpotency theorem ($`\delta \le 1/(a+2)`$), proving the $`2^{-1/n}`$ fixed $n$ Schur trace ceiling, and tightening RAM/complexity bounds ($`d \le 5 \times 10^6`$ for $`O(d)`$ power/ablations and $`d \le 2.5 \times 10^6`$ for $`O(k m d)`$ DP + Bluestein FFT).

---

## 1. Track 1 — Exact Algebraic & Structural Theorems (`[PROVEN]`)

Fix odd $`a \ge 3`$, density $`\theta \in (0, 1)`$, twist $`\phi \in [0, 2\pi)`$, and odd $`d \ge 3`$ with $`\gcd(d, 2a) = 1`$. Let $`\lvert z \rvert_d = \min(z \bmod d,\, d - (z \bmod d))`$ denote the signed distance to $`0 \bmod d`$, and let $`A_{\theta, \phi} = (M_{\theta, \phi}^{\ast}\big\rvert_{V_0})^{\mathsf{T}}`$ act on primitive Fourier modes $`W_{\mathrm{prim}}(d)`$ via:

```math
(A_{\theta, \phi} v)(z) = (1 - \theta)\, v(2^{-1} z \bmod d) + \theta e^{-i\phi} \omega^{2^{-1} z}\, v(2^{-1} a z \bmod d).
```

Partition $`W_{\mathrm{prim}}(d) = S(\delta) \oplus M(\delta)`$ where $`S(\delta) = \{z \in (\mathbb{Z}/d\mathbb{Z})^{\times} : \lvert z \rvert_d < \delta d\}`$ and $`M(\delta) = W_{\mathrm{prim}}(d) \setminus S(\delta)`$, yielding block form

```math
A_{\theta, \phi}\big|_{W_{\mathrm{prim}}(d)} = \begin{pmatrix} A_{SS} & A_{SM} \\ A_{MS} & A_{MM} \end{pmatrix}.
```

### Theorem 1 — Sharp Nilpotency of $`A_{SS}`$ ($`\delta \le 1/(a+2)`$) & Feshbach–Schur Identity (`[PROVEN]`)

**Statement:**
1. **(Sharp $`A_{SS}`$ Nilpotency):** For every odd $`a \ge 3`$, every odd $`d \ge 3`$ with $`\gcd(d, 2a) = 1`$, and every threshold $`0 < \delta \le 1/(a + 2)`$ (i.e., $`\delta \le 1/5`$ for $`a = 3`$):
   - Every **odd** balanced lift $`r = \pm \lvert z \rvert_d \in \mathbb{Z}`$ inside $`S(\delta)`$ ($`0 < \lvert r \rvert < \delta d`$, i.e., $`(a + 2)\lvert r \rvert < d`$ at threshold $`\delta = 1/(a + 2)`$) satisfies $`\lvert 2^{-1} z \rvert_d > \frac{(1 - \delta) d}{2} \ge \delta d`$ and $`\lvert 2^{-1} a z \rvert_d > \frac{(1 - a\delta) d}{2} \ge \delta d`$: **both** transitions exit $`S(\delta)`$ immediately in $1$ step.
   - Every **even** balanced lift $`r = 2 q`$ maps on $`z \mapsto 2^{-1} z \bmod d`$ to $`q`$ (halving $`\lvert r \rvert`$) and on $`z \mapsto 2^{-1} a z \bmod d`$ to $`a q`$ (when $`a \lvert q \rvert < \delta d`$, otherwise exiting $`S(\delta)`$); because $`a`$ is odd, **both** surviving even transitions strictly decrement the 2-adic valuation $`v_2(\lvert r \rvert)`$ by $1$ without wrap-around.
   Consequently, every directed walk inside $`S(1/(a+2)) \setminus \{0\}`$ has length at most $`v_2(\lvert r \rvert) \le \lfloor \log_2(\lvert r \rvert) \rfloor \le \lfloor \log_2(d / (a + 2)) \rfloor`$, forcing

```math
A_{SS}^{L_{\max}} = 0 \qquad \big(L_{\max} = \lfloor \log_2(d / (a + 2)) \rfloor + 1\big) \qquad \text{and} \qquad \rho(A_{SS}) = 0.
```

   - **Universal Sharpness above $`1/(a+2)`$:** For **every** odd $`a \ge 3`$, choosing $`d = a + 2`$ satisfies $`\gcd(a + 2, 2 a) = 1`$ and the multiplying transition $`z \mapsto 2^{-1} a z \pmod{a + 2}`$ swaps $`+1 \leftrightarrow -1`$ ($`1 \leftrightarrow a + 1`$), which have $`\lvert r \rvert / d = 1 / (a + 2)`$. Thus **every** $`\delta > 1/(a + 2)`$ admits a directed 2-cycle inside $`S(\delta)`$ (at $`a = 3, d = 5, \delta = 0.201`$, $`1 \leftrightarrow 4`$). On larger moduli, e.g. $`a = 3, p = 19, \delta = 0.27 < 1/3`$, $`\lfloor 0.27 \cdot 19 \rfloor = 5`$ admits the 3-cycle $`5 \to 17 \to 16 \to 5 \pmod{19}`$ (signed lifts $`+5 \to -2 \to -3 \to +5`$) strictly inside $`S(0.27)`$.

2. **(Feshbach–Schur Return Identity):** For every $`\lambda \in \mathbb{C}`$ with $`\lvert \lambda \rvert > \rho(A_{MM})`$, $`\lambda I - A_{MM}`$ is invertible and $`\lambda`$ is an eigenvalue of $`A_{\theta, \phi}\big\rvert_{W_{\mathrm{prim}}(d)}`$ if and only if $`\det\big(K_\delta(\lambda) - \lambda I_S\big) = 0`$, where

```math
K_\delta(\lambda) = A_{SS} + A_{SM} (\lambda I_M - A_{MM})^{-1} A_{MS}.
```

   **Structural caveat:** Because $`A_{MM}`$ is strongly non-normal, $`\lVert (\lambda I_M - A_{MM})^{-1} \rVert_2`$ can greatly exceed $`(\lvert \lambda \rvert - \rho(A_{MM}))^{-1}`$; hence $`K_\delta(\lambda)`$ serves as an exact structural decomposition showing that all non-zero eigenvalues require $`S \to M \to S`$ return loops, rather than a stand-alone norm bound.

---

### Theorem 2 — Parseval, $`N_0`$, and $`E_{\mathrm{coll}}`$ Identities, Möbius Primitive Trace & Fixed $n$ Schur Bottleneck (`[PROVEN]`)

Define the weight $m$ exponential sum along anchor $`z_0 \in \mathbb{Z}/d\mathbb{Z}`$ by $`S(z_0) := \sum_{\lvert v \rvert = m} \omega^{z_0 \cdot 2^{-k} C_a(v)}`$, where $`\omega = e^{2\pi i / d}`$.

1. **Exact First and Second Moments:** Across $`d \ge 3`$ with $`\gcd(d, 2a) = 1`$,

```math
\sum_{z_0 = 1}^{d - 1} S(z_0) = d\, N_0^{(a)}(k, m; d) - \binom{k}{m}, \qquad \sum_{z_0 = 0}^{d - 1} \lvert S(z_0) \rvert^2 = d\, E_{\mathrm{coll}}^{(a)}(k, m; d),
```

   where $`E_{\mathrm{coll}}^{(a)}(k, m; d) = \#\{(u, v) : \lvert u \rvert = \lvert v \rvert = m,\, C_a(u) \equiv C_a(v) \pmod{d}\}`$.
2. **Exact Möbius Multi-Cycle Trace Identity:** Whenever $`d \mid (2^k - a^m)`$ and $`n \ge 1`$, extracting the $`n m`$ weight Fourier mode of $`A_{\theta, \phi}^{n k}`$ over $`W_{\mathrm{prim}}(d)`$ yields

```math
I_n := \frac{1}{2\pi} \int_0^{2\pi} e^{i n m \phi}\, \mathrm{Tr}_{W_{\mathrm{prim}}(d)}\!\big(A_{\theta, \phi}^{n k}\big)\, d\phi = (1 - \theta)^{n(k - m)} \theta^{n m} \sum_{g \mid d} \mu(g) \Big( (d / g)\, N_0^{(a)}(n k, n m; d / g) - \binom{n k}{n m} \Big).
```

3. **Unconditional Schur Lower Bound & Fixed $n$ Bottleneck:**
   - **(a) Exact Schur Trace Bound (`[PROVEN]`):** Since $`\lvert \mathrm{Tr}_{W_{\mathrm{prim}}(d)}(A_{\theta, \phi}^{n k}) \rvert \le \varphi(d) \rho_{\mathrm{prim}}^{n k}`$, taking $`(n k)`$th roots gives $`\max_\phi \rho_{\mathrm{prim}}(A_{\theta, \phi}) \ge \big(\lvert I_n \rvert / \varphi(d)\big)^{1/(n k)}`$.
   - **(b) Obstructed-Prime Limit (`[PROVEN]`):** When $`p = D_3(k, m)`$ is obstructed at $`n = 1`$ ($`N_0(k, m; p) = 0`$), the integral is **negative**, $`I_1 = -(1 - \theta)^{k - m} \theta^m \binom{k}{m}`$. Before dividing by $`\varphi(p) = p - 1`$, $`\lvert I_1 \rvert^{1/k} \to 1`$ as $`k \to \infty`$ at $`\theta = m/k \to 1/\log_2 3`$; dividing by $`p - 1 \sim \gamma \cdot 2^k`$ yields $`\big(\lvert I_1 \rvert / (p - 1)\big)^{1/k} \le (p - 1)^{-1/k} \sim \gamma^{-1/k} / 2 \to 1/2`$ as $`k \to \infty`$ (at small finite $k$ with small $`\gamma`$, $`(p - 1)^{-1/k} > 1/2`$ permits values slightly above $`0.5`$, e.g. `0.6256` on $`d = 13`$).
   - **(c) Conditional Fixed $n$ Subspace Ceiling (`[PROVEN]` under subexponential multiplicity):** If $`\lvert \mathrm{Tr}_{W_{\mathrm{prim}}(d)}(A_{\theta, \phi}^{n k}) \rvert \le M(k) \rho_{\mathrm{prim}}^{n k}`$ with $`M(k)^{1/k} \to 1`$ (for instance $`O(1)`$ or $`\mathrm{poly}(k)`$ dominant resonant modes), then $`\big(\lvert I_n \rvert / \varphi(d)\big)^{1/(n k)} \le \big(M(k) / \varphi(d)\big)^{1/(n k)} \rho_{\mathrm{prim}} \to 2^{-1/n} \rho_{\mathrm{prim}}`$ along any fixed $n$ whenever $`\varphi(d)^{1/k} \to 2`$. Bypassing the $`2^{-1/n}`$ scaling factor via trace integration therefore requires $`n \to \infty`$.

---

### Theorem 3 — Exact Split-Word & Smooth-Anchor Cancellation Identity (`[PROVEN]`)

For any odd $`a \ge 3`$ and any binary concatenation $`v = v_1 \,\|\, v_2`$ of lengths $`k_1, k_2`$ and weights $`m_1, m_2`$ ($`k = k_1 + k_2, m = m_1 + m_2`$), in $`\mathbb{N}`$:

```math
C_a(v_1 \,\|\, v_2) = a^{m_2} C_a(v_1) + 2^{k_1} C_a(v_2).
```

Consequently, whenever $`2^k \equiv a^m \pmod{d}`$ and $`z_0 \equiv 2^u a^w \pmod{d}`$, the cycle phase argument simplifies via modular cancellation:

```math
z_0 \cdot 2^{-k} C_a(v_1 \,\|\, v_2) \equiv 2^u a^{w - m_1} C_a(v_1) + 2^{u - k_2} a^{w} C_a(v_2) \pmod{d}.
```

In particular, setting $`u = 0, w = m_1 \approx m/2`$ (such as $`z_0 = 3^5 = 243`$ on $`D_3(16, 10) = 6{,}487`$) cancels every $`a^{m_1}`$ factor from the **first half** $`C_a(v_1)`$, reducing the first term to the unwrapped natural number $`C_a(v_1) < a^{k_1}`$ (whenever $`a^{k_1} < d`$), while the second half $`2^{-k_2} a^{m_1} C_a(v_2) \bmod d`$ remains modular.

---

## 2. Track 2 — Sequenced Attack Fan (`H007-a`, `H007-b`, & Pivot `H008`, `[OPEN]`)

- **Path A (`H007-a` — Two-Branch $`\gamma`$ Sweep & Causal Phase Ablations, $`k \le 24, d \le 5 \times 10^6`$ + $`(27, 17)`$ Fine $`\phi`$ Re-Check):**
  - Evaluate **both** tight ($`m_1 = \lfloor k/\log_2 3 \rfloor`$) and loose ($`m_2 = m_1 - 1`$) branches of $`\gamma = 1 - 3^m/2^k`$ at both fixed $`\theta_3 = 1/\log_2 3`$ and branch-tuned $`\theta = m/k`$ using fine Cauchy grids (`16` phases for $`d \le 5 \times 10^5`$, `12` phases for $`d > 5 \times 10^5`$), fixing `H006`'s coarse `4`-phase limitation on large denominators, plus adjacent prime controls (`6481, 6491, 84991, 502841, 1000003`).
  - Measure $`\rho(A_{MM})`$ alongside causal phase ablations at $`\delta = 1/5`$: (1) setting $`\omega = 1`$ inside $`S(1/5)`$, (2) randomizing ONLY $`M(1/5)`$ with $3$ deterministic SplitMix64 seeds (`rho_rand_m`), (3) randomizing ONLY $`S(1/5)`$ (`rho_rand_s`), and (4) randomizing ALL modes in both $`S(1/5)`$ and $`M(1/5)`$ (`rho_rand_all`) to separate pure graph topology from $`S(1/5)`$ phase coherence.
  - **Falsification Criterion:** The random $`M(\delta)`$ bath model is **refuted** if randomizing $`M(\delta)`$ collapses $`\rho_{\mathrm{prim}}`$ by $`> 0.02`$ (for $`k \ge 18`$), or if $`\lvert r(\rho_{\mathrm{prim}}, \gamma \mid k) \rvert < 0.2`$ at fixed $k$ refutes naive $`\gamma`$-driven dispersion.
- **Path B (`H007-b` — Exact Rolling DP + Zero-Dependency Bluestein FFT Scaling of $`M_k`$, $`k \le 24, d \le 2.5 \times 10^6`$):**
  - Compute the exact weight $m$ histogram of $`C_3(v) \bmod d`$ via $`O(k m d)`$ rolling `u64` DP, then transform all $`d`$ frequencies in $`O(d \log d)`$ via iterative radix-2 **Bluestein FFT**, verifying Theorem 2 Parseval moments to $`< 10^{-6}`$.
  - Track $`M_k = \max_{z_0 \in H_d} \lvert S(z_0) \rvert / \binom{k}{m}`$ and exact unwrapped $`\{2, 3\}`$-smooth balanced-lift argmax anchors against adjacent prime controls (`6481, 84991, 502841`). **Note:** Per Critic audit, $`M_k`$ and 1-cycle rates are strictly phase-alignment diagnostics rather than spectral lower bounds.
  - **Falsification Criterion:** Exponential decay $`M_k \le C e^{-c k}`$ ($`c > 0`$) **refutes** asymptotic coherent alignment of weight $m$ sums; $`1/\mathrm{poly}(k)`$ persistence supports coherent smooth-anchor phase alignment.
- **Path C (Automatic Decision Redirect to `H008`):**
  - If **Path A** shows phase coherence in $`M(\delta)`$ drives the climb AND **Path B** shows $`M_k \sim 1/\mathrm{poly}(k)`$, redirect `H008` toward constructive smooth-anchor mode/quasimode asymptotics pushing $`\rho_{\mathrm{prim}}`$.
  - If **Path A** shows dispersion in $`M(\delta)`$ OR $`\rho_{\mathrm{prim}}`$ saturates strictly below $`1`$, redirect `H008` toward weighted $`S(\delta) \oplus M(\delta)`$ Lyapunov norms exploiting Theorem 1's exact $`\rho(A_{SS}) = 0`$ nilpotency.

---

## 3. Verification Targets

- **Rust (`native/crates/h007-resonance`, `<= 8` threads, `<= 4 GiB` RAM, zero external crates):** Causal ablations, `A_{SS}` DAG nilpotency verification, exact DP + Bluestein FFT, Parseval checks, and multi-cycle Schur ceiling table (`>= 6` unit tests).
- **Python (`research/H007_resonance_mechanism_and_asymptotics/{experiment.py, test_experiment.py}`):** Independent dense eigensolver checks ($`d \le 350`$), Bluestein vs. naive DFT checks ($`d \le 2000`$), Theorem 1 Feshbach–Schur determinant check on `D3(10,6)=295`, Theorem 2 Möbius/Schur checks, Theorem 3 anchor checks, and a 3-panel dark-mode summary figure.
- **Pure Lean 4 (`formal/CollatzLab/H007Resonance.lean`, `Init`-only):** Formalize sharp $`A_{SS}`$ nilpotency (`(a + 2) * r < d` exit bound), `p = 19` 3-cycle counterexample witness, `caWord_append_general`, `smooth_anchor_split_mod`, and `witness_h007_anchor_243_d6487`.
