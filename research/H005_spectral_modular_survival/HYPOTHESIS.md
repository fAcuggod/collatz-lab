# H005 — Spectral Modular Cycle Survival (`N_0 > 0`), Exact Rational PF Certificates & Complex `Q*` Barriers

- **Hypothesis ID:** `H005` (`H005_spectral_modular_survival`)
- **Status:** `CLOSED` (Track 1 `H005-a` `PROVEN`; Track 2 `H005-b` `SUPPORTED_EMPIRICALLY`)
- **Track:** Track A (Full Track) + pure Lean 4 (`Init`-only) formal verification in `formal/CollatzLab/H005Spectral.lean`
- **Research Front:** Unconditional Fourier/Markov spectral survival bounds for $`N_0^{(a)}(k, m; d) > 0`$, exact rational Perron–Frobenius infinite-horizon classifications for all $k \ge 2$, and the $1/\log d$ phase-forgetting barrier

---

## Stage 0 — Literature & Proof-Barrier Extraction

| Study / Front | Core Method | Proven Frontier | Exact Proof Barrier (Where Progress Stalls) |
| :--- | :--- | :--- | :--- |
| **Böhm & Sontacchi (1978) / Lagarias (1990)** | Exact 2-adic rational cycle formula $`C_a(v)/(2^k - a^m)`$ | Characterizes all periodic $`\mathbb{Z}_{(2)}`$ orbits `[PROVEN]` | Gives no existence criterion for $`d \mid C_a(v)`$ when $`d \mid (2^k - a^m)`$. |
| **`H002` & `H004` (`collatz-lab`)** | Exact $`O(k \cdot m \cdot d)`$ DP, `O(binom(k/2, m/2))` MitM, and spectral checks | `0 / 81` dense ($\lambda \ge 20$) divisors obstructed up to $k \le 53$ `[EMPIRICAL]` | Finite verification cannot prove survival for infinitely many $k$ or establish a uniform threshold $d \le f(k)$. |
| **Bourgain & Gamburd (2008) / Varjú (2012)** | Random walks on $`\mathrm{SL}_d(\mathbb{F}_p)`$ and solvable affine groups $`\mathrm{Aff}(\mathbb{Z}/d\mathbb{Z})`$ | Uniform spectral gaps for $\phi = 0$ walks on prime moduli under Diophantine conditions `[PROVEN]` | Non-uniform at composite prime powers $p^e$, fails when $`\lvert \langle 2, a \rangle \rvert \approx \log_2 p`$ (Mersenne primes), and the Cauchy twist $`e^{i \phi}`$ breaks Markov coupling. |
| **Laurent, Mignotte & Nesterenko (1995)** | Linear forms in two logarithms | Lower bound $`2^k - a^m \gg_a 2^k \cdot e^{-O_a((\ln k)^2)}`$ `[PROVEN]` | Bounds denominator size archimedeanly, without resolving modular divisibility $`d \mid C_a(v)`$. |

**Honest Goal of `H005`:** Prove, from completely elementary Fourier analysis and linear algebra without external spectral-gap black boxes:
1. An **unconditional uniform subexponential survival theorem** guaranteeing $`N_0^{(a)}(k, m; d) > 0`$ for **every** odd divisor $`d \mid (2^k - a^m)`$ (prime or composite) satisfying $`d \le \exp(C \sqrt{k})`$ (`[PROVEN]`).
2. A **matching lower barrier** proving that any proof passing through the phase-forgetting majorant $Q^{\ast}$ cannot surpass $d \le \exp(O(\log d \cdot \dots))$ — specifically $\rho(Q^{\ast}) \ge 1 - O(\log \log d / \log d)$ along $d = 2^k - a^m$, explaining rigorously why $\exp(C \sqrt{k})$ is tight for $Q^{\ast}$ (`[PROVEN]`).
3. **Complete infinite-horizon ($\forall k \ge 2$) classifications** for minimal-upper, upper-CF, and density-window ($`\theta \in [\theta_-, \theta_+]`$) pairs mod concrete prime and composite $d$ via exact rational Perron–Frobenius certificates combined with finite exact DP (`[PROVEN]`).

---

## 1. Track 1 — Exact Spectral & Algebraic Theorems (`[PROVEN]`)

Throughout, fix odd multiplier $a \ge 3$, integers $k > m \ge 1$ with $\theta = m / k \in (0, 1)$, and any odd divisor $d \ge 3$ dividing $`D_a(k, m) = 2^k - a^m`$. Since $2^k \equiv a^m \pmod{d}$ with $d$ odd, $\gcd(d, 2a) = 1$ holds unconditionally.

Let $`P_0, P_1 \in \mathbb{C}^{d \times d}`$ be the permutation matrices acting on standard basis vectors by $`P_0 e_x = e_{2^{-1} x \bmod d}`$ and $`P_1 e_x = e_{2^{-1}(a x + 1) \bmod d}`$. Both preserve the `(d - 1)`-dimensional mean-zero subspace $`V_0 = \{u \in \mathbb{C}^d : \sum_{x=0}^{d-1} u_x = 0\}`$.

### Theorem 1 — Uniform Subexponential Modular Cycle Survival (`[PROVEN]`)

**Statement:** Fix an odd integer $a \ge 3$ and any compact density window $`[\theta_-, \theta_+] \subset (0, 1)`$. There exist explicit constants $`C = C(a, \theta_-, \theta_+) > 0`$ and $`k_0 = k_0(a, \theta_-, \theta_+) \ge 2`$ such that for **every** $(k, m)$ with $`k \ge k_0`$ and $`\theta = m/k \in [\theta_-, \theta_+]`$, and **every** odd divisor $d \mid (2^k - a^m)$ (prime or composite) satisfying

```math
3 \le d \le \exp\!\big(C \sqrt{k}\big),
```

we have unconditionally $`N_0^{(a)}(k, m; d) > 0`$.

#### Proof Architecture (Zero Black-Box Spectral Gaps)

#### Step 1 — Schur Trace Bound & Elementary Binomial Mode Inequality

By $2^k \equiv a^m \pmod{d}$, composing Terras maps along any word $v$ of weight $m$ yields the pure translation $`F_v(x) \equiv x + 2^{-k} C_a(v) \pmod{d}`$, which has trace $d$ if $`d \mid C_a(v)`$ and $0$ otherwise. Summing over $`\{0, 1\}^k`$ gives

```math
N_0^{(a)}(k, m; d) - \frac{1}{d}\binom{k}{m} = \frac{1}{d} [z^m] \mathrm{Tr}_{V_0}\!\big((P_0 + z P_1)^k\big).
```

Evaluating $[z^m]$ via the Cauchy circle $`\lvert z \rvert = r = \theta/(1-\theta)`$ (or equivalently the exact `(k + 1)`-point DFT over $z = r e^{i\phi}$) and writing $`M_{\theta, \phi} = (1 - \theta) P_0 + \theta e^{i\phi} P_1`$, Schur triangularization $B = U T U^{\ast}$ gives $`\mathrm{Tr}_{V_0}(B^k) = \sum_{j=1}^{d-1} \lambda_j(B)^k`$ with **zero Jordan-block amplification** even when $`M_{\theta, \phi}`$ is non-normal. Combined with the exact elementary binomial mode lower bound $(k + 1)\binom{k}{m} \theta^m (1 - \theta)^{k - m} \ge 1$ — since $j = m$ maximizes $\binom{k}{j} \theta^j (1-\theta)^{k-j}$ across $0 \le j \le k$ — we obtain

```math
\left|\frac{N_0^{(a)}(k, m; d)}{\binom{k}{m} / d} - 1\right| \le (d - 1)(k + 1)\, \rho_{\mathrm{cauchy}}(\theta; d)^k, \qquad \rho_{\mathrm{cauchy}}(\theta; d) := \max_{\phi \in [0, 2\pi)} \rho\!\big(M_{\theta, \phi}\big|_{V_0}\big).
```

#### Step 2 — Permuted Orthonormal Fourier Basis & Phase-Forgetting Majorant $`Q^{\ast}_{\theta, d}`$

On $`V_0`$, use the permuted orthonormal Fourier basis $`\psi_z(x) = \frac{1}{\sqrt{d}} e^{2\pi i (4 z) x / d}`$ for $`z \in (\mathbb{Z}/d\mathbb{Z}) \setminus \{0\}`$ (valid since $\gcd(4, d) = 1$). Because $`(P_0^{\ast} \chi_\xi)(x) = \chi_{2^{-1}\xi}(x)`$ and $`(P_1^{\ast} \chi_\xi)(x) = \omega^{2^{-1}\xi} \chi_{2^{-1} a \xi}(x)`$ with $\omega = e^{2\pi i / d}$, applying $`(M_{\theta, \phi}^{\ast})^2`$ to $`\psi_z`$ combines the two middle cross-terms $`P_0^{\ast} P_1^{\ast} \psi_z`$ and $`P_1^{\ast} P_0^{\ast} \psi_z`$ into a single frequency $`\psi_{2^{-2} a z}`$ with coefficient phase sum $\omega^{2 z} + \omega^z$, whose exact modulus is $`\lvert \omega^{2 z} + \omega^z \rvert = 2 \lvert \cos(\pi z / d) \rvert`$.

Consequently, in the $`\psi_z`$ basis, the transposed matrix entries $`((M_{\theta, \phi}^{\ast}\big|_{V_0})^2)_{y, z}`$ (summing into target row $y$ from source column $z$) are bounded in modulus for **every** $\phi \in [0, 2\pi)$ (including when target frequencies collide, e.g. $d \mid (a - 1)z$, by the triangle inequality) by $`(Q^{\ast}_{\theta, d})_{z, y}`$ — i.e., $`\lvert ((M_{\theta, \phi}^{\ast}\big|_{V_0})^2)^T \rvert \le Q^{\ast}_{\theta, d}`$ entrywise — where $`Q^{\ast}_{\theta, d}`$ assigns row weight at $`z \in (\mathbb{Z}/d\mathbb{Z}) \setminus \{0\}`$:

```math
(Q^{\ast}_{\theta, d})_{z, y} = (1-\theta)^2\,\mathbf{1}_{4y \equiv z} + 2\theta(1-\theta)\,\left|\cos\!\left(\frac{\pi z}{d}\right)\right|\mathbf{1}_{4y \equiv a z} + \theta^2\,\mathbf{1}_{4y \equiv a^2 z} \pmod{d}.
```

Since $`\rho(B)^2 = \rho(B^{\ast})^2 = \rho((B^{\ast})^2) = \rho(((B^{\ast})^2)^T) \le \rho(Q^{\ast}_{\theta, d}) \le \lVert (Q^{\ast}_{\theta, d})^n \rVert_\infty^{1/n}`$ for all $n \ge 1$ (working equally for both even and odd $k$), we obtain unconditionally $`\rho_{\mathrm{cauchy}}(\theta; d) \le \lVert (Q^{\ast}_{\theta, d})^n \rVert_\infty^{1/(2n)}`$.

#### Step 3 — Deterministic 2-adic Escape Lemma (Valid for Arbitrary Odd Composite $d$)

Define the balanced representative $`\lvert z \rvert_d = \min(z \bmod d, d - (z \bmod d)) \in \{1, \dots, (d-1)/2\}`$ with signed lift $\tilde{z} \in (-(d/2), d/2)$ satisfying $`\lvert \tilde{z} \rvert = \lvert z \rvert_d`$. Partition $`(\mathbb{Z}/d\mathbb{Z}) \setminus \{0\}`$ into the small zone $`S = \{z \neq 0 : \lvert z \rvert_d < d / (a^2 + 4)\}`$ and the macro zone $`M_{\mathrm{ac}} = S^c`$.

- **Case $d \le a^2 + 4$ ($T = 0$):** Every $z \neq 0$ has $`\lvert z \rvert_d \ge 1 \ge d / (a^2 + 4)`$, so $S = \emptyset$ and every vertex lies in $`M_{\mathrm{ac}}`$.
- **Case $d > a^2 + 4$ ($T \ge 1$):** Any single edge $`z_t \to z_{t+1}`$ of $Q^{\ast}$ satisfies $`4 z_{t+1} \equiv a^{X_{t+1}} z_t \pmod{d}`$ for some $`X_{t+1} \in \{0, 1, 2\}`$. If both $`z_t, z_{t+1} \in S`$, then

```math
|4 \tilde{z}_{t+1} - a^{X_{t+1}} \tilde{z}_t| \le 4|\tilde{z}_{t+1}| + a^2 |\tilde{z}_t| < (4 + a^2)\frac{d}{a^2 + 4} = d.
```

Being divisible by $d$ and strictly smaller than $d$ in magnitude forces **exact integer equality** $`4 \tilde{z}_{t+1} = a^{X_{t+1}} \tilde{z}_t`$ in $\mathbb{Z}$. Iterating over $0 \le t < T$ gives $`4^T \tilde{z}_T = a^{S_T} \tilde{z}_0`$ in $\mathbb{Z}$. Since $a$ is odd, $`\gcd(4^T, a^{S_T}) = 1`$, forcing $`4^T \mid \tilde{z}_0`$ even when $`\gcd(\tilde{z}_0, d) > 1`$. Because $`z_0 \neq 0`$, $`\lvert \tilde{z}_0 \rvert \ge 4^T`$, yielding $`(a^2 + 4)\cdot 4^T \le (a^2 + 4)\lvert \tilde{z}_0 \rvert < d`$. Therefore, setting

```math
T(d, a) = \max\!\left(0,\, \left\lceil \frac{1}{2} \log_2 \frac{d}{a^2 + 4} \right\rceil\right),
```

every path of length $T$ inside $S$ is impossible, i.e., $`Q_S^T = 0`$ identically!

#### Step 4 — Algebraic Telescoping Contraction & Uniform Rate

For every $`z \in M_{\mathrm{ac}}`$, $`1 / (a^2 + 4) \le \lvert z \rvert_d / d \le 1/2`$, so $`\lvert \cos(\pi z / d) \rvert \le \cos(\pi / (a^2 + 4))`$ and every row sum in $`M_{\mathrm{ac}}`$ is at most $`1 - p_{\mathrm{kill}}`$ where

```math
p_{\mathrm{kill}}(a, \theta) = 2\theta(1 - \theta)\!\left(1 - \cos\!\frac{\pi}{a^2 + 4}\right) > 0.
```

Using the purely algebraic induction over $\tau \ge 0$ built from $Q^{\ast} \mathbf{1} \le \mathbf{1}$ and $`(Q^{\ast} \mathbf{1})_{M_{\mathrm{ac}}} \le (1 - p_{\mathrm{kill}})\mathbf{1}_{M_{\mathrm{ac}}}`$:

```math
(Q^{\ast})^{\tau + 1} \mathbf{1} \le (1 - p_{\mathrm{kill}}) \mathbf{1} + p_{\mathrm{kill}}\, Q_S^\tau \mathbf{1}_S,
```

setting $\tau = T(d, a)$ where $`Q_S^T = 0`$ immediately gives $`\lVert (Q^{\ast})^{T + 1} \rVert_\infty \le 1 - p_{\mathrm{kill}}`$ for both $T = 0$ and $T \ge 1$. Hence

```math
\rho_{\mathrm{cauchy}}(\theta; d) \le (1 - p_{\mathrm{kill}})^{1/(2(T + 1))} = \exp\!\left(-\Omega_{a, \theta_-,\theta_+}\!\left(\frac{1}{\log d}\right)\right).
```

Substituting into the trace error bound makes $`(d - 1)(k + 1)\,\rho_{\mathrm{cauchy}}(\theta; d)^k < 1`$ once $k / \log d \ge C' \log(d k)$, i.e., for $d \le \exp(C \sqrt{k})$ and $`k \ge k_0(a, \theta_-, \theta_+)`$. **Sharpness of quantifiers:** compact $\theta \subset (0, 1)$ and $`k \ge k_0`$ are strictly necessary because $`N_0^{(5)}(k, 1; 3) = 0`$ for every odd $k$ ($\theta \to 0$) and $`N_0^{(7)}(2, 1; 3) = 0`$ ($`k = 2 < k_0`$). $\blacksquare$

---

### Theorem 2 — Exact Matching $1/\log d$ Barrier for the Majorant $Q^{\ast}$ (`[PROVEN]`)

**Statement:** Along the natural cycle denominators $d = 2^k - a^m$ with $`\theta = m/k \in [\theta_-, \theta_+]`$ and $`k \ge k_2(a, \theta_-, \theta_+)`$ sufficiently large, the phase-forgetting majorant $`Q^{\ast}_{\theta, d}`$ itself satisfies

```math
\sqrt{\rho(Q^{\ast}_{\theta, d})} \ge 1 - O_{a, \theta_-, \theta_+}\!\left(\frac{\log \log d}{\log d}\right) \quad \text{when } \frac{2^k}{d} \le k^{O(1)},
```

and $`\sqrt{\rho(Q^{\ast}_{\theta, d})} \ge 1 - O_{a, \theta_-, \theta_+}\!\big(\frac{(\log\log d)^2}{\log d}\big)`$ unconditionally for every $d = 2^k - a^m$ via Laurent–Mignotte–Nesterenko's lower bound on $\ln(2^k/d)$. Consequently, proving exponential survival $d \le \exp(c k)$ is **strictly impossible** by analyzing $Q^{\ast}$ alone and requires genuine multi-step complex phase cancellation in $`M_{\theta, \phi}`$.

**Proof Sketch:** Write $N = K = k/2$ if $k$ is even (or $N = k$ alternating two 2-step epochs of lengths $K + 1$ and $K$ when $k = 2K + 1$ is odd). Set $`R = \lceil \log_4(a^2 k \cdot 2^k / d) \rceil + 1`$ and anchor at $`z_0 = 4^{K - R} \in \mathbb{Z}/d\mathbb{Z}`$. For the first $K - R$ steps of $Q^{\ast}$, cyclic ballot rotation ensures at least a $\frac{1}{2K}$ fraction of paths of weight $`S_{K - R} \approx m(K-R)/K`$ keep $`\lvert z_t \rvert_d \le 4^{K - R - t} a^{S_t} \le d / k`$ (using $a^{2\theta} < 4$), so $`\lvert \cos(\pi z_t / d) \rvert \ge 1 - \frac{\pi^2}{2 k^2}`$ at every middle step (giving product $1 - O(1/k)$ in total). Completing the final $R$ steps with deterministic $`X_t \in \{0, 2\}`$ avoids further cosine loss at probability cost $\min(\theta, 1-\theta)^{2R}$ while hitting $`S_K = m`$, so $`z_K \equiv 2^{-k} a^m z_0 \equiv z_0 \pmod{d}`$. Thus $`((Q^{\ast})^K)_{z_0, z_0} \ge k^{-O(1)} (d/2^k)^{O(1)}`$, giving $`\rho(Q^{\ast}_{\theta, d})^{1/2} \ge 1 - O_{a, \theta}((\log k + \ln(2^k/d)) / k)`$. Since $k = \Theta(\log d + \ln(2^k/d))$ and Laurent–Mignotte–Nesterenko bounds $`\ln(2^k/d) \ll_a (\ln k)^2`$, the theorem follows. $\blacksquare$

---

### Theorem 3 — Exact Rational Perron–Frobenius Infinite-Horizon Certification (`[PROVEN]`)

For a fixed modulus $d$ ($\gcd(d, 2a) = 1$) and an exact integer-derived compact minimal-upper interval $`[\theta_-, \theta_+] \subset (0, 1)`$ covering all minimal upper pairs and upper CF convergents/semiconvergents with $`k \ge K_{\mathrm{cut}}`$:
1. **Rational Majorant Envelope $`\widehat{Q}^{\ast}_{\theta, d} \ge Q^{\ast}_{\theta, d}`$:** Using $`\pi_- = 314159265 / 10^8 \in \mathbb{Q}`$ ($`\pi_- < \pi`$) and $`x_- = \pi_- \lvert z \rvert_d / d \in (0, \pi/2)`$, the fourth-order Taylor upper bound $`c_z := \mathrm{ceil}_M(1 - x_-^2 / 2 + x_-^4 / 24)`$ satisfies $`\lvert \cos(\pi z / d) \rvert \le c_z < 1`$ purely over $\mathbb{Q}$.
2. **Exact Interval Certificate:** For any strictly positive vector $`h \in \mathbb{Q}_{>0}^{d-1}`$, each coordinate ratio $`(\widehat{Q}^{\ast}_{\theta, d} h)_z / h_z`$ is a quadratic $`q_z(\theta) = \alpha_z \theta^2 + \beta_z \theta + \gamma_z \in \mathbb{Q}[\theta]`$. Maximizing $`q_z(\theta)`$ over $`\theta \in [\theta_-, \theta_+]`$ via endpoints — and, when $`\alpha_z < 0`$ and the vertex $`-\beta_z/(2\alpha_z)`$ lies in $`(\theta_-, \theta_+)`$, its exact rational vertex — yields $`\lambda_{\max} \in \mathbb{Q}`$ satisfying $`\max_{\theta \in [\theta_-, \theta_+]} \rho(Q^{\ast}_{\theta, d}) \le \lambda_{\max}`$.
3. **Unbounded-`k` Classification:** Whenever $`\lambda_{\max} < 1`$ and $`k_0 \ge K_{\mathrm{cut}}`$ satisfies the exact rational inequalities $`(d - 1)^2 (k_0 + 1)^2 \lambda_{\max}^{k_0} < 1`$ and $`(k_0 + 2)^2 \lambda_{\max} < (k_0 + 1)^2`$, every pair with $`k \ge k_0`$ in $`[\theta_-, \theta_+]`$ has $`N_0^{(a)}(k, m; d) > 0`$. Running exact DP on all pairs with $`2 \le k < k_0`$ — checking **both** all minimal-upper (and for $a = 3$, upper-CF) pairs and all divisible density-window pairs $`\theta \in [\theta_-, \theta_+]`$ — completes a finite-time, `[PROVEN]` classification of **every** modular obstruction mod $d$ inside $`[\theta_-, \theta_+]`$ and along minimal-upper/CF trajectories for **all** $k \ge 2$. Pairs outside $`[\theta_-, \theta_+]`$, such as low-density `(5, 2) mod 23` or `(k, 1) mod 3`, lie outside the certificate window.

---

## 2. Track 2 — Empirical Spectral Comparison (`H005-b`, `[SUPPORTED_EMPIRICALLY]`)

- **Question:** Along actual cycle denominators $`d = D_3(k, m)`$, where Theorem 2 forces $\sqrt{\rho(Q^{\ast})} \to 1$ at rate $\log \log d / \log d$, does the true complex Cauchy spectral radius $`\rho_{\mathrm{cauchy}}(\theta; d)`$ still maintain a uniform gap away from $1$ due to multi-step phase cancellation?
- **Experimental Scope:** Compare $`\rho_{\mathrm{cauchy}}(\theta; d)`$ (sampled on an $`N_\phi = 36`$ Fourier phase grid) vs $\sqrt{\rho(Q^{\ast})}$ and Theorem 1's $`(1 - p_{\mathrm{kill}})^{1/(2(T+1))}`$ across `13` sample primes $p \le 503$ and cycle denominators $`D_3(k, m)`$ (`k = 5 .. 18`).
- **Lean 4 Machine Check:** Formalize the deterministic 2-adic escape lemma, integer telescoping contraction, exact elementary binomial mode inequality, monotonic rational PF envelope soundness, and kernel-verified `decide` certificates for canonical primes in `formal/CollatzLab/H005Spectral.lean` (using `Init` only, zero `sorry`).
