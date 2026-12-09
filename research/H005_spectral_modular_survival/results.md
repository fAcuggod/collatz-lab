# H005 — Results & Spectral Survival Certificates

**Status:** `CLOSED` (Track 1 `H005-a` `PROVEN`; Track 2 `H005-b` `SUPPORTED_EMPIRICALLY`)  
**Tracks Executed:**
- **Track 1 (`H005-a`):** Unconditional uniform subexponential survival theorem (`[PROVEN]`), matching Theorem 2 phase-forgetting $Q^{\ast}$ barrier (`[PROVEN]`), infinite-horizon rational Perron–Frobenius + exact DP classifications across `27` moduli for $`a \in \{3, 5, 7\}`$ (`[PROVEN]`), and pure `Init`-only Lean 4 formalization (`formal/CollatzLab/H005Spectral.lean`, `[PROVEN]`).
- **Track 2 (`H005-b`):** Empirical spectral gap comparison between $`\rho_{\mathrm{cauchy}}(\theta; d)`$ (`N_phi = 36` quadrature), $`\sqrt{\rho(Q^{\ast}_{\theta, d})}`$, and Theorem 1 across `13` sample primes ($5 \le p \le 503$) and `9` cycle denominators $`D_3(k, m)`$ (`k = 5 .. 18`) (`[EMPIRICAL]`).

---

## 1. Track 1 — Uniform Subexponential Survival & Theorem 2 Barrier (`[PROVEN]`)

### Explicit Theorem 1 Constants (Exact Rational `p_kill` + `tau_coeff_q = 2542/1000`)

Across the compact integer-bracketed density windows $`[\theta_-, \theta_+]`$ (verified axiom-free in `witness_exact_log_brackets`), `explicit_theorem1_constants` computes exact rational lower bounds on $`p_{\mathrm{kill}}`$ using $`\pi_- = 314159265 / 10^8 < \pi`$ and exact integer $`C, k_0`$ satisfying $`d \le \exp(C \sqrt{k}) \implies N_0^{(a)}(k, m; d) > 0`$ for all $`k \ge k_0`$:

| Multiplier `a` | Exact $`[\theta_-, \theta_+]`$ | Exact $`p_{\mathrm{kill}}`$ (lower bound) | Threshold Constant $C$ | Minimal $`k_0`$ | Proven Guarantee (`[PROVEN]`) |
| :---: | :---: | :---: | :---: | :---: | :--- |
| `3` | `[4059/6500, 53/84]` | `0.013532` | `0.0364` | `105,443` | Every odd $`d \mid D_3(k,m)`$ with $d \le \exp(0.0364 \sqrt{k})$ survives ($\forall k \ge 105,443$) |
| `5` | `[341/800, 28/65]` | `0.002867` | `0.0167` | `649,972` | Every odd $`d \mid D_5(k,m)`$ with $d \le \exp(0.0167 \sqrt{k})$ survives ($\forall k \ge 649,972$) |
| `7` | `[1287/3650, 31/87]` | `0.000802` | `0.0088` | `2,718,259` | Every odd $`d \mid D_7(k,m)`$ with $d \le \exp(0.0088 \sqrt{k})$ survives ($\forall k \ge 2,718,259$) |

### Deterministic 2-Adic Escape & Telescoping Contraction Checks (`11 / 11` Passed)

All `11` test moduli spanning primes and composite moduli (`d = 35 = 5*7`, `d = 295 = 5*59`, `d = 21 = 3*7`, `d = 15 = 3*5`) satisfy exact submatrix extinction $`(Q^{\ast}_S)^T = 0`$ and the closed-form row-sum upper bound $`\lVert (Q^{\ast})^{T+1} \rVert_\infty \le 1 - p_{\mathrm{kill}}`$:

| `a` | `d` | `T` | $`\lvert S \rvert`$ | $`\max (Q^{\ast}_S)^T`$ | $`\lVert (Q^{\ast})^{T+1} \rVert_\infty`$ | Theorem 1 Bound `1 - p_kill` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3` | `5`, `7`, `13` | `0` | `0` | `0.0` | `0.910738`, `0.953715`, `0.986419` | `0.986419` |
| `3` | `35` (`5*7`) | `1` | `4` | `0.0` | `0.905674` | `0.986419` |
| `3` | `295` (`5*59`) | `3` | `44` | `0.0` | `0.827237` | `0.986419` |
| `5` | `3`, `7`, `21` (`3*7`) | `0` | `0` | `0.0` | `0.755111`, `0.951497`, `0.994530` | `0.997129` |
| `7` | `3`, `5`, `15` (`3*5`) | `0` | `0` | `0.0` | `0.771181`, `0.912599`, `0.990000` | `0.999196` |

---

## 2. Complete Infinite-Horizon Classifications (`27 / 27` Moduli Verified, `[PROVEN]`)

For every target modulus $d$, exact `Fraction` Perron–Frobenius verification proves contraction ($`\lambda_{\max} < 1`$) across all $`\theta \in [\theta_-, \theta_+]`$, certifying unconditional survival for every divisible pair with $`k \ge k_0`$ and $`\theta \in [\theta_-, \theta_+]`$. Exhaustive exact DP then checks **all** divisible pairs with $`2 \le k < k_0`$ across two independent families:
- **Minimal-upper / CF trajectories (`min_dp`, `min_obs`):** minimal upper pairs $`(k_{\min}(m), m)`$ and ($a = 3$) upper CF convergents/semiconvergents.
- **Density-window sweep (`win_dp`, `win_obs`):** every divisible $(k, m)$ with $`\theta = m/k \in [\theta_-, \theta_+]`$ and $`2 \le k < k_0`$.

Every pair outside those explicit obstructions with $`k < k_0`$ — as well as **every** divisible minimal-upper/CF or in-window pair with $`k \ge k_0`$ (including cases such as `a=3, d=83` and `a=3, d=1909`, whose next minimal-upper candidate lies above $`k_0`$) — satisfies $`N_0^{(a)}(k, m; d) > 0`$.

| `a` | `d` | Exact $`\lambda_{\max}`$ (float) | $`k_0`$ | `min_dp` | Exact `min_obs` | `win_dp` | Exact `win_obs` | Example Survivor `(k, m, N_0)` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `3` | `5` | `0.771156` | `100` | `16` | `(5, 3)` | `9` | `None` | `(27, 17, 1656369)` |
| `3` | `7` | `0.828952` | `100` | `11` | `None` | `6` | `None` | `(4, 2, 2)` |
| `3` | `11` | `0.822409` | `100` | `5` | `None` | `3` | `None` | `(18, 11, 2916)` |
| `3` | `13` | `0.884438` | `119` | `13` | `(8, 5)` | `14` | `(8, 5)` | `(16, 10, 656)` |
| `3` | `19` | `0.831537` | `100` | `4` | `None` | `3` | `None` | `(31, 19, 7427662)` |
| `3` | `23` | `0.824474` | `100` | `5` | `None` | `1` | `None` | `(12, 7, 24)` |
| `3` | `29` | `0.842921` | `100` | `2` | `None` | `1` | `None` | `(53, 33, 6977759774188)` |
| `3` | `47` | `0.836961` | `100` | `2` | `(7, 4)` | `1` | `None` | `(59, 37, 190731432040579)` |
| `3` | `59` | `0.843808` | `103` | `2` | `None` | `0` | `None` | `(10, 6, 10)` |
| `3` | `83` | `0.847225` | `110` | `1` | `(12, 7)` | `0` | `None` | `(next candidate >= k_0)` |
| `3` | `233` | `0.855654` | `133` | `3` | `(13, 8)` | `0` | `None` | `(26, 16, 22308)` |
| `3` | `295` (`5*59`) | `0.898674` | `207` | `2` | `(10, 6)` | `0` | `None` | `(20, 12, 500)` |
| `3` | `1631` (`7*233`) | `0.904178` | `258` | `3` | `(13, 8)` | `0` | `None` | `(26, 16, 3536)` |
| `3` | `1909` (`23*83`) | `0.926838` | `354` | `1` | `(12, 7)` | `0` | `None` | `(next candidate >= k_0)` |
| `5` | `3` | `0.756318` | `100` | `24` | `(3, 1)` | `14` | `None` | `(7, 3, 14)` |
| `5` | `7`, `11`, `13`, `19` | `0.7916`..`0.8686` | `100`..`101` | `2`..`8` | `None` | `1`..`7` | `None` | `(14, 6, 259)` (`d=11`) |
| `5` | `21` (`3*7`), `29` | `0.925282`, `0.864328` | `216`, `111` | `8`, `3` | `None` | `9`, `2` | `None` | `(42, 18, 17002544979)` (`d=21`) |
| `7` | `3`, `5`, `11`, `13`, `15`, `19` | `0.7725`..`0.8701` | `100`..`110` | `2`..`15` | `None` | `1`..`8` | `None` | `(48, 17, 223391376192)` (`d=19`) |

---

## 3. Track 2 — Complex Cancellation vs Phase-Forgetting Majorant (`H005-b`, `[EMPIRICAL]`)

Across `13` sample primes ($5 \le p \le 503$) at $`\theta = 1/\log_2 3`$ with phase grid $`N_\phi = 36`$, the complex Cauchy operator maintains a wide uniform gap away from `1` ($`\rho_{\mathrm{cauchy}}`$ between `0.71` and `0.77` for $p \ge 7$), strictly below the phase-forgetting majorant ($\sqrt{\rho(Q^{\ast})}$ between `0.90` and `0.94`) and Theorem 1's explicit `1/log d` bound (`0.9932..0.9983`):

| Sample Modulus | Type | $`\rho_{\mathrm{cauchy}}`$ | $\sqrt{\rho(Q^{\ast})}$ | Ballot Single-Loop LB / Thm 1 Bound |
| :---: | :---: | :---: | :---: | :---: |
| `p = 5` | Sample prime | `0.835897` | `0.875867` | `0.993211` (Thm 1, `T=0`) |
| `p = 13` | Sample prime | `0.770186` | `0.940215` | `0.993211` (Thm 1, `T=0`) |
| `p = 83` | Sample prime | `0.726475` | `0.910481` | `0.997732` (Thm 1, `T=2`) |
| `p = 233` | Sample prime | `0.721829` | `0.909884` | `0.998298` (Thm 1, `T=3`) |
| `p = 503` | Sample prime | `0.730639` | `0.910331` | `0.998298` (Thm 1, `T=3`) |
| `D_3(5, 3) = 5` | Cycle denom | `0.827064` | `0.871780` | `0.510170` (Ballot LB) |
| `D_3(8, 5) = 13` | Cycle denom | `0.766628` | `0.939846` | `0.560679` (Ballot LB) |
| `D_3(10, 6) = 295` | Cycle denom | `0.827064` | `0.928651` | `0.510170` (Ballot LB) |
| `D_3(12, 7) = 1909` | Cycle denom | `—` | `0.938918` | `0.509501` (Ballot LB) |
| `D_3(18, 11) = 84997` | Cycle denom | `—` | `0.952667` | `0.532730` (Ballot LB) |

**Visual Comparison:** `figures/h005_spectral_survival.png` displays all three regimes simultaneously: (left) spectral gap `1 - rho` vs `log10(d)` showing the Theorem 2 decay on `D_3(k, m)` and persistent complex phase cancellation on `rho_cauchy`; (center) exact certified cutoffs `k0(d)` up to `d = 1909` (`k0 = 354`); (right) `log10(d)` vs `k` contrasting Theorem 1's proven survival region, Theorem 3 infinite-horizon rays, the `H002/H004` dense frontier, and all observed obstructions.

---

## 4. Machine-Checked Lean 4 Formalization (`[PROVEN]`)

`formal/CollatzLab/H005Spectral.lean` compiles cleanly using **only** Lean's `Init` library (`zero sorry`, `zero axiom`, `zero native_decide`, `zero unsafe`, built cleanly in `12` jobs via `lake --dir formal build`):

- **End-to-End 2-Adic Escape + Telescoping (`telescoping_2adic_contraction`):** Composes `no_escape_path_of_le` (`d <= (a^2+4)*4^T`) with pure `Nat` telescoping (`telescoping_contraction`) over arbitrary composite odd $d$ — valid even when $`\gcd(z_0, d) > 1`$ — proving uniform row-sum contraction on $`Q^{T+1}`$.
- **Elementary Binomial Lower Bound (`binomial_central_lower_bound`):** Proves $k^k \le (k+1)\binom{k}{m}m^m(k-m)^{k-m}$ for all $m \le k$ from a self-contained binomial theorem.
- **Monotonic Rational PF Envelope Soundness (`checkEnvelopePf_sound` -> `pf_cert_rowsum_bound`):** Proves over `Nat`/`Int` that a `true` envelope check on $`[\theta_-, \theta_+]`$ ($`\theta_- \ge 1/2`$) implies uniform Perron–Frobenius contraction for **every** rational $`\theta \in [\theta_-, \theta_+]`$.
- **Axiom-Free Kernel Witnesses (`#print axioms` -> `[]`):** `witness_exact_log_brackets` ($`a \in \{3, 5, 7\}`$) and `witness_pf_p5`, `witness_pf_p7`, `witness_pf_p13` over `[4059/6500, 53/84]` ($`\lambda \in \{78/100, 84/100, 90/100\}`$).

---

## 5. Stage 4 Adversarial Critic Audit & Resolutions

A `pro` referee (`d461042c-7f46-442b-8f7a-26cbe1c1dbec`) audited `HYPOTHESIS.md`, `experiment.py`, `test_experiment.py`, `H005Spectral.lean`, `formal/README.md`, and `results.md` and raised 6 issues, all resolved:

1. **Exact Rational Constants in Theorem 1:** Replaced float `math.pi` and rounded `tau_coeff = 2.5419` in `explicit_theorem1_constants` with `PI_MINUS` and conservative `tau_coeff_q = Fraction(2542, 1000)` (`a=3: k0 = 105,443, C = 0.0364`).
2. **Proof Clarity in Theorems 1 & 2 (`HYPOTHESIS.md`):** Clarified the matrix transpose relation $`\lvert ((M_{\theta, \phi}^{\ast}\big|_{V_0})^2)^T \rvert \le Q^{\ast}_{\theta, d}`$, giving $`\rho(B)^2 = \rho(((B^{\ast})^2)^T) \le \rho(Q^{\ast})`$, and restored the missing $4^{-t}$ factor and asymptotic $`k \ge k_2(a, \theta_-, \theta_+)`$ precondition in Theorem 2.
3. **End-to-End Lean Theorem Composition (`H005Spectral.lean` & `formal/README.md`):** Added `telescoping_2adic_contraction` (bridging `no_escape_path_of_le` directly into `telescoping_contraction`) and `checkEnvelopePf_sound` (bridging Boolean kernel checks directly into `pf_cert_rowsum_bound` for all rational $`\theta \in [\theta_-, \theta_+]`$), plus synchronized `formal/README.md` Module 4.
4. **Unit Test Coverage Expansion (`test_experiment.py`):** Enabled `run_full_dp=True` across all `27` moduli and added direct unit tests for `explicit_theorem1_constants`, even/odd `k` in `theorem2_ballot_lower_bound`, `exact_sqrt_rho_Q_per_orbit`, and `n_phi=36` vs `360` quadrature accuracy on `exact_rho_cauchy`.
5. **Theorem 3 In-Window Exhaustive DP Sweep (`experiment.py` & docs):** Extended `verify_pf_certificate_exact` to check **every** divisible pair inside $`[\theta_-, \theta_+]`$ (`window_pairs_checked`, `window_obstructions`) alongside minimal-upper/CF trajectories, explicitly verifying survivors like `(112, 70) mod 13` and `(136, 58), (178, 76), (210, 90) mod 21`, and documenting the compact $`[\theta_-, \theta_+]`$ boundary in `HYPOTHESIS.md` and `results.md`.
6. **Accurate Reporting of `d=83, 1909` & `13` Sample Primes:** Replaced imprecise prose with exact JSON metrics (`min_dp`, `win_dp`, and explicit `next candidate >= k0` status for `d = 83, 1909`).
