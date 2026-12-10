# H006 Results: True Complex Cauchy Spectrum on $`V_0`$ vs. Hostile Families

**Status:** `CLOSED` (`Track 1 PROVEN`; `Track 2 SUPPORTED_EMPIRICALLY` / `OPEN` asymptotic resonance)  
**Tracks:** Track 1 (`H006-a` analytic/algebraic theorems + dense/native cross-verification, `[PROVEN]`) and Track 2 (`H006-b` hostile-family false-positive/resonance search, `[EMPIRICAL]` / `[OPEN]`)  
**Primary Artifacts:**
- Specification: `research/H006_complex_cauchy_spectrum/HYPOTHESIS.md`
- Python verification & figure driver: `research/H006_complex_cauchy_spectrum/experiment.py`, `research/H006_complex_cauchy_spectrum/test_experiment.py`
- Rust eigenvalue / Arnoldi engine: `native/crates/h006-spectrum/src/{lib.rs,main.rs}`
- Machine outputs: `research/H006_complex_cauchy_spectrum/native_results.json`, `research/H006_complex_cauchy_spectrum/results_summary.json`
- Figure: `research/H006_complex_cauchy_spectrum/figures/h006_complex_cauchy_spectrum.png`
- Lean 4 formalization: `formal/CollatzLab/H006Spectrum.lean` (documented in `formal/README.md`)

---

## Executive Summary

Removing the phase-forgetting majorant $`Q^{\ast}`$ from `H005` exposes a sharp bifurcation between **generic/structured modular families** and **true cycle denominators** $`D_a(k, m) = 2^k - a^m`$ (specifically tested for $`a = 3, 5`$):

1. **Track 1 (`[PROVEN]`): Four Exact Theorems Without Phase-Forgetting Majorants.**
   - **Theorem 1 (Universal $`L^2`$ Wavepacket Barrier on $`V_0`$):** Using only short-word 2-adic injectivity (`caWord_injective_fixed_weight` + phase-cancellation control via $`\lvert\mathrm{sum\ of\ roots}\rvert`$), fixing any $`\varepsilon \in (0, 1)`$ keeps $`\lVert (M_{\theta,\phi}\big\rvert_{V_0})^n \rVert_2 \ge 1 - \varepsilon`$ up to $`n = c(\varepsilon) \log d`$, and taking $`n`$-th roots yields the per-step norm rate $`\lVert (M_{\theta,\phi}\big\rvert_{V_0})^n \rVert_2^{1/n} \ge 1 - O(1/\log d)`$ at $`n = \Theta(\log d)`$ for **every** odd modulus $d$ coprime to $`2a`$ and **every** Cauchy twist $`\phi \in [0, 2\pi)`$. Thus $`L^2`$ norm alone cannot prove contraction on $`V_0`$ below logarithmic horizons.
   - **Theorem 2 (Exact Complex Phase-Sum Word Identity):** The complex path sum along Cauchy twist $`\phi`$ equals the reversed base-$`a`$ affine evaluation $`C_a(\mathrm{rev}(w))`$, verified exhaustively on `(k=12, m=7, d=1909, z0=42)` across all `792` binary words (`0` mismatches).
   - **Theorem 3 (Two-Step & Short-Time Hilbert–Schmidt Identity):** Along $`V_0`$, the exact bulk scale $`r_{\mathrm{HS}}(\theta, a)`$ gives `0.7309481519` at $`a=3, \theta = 1/\log_2 3`$ and `0.7138707721` at $`a=5, \theta = 1/\log_2 5`$. Moreover, for $`t < \mathrm{ord}_p(a)`$ (and `2`-adic collision-free short words), $`\lVert (A_{\theta,\phi}\big\rvert_{V_0})^t \rVert_{\mathrm{HS}}^2`$ is algebraically independent of $`\phi`$ and matches the closed combinatoric formula.
   - **Theorem 4 (Divisor-Stratification & $`H_d`$-Coset Decomposition):** For composite moduli (and prime powers $`p^e`$), $`W_{\mathrm{prim}}(m)`$ carries an orthogonal Fourier subspace avoiding proper sublattices; in addition, $`A_{\theta,\phi}`$ preserves orbits of $`H_d = \langle 2, a \rangle \le (\mathbb{Z}/d\mathbb{Z})^{\times}`$, splitting into coset blocks.
2. **Track 2 (`[EMPIRICAL]` / `[OPEN]`): Hostile-Family Falsification Discovery.**
   - Across **69 moduli** spanning generic/adjacent controls, Mersenne & small-order primes, primitive prime powers $`W_{\mathrm{prim}}(p^e)`$, and cycle denominators $`D_3(k, m)`$ (up to $`D_3(27, 17) = 5{,}077{,}565`$) plus cofactors and $`D_5(k, m)`$, **only cycle denominators and their cofactors break away from the `0.73` bulk band**:
     - Generic & local adjacent controls ($p$ up to $`1{,}000{,}003`$, including controls adjacent to denominators like $`6481, 6491, 84991, 502841`$) remain tightly clustered in $`[0.715657, 0.771615]`$ for $`p \ge 23`$.
     - Mersenne primes ($`M_5=31`$ to $`M_{19}=524{,}287`$) and small-order primes ($`p=13, 757, 1093, 3877`$) stay in $`[0.714275, 0.770186]`$ (with $`p \ge 31`$ all in $`[0.7143, 0.7336]`$).
     - Primitive prime-power subspaces $`W_{\mathrm{prim}}(p^e)`$ (up to $`7^7 = 823{,}543`$ and $`5^8 = 390{,}625`$) stay in $`[0.664383, 0.736725]`$.
     - By contrast, **$`a = 3`$ cycle denominators $`D_3(k, m)`$ climb past `0.825`**: $`D_3(20, 12) = 517{,}135 \to 0.804038`$, $`D_3(21, 13) = 502{,}829 \to 0.806303`$, $`D_3(24, 15) = 2{,}428{,}309 \to 0.821042`$, composite $`D_3(23, 14) = 3{,}605{,}639 \to 0.825395`$, and cofactor $`D_3(24, 15)/13 = 186{,}793 \to 0.825826`$.
   - The dominant eigenvectors localize $`20\%\text{--}96\%`$ of their $`L^2`$ mass in the small-frequency zone $`\lvert z \rvert_d < d/13`$ and inside the identity coset $`H_d`$ (on $`D_3(16, 10) = 6{,}487`$, $`H_d`$ gives `0.790043` vs. non-identity cosets at `0.741444`).
   - **Honest Status (`[OPEN]`):** `H006` rules out naive extrapolation from small `H005-b` primes ($`p \le 503`$) to uniform contraction near `0.73`. Whether $`\sup_{(k,m)} \rho_{\mathrm{prim}}(A_{\theta,\phi}\big\rvert_{V_0}; D_3(k,m)) < 1`$ stays strictly below $`1`$ or approaches $`1`$ asymptotically remains **open** and connects directly to Ballot-KL path resonance tuned to $`2^k \equiv 3^m \pmod{d}`$.

---

## 1. Track 1 (`H006-a`): Exact Theorems & Cross-Verification (`[PROVEN]`)

### 1.1 Dense Python vs. Rust Hessenberg QR Cross-Check

All `22` dense moduli up to $`d \le 350`$ ($`a = 3, 5`$) computed via Python dense eigensolver matched the Rust complex Hessenberg QR (`complex_eigenvalues` + `dominant_eigenpair_small`) to solver precision:

- **Moduli checked:** `22` ($`d \le 350`$, covering `7^3 = 343`)
- **Maximum absolute difference in spectral radius:** $`1.3368320894713293 \times 10^{-9}`$ (worst case at `p=233`)

### 1.2 Theorem 1: Universal $`L^2`$ Wavepacket Barrier on $`V_0`$

For $`d \in \{1009, 10007, 84991, 502829\}`$ evaluated at twist $`\phi = 1.0\text{ rad}`$ (`verify_theorem1_wavepacket`), short-word wavepackets localized in consecutive modular frequencies yield verified $`L^2`$ lower bounds strictly satisfying Theorem 1's analytical lower bound:

| Modulus $d$ | Steps $n$ | Block factor $K$ | Observed $`\lVert (M_{\theta,1.0}\big\rvert_{V_0})^n v_0 \rVert_2`$ (`actual`) | Theorem 1 Analytic Lower Bound (`analytic_lb`) | Phase-spread $`\delta`$ ($`< 1/\pi`$) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `1009` | `1` | `3` | `0.919093` | `0.679217` | `0.0535` |
| `10007` | `2` | `2` | `0.843287` | `0.563258` | `0.0648` |
| `84991` | `2` | `3` | `0.898583` | `0.640482` | `0.0686` |
| `502829` | `3` | `2` | `0.832990` | `0.629811` | `0.0348` |

On `d = 10007` (`l2_barrier_d10007`, $`\phi = 0`$), tracking $`\lVert (M_{\theta,0}\big\rvert_{V_0})^n \rVert_2^{1/n}`$ over steps $`n = 1 \dots 16`$ demonstrates monotonic decay from `0.995506` ($`n=1`$, analytic bound `0.821981`) and `0.979937` ($`n=2`$, bound `0.750505`) down to `0.844102` ($`n=16`$), still well above both the exact spectral radius $`\rho_{\mathrm{exact}}(\phi=0) = 0.702353`$ and the 1-step bulk RMS `0.730948`.

### 1.3 Theorems 2 & 3: Phase-Sum Word Identity & Exact $`\phi`$-Independent Hilbert–Schmidt Norms

- **Theorem 2 (`theorem2_phase_sum`):** Checked on $`(k, m, d, z_0) = (12, 7, 1909, 42)`$ across all $`\binom{12}{7} = 792`$ binary words: `0` mismatches between the iterated transfer phase sum and the algebraic affine formula $`C_3(\mathrm{rev}(w))`$.
- **Theorem 3 (`theorem3_hs_checks`):**
  - **Bulk Hilbert–Schmidt Radii:** $`r_{\mathrm{HS}}(\theta_3, 3) = 0.7309481519`$, $`r_{\mathrm{HS}}(\theta_5, 5) = 0.7138707721`$.
  - **Prime $`p = 13`$ ($`\mathrm{ord}_{13}(3) = 3`$):** Exact squared HS norms $`\lVert (A_{\theta,\phi}\big\rvert_{V_0})^t \rVert_{\mathrm{HS}}^2`$ at $`\phi = 0`$ and $`\phi = 1.4\text{ rad}`$ are identical and match the closed formula for $`t = 1, 2`$ (`6.411422`, `3.317083`), then split at $`t = \mathrm{ord}_{13}(3) = 3`$ (`1.631135` at $`\phi=0`$ vs. `1.668767` at $`\phi=1.4\text{ rad}`$), directly witnessing where $`\phi`$-dependence activates.
  - **Prime $`p = 83`$ ($`\mathrm{ord}_{83}(3) = 41`$):** Exact $`\phi`$-independence and 2-adic collision-free injectivity (`collision_free = true`) hold across all $`t = 1 \dots 5`$ (e.g., `6.478618` at $`t=4`$, `3.357570` at $`t=5`$).

---

## 2. Track 2 (`H006-b`): Hostile-Family Spectrum & Denominator Resonance (`[EMPIRICAL]` / `[OPEN]`)

The native Rust sweep (`cargo run --manifest-path native/Cargo.toml --release --bin h006-spectrum -- --threads 8`) evaluated **69 moduli** across 6 families in `248.782s` (within the 10-minute heavy-run cap). Every `spectrum_records` entry maximizes over a discrete Cauchy phase grid $`\Phi_d`$ (`12` phases for $`d \le 500`$, `8` for $`500 < d \le 20{,}000`$, `6` for $`20{,}000 < d \le 600{,}000`$, and `4` phases $`\{0, \pi/2, \pi, 3\pi/2\}`$ for $`d > 600{,}000`$).

### 2.1 Comparison Across All 6 Hostile Families

| Family Tag | Count $n$ | Spectral Radius Range ($`\max_{\phi \in \Phi_d} \rho_{\mathrm{prim}}`$) | Representative Moduli & Behavior |
| :--- | :---: | :---: | :--- |
| `generic_prime` | `15` | `[0.709729, 0.835897]` (`[0.715657, 0.771615]` for $`p \ge 23`$) | Controls adjacent to denominators: `6481 -> 0.718845`, `6491 -> 0.715657`, `84991 -> 0.724031`, `502841 -> 0.725546`, `1000003 -> 0.726282`. |
| `mersenne_small_ord` | `10` | `[0.714275, 0.770186]` (`[0.714275, 0.733585]` for $`p \ge 31`$) | Mersennes: `31 -> 0.724239`, `127 -> 0.714275`, `8191 -> 0.733585`, `131071 -> 0.722346`, `524287 -> 0.725434`; small order / Wieferich: `757 -> 0.715304`, `1093 -> 0.717035`, `3877 -> 0.721477`. |
| `prime_power` ($`W_{\mathrm{prim}}(p^e)`$) | `21` | `[0.664383, 0.736725]` | Large prime powers stay near bulk: `5^8 = 390625 -> 0.721293`, `7^7 = 823543 -> 0.727760`, `11^5 = 161051 -> 0.724317`, `13^5 = 371293 -> 0.723666`. |
| `cycle_denom_a3` | `15` | `[0.717874, 0.835897]` | Systematic upward climb with $`(k,m)`$: `1909 -> 0.754825`, `6487 -> 0.790181`, `517135 -> 0.804038`, `502829 -> 0.806303`, `2428309 -> 0.821042`, `3605639 -> 0.825395`, `5077565 -> 0.793856`. |
| `cycle_denom_a3_cofac` | `3` | `[0.771856, 0.825826]` | Removing small factors can attenuate (`D3(23,14)/79 = 45641 -> 0.771856` vs. `3605639 -> 0.825395`) or exceed composite finite-window estimates (`D3(24,15)/13 = 186793 -> 0.825826`, `D3(27,17)/5 = 1015513 -> 0.810500`). |
| `cycle_denom_a5` | `5` | `[0.719421, 0.786500]` | Moderate elevation on $`D_5`$: `D5(10,4)=399 -> 0.759814`, `D5(14,6)=759 -> 0.719421`, `D5(17,7)=52947 -> 0.786500`, `D5(19,8)=133663 -> 0.767480`. |

### 2.2 Eigenvector Localization & Coset Asymmetry (`D3(k, m)`)

Unlike generic/Mersenne eigenvectors spread across Fourier modes, $`D_3(k, m)`$ dominant modes concentrate heavily at low frequencies $`\lvert z \rvert_d < d/13`$ and inside $`H_d`$:

- **Small-Frequency Mass Fraction ($`\lvert z \rvert_d < d/13`$):** `0.3631` (`1909`), `0.3786` (`13085`), `0.3085` (`6487`), `0.4860` (`84997`), **`0.9614` (`D3(20,12)=517135`)**, `0.7686` (`502829`), `0.7736` (`2428309`), `0.7273` (`3605639`), and `0.6441` (`186793`), vs. `0.1984` on `5077565` and `0.2704` on `1015513` at the 240-step horizon.
- **Theorem 4 Coset Splitting (`coset_records`, evaluated at $`\phi = 0`$):**
  - On `D3(16,10) = 6,487` (`3` cosets, $`\lvert H_d \rvert = 1992`$), the identity coset $`H_d`$ attains `0.790043` whereas every non-identity coset peaks at `0.741444` (`bulk`-like!).
  - On `1909`, `1631`, and `84997` (`2` cosets), inversion $`-1 \notin H_d`$ pairs the two cosets into conjugate spectra (`0.7548`, `0.7474..0.7483`, `0.780238`).

### 2.3 Ballot-KL Resonance Curve (`theta_sweep_d502829`)

Sweeping $`\theta`$ on the prime cycle denominator $`D_3(21, 13) = 502{,}829`$ ($`\phi = 0`$) separates the resonant cycle-tuned peak from the free-unitary bulk $`r_{\mathrm{HS}}(\theta, 3) = \sqrt{\theta^2 + (1-\theta)^2}`$:

| $`\theta`$ | `220`-Step Power Rate / Arnoldi Est. | Bulk $`r_{\mathrm{HS}}(\theta, 3)`$ | Ballot-KL Bound | Interpretation |
| :---: | :---: | :---: | :---: | :--- |
| `0.40` | `0.732418` | `0.7211` | `0.9073` | Near bulk baseline |
| `0.50` | `0.785898` | `0.7071` | `0.9718` | Transition into ballot resonance |
| `13/21 = 0.619048` | `0.813262` (power) / `0.807969` (Arnoldi, `res = 0.04555`) | `0.7269` | `1.0000` | Peak near exact $`m/k = 13/21`$ resonance |
| `1/log2(3) = 0.630930` | `0.813284` | `0.7309` | `0.9997` | Near-identical peak at neutral Collatz slope |
| `0.72` | `0.792420` | `0.7725` | `0.9765` | Dips slightly as $`\theta`$ detunes past $`13/21`$ |
| `0.78` | `0.811489` | `0.8104` | `0.9360` | Crosses over onto rising bulk curve |
| `0.85` | `0.862450` | `0.8631` | `0.8532` | Tracks bulk $`\sqrt{\theta^2+(1-\theta)^2}`$ cleanly |

### 2.4 Estimator Diagnostics & Caveats

To avoid over-interpreting finite-iteration Krylov/power estimators on huge non-normal matrices:

- **Composite vs. Cofactor Separation (`primitive_only = true`):** All `spectrum_records` restrict to $`W_{\mathrm{prim}}(d)`$ (`gcd(z, d) = 1`), so `D3(27,17) = 5,077,565` (`= 5 * 1015513`) is **orthogonal** to the factor-`5` subspace by Theorem 4. Its lower `240`-step reading (`0.793856`) compared to `1015513` (`0.810500`) and composite `D3(23,14) = 3,605,639` (`= 79 * 45641`, `0.825395`) reflects slower 240-step finite-window convergence across non-normal $`H_d`$-subblocks on a larger primitive space with a `4`-phase grid (`conv_delta = 0.007431`), not factor-`5` mode contamination.
- **Transient Window Inflation vs. Arnoldi on `D3(21,13) = 502,829`:** At $`\theta = 1/\log_2 3`$, `main.rs`'s `320`-step power sweep (`max_\phi`) yields `0.806303` (`conv_delta = 0.000976`, `arnoldi_res = 0.052434`), whereas `theta_sweep_d502829`'s shorter `220`-step sweep at $`\phi = 0`$ reads `0.813284` (`+0.0070` transient excess). Likewise, at $`\theta = 13/21`$, `220`-step power gives `0.813262` while restarted Arnoldi (`m = 55, 3` restarts) gives `0.807969` with residual `0.045551` (`arnoldi est.`).
- **Residual & Window Drift Bounds Across All 69 Moduli:** For $`500 < d \le 20{,}000`$, restarted Arnoldi hits clustered-spectrum residuals up to `0.073462` (`5^6 = 15625`), `0.072808` (`11^4 = 14641`), `0.052963` (`p = 6491`), and `0.049957` (`p = 6481`), while `power_windows` reaches `conv_delta = 0.017473` on `D3(24,15) = 2,428,309` and `0.012244` on `D3(24,15)/13 = 186,793` (`<= 0.0105` elsewhere). These `~0.01–0.05` estimator uncertainties are far smaller than the `0.08–0.10` separation separating `D3(k,m)` peaks (`0.80–0.826`) from the `0.73` bulk cluster.

---

## 3. Lean 4 Pure `Init` Formalization (`formal/CollatzLab/H006Spectrum.lean`)

- **Compiled Status:** `~/.elan/bin/lake --dir formal build` succeeded (`14` jobs, `0` errors, `0` warnings).
- **Zero Forbidden Axioms:** Zero `sorry`, `axiom`, `native_decide`, `unsafe`, or `implemented_by` anywhere in `formal/CollatzLab/`.
- **Axiom Footprints (`#print axioms`):**
  - General algebraic theorems (`caWord_lt_pow`, `caWord_injective_fixed_weight`, `phase_sum_eq_caWord_rev`, `affine_shift_fixed_point_unique`, `affine_fixed_point_unique`, `gcd_mod_mul_coprime`, `step_preserves_gcd_and_coset`, `wavepacket_distinct_and_small` over all `r + n <= R, t < n, s < n`): `[propext, Quot.sound]` (zero `Classical.choice`).
  - Concrete arithmetic witnesses (`witness_h006_fixed_points`, `witness_h006_fixed_point_1909`, `witness_h006_fixed_point_502829`, `witness_h006_phase_sum`, `witness_h006_collision_free_p83` across all `16` length-`4` words mod `83`): `does not depend on any axioms` (`[]`) for the `decide` witnesses, and `[propext, Quot.sound]` for `witness_h006_fixed_point_{1909,502829}`.

---

## 4. Stage 4 Adversarial Critic Audit & Resolutions

An adversarial `pro` referee (`79d37a93-4fe4-404b-b92a-563fb5ed6202`) reviewed `HYPOTHESIS.md`, `results.md`, Python, Rust, and Lean artifacts, returning **0 BLOCKER, 6 MAJOR, 5 MINOR** findings. Every finding was resolved prior to this checkpoint:

1. **Theorem 1 Quantifier & Range (`HYPOTHESIS.md`, `results.md`):** Restated Theorem 1's implication accurately with fixed $`\varepsilon \in (0, 1)`$ for $`\lVert (M_{\theta,\phi}\big\rvert_{V_0})^n \rVert_2`$ and $`n`$-th root $`1 - O(1/\log d)`$, and fixed $`\phi \in [0, 2\pi)`$.
2. **Accurate Phase Grids, Composite Labels & Cofactor Summary (`results.md`):** Relabeled Section 2.1 as $`\max_{\phi \in \Phi_d}`$, fixed the composite label on `D3(23,14) = 3,605,639` (`= 79 * 45641`), removed the contradictory factor-`5` explanation on `primitive_only = true` (`5077565`), and accurately noted cofactor behavior (`45641` attenuates vs. `186793` / `1015513` climbing).
3. **Estimator Diagnostics & Plot Labels (`results.md`, `experiment.py`):** Documented the `220` vs `320` step transient difference on `502829`, maximum `arnoldi_res` (`0.0735`) and `conv_delta` (`0.0175`), relabeled Panel 2 `"Arnoldi est. (res=0.046)"`, and changed `theorem1_l2_curve` to emit `None` when $`a^n > d`$ (separating exact multi-step HS points from the 1-step bulk line in Panel 3).
4. **Lean Statement Fidelity (`H006Spectrum.lean`, `formal/README.md`):** Widened `wavepacket_distinct_and_small` to `r + n <= R, t < n, s < n` with explicit phase-budget consequence `2 * n * (...) < n * (2^n * a^R)`, generalized fixed-point uniqueness to arbitrary shifts `m * x + b` (`affine_shift_fixed_point_unique` for Theorem 3(2)), upgraded `witness_h006_collision_free_p83` to all `16` words (`j = 0..4`), and synced `formal/README.md` (14 jobs + accurate Module 5 descriptions).
5. **Expanded Python Unit Tests (`test_experiment.py`):** Added direct complex wavepacket $`v_0`$ tests for $`\phi \neq 0`$ and $`a \in \{3, 5\}`$, `(k+1)`-point Fourier integral verification for Theorem 2, closed HS formula + `ord_13(3) = 3` split test for Theorem 3, explicit zero cross-block matrix checks & coset `rho_max` equivalence for Theorem 4, raised dense native cross-check to $`d \le 350`$ (`22` moduli including `7^3 = 343`), validated JSON checks, and added an end-to-end `run_experiment` + PNG test.
6. **Notation, Typography & MathJax (`HYPOTHESIS.md`, `results.md`, `formal/README.md`):** Clarified `P_0, P_1` definitions and $`A_{\theta,\phi} = (M_{\theta,\phi}^{\ast}\big\rvert_{V_0})^{\mathsf{T}}`$, fixed `a^{R-1} <= a^{R-1}`, renamed Theorem 4's heading to Divisor-Stratification, fixed Theorem 1 (`\phi = 1.0 rad`) & Theorem 3 (`\phi = 1.4 rad`) labels, and wrapped all complex inline expressions in GitHub-safe `$`...`$`.

---

## 5. Reproducibility & Verification Commands Executed

```bash
cargo run --manifest-path native/Cargo.toml --release --bin h006-spectrum -- \
  --threads 8 --json research/H006_complex_cauchy_spectrum/native_results.json
# Elapsed: 248.782s (69 moduli, dense/theorem checks, theta sweep, cosets)

MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H006_complex_cauchy_spectrum/experiment.py
MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H006_complex_cauchy_spectrum/test_experiment.py -v
# Dense cross-checks (d<=350): 22, max_abs_diff=1.34e-09
# Ran 7 tests — OK (all 7 repo suites: 96 passed; Rust workspace: 29 passed; Lean 4: 14 jobs)
```

![H006 Complex Cauchy Spectrum](figures/h006_complex_cauchy_spectrum.png)
