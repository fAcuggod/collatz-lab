# H002 Results: Exact Modular Cycle Obstructions, Spectral Decay, and CRT Independence

- **Status:** `CLOSED` (PI-approved verdict; Stage 3 executed, Stage 4 Adversarial Critic audit completed & addressed)
- **Reproduction Command:**
  ```bash
  MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H002_cycle_modular_obstructions/experiment.py
  MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 -m unittest discover -s research/H002_cycle_modular_obstructions -p "test_*.py" -v
  ```
- **Test Status (post-final edit):** `8/8` tests pass in [test_experiment.py](test_experiment.py); `14/14` pass in `H001`; `44/44` core repository tests pass in `tests/`.
- **Wall-Clock Runtime:** `~3.47 s` (`track1=0.02s`, `track2+3=1.98s`, `plot=1.47s`).

---

## Executive Verdict Summary

| Sub-Track | Pre-Registered Verdict | Evidence Classification | Core Scientific Finding |
| :--- | :--- | :--- | :--- |
| **Track 1 — Trace, Cyclic & Orbit Structure** | `PROVEN` | `[PROVEN]` + `[EMPIRICAL]` | 3-way equivalence (brute force, exact $O(k \cdot m \cdot d)$ DP, affine trace) verified across all `11` test cases including negative cycle $n = -17$ ($N_0(11, 7; 139) = 11$); $k \mid N_0$ whenever $\gcd(k, m) = 1$; $H_d$-orbit invariance verified on prime and composite moduli. |
| **H002-a — Single-Prime Spectral Equidistribution** | `SUPPORTED_EMPIRICALLY` | `[EMPIRICAL]` (`m <= 41`, `k <= 120`, `p <= 3000`) | `0` dense single-prime obstructions (`dens >= 20`) across `72` evaluations; `5` sparse obstructions (`(5,3) p=5`, `(7,4) p=47`, `(8,5) p=13`, `(12,7) p=83`, `(13,8) p=233`). All `7` fixed primes decay exponentially below $`\rho_{\text{cauchy}}^k`$; `(65, 41)` gives exact $\delta \approx 1.80 \times 10^{-9}$ (`p=19`) and $5.74 \times 10^{-9}$ (`p=29`). |
| **H002-b — CRT Composite Obstructions & Independence** | `INCONCLUSIVE` | `[EMPIRICAL]` (`d <= 3000`, `31` composite pairs) | Discovered **1 genuine composite CRT obstruction** ruling out cycles in $`\mathbb{Z}_{(590)}`$: `(10, 6) mod 295` ($N_0(5) = 60$, $N_0(59) = 10$, yet $N_0(295) = 0$). Under the literal `dens >= 20` cutoff, `2` moderate-length pairs (`(20,12) d=295` and `(26,16) d=1631`) violate $\lvert R - 1 \rvert > 0.05$; for $k \ge 27$, all `26` remaining dense pairs satisfy $\lvert R - 1 \rvert \le 7.89 \times 10^{-3}$, plunging to $1.02 \times 10^{-7}$ at `(65, 41) mod 551`. |

---

## 1. Track 1 — Exact Validation & Cycle Detection (`[PROVEN]` & `[EMPIRICAL]`)

- **3-Way Cross-Check (`[EMPIRICAL]`):** Brute-force enumeration (`compute_c`), exact DP (`count_residues_mod_d`), and the affine-operator trace (`trace_zero_count_mod_d`) agree identically across `11` test cases (`7` trace-checked), with zero mismatches and exact cyclic divisibility $k \mid N_0(k, m; d)$ whenever $\gcd(k, m) = 1$.
- **Positive Cycle Detection (`[EMPIRICAL]`):** On the known negative integer cycle $n = -17$ (`k = 11, m = 7, D = -139`), DP recovers $N_0(11, 7; 139) = 11$ (divisible by $11$), proving sensitivity to genuine cycles.
- **Periodic Caveat (`[PROVEN]`):** At `(4, 2)` ($D = 7$, $\gcd(4, 2) = 2$), the two cyclic rotations of the trivial cycle `[1, 0, 1, 0]` yield $N_0(4, 2; 7) = 2$ ($4 \nmid 2$).
- **Non-Divisor Separation (`[EMPIRICAL]`):** Confirmed that `trace_zero_count_mod_d(8, 5, 5)` differs from `dp[0]`, reflecting that $F_v$ is a pure translation on $\mathbb{Z}/d\mathbb{Z}$ only when $d \mid (2^k - 3^m)$.
- **Orbit Invariance (`[EMPIRICAL]`):** $H_d = \langle 2, 3 \rangle$ cyclic orbit invariance passed exhaustively on `6` prime/composite cases (`(4,2,7)`, `(5,3,5)`, `(7,4,47)`, `(8,5,13)`, `(10,6,5)`, `(11,7,139)`) plus composite `(10, 6, 295)` in unit tests.

---

## 2. Track 2 — Single-Prime Catalog & Spectral Decay (`[EMPIRICAL]`)

Across `40` catalog pairs (`m <= 41` minimal upper pairs + CF upper convergents/semiconvergents up to `k <= 65`), `29` denominators $D = 2^k - 3^m$ were completely factored (`19` via deterministic 64-bit Miller–Rabin cofactor certification), yielding `72` prime factor evaluations $p \le 3000$.

### 2.1 Single-Prime Modular Obstructions ($N_0 = 0$)

| $(k, m)$ | Pair Kind | $p$ | Full $D$? | $\binom{k}{m}$ | Expected $E = \binom{k}{m}/p$ | Density $\frac{\binom{k}{m}}{k \cdot p}$ | Ring Excluded |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `(5, 3)` | `semiconvergent` | `5` | `True` ($D=5$) | `10` | `2.000` | `0.4000` | $`\mathbb{Z}_{(10)}`$ |
| `(7, 4)` | `minimal_upper` | `47` | `True` ($D=47$) | `35` | `0.745` | `0.1064` | $`\mathbb{Z}_{(94)}`$ |
| `(8, 5)` | `convergent` | `13` | `True` ($D=13$) | `56` | `4.308` | `0.5385` | $`\mathbb{Z}_{(26)}`$ |
| `(12, 7)` | `minimal_upper` | `83` | `False` ($D=1909$) | `792` | `9.542` | `0.7952` | $`\mathbb{Z}_{(166)}`$ |
| `(13, 8)` | `minimal_upper` | `233` | `False` ($D=1631$) | `1287` | `5.524` | `0.4249` | $`\mathbb{Z}_{(466)}`$ |

**Dense obstructions ($\binom{k}{m} / (k \cdot p) \ge 20$):** `0 / 72`.

### 2.2 Convergent & Semiconvergent Highlights (Exact Enumeration-Free DP)

| $(k, m)$ | Pair Kind | $p$ | Exact $N_0(k, m; p)$ | Total $\binom{k}{m}$ | $\delta(k, m; p)$ | Density $\frac{\binom{k}{m}}{k \cdot p}$ |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: |
| `(5, 3)` | `semiconvergent` | `5` | `0` | `10` | `1.000` | `0.400` |
| `(8, 5)` | `convergent` | `13` | `0` | `56` | `1.000` | `0.538` |
| `(27, 17)` | `semiconvergent` | `5` | `1,656,369` | `8,436,285` | `1.831e-02` | `6.249e+04` |
| `(27, 17)` | `semiconvergent` | `71` | `115,020` | `8,436,285` | `3.199e-02` | `4.401e+03` |
| `(65, 41)` | `convergent` | `19` | `20,914,238,544,634,630` | `397,370,533,061,665,800` | `1.796e-09` | `3.218e+14` |
| `(65, 41)` | `convergent` | `29` | `13,702,432,253,220,555` | `397,370,533,061,665,800` | `5.742e-09` | `2.108e+14` |

### 2.3 Fixed-Prime Spectral Decay vs. Complex-Saddle Cauchy Bound ($k \le 120$)

| Prime $p$ | Lattice Points | Empirical $\hat{\rho}$ ($k \ge 20$) | Real Saddle $`\rho_{\text{saddle}}`$ ($\phi = 0$) | Cauchy Contour $`\rho_{\text{cauchy}}`$ |
| :---: | :---: | :---: | :---: | :---: |
| `5` | `73` | `0.8257` | `0.8359` | `0.8359` |
| `7` | `49` | `0.6980` | `0.7026` | `0.7166` |
| `11` | `29` | `0.6862` | `0.6986` | `0.7097` |
| `13` | `29` | `0.7306` | `0.6969` | `0.7702` |
| `19` | `17` | `0.7387` | `0.7732` | `0.7732` |
| `23` | `25` | `0.7385` | `0.7473` | `0.7511` |
| `29` | `10` | `0.7031` | `0.7535` | `0.7535` |

**Key Spectral Finding:** For $p = 13$, the real saddle point at $\phi = 0$ ($`\rho_{\text{saddle}} = 0.6969`$) **underestimates** the empirical decay rate ($\hat{\rho} = 0.7306$), confirmed along the exact fixed-slope ray $(8t, 5t)$ up to $k = 160$ where $\delta^{1/k} = 0.7342 > 0.6969$. Off-axis complex saddle points on $|z| = z_0$ ($`\rho_{\text{cauchy}} = 0.7702`$) govern the true decay envelope for all `7` primes.

---

## 3. Track 3 — Composite CRT Obstructions & Prime Independence (`[EMPIRICAL]`)

Across `31` square-free composite pairs $d = p_1 p_2 \le 3000$:

- **Genuine Composite CRT Obstruction (`1` discovered):**
  - `(10, 6)` ($D = 5 \times 59 = 295$, `fullD = True`): $N_0(5) = 60 > 0$ and $N_0(59) = 10 > 0$, yet **$N_0(295) = 0$** (`R = 0`), yielding a purely modular proof that no cycle of shape `(10, 6)` exists in $`\mathbb{Z}_{(590)}`$.
- **Single-Prime Inherited Obstructions (`2`):** `(12, 7)` ($d = 23 \times 83 = 1909$) and `(13, 8)` ($d = 7 \times 233 = 1631$).
- **Selected Surviving Composite Pairs (`28` total):**

| $(k, m)$ | $d = p_1 \cdot p_2$ | $N_0(p_1)$ | $N_0(p_2)$ | $N_0(p_1 p_2)$ | Exact Ratio $R$ (`float`) | $\lvert R - 1 \rvert$ | Density |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `(20, 12)` | `5 * 59 = 295` | `26,700` | `2,190` | `500` | `1.077164` | `7.716e-02` | `21.35` |
| `(26, 16)` | `7 * 233 = 1631` | `759,031` | `22,308` | `3,536` | `1.109248` | `1.092e-01` | `125.3` |
| `(27, 17)` | `5 * 71 = 355` | `1,656,369` | `115,020` | `22,761` | `1.007888` | `7.888e-03` | `880.2` |
| `(31, 19)` | `19 * 23 = 437` | `7,427,662` | `6,141,627` | `323,857` | `1.001862` | `1.862e-03` | `1.042e+04` |
| `(40, 25)` | `13 * 191 = 2483` | `3,094,395,360` | `210,665,016` | `16,205,720` | `1.000000` | `2.595e-07` | `4.050e+05` |
| `(61, 38)` | `7 * 17 = 119` | `5,362,801,792,539,860` | `2,208,212,492,442,174` | `315,458,925,895,099` | `1.000000` | `4.460e-09` | `5.171e+12` |
| `(65, 41)` | `19 * 29 = 551` | `20,914,238,544,634,630` | `13,702,432,253,220,555` | `721,180,570,050,785` | `1.000000` | `1.020e-07` | `1.110e+13` |

**Why `H002-b` is marked `INCONCLUSIVE`:** Under the literal pre-registered cutoff $\binom{k}{m}/(k \cdot d) \ge 20$, two moderate-length pairs (`(20, 12) mod 295` and `(26, 16) mod 1631`) show $`|R - 1| \in \{0.0772, 0.1092\} > 0.05`$. This reflects that $\binom{k}{m}/(k \cdot d)$ measures combinatorial sample size rather than **spectral mixing length $k$** ($(20, 12) = 2 \cdot (10, 6)$ still retains CRT correlation at $k = 20$, and `d = 1631` has `1630` error modes at $k = 26$). For all `26` remaining dense composite pairs with $k \ge 27$, $|R - 1| \le 7.89 \times 10^{-3}$ (and `d = 295` drops to `0.0116` by `(30, 18)`).

![H002 Modular Spectrum](figures/h002_modular_spectrum.png)

---

## 4. Stage 4 Adversarial Critic Audit & Resolutions

An adversarial `pro` critic audited `HYPOTHESIS.md`, `experiment.py`, `test_experiment.py`, and all observed metrics, driving four concrete fixes:
1. **Complex off-axis saddles (`p = 13`):** Switched Panel 2's spectral reference from $`\rho_{\text{saddle}}`$ ($\phi = 0$) to $`\rho_{\text{cauchy}}`$ and added the exact-ray check `(8t, 5t)` up to $k = 160$ ($\delta^{1/k} = 0.7342 > 0.6969$).
2. **`H002-b` threshold diagnosis:** Documented why `(20, 12)` and `(26, 16)` trigger `dens >= 20` before spectral mixing completes, setting `H002-b` truthfully to `INCONCLUSIVE` rather than overclaiming `SUPPORTED_EMPIRICALLY`.
3. **Algebraic rigor fixes in `HYPOTHESIS.md`:** Restricted Track 1 proofs to $m \ge 1$ (since $3 \mid (2^k - 1)$ at $m = 0$ for even $k$), narrowed non-archimedean exclusion to $`\mathbb{Z}_{(2d)}`$ (positive rationals for $2^k > 3^m$), and clarified $H_d$-orbit vs. coset wording.
4. **Overflow/underflow & test coverage:** Replaced `_exact_rel_dev` shift logic with `math.ldexp` bit-scaling (eliminating `ZeroDivisionError` when $d \ge 2^{900}$), wired `is_prime_exact_64` into exact cofactor certification, and expanded [test_experiment.py](test_experiment.py) to cover composite orbit invariance `(10, 6, 295)`, prime powers, `m=0`/`m=k`/`d=1` edge cases, `_exact_rel_dev` huge ints, and `render_figure`.

---

## 5. Limitations & Next Steps

- **Computational ceiling on $d$:** Exact DP scales as $O(k \cdot m \cdot d)$, limiting single-process exploration here to $d \le 3000$. Ruling out larger full denominators $D$ at convergents like `(65, 41)` ($59$-bit $D$) requires meet-in-the-middle or polynomial/lattice methods rather than dense DP tables.
- **Natural Next Investigation (`H003`):** Pivot to **Front 3 — Joint Modular Sieving $\bmod\ 2^k \cdot 3^r$ with Algebraic Coalescence**, measuring the exact Pareto frontier between table size, elimination fraction, and verification speedup.

> **Native Rust Scaling Follow-up:** See [SCALING_RESULTS.md](SCALING_RESULTS.md) for the zero-dependency Rust extension scaling $N_0 = 0$ checks to $d \le 1,000,000$ (`3` new CRT obstructions including 3-way `(20, 12) d = 517,135`, plus `2` new single-prime obstructions) and exact CRT independence to $k = 96, d \le 50,000$.
