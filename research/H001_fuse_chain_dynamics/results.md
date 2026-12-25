# H001 Results: Fuse-Chain Congruence Algebra and Glide Large-Deviation Dynamics

- **Status:** `CLOSED` (PI-approved verdict; Stage 3 executed, Stage 4 Adversarial Critic audit completed & addressed)
- **Reproduction Command:**
  ```bash
  MPLCONFIGDIR=/tmp/matplotlib PYTHONPATH=src python3 research/H001_fuse_chain_dynamics/experiment.py
  PYTHONPATH=src python3 -m unittest discover -s research/H001_fuse_chain_dynamics -p "test_*.py" -v
  ```
- **Test Status (post-final edit):** `14/14` tests pass in [test_experiment.py](test_experiment.py); `44/44` core repository tests pass in `tests/`.
- **Wall-Clock Runtime:** `~4.24 s` (`--no-plot`) / `~5.69 s` (with PNG rendering).

---

## Executive Verdict Summary

| Sub-Track | Pre-Registered Verdict | Evidence Classification | Core Scientific Finding |
| :--- | :--- | :--- | :--- |
| **Track 1 — Fuse-Chain Lemma** | `PROVEN` | `[PROVEN]` + `[EMPIRICAL]` ($B \le 16$) | Exact bijection $`(t_1 \xrightarrow{v_1} \cdots \xrightarrow{v_{L-1}} t_L) \leftrightarrow 1^{t_1} 0^{v_1-1} \cdots 1^{t_L} 0`$ verified across all `16,384` chains (`0` failures); mod-3 witness rule verified. |
| **H001-a — Cramér Form vs. $3m+1$ Bias** | `INCONCLUSIVE` | `[EMPIRICAL]` (`odd m <= 199,999`) | Both Collatz and pure i.i.d. $`\mathbb{Z}_2`$ MC barrier walks strongly reject the *asymptotic* 1D Cramér curve due to finite-barrier survivorship truncation. Deduplicating `~53–64%` upward-merged interior states yields strong 2-sample agreement with i.i.d. $`\mathbb{Z}_2`$ MC ($p \in [0.33, 0.996]$). |
| **H001-b — Cycle-to-Cycle Independence** | `REFUTED` | `[EMPIRICAL]` (`odd m <= 199,999`) | Significant lag-1 correlations ($\lvert z \rvert > 3$) persist in `typical` (`z = -5.06`) and `peak` (`z = -6.97`, `-5.69`) even under `t_i <= bits // 2` truncation control. **Mechanism diagnosed:** identical correlations appear in pure i.i.d. $`\mathbb{Z}_2`$ MC walks via barrier conditioning and Simpson's paradox, not `3m+1` carry memory. |

---

## 1. Track 1 — Exact Congruence Algebra (`[PROVEN]` & `[EMPIRICAL]`)

- **Verified Range (`[EMPIRICAL]`):** Every Syracuse fuse chain with Terras bit-length $2 \le B \le 16$ (`16,384` chains total) was enumerated and verified via `syracuse_transition` and `trailing_ones`.
- **Failures:** `0 / 16,384`.
- **Mod-3 Symmetry (`[EMPIRICAL]`):** Across the `16,384` minimal residues $r(w) \bmod 2^B$, residues mod $3$ distribute nearly uniformly (`{0: 5467, 1: 5488, 2: 5429}`). Every chain with $3 \mid r(w)$ was verified to take $r(w) + 2^B$ as its minimal positive non-multiple-of-3 witness.
- **Canonical Witness Check (`[PROVEN]`):** `FuseChain((2, 5), (2,))` (`27 -> 41 -> 31 -> ...`) yields $w = (1, 1, 0, 1, 1, 1, 1, 1, 0)$ ($B = 9$), $r(w) = 27 \pmod{512}$ ($3 \mid 27$), and minimal non-multiple-of-3 witness `539` (`539 % 3 == 2`). Omitting the final `0` yields $27 \pmod{256}$, admitting $283$ which extends $t_2$ to $6$.

---

## 2. Track 2 — Glide Decomposition & Large-Deviation Comparison (`[EMPIRICAL]`)

**Domain:** All `99,999` odd integers $`m \in [3, 199\,999]`$ (`49,999` drop in 1 step with $m \equiv 1 \pmod 4$; `50,000` have $m \equiv 3 \pmod 4$; `13,997` have $\ge 3$ cycles and thus non-empty `regenerated_interior` $i \ge 2$).

### 2.1 Primary Sample: Regenerated Interior Cycles ($i \ge 2$, excluding exit cycle)

**Note:** `chi2_t` and `chi2_u` compare each cohort against the 1-parameter asymptotic Cramér geometric pair $(p_t(\lambda^{\ast}), p_u(\lambda^{\ast}))$ with conservative `fitted_params=1` df deduction.

| Cohort | $`N_{\text{orb}} / N_{\text{cohort}}`$ | $`N_{\text{cyc}}`$ | $E[t] \pm \text{SE}$ | $E[u] \pm \text{SE}$ | $\lambda^{\ast}$ | $\chi^2_t\ (p)$ | $\chi^2_u\ (p)$ | $`r(t_i, t_{i+1})\ (z)`$ | $`r(u_i, t_{i+1})\ (z)`$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `typical` | `13997 / 13997` | `45339` | `2.3255 ± 0.0074` | `1.4259 ± 0.0035` | `0.3341` | `1129.27 (2.2e-230)` | `919.12 (3.6e-194)` | `-0.031 (-5.5)` | `+0.016 (+2.8)` |
| `glide_top1pct` | `999 / 999` | `11874` | `2.5743 ± 0.0174` | `1.5389 ± 0.0080` | `0.3487` | `69.44 (1.0e-09)` | `26.83 (1.6e-04)` | `-0.008 (-0.8)` | `+0.002 (+0.2)` |
| `glide_top01pct` | `99 / 99` | `2075` | `2.5696 ± 0.0455` | `1.5475 ± 0.0201` | `0.3437` | `42.58 (5.9e-06)` | `4.99 (2.9e-01)` | `-0.064 (-2.9)` | `-0.024 (-1.1)` |
| `peak_top1pct` | `989 / 999` | `9450` | `2.6933 ± 0.0219` | `1.6325 ± 0.0101` | `0.3380` | `143.71 (3.8e-24)` | `93.37 (6.0e-18)` | `+0.015 (+1.4)` | `-0.072 (-6.6)` |
| `peak_top01pct` | `99 / 99` | `1379` | `2.8571 ± 0.0647` | `1.7172 ± 0.0289` | `0.3430` | `87.39 (5.4e-15)` | `53.21 (7.7e-11)` | `+0.051 (+1.8)` | `-0.146 (-5.2)` |
| `mc_typical` | `55824 / 55824` | `183399` | `2.3205 ± 0.0037` | `1.4244 ± 0.0017` | `0.3335` | `4626.01 (<1e-300)` | `3822.53 (<1e-300)` | `-0.053 (-18.9)` | `+0.012 (+4.4)` |
| `mc_glide_top1pct` | `4000 / 4000` | `49717` | `2.5597 ± 0.0084` | `1.5275 ± 0.0039` | `0.3500` | `218.41 (1.5e-37)` | `68.65 (2.8e-12)` | `-0.044 (-9.5)` | `-0.004 (-0.9)` |
| `mc_glide_top01pct` | `400 / 400` | `9210` | `2.5992 ± 0.0204` | `1.5479 ± 0.0093` | `0.3512` | `21.05 (7.2e-02)` | `11.68 (7.0e-02)` | `-0.022 (-2.0)` | `+0.003 (+0.3)` |
| `mc_peak_top1pct` | `3968 / 4000` | `39589` | `2.6637 ± 0.0105` | `1.6152 ± 0.0049` | `0.3380` | `265.84 (2.9e-47)` | `225.24 (5.1e-45)` | `-0.026 (-5.0)` | `-0.059 (-11.0)` |
| `mc_peak_top01pct` | `400 / 400` | `6653` | `2.7657 ± 0.0281` | `1.6580 ± 0.0131` | `0.3455` | `105.57 (4.5e-17)` | `121.30 (1.7e-24)` | `+0.024 (+1.9)` | `-0.075 (-5.9)` |

### 2.2 Bit-Length Stratification (`M3` Finite-Bit Ceiling Check)

Across bit-length bands of `typical` Collatz orbits (`regenerated_interior`), means and drift remain virtually invariant:
- `10–13 bits` (`538` orbits, `1706` cycles): `E[t] = 2.3095 ± 0.0378`, `E[u] = 1.4144 ± 0.0181`, $\lambda^{\ast} = 0.3351$
- `14–15 bits` (`1715` orbits, `5486` cycles): `E[t] = 2.3301 ± 0.0214`, `E[u] = 1.4280 ± 0.0099`, $\lambda^{\ast} = 0.3344$
- `16–17 bits` (`6874` orbits, `22228` cycles): `E[t] = 2.3262 ± 0.0107`, `E[u] = 1.4286 ± 0.0050`, $\lambda^{\ast} = 0.3331$
- `18 bits` (`4832` orbits, `15761` cycles): `E[t] = 2.3229 ± 0.0126`, `E[u] = 1.4222 ± 0.0060`, $\lambda^{\ast} = 0.3351$

### 2.3 Upward Orbit-Merging Deduplication & 2-Sample Collatz vs. Finite-MC Comparison

Because upward Collatz steps (`3m+1` climbs) can merge into larger starting integers within `[3, 199,999]` before exiting their glides (e.g., `37503 -> 56255 -> 84383 -> 126575`), raw cohort counts contain `52.8%–63.8%` shared interior cycles. Deduplicating by exact starting integer `x` of each cycle eliminates pseudoreplication and reveals **complete statistical compatibility** with pure i.i.d. $`\mathbb{Z}_2`$ barrier walks:

| Cohort | Raw Cycles | Unique Cycles | Shared % | Unique $E[t] \pm \text{SE}$ | Unique $E[u] \pm \text{SE}$ | Dedup vs. MC $\chi^2_t\ (\text{df}, p)$ | Dedup vs. MC $\chi^2_u\ (\text{df}, p)$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `typical` | `45339` | `18230` | `59.8%` | `2.3536 ± 0.0118` | `1.4145 ± 0.0055` | `11.93 (12, 0.451)` | `3.62 (6, 0.727)` |
| `glide_top1pct` | `11874` | `4298` | `63.8%` | `2.6177 ± 0.0298` | `1.5368 ± 0.0134` | `11.36 (11, 0.414)` | `1.10 (5, 0.954)` |
| `glide_top01pct` | `2075` | `915` | `55.9%` | `2.6317 ± 0.0664` | `1.5607 ± 0.0306` | `1.68 (9, 0.996)` | `3.38 (4, 0.497)` |
| `peak_top1pct` | `9450` | `3584` | `62.1%` | `2.7561 ± 0.0364` | `1.6264 ± 0.0164` | `11.48 (12, 0.489)` | `0.60 (6, 0.996)` |
| `peak_top01pct` | `1379` | `651` | `52.8%` | `2.8464 ± 0.0954` | `1.6882 ± 0.0405` | `11.31 (10, 0.334)` | `5.29 (5, 0.382)` |

### 2.4 Correlation Diagnostics, Finite-Bit Control & Simpson's Paradox

- **Truncated-Safe Control ($t_i \le \lfloor \text{bits}/2 \rfloor$):**
  - `typical` (`31,008` pairs): $`r(t_i, t_{i+1}) = -0.0287`$ ($z = -5.06$), $r(t_i, u_i) = +0.1647$ ($z = +34.97$).
  - `glide_top1pct` (`10,683` pairs): $`r(t_i, t_{i+1}) = +0.0022`$ ($z = +0.23$), $`r(u_i, t_{i+1}) = -0.0017`$ ($z = -0.18$), $r(t_i, u_i) = +0.0804$ ($z = +8.71$).
  - `peak_top1pct` (`8,212` pairs): $`r(t_i, t_{i+1}) = +0.0467`$ ($z = +4.23$), $`r(u_i, t_{i+1}) = -0.0769`$ ($z = -6.97$).
  - `peak_top01pct` (`1,228` pairs): $`r(u_i, t_{i+1}) = -0.1625`$ ($z = -5.69$).
- **Berkson Survivorship Coupling:** Conditioning on `len(cycles) >= 3` and excluding the exit cycle forces surviving interior cycles to survive above $m$: a large $u_i$ survives iff $t_i$ is also large, inducing $r(t_i, u_i) \approx +0.165$ in `typical` Collatz and $+0.169$ in pure i.i.d. $`\mathbb{Z}_2`$ MC.
- **Simpson's Paradox in `peak_top1pct`:** Splitting regenerated interior pairs around `peak_cycle_idx` turns the pooled negative correlation $`r(u_i, t_{i+1}) = -0.072`$ ($z = -6.6$) into **positive** correlations inside both regimes:
  - `pre_peak` (`3,493` pairs): $`r(u_i, t_{i+1}) = +0.0596`$ ($z = +3.52$)
  - `post_peak` (`4,968` pairs): $`r(u_i, t_{i+1}) = +0.0799`$ ($z = +5.63$)

### 2.5 Secondary Slices & Strict Records (`odd m <= 199,999`)

- **Initial vs. Exit Bias (quantified):** In `typical` (`13,997` orbits), `initial_cycle` averages `E[t] = 3.8815, E[u] = 1.1674` (drift `+1.1032`) while `exit_cycle` averages `E[t] = 1.4895, E[u] = 3.2088` (drift `-2.3375`). In `peak_top1pct`, `initial_cycle` reaches `E[t] = 5.6577`.
- **Top Strict Syracuse Glide Records:** `27` (`37` steps, `15` cycles), `703` (`51` steps), `10087` (`66` steps), `35655` (`85` steps, `32` cycles, odd peak/m `384.83`).
- **Top Strict Odd Peak/m Records:** `26623` (`1331.66x`), `60975` (`3243.29x`), `77671` (`6741.36x`), `113383` (`7297.13x`), `159487` (`35953.56x = 5734125917 / 159487`).

![H001 Fuse Dynamics vs Cramér](figures/h001_fuse_vs_cramer.png)

---

## 3. Stage 4 Adversarial Critic Audit & Resolutions

An adversarial `pro` critic reviewed `HYPOTHESIS.md`, `experiment.py`, `test_experiment.py`, and all observed metrics, surfacing four structural points:
1. **Upward orbit-merging pseudoreplication (~60% shared states):** Fixed by implementing `deduplicate_regenerated_interior` and 2-sample `two_sample_chi2` against the MC control, showing `p in [0.33, 0.996]` across all 5 cohorts after deduplication.
2. **GOF `df` & independence flaw:** Fixed `gof_t_cramer` / `gof_u_cramer` to deduct `fitted_params=1` and removed `joint_chi2_cramer` (which falsely assumed $t \perp u$ despite Berkson coupling).
3. **Simpson's paradox & survivorship bias:** Added `pre_post_peak_correlations` and `total_cohort_orbits` tracking (`989/999` in `peak_top1pct`, revealing the 10 giant-initial-fuse orbits with `<= 2` cycles).
4. **Track 1 minimality & test coverage:** Added explicit minimality verification in `run_track1_verification`, clarified `glide_peak` as the odd Syracuse peak in `HYPOTHESIS.md`, and expanded [test_experiment.py](test_experiment.py) from `11` to `14` passing tests covering `run_mc_barrier_control`, `analyze_slice`, `two_sample_chi2`, `deduplicate_regenerated_interior`, `truncate_to_half_bits`, and `run_full_experiment`.

---

## 4. Limitations & Next Steps (`H002` Candidates)

- **Stopping-condition gap in MC:** The MC control uses multiplicative stopping $3^M < 2^K$ (omitting $+1$ affine terms $C > 0$ and the 18-bit ceiling). Future work at larger $b$-bit bands (e.g. $`b \in \{32, 48, 64\}`$ via random sampling) eliminates upward orbit merging (`shared_fraction -> 0`) and $+1/m$ effects simultaneously.
- **Natural follow-ups:** Pivoting to **Front 1** (exact modular DP for $C(v) \bmod p$ around $\log_2 3$ convergents) or **Front 3** (joint `mod 2^k * 3^r` coalescent sieving) avoids small-integer upward-merging overlap altogether.
