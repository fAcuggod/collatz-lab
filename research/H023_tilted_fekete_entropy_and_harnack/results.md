# Results — H023: Unconditional Tilted Fekete Entropy Rate, Pointwise `M1` Deficit Decay (`delta_n -> 0`), and Log-Fiber Harnack Good-Set Crossover

**Verdict:**
- **Track 1 (Lean 4 + `Mathlib4 v4.37.1`):** **`PROVEN`** (`2` self-contained modules, `4,637` lines, `38` public theorems + `54` public lemmas = `92` public proved theorems/lemmas + `7` private lemmas + `19` public / `1` private defs, `6,491` Lake jobs, `0` errors, `0` warnings, `0` `sorry`, `92/92` `#print axioms` strictly inside `{propext, Classical.choice, Quot.sound}`, zero external Tier-0 dependencies).
- **Track 2 (`H023-a` Exact Oracle & Parity):** **`SUPPORTED_EMPIRICALLY`** (`10/10` non-circular unit tests passing, zero-discrepancy (`0/1`) exact `Fraction` checks on `ESC`, disintegration, and Harnack; FFT vs. exact `Fraction` parity `8.674e-18`; `0` monotonicity violations in $`\delta_{n+1} \le \delta_n`$ across all `9` trajectories).
- **Track 2 (`H023-b` Habit 1 Sub-Exponential Cold-Arc Probe):** **`INCONCLUSIVE`** overall for the asymptotic $`\delta \to 0^+`$ regime (empirically supportive at moderate decay $`\delta \in \{0.25, 0.50\}`$ where $`L_n^\ast(e^{-\delta n})`$ stays small at `1`--`4` for $`q = 5`$, `3`--`7` for $`q = 7`$, and `2`--`3` for $`q = 11`$ vs. rising to `6`--`18` for $`q = 5`$, `45`--`81` for $`q = 7`$, and `49`--`96` for $`q = 11`$ in the dark band $`\rho = 0.5`$, while small $`\delta = 0.10`$ at finite depth $`n_{\mathrm{gap}} \le 8`$ still overlaps the fixed threshold $`\tau \approx 0.45`$ and cannot yet distinguish $`o(n)`$ from small linear growth).

---

## 1. Exact Python Oracle & Unit-Test Verification (`H023-a`)

Reproduced via `python3 research/H023_tilted_fekete_entropy_and_harnack/experiment.py` and `python3 -m unittest -q research/H023_tilted_fekete_entropy_and_harnack/test_experiment.py` (`10/10` tests OK; machine-readable output in [results_summary.json](results_summary.json)):

| Verification Check | Scope | Observed Discrepancy / Metric | Status |
| :--- | :--- | :--- | :--- |
| **Fixed-sum $`q`$-adic `ESC` injectivity** | $`q \in \{3, 5, 7\}`$, `12` `(L, S)` pairs | `12/12` exact integer & mod $`q^K`$ injective; `12/12` $`N_q(u) < 2^{S+L} q^L`$ | `[PROVEN]` / Exact |
| **Fixed-sum affine disintegration** | $`q = 5, L = 2, m = 2, S \in \{0 \dots 5\}`$ | `0` mismatches across all `(word, y0)` pairs | `[PROVEN]` / Exact |
| **Discrete Harnack & arc-to-point bound (`Fraction`)** | `(5, 2, 1/3)`, `(5, 3, 1/3)`, `(7, 2, 1/4)` | Diff-identity err `0`; `0` Harnack & `0` arc violations; exact $`c = q\rho(1-\rho)^{d_q-1}`$ | `[PROVEN]` / Exact |
| **FFT vs. exact `Fraction` oracle parity** | $`q = 5, n = 3, \rho = 1/3`$ (`125` states) | Max absolute diff `8.674e-18` | Exact parity |
| **Monotone `M1` deficit $`\delta_{n+1} \le \delta_n`$** | All `9` trajectories (`q = 3, 5, 7, 11`, supercritical & dark band) | Max violation `0.00e+00` | `[PROVEN]` / Exact |
| **Prime-digit convolution strict gap (`Z/qZ`)** | $`q \in \{3, 5, 7\}`$ | Strict entropy gain `0.0500`--`0.0577` nats | `[PROVEN]` / Exact |

---

## 2. Quantitative Tables (`H023-a` & `H023-b`)

Exact critical and entropy-phase constants (`rho_H(q)` solving $`H(\mathrm{Geom}(\rho)) = \log q`$):
- $`q = 5`$: $`\rho_{\mathrm{crit}} = 0.363125`$, $`\rho_H = 0.423346`$
- $`q = 7`$: $`\rho_{\mathrm{crit}} = 0.228093`$, $`\rho_H = 0.323481`$
- $`q = 11`$: $`\rho_{\mathrm{crit}} = 0.126943`$, $`\rho_H = 0.219444`$

| Regime | Depth $N$ ($`n_{\mathrm{gap}} = N - 1`$) | Exact Limit $`\max(0, \log q - H)`$ | $`\delta_0 \to \delta_{N-1}`$ | $`\mathcal{D}_N / N`$ | $`\mu_N(G_N(0.25))`$ (KL LB) | $`L^\ast(0.5)`$ (vs. i.i.d.) | $`L^\ast(e^{-0.10 n})`$ | $`L^\ast(e^{-0.25 n})`$ | $`L^\ast(e^{-0.50 n})`$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`q = 5`, `0.85 * rho_crit`** | `9` (`8`) | `0.000000` | `0.303638` → `0.016497` | `0.074063` | `0.78860` (`0.21873`) | `8` (`0.520x`) | `6` | `3` | `1` |
| **`q = 5`, `rho_crit`** | `9` (`8`) | `0.000000` | `0.340242` → `0.050614` | `0.115973` | `0.74097` (`0.14348`) | `12` (`0.551x`) | `12` | `4` | `2` |
| **`q = 5`, `rho = 0.5` (dark)** | `9` (`8`) | `0.223144` | `0.472521` → `0.263317` | `0.312631` | `0.39946` (`0.01984`) | `41` (`0.694x`) | `34` | `18` | `6` |
| **`q = 7`, `0.85 * rho_crit`** | `7` (`6`) | `0.000000` | `0.862603` → `0.015113` | `0.174950` | `0.42607` (`0.09816`) | `7` (`0.284x`) | `10` | `6` | `3` |
| **`q = 7`, `rho_crit`** | `7` (`6`) | `0.000000` | `0.869271` → `0.035793` | `0.205558` | `0.40594` (`0.07574`) | `14` (`0.483x`) | `15` | `7` | `4` |
| **`q = 7`, `rho = 0.5` (dark)** | `7` (`6`) | `0.559616` | `0.990210` → `0.573571` | `0.667005` | `0.09424` (`0.00152`) | `95` (`0.695x`) | `97` | `81` | `45` |
| **`q = 11`, `rho_crit`** | `5` (`4`) | `0.000000` | `0.167958` → `0.017319` | `0.063254` | `0.83914` (`0.24299`) | `4` (`0.545x`) | `7` | `3` | `2` |
| **`q = 11`, `rho = 0.5` (dark)** | `5` (`4`) | `1.011601` | `1.019354` → `1.012178` | `1.014624` | `0.07007` (`0.00031`) | `111` (`0.835x`) | `111` | `96` | `49` |
| **`q = 3`, `rho = 0.5` (ref.)** | `12` (`11`) | `0.000000` | `0.462098` → `0.018319` | `0.091735` | `0.66667` (`0.15138`) | `8` (`0.383x`) | `5` | `2` | `1` |

**Key empirical observation (`H023-b`):** Across every supercritical sweep, cold sites in `expToLift` order are anti-clustered relative to i.i.d. randomness (`0.284x`--`0.551x` of the i.i.d. longest-run scale at $`\tau = 0.5`$), and decaying-threshold gaps $`L^\ast(e^{-0.50 n})`$ stay within `0`--`1` of the exact non-Wieferich mod $`q`$ max dead-leaf run (`1` for $`q = 5, 11`$ and `3` for $`q = 7`$, yielding `1`--`2` for $`q = 5`$, `3`--`4` for $`q = 7`$, and `2` for $`q = 11`$) while growing to `6` ($`q = 5`$), `45` ($`q = 7`$), and `49` ($`q = 11`$) in the dark band $`\rho = 0.5`$ (note that in `q = 11, rho = 0.5`, the extreme-tail `min_base_D` reaches $`1.58 \times 10^{-11}`$, near float64 roundoff for $`p_W`$, whereas all gap thresholds $`\tau \ge e^{-0.50 \times 4} \approx 0.135`$ sit orders of magnitude above roundoff). Because $`e^{-0.10 \times 8} \approx 0.45`$ remains near the fixed threshold at $`n_{\mathrm{gap}} = 8`$, the asymptotic $`\delta \to 0^+`$ regime stays honestly tagged `INCONCLUSIVE`.

---

## 3. Summary Figure

![H023 Unconditional Tilted Fekete Entropy Rate, Pointwise Deficit Decay, and Front A Cold-Arc Crossover](figures/fig1_h023_tilted_entropy_and_harnack.png)

---

## 4. Machine-Checked Lean 4 Summary (`formal_mathlib/CollatzAnalytic/`)

Both new modules compile cleanly under `Lean v4.37.1` + `Mathlib4 v4.37.1` (`lake --dir formal_mathlib build CollatzAnalytic`: `6,491` jobs, `0` errors, `0` warnings, `0` `sorry`, `0` forbidden tokens, `92/92` public theorems/lemmas audited via `#print axioms` strictly inside `{propext, Classical.choice, Quot.sound}`):

1. **[H023FixedSumESCAndHarnack.lean](../../formal_mathlib/CollatzAnalytic/H023FixedSumESCAndHarnack.lean)** (`2,184` lines; `26` public theorems + `25` public lemmas = `51` public / `5` private, `9` public / `1` private defs):
   - **Pillar 1A:** `ringKL_succ_sub_antitone` ($`\delta_{n+1} \le \delta_n`$), `shannonEntropy_piFinTilted_increment_mono`, `tendsto_ringKL_step_deficit_eq_fekete`, `shannonEntropy_piFinTilted_le_mul_geomEntropy`, `max_sub_geomEntropy_le_inv_mul_ringKL`.
   - **Pillar 1B:** `syrWordNum_injective_of_same_sum`, `syrWordNum_mod_injective_of_le` (exact fixed-sum $`q`$-adic `ESC`), `hasSum_fixedSumWordLaw`, `negBinProb_typical_ge`, `negBinEntropy_le`, `exists_binomial_entropy_rate_uniform`.
   - **Pillar 3:** `logConvProb_harnack_le` (zero wrap-around error), `min_logConvProb_arc_lower_bound` (exact constant $`q\rho(1-\rho)^{d_q - 1}`$), `goodSet_haar_ge_of_ringKL`.
2. **[H023TiltedEntropyDimension.lean](../../formal_mathlib/CollatzAnalytic/H023TiltedEntropyDimension.lean)** (`2,453` lines; `12` public theorems + `29` public lemmas = `41` public / `2` private, `10` public defs):
   - **Pillar 2A--2B:** `prime_conv_shannonH_gap` (compactness + strict concavity on prime $`\mathbb{Z}/q\mathbb{Z}`$), `multiscale_zero_carry_conv_entropy_ge`, `multiscale_linear_entropy_boost`, `fixedSum_disintegration_entropy_ge`.
   - **Pillar 2C (Master Theorems & Corollaries):** `tendsto_inv_mul_ringKL_eq_max`, `tendsto_ringKL_step_deficit_eq_max`, `tendsto_entropy_dim_tilted_eq_min`, `tendsto_condEntropy_deficit_zero_supercritical`, `tendsto_condEntropy_deficit_zero_rhoCrit`, and `typical_coldPoint_exclusion_supercritical`.
