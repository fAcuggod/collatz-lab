# Collatz Lab — Pure Lean 4 Formal Verification (`H003`, `H005–H012`)

**Status:** `ACTIVE` (`H003`, `H005–H012` algebraic cores verified; pure Lean 4 under [Workflow v2](../research/WORKFLOW.md))
**Toolchain:** `leanprover/lean4:v4.36.0` (installed via `elan`, **pure `Init` only — zero Mathlib**, zero third-party packages)
**Axiom Guarantee:** Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`.

---

## 1. Overview & Motivation

This standalone Lean 4 package (`formal/`) machine-checks the algebraic cores of **Hypothesis `H003` (Joint Modular Sieving `mod 2^k * 3^r` with Algebraic Coalescence)**, **`H005` (Spectral Modular Survival)**, **`H006` (Complex Cauchy Spectrum on $`V_0`$)**, **`H007` (Two-Scale $`A_{SS}`$ Nilpotency & Smooth-Anchor Cancellation)**, **`H008` (Loose Ballot-Bridge Construction & Pure `Nat` Raney Lower Bound)**, **`H009` (Multi-Bridge Closure, Universal Tent Quasimode No-Go & Graded Gauge Laws)**, and **`H010` (3-Adic Spine-Folded Syracuse Transfer, `r`-Step Nilpotency, $`L^2`$ Growth & Mod-9 Anti-Correlation)**, and **`H011` (Inverse-Word Split, Automatic Positivity, `2`/`3`-Adic Duality, `a = 1` Primitivity & Finite `H010` Bridge)** inside Lean's minimal kernel (`Init` only). Rather than relying solely on empirical assertions in Python or Rust, every soundness step connecting forward Terras iteration, backward inverse trees, congruence-class invariance, Perron–Frobenius contraction envelopes, Cauchy phase-sum identities, affine fixed-point uniqueness, wavepacket non-wrapping bounds, $`A_{SS}`$ nilpotency bounds, split-word smooth-anchor cancellation, loose ballot-diamond phase budgets, bridge disjointness without `0`-step shortcuts, Raney cyclic counting, universal tent quasimode norm/difference sums, dyadic bridge-shadow coupling, $`\pi`$ flip parity, mirror symmetry, graded $`\phi`$ gauge invariance, linear cylinder injectivity radius, spine odometer periodicity, finite cleared-denominator transfer nilpotency, cleared $`L^2`$ cross-term growth, and mod-`9` dead-shadow anti-correlation is checked directly by Lean's type theory kernel.

### Directory Layout

```text
formal/
├── lean-toolchain               # leanprover/lean4:v4.36.0
├── lakefile.toml                # pure Lean 4 library target CollatzLab
├── CollatzLab.lean              # umbrella module exporting Basic, H003Soundness, H003Plateau, H005Spectral, H006Spectrum, H007Resonance, H008BallotBridge, H009MultiBridge, H010SpineTransfer, H011InverseDuality, H012GeneralizedAffine
└── CollatzLab/
    ├── Basic.lean               # Terras map T, T_iter, U0/U1 inverses, ValidWord, coalescence
    ├── H003Soundness.lean       # Congruence invariance, cutoff/slope-1 lemmas, end-to-end sieve soundness
    ├── H003Plateau.lean         # aMaxPre, MinimalContractPre, CoveredByPre residue-set Plateau Theorem & decide witnesses
    ├── H005Spectral.lean        # H005 2-adic escape, telescoping contraction, binomial mode inequality & PF witnesses
    ├── H006Spectrum.lean        # H006 caWord bounds/injectivity, Theorem 2 phase sum, Theorem 3/4 cores & decide witnesses
    ├── H007Resonance.lean       # H007 balLift/A_SS nilpotency core (Theorem 1), split-word anchor cancellation (Theorem 3) & witnesses
    ├── H008BallotBridge.lean    # H008 loose denominator bounds, ballot diamond budget, bridge disjointness, Raney bound & witnesses
    ├── H009MultiBridge.lean     # H009 tent quasimode norm/diff sums, box injectivity, bridge shadow, pi-flip, mirror, gauge, radius & witnesses
    ├── H010SpineTransfer.lean   # H010 spine odometer, c0 inverse identities, K_r nilpotency, stationary laws, L^2 identity, mod-9 anti-correlation & witnesses
    ├── H011InverseDuality.lean  # H011 inverse words, automatic positivity, 2/3-adic duality, a=1 primitivity, finite H010 bridge & witnesses
    └── H012GeneralizedAffine.lean # H012 generalized (q,c) spine odometer, c-conjugacy, q/3 L^2 identity, sharp c<=q-2 positivity, cycle sign-dichotomy & mod 9/25/49 witnesses
```

---

## 2. Verified Theorem Catalog (`#print axioms`)

Every theorem below compiles cleanly with **zero warnings** and **zero errors** (`cd formal && lake build`, `26` jobs). Running `#print axioms` confirms that concrete kernel witnesses use **no axioms at all**, while general universally quantified theorems depend strictly on Lean's built-in constructive/classical kernel foundations (`propext`, `Classical.choice`, `Quot.sound` — with `H008`, `H009`, `H010`, `H011`, and `H012` entirely free of `Classical.choice`).

### Module 1 — `CollatzLab.Basic`

| Symbol | Mathematical Content (`[PROVEN]`) | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `T`, `T_iter`, `T_pos`, `T_iter_pos` | Accelerated Terras map $`T(n)`$ preserving $`n \ge 1`$ under `k`-fold iteration | Kernel definition (`[propext]` for pos) |
| `reachesOne_of_coalescence` | If $`T^j(n) = T^L(m)`$ and $m$ reaches $`1`$, then $n$ reaches $`1`$ (covering $`L \le s`$ and $`s < L`$ via $`\{1, 2\}`$) | Standard kernel |
| `T_U0`, `T_U1`, `U1_pos_lt` | Inverse step correctness $`T(U_0(y)) = y`$, $`T(U_1(y)) = y`$, and $`1 \le U_1(y) < y`$ when $`y \equiv 2 \pmod{3}`$ | Standard kernel |
| `T_iter_applyWord`, `applyWord_pos` | Applying any valid inverse word $w$ of length $L$ satisfies $`T^L(\mathrm{applyWord}(w, y)) = y`$ and positivity | Standard kernel |

### Module 2 — `CollatzLab.H003Soundness`

| Symbol | Mathematical Content (`[PROVEN]`) | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `strong_induction_sieve` | Eliminating every $`n > \mathrm{thr}`$ via $`1 \le n' < n`$ with $`T^j(n) = T^L(n')`$ proves $`\forall n \ge 1,\, \mathrm{ReachesOne}(n)`$ | `[propext]` |
| `contraction_cutoff_lt` | For $`0 \le A < Q`$ and $`Q \mid (A n + B)`$, $`n > \max(0, \lfloor B / (Q - A) \rfloor) \implies (A n + B)/Q < n`$ | `[propext, Quot.sound]` |
| `slope1_translation_lt` | Downward slope-1 ($`A = Q > 0`$, $`B < 0`$) strictly decreases every divisible integer: $`(Q n + B)/Q < n`$ | `[propext, Quot.sound]` |
| `backtracking_not_lt` | Trivial backtracking ($`A = Q`$, $`B = 0`$) satisfies $`\neg ((Q n + 0)/Q < n)`$, ruling out self-loops | `[propext]` |
| `dead_leaf_no_u1` | Multiples of $`3`$ are closed under $`U_0`$ and never admit $`U_1`$ (`dead_leaf_no_u1`) | `[propext, Quot.sound]` |
| `applyWord_affine` | Exact backward affine identity $`3^{b(w)} \cdot \mathrm{applyWord}(w, y) + D_w = 2^{\lvert w \rvert} \cdot y`$ | `[propext, Quot.sound]` |
| `ternary_precision_iff` | Necessary and sufficient ternary precision: $`3^b \mid 2^e \cdot 3^{m + r} \iff b \le m + r`$ | `[propext, Classical.choice, Quot.sound]` |
| `branch_and_bound_necessary` | Exact integer pruning inequality $`b \le m + r \land 2^{a+b} 3^m \le 2^j 3^b \implies 2^{a+m+r} \le 2^j 3^r`$ | `[propext, Quot.sound]` |
| `T_iter_forward_affine` | Exact forward Terras affine identity $`2^j T^j(x) = 3^m x + C`$ for `(m, C) = terrasForward j x` | `[propext, Quot.sound]` |
| `T_iter_mod_pow2` | $`x \equiv y \pmod{2^{j + d}} \implies T^j(x) \equiv T^j(y) \pmod{2^d}`$ | `[propext, Quot.sound]` |
| `terrasForward_mod_pow2` | Forward $`(m, C)`$ signature depends only on $`x \bmod 2^j`$ | `[propext, Classical.choice, Quot.sound]` |
| `ValidWord_congr_pow3` | `ValidWord w y` is uniquely determined by $`y \bmod 3^{b(w)}`$ | `[propext, Quot.sound]` |
| `backward_coalescence_step` | Composes forward affine, `applyWord_affine`, `applyWord_pos`, and `T_iter_applyWord` into $`Q n' = A n + B`$ | `[propext, Classical.choice, Quot.sound]` |
| `contraction_certificate_sound` | Composes `backward_coalescence_step` with `contraction_cutoff_lt` to emit $`1 \le n' < n`$ and coalescence | `[propext, Classical.choice, Quot.sound]` |
| `slope1_certificate_sound` | Composes `backward_coalescence_step` with `slope1_translation_lt` (positivity from `applyWord_pos`) | `[propext, Classical.choice, Quot.sound]` |
| `certificate_sieve_soundness` | End-to-end sieve soundness theorem uniting base check, contraction/slope-1 certificates, and strong induction | `[propext, Classical.choice, Quot.sound]` |

### Module 3 — `CollatzLab.H003Plateau`

| Symbol | Mathematical Content (`[PROVEN]`) | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `aMaxPre_spec` | Exact equivalence $`2^{a + r} < 3^r \iff a \le \mathrm{aMaxPre}(r)`$ for all $`r \ge 1`$ | `[propext, Classical.choice, Quot.sound]` |
| `aMaxPre_step` | $`\mathrm{aMaxPre}(r + 1) \in \{\mathrm{aMaxPre}(r), \mathrm{aMaxPre}(r) + 1\}`$ for all $`r \ge 1`$ | `[propext, Classical.choice, Quot.sound]` |
| `minimal_ends_in_u1` | Every minimal contracting inverse word at $`j = 0`$ ends with `U1` | `[propext, Quot.sound]` |
| `plateau_no_minimal_word` | When $`\mathrm{aMaxPre}(r) = \mathrm{aMaxPre}(r - 1)`$, zero minimal contracting words of weight $r$ exist | `[propext, Classical.choice, Quot.sound]` |
| `active_drop_pins_a` | When $`\mathrm{aMaxPre}(r) = \mathrm{aMaxPre}(r - 1) + 1`$, any minimal word of weight $r$ pins $`a = \mathrm{aMaxPre}(r)`$ | `[propext, Classical.choice, Quot.sound]` |
| `coveredByPre_contraction` | Every $`x \ge 1`$ satisfying `CoveredByPre r x` strictly contracts to $`1 \le n' < x`$ | `[propext, Classical.choice, Quot.sound]` |
| `coveredByPre_mod_pow3` | `CoveredByPre r x` depends solely on $`x \bmod 3^r`$ (exact characterization of $`S_{\mathrm{pre}}(r)`$ set) | `[propext, Quot.sound]` |
| `plateau_residue_set_invariant` | Whenever $`\mathrm{aMaxPre}(r) = \mathrm{aMaxPre}(r - 1)`$ ($`r \ge 2`$), $`\forall x,\ \mathrm{CoveredByPre}(r, x) \iff \mathrm{CoveredByPre}(r - 1, x)`$ | `[propext, Classical.choice, Quot.sound]` |

### Kernel-Checked Concrete Witnesses (`decide` only)

| Witness | Statement Checked Directly by Kernel Reduction | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `witness_pre1_5` | `pre(1)` coalescence at $`n = 5`$: $`T(3) = 5`$ and $`3 < 5`$ | **None** (`[]`) |
| `witness_pre2_13` | `pre(2)` coalescence at $`n = 13`$: $`T^3(11) = 13`$ and $`11 < 13`$ | **None** (`[]`) |
| `witness_B6_15_79` | `B(6)` coalescence on $`15 \equiv 79 \pmod{64}`$ (with $`3 \mid 15`$, $`T^6(15)=T(13)`$, $`T^6(79)=T(67)`$ verified) | **None** (`[]`) |
| `witness_D44_dead_leaf_rescue` | `D(4, 4)` dead-leaf rescue: $`3 \mid 1275`$, $`1007 < 1275`$, and $`T^4(1275) = T^{10}(1007) = 2153`$ | **None** (`[]`) |
| `witness_plateaus_up_to_20` | Exact verification of all 8 plateaus $`r \in \{3, 5, 8, 10, 13, 15, 17, 20\}`$ | **None** (`[]`) |
| `witness_active_drops_up_to_20` | Exact verification of all 11 active drops $`r \in \{2, 4, 6, 7, 9, 11, 12, 14, 16, 18, 19\}`$ and $`\mathrm{aMaxPre}(19) = 11`$ | **None** (`[]`) |

### Module 4 — `CollatzLab.H005Spectral`

| Symbol | Mathematical Content (`[PROVEN]`) | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `deterministic_2adic_escape` | Any path of length $T$ inside $`S = \{z \neq 0 : (a^2 + 4)\lvert z \rvert_d < d\}`$ forces $`(a^2 + 4)\cdot 4^T < d`$ for all odd $`a, d`$, including composite $d$ with $`\gcd(z_0, d) > 1`$ | `[propext, Classical.choice, Quot.sound]` |
| `no_escape_path_of_le` | Contrapositive: $`d \le (a^2 + 4)\cdot 4^T`$ forbids any trajectory of length $T$ remaining inside $S$ | `[propext, Classical.choice, Quot.sound]` |
| `telescoping_contraction` | Pure `Nat` algebraic telescoping: if $`Q_S^T = 0`$ and macro rows satisfy $`\le D - p_{\mathrm{kill}}`$, then row sums of $`Q^{T+1}`$ satisfy $`\le D^T (D - p_{\mathrm{kill}})`$ | `[propext, Quot.sound]` |
| `telescoping_2adic_contraction` | End-to-end Theorem 1 core bridge: composes `no_escape_path_of_le` with `telescoping_contraction` under $`d \le (a^2 + 4)\cdot 4^T`$ to prove uniform row-sum contraction on $`Q^{T+1}`$ | `[propext, Classical.choice, Quot.sound]` |
| `binomial_central_lower_bound` | Elementary mode bound: $`k^k \le (k + 1)\binom{k}{m} m^m (k - m)^{k - m}`$ for all $`m \le k`$ via self-contained binomial theorem | `[propext, Quot.sound]` |
| `pf_cert_iterated_bound`, `pf_cert_rowsum_bound` | Positive integer Perron–Frobenius vector $`Q h \le \lambda h`$ propagates across all iterations $`t \ge 0`$ to uniform row-sum contraction | `[propext, Quot.sound]` |
| `checkEnvelopePf_sound` | Monotonic rational quadratic PF soundness on $`[\theta_-, \theta_+]`$ ($`\theta_- \ge 1/2`$): a `true` check implies `pf_cert_rowsum_bound` for every rational $`\theta \in [\theta_-, \theta_+]`$ (conditional on $`314159/100000 < \pi`$ implied by the Taylor majorant `c`) | `[propext, Classical.choice, Quot.sound]` |
| `witness_exact_log_brackets` | Exact integer density brackets for $`a \in \{3, 5, 7\}`$ ($`3^{41} < 2^{65} < 2^{84} < 3^{53}`$, $`5^{31} < 2^{72}`$, $`2^{65} < 5^{28}`$, $`7^{26} < 2^{73}`$, $`2^{87} < 7^{31}`$) | **None** (`[]`) |
| `witness_pf_p5`, `witness_pf_p7`, `witness_pf_p13` | Kernel `decide` verification of `checkEnvelopePf` over `[4059/6500, 53/84]` for $`p \in \{5, 7, 13\}`$ with $`\lambda \in \{78/100, 84/100, 90/100\}`$ | **None** (`[]`) |

### Module 5 — `CollatzLab.H006Spectrum`

| Symbol | Mathematical Content (`[PROVEN]`) | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `caWord_lt_pow` | Exponential upper bound $`C_a(u) < a^{\lvert u \rvert}`$ for all odd multipliers $`a \ge 3`$ and words $u$ | `[propext, Quot.sound]` |
| `caWord_injective_fixed_weight` | Fixed-weight 2-adic injectivity of $`u \mapsto C_a(u)`$ in $`\mathbb{N}`$ (combined with `caWord_lt_pow`, forces zero collisions mod $p$ whenever $`a^t \le p`$) | `[propext, Quot.sound]` |
| `phase_sum_eq_caWord_rev` | Exact natural-number identity tying the complex Fourier phase sum along forward word $w$ to $`C_a(\mathrm{rev}(w))`$ | `[propext, Quot.sound]` |
| `affine_shift_fixed_point_unique`, `affine_fixed_point_unique` | Uniqueness of the fixed point $`(m x + b) \equiv x \pmod{d}`$ whenever $`\gcd(m - 1, d) = 1`$ (covering Theorem 3a $`m=a, b=1`$ and Theorem 3b $`m=a^{\lvert j-j'\rvert}`$ for $`t < \mathrm{ord}_p(a)`$ strictly) | `[propext, Quot.sound]` |
| `gcd_mod_mul_coprime`, `step_preserves_gcd_and_coset` | Transition maps $`z \mapsto 2^{-1} z`$ and $`z \mapsto 2^{-1} a z`$ preserve both $`\gcd(z, d)`$ and multiplicative $`\langle 2, a \rangle`$ cosets | `[propext, Quot.sound]` |
| `wavepacket_distinct_and_small` | Non-wrapping arithmetic core of Theorem 1: $`2^n a^R < d`$ keeps wavepacket supports ordered in $`[1, d)`$ and all intermediate frequencies $`2^t a^{r+s}`$ ($`r+n \le R, t < n, s < n`$) below $`d/2`$ with phase budget $`< n (2^n a^R)`$ | `[propext, Quot.sound]` |
| `witness_h006_fixed_points`, `witness_h006_fixed_point_1909`, `witness_h006_fixed_point_502829` | Kernel verification of unique fixed points on $`d \in \{83, 1909, 502829\}`$ | **None** (`witness_h006_fixed_points`: `[]`; uniqueness theorems: `[propext, Quot.sound]`) |
| `witness_h006_phase_sum`, `witness_h006_collision_free_p83` | Kernel `decide` witnesses for `phaseSumAcc = caWord rev` and zero collisions across all 16 words (`j = 0..4`) at $`t = 4`$ mod $`83`$ | **None** (`[]`) |

### Module 6 — `CollatzLab.H007Resonance`

| Symbol | Mathematical Content (`[PROVEN]`) | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `step0_odd_exits`, `step1_odd_exits` | For odd $`d`$, odd $`a \ge 3`$, and odd small $`0 < r < d/(a+2)`$, both $`r`$ and $`d - r`$ strictly exit $`S(1/(a+2))`$ under `step0` and `step1` (since $`d < (a+2)\,\mathrm{balLift}(d, \cdot)`$ holds) | `[propext, Quot.sound]` |
| `step0_even_halves`, `step1_even_mul` | Even small residues $`r = 2q`$ halve under `step0` ($`2q \mapsto q`$, $`d-2q \mapsto d-q`$) and map to $`a q`$ (resp. $`d - a q`$) under `step1` | `[propext, Quot.sound]` |
| `ass_step_v2_decr`, `ass_nilpotent_walk_exact`, `ass_nilpotent_walk_bound` | Theorem 1 $`A_{SS}`$ nilpotency core: every walk $`w`$ inside $`S(1/(a+2)) \setminus \{0\}`$ strictly decrements $`v_2(\mathrm{balLift}(d, z))`$ at every step, giving $`\lvert w \rvert \le v_2(\mathrm{balLift}(d, z_0))`$, $`\lvert w \rvert < t`$ for $`\mathrm{balLift}(d, z_0) < 2^t`$, and the sharp bound $`\lvert w \rvert \le \lfloor \log_2 \mathrm{balLift}(d, z_0) \rfloor`$ (excluding length $`L_{\max} = \lfloor \log_2 \mathrm{balLift}(d, z_0) \rfloor + 1`$, i.e. $`A_{SS}^{L_{\max}} = 0`$) | `[propext, Quot.sound]` |
| `sharpness_cycle_a_plus_2` | Universal sharpness for all odd $`a \ge 3`$: at $`d = a + 2`$ ($`(a+2)\,\mathrm{balLift}(d, 1) = d`$), $`1 \to a+1 \to 1`$ is a `step1` 2-cycle of balanced lift $`1`$ | `[propext, Quot.sound]` |
| `witness_h007_d5_cycle` | Kernel `decide` witness verifying $`d = 5, a = 3, \mathrm{inv2} = 3`$: $`1 \to 4 \to 1`$ with $`\mathrm{balLift}(5, 1) = \mathrm{balLift}(5, 4) = 1`$ | **None** (`[]`) |
| `witness_h007_p19_cycle` | Kernel `decide` witness verifying the 3-cycle $`5 \to 17 \to 16 \to 5 \pmod{19}`$ under $`(10 \cdot 3 z) \bmod 19`$ with $`\mathrm{balLift}(19, z) \le 5`$ (sharpness above $`1/5`$) | **None** (`[]`) |
| `caWord_append_general`, `smooth_anchor_split_mod` | Theorem 3 split-word identity $`C_a(v_1 \mathbin{+\!+} v_2) = a^{\lvert v_2 \rvert_1} C_a(v_1) + 2^{\lvert v_1 \rvert} C_a(v_2)`$ and modular cancellation of $`a^{\lvert v_1 \rvert_1}`$ under smooth anchors $`2^{\lvert v_1 \rvert + \lvert v_2 \rvert} \equiv a^{\lvert v_1 \rvert_1 + \lvert v_2 \rvert_1} \pmod{d}`$ | `caWord_append_general`: `[propext]`; `smooth_anchor_split_mod`: `[propext, Quot.sound]` |
| `witness_h007_anchor_243_d6487` | Kernel `decide` witness checking $`2^{16} \equiv 3^{10} \pmod{6487}`$, $`243 \cdot 3^5 \equiv 2^{16} \pmod{6487}`$, and `smooth_anchor_split_mod` on an `8+8`-bit weight-`10` word | **None** (`[]`) |

### Module 7 — `CollatzLab.H008BallotBridge`

| Symbol | Mathematical Content (`[PROVEN]`) | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `loose_denom_bounds` | For $`k \ge 4`$, $`1 \le m`$, $`3^m < 2^{k-1}`$, and $`d := 2^k - 3^m`$: proves $`d \equiv 1 \pmod{2}`$, $`3 \nmid d`$, $`2^{k-1} < d`$, $`3^m < d`$, and $`2^k \equiv 3^m \pmod{d}`$ | `[propext, Quot.sound]` |
| `ballot_diamond_even_and_small` | Under $`c \le m \le k`$, $`3^m < 2^{k-1}`$, $`3^{m+1} \le 2^k`$, and $`9k \le 2 \cdot 2^c`$, every $`(t, w)`$ in the ballot diamond $`B_0(k)`$ satisfies $`1 \le z \le 2^{k-c}`$, $`5z < d`$ (`inSmallNZ 3 d z`, `balLift d z = z`), evenness with $`6k(z/2) \le d`$ for $`t < k - c`$, and unique odd vertex $`v_{\ast} = 3^{m-c}`$ at $`t = k - c`$ | `[propext, Quot.sound]` |
| `pow2_mul_pow3_inj`, `bridge_disjoint_pow2_pow3`, `bridge_pairwise_disjoint`, `step0_bridge_eq`, `step0_bridge_no_shortcut_B0`, `step0_bridge_no_shortcut_bridge`, `step0_vstar_no_shortcut`, `ballot_bridge_disjoint_and_no_shortcuts` | Unique factorization injectivity of $`2^u 3^w < d`$, disjointness of bridge vertices $`b_j`$ ($`2^j b_j \equiv 3^{m-c+j} \pmod{d}`$, $`1 \le j \le c - 1`$) from all $`2^u 3^w < d`$ and from each other, inverse scaling $`2^{j+1}\,\mathrm{step}_0(b_j) \equiv 3^{m-c+j} \pmod{d}`$, and zero `step0` shortcuts for all $`0 \le j < c`$ (including $`b_0 = v_{\ast} = 3^{m-c}`$) back into $`B_0(k)`$ or $`\{b_0, b_1, \dots, b_{c-1}\}`$ | `step0_bridge_eq`: `[propext]`; others: `[propext, Quot.sound]` |
| `raney_cyclic_rotation`, `raney_ballot_lower_bound` | Pure `Nat` multiplicative Raney cyclic theorem: for $`1 \le N`$ and $`3^M < 2^N`$, every weight $`M`$ length $`N`$ word has a cyclic rotation satisfying the prefix invariant $`3^{w_{\mathrm{pref}}} \le 2^{\mathrm{len}_{\mathrm{pref}}}`$, giving $`\binom{N}{M} \le N \cdot \mathrm{ballotCount}(N, M)`$ | `[propext, Quot.sound]` |
| `witness_h008_d3367_loose`, `witness_h008_d45853_loose` | Kernel `decide` witnesses for $`(k,m,c) = (12,6,6)`$ ($`d = 3367`$) and $`(16,9,7)`$ ($`d = 45853`$) verifying parameter bounds, `B_0(k)` smallness & phase budget, disjointness, `j = 0..c-1` `step0` exclusion outside $`B_k`$, and Raney bounds | **None** (`[]`) |

### Module 8 — `CollatzLab.H009MultiBridge`

| Symbol | Mathematical Content (`[PROVEN]`) | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `tent_sum_sq` | Exact 1D tent squared-norm identity $`3 \sum_{x=0}^{2L} \min(x, 2L - x)^2 = 2L^3 + L`$ for all $`L \ge 0`$ | `[propext, Quot.sound]` |
| `tentDiff_eq_pm_one`, `tentDiffSq_eq_one`, `tentDiffSq_eq_int_sq`, `tent_diff_sq_sum` | Exact tent unit-step magnitude $`\pm 1`$ on $`[0, 2L - 1]`$ and finite-difference sum $`\sum_{x=0}^{2L-1} (T_L(x) - T_L(x+1))^2 = 2L`$ | `tentDiffSq_eq_int_sq`: `[propext]`; others: `[propext, Quot.sound]` |
| `tent_box_injective_and_nowrap` | For odd $`d`$ coprime to $`3`$ with $`2^{2L} 3^{2L} < d`$: injectivity of $`(u, w) \in [0, 2L]^2 \mapsto 2^u 3^w \bmod d`$ and zero-wrapping evenness + exact `step0`/`step1` preimage closure on $`1 \le u, w \le 2L - 1`$ | `[propext, Quot.sound]` |
| `dyadic_bridge_shadow`, `bridgeVert_scale` | Iterative `powMod`-based bridge vertex $`b_j^{(c)} = 2^{-j} 3^{m - c + j} \bmod d`$ satisfies $`b_j^{(c+1)} = (2^{-1} b_{j-1}^{(c)}) \bmod d`$ for all $`1 \le j \le c + 1 \le m`$ and $`\gcd(d, 6) = 1`$ | `[propext, Quot.sound]` |
| `odd_residue_pi_flip` | For odd $`d`$ and $`1 \le z < d`$, `halfMod d z` satisfies $`2 \cdot \mathrm{halfMod}(d, z) = z`$ (even $`z`$) or $`z + d`$ (odd $`z`$) and equals $`((d+1)/2 \cdot z) \bmod d`$ | `[propext, Quot.sound]` |
| `conjugate_mirror_steps` | Involution $`z \mapsto d - z`$ preserves `halfMod` and `step1Mod` for $`d \equiv 1 \pmod{2}`$, $`3 \nmid d`$, $`1 \le z < d`$ | `[propext, Quot.sound]` |
| `graded_gauge_laws` | Graded integer potential $`h(x, y) := m x - k y`$ satisfies `(k, m)` periodicity, `+m` on `step0`, and `+(m - k)` on `step1` | `[propext, Quot.sound]` |
| `cylinder_injectivity_radius` | For loose $`d = 2^k - 3^m`$ ($`3^m < 2^{k-1}`$): $`2^a 3^b \not\equiv 1 \pmod{d}`$ for $`0 < a + b \le m`$ and $`2^a \not\equiv 3^y \pmod{d}`$ for $`a < k, y \le m, (a, y) \neq (0, 0)`$ | `[propext, Quot.sound]` |
| `witness_h009_d3367_multi`, `witness_h009_d45853_multi` | Kernel `decide` witnesses for $`(k, m, c_{\min}, c_k) = (12, 6, 3, 6)`$ ($`d = 3367`$, $`\lvert S_{\mathrm{multi}}\rvert = 50`$) and $`(16, 9, 3, 7)`$ ($`d = 45853`$, $`\lvert S_{\mathrm{multi}}\rvert = 86`$) checking disjointness, `0` `h`-breaks, bridge shadows, and $`B_k`$ closure | **None** (`[]`) |

### Module 9 — `CollatzLab.H010SpineTransfer`

| Symbol | Mathematical Content (`[PROVEN]`) | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `sigmaIter_zero`, `sigmaIter_succ`, `sigmaIter_add`, `sigmaIter_succ_inside`, `sigma_iter_conj`, `pow4_three_pow_mod`, `pow4_three_pow_mod_one`, `pow4_mod_pow3_eq_one_iff` | Spine odometer $`\sigma(x) = 4x + 1`$ iteration laws, conjugation $`3\sigma^k(x) + 1 = 4^k(3x + 1)`$, `3`-adic lifting $`4^{3^r} \equiv 1 + 3^{r+1} \pmod{3^{r+2}}`$, and exact order $`4^k \equiv 1 \pmod{3^{r+1}} \iff 3^r \mid k`$ | `[propext, Quot.sound]` |
| `sigma_period_mod`, `sigma_exact_period_iff`, `sigma_orbit_injective`, `sigma_orbit_surjective` | Exact cycle period $`\sigma^k(x) \equiv x \pmod{3^r} \iff 3^r \mid k`$ and single full cycle on $`\mathbb{Z}/3^r\mathbb{Z}`$ | `[propext, Quot.sound]` |
| `c0_affine`, `c0_mul2_eq`, `c0_mul4_eq_sigma`, `c0_mod_lift`, `c0_mul4_mod_eq_sigma`, `c0_mul2_mod_eq`, `c0_three_mul_add_one`, `pow4_mod_pow3_eq_sigmaIter`, `c0_pow4_mod_eq_sigmaIter`, `c0_minus_one_mod` | Syracuse inverse branch $`c_0(y)`$ affine laws, $`c_0(2y) = c_0(y)`$ for $`y \equiv 1 \pmod{3}`$, $`c_0(4y) = \sigma(c_0(y))`$, modular lifts mod $`3^r`$, spine orbit transport, and $`c_0(3^r - 1) \equiv 3^{r-1} - 1 \pmod{3^{r-1}}`$ | `[propext, Quot.sound]` |
| `P_r_pos`, `P_r_ge_two`, `P_r_even`, `D_r_pos`, `pow2_P_r_mod`, `ord3_pow2`, `K_r_mod_prev`, `K_r_pos`, `K_r_row_sum`, `K_r_iter_mod`, `K_r_nilpotent`, `K_r_iter_row_sum`, `K_r_nilpotent_stationary`, `K_r_stationary_unique` | Finite cleared kernel $`K_r`$ (`P_r = 2 * 3^(r-1)`, `D_r = 2^(P_r) - 1`, multiplicative order `ord3_pow2`): row dependence on $`m \bmod 3^{r-1}`$, row sum $`D_r`$, `r`-step nilpotency $`K_r^r(m_1, y) = K_r^r(m_2, y)`$, stationarity, and uniqueness | `[propext, Quot.sound]` |
| `w_dead_leaf`, `K_r_mul2_eq`, `w_mul2_eq`, `K_r_spine_step_mod2`, `w_spine_step_mod2`, `w_spine_step` | Kernel & stationary law consequences: $`w(3k) = 0`$, $`w(2y \bmod 3^r) = 2 w(y)`$ for $`y \equiv 1 \pmod 3`$, and $`4w(y) = p_r(c_0(y) \bmod 3^{r-1}) + w(4y \bmod 3^r)`$ | `[propext, Quot.sound]` |
| `w_l2_coset_sum`, `w_l2_nat_identity`, `w_l2_full_nat_identity` | Exact cleared-denominator `Nat` $`L^2`$ energy growth law $`3\sum_{y<3^r} w(y)^2 = \sum_{m'<N} p_r(m')^2 + 2\sum_{k<N} p_r(c_0(4^k \bmod 3^r) \bmod N)\, w(4^{(k+1)\bmod N} \bmod 3^r)`$ | `[propext, Quot.sound]` |
| `w_minus_one_eq`, `w_minus_one_lower_bound`, `w_pos_of_nonzero_mass`, `w_minus_one_strict` | Fixed-point singularity lower bound $`p_r(3^{r-1} - 1) \le 2w(3^r - 1)`$ (strict $`<`$ whenever $`\sum w > 0`$) | `[propext, Quot.sound]` |
| `mod9_dead_leaf_iff`, `mod9_spine_children_cases`, `mod9_dead_shadow_anticorrelation`, `mod9_dead_shadow_c0_anticorrelation` | Depth-1 dead leaves $`\{5, 7\} \pmod 9`$ map $`(c_1(y), c_2(y)) \bmod 9`$ into $`\{(1,5), (4,8), (7,2)\}`$, forbidding simultaneous depth-2 dead shadows | `[propext, Quot.sound]` |
| `checkStationaryBool_sound`, `w1_isStationary`, `w2_isStationary` | Decidable stationary checker soundness and machine-checked `IsStationary` proofs for `w_1` and `w_2` | `[propext, Quot.sound]` |
| `witness_h010_r1`, `witness_h010_r2`, `witness_h010_nilpotency_r2`, `witness_h010_l2_growth`, `witness_h010_mod9` | Kernel `decide` witnesses for $`r = 1, 2`$ stationary vectors, `r = 2` nilpotency ($`K_2^2 = 63 w_2`$), $`L_2 - L_1 = 10/21`$ in `Nat`, and mod-9 anti-correlation | **None** (`[]`) |

---

### Module 10 — `CollatzLab.H011InverseDuality`

| Theorem / Witness | Mathematical Content | Axioms Used |
| :--- | :--- | :--- |
| `invWordD_append`, `invWordD_snoc`, `invWordD_odd`, `forward_order_counterexample` | Inverse-word concatenation & `snoc` algebra, oddness for positive words (`IsPosWord`), and explicit `[1, 1, 10]` counterexample showing forward-order prefix failure vs. inverse-order success | `propext`, `Quot.sound` |
| `prefix_mod_pow3`, `prefix_witness_pos_odd`, `invWordD_prefix_lt`, `prefix_odd_integrality`, `invState_syracuse_step`, `root_one_strict_lt` | Automatic prefix positivity & odd integrality ($`D_u < 2^{V_u}`$ cascades to every prefix $`t \le s`$), Syracuse step identity on intermediate states, and strict root-`1` inequality $`D_u + 3^s \le 2^{V_u}`$ | `propext`, `Quot.sound` |
| `twoAdic_leaf_congruence`, `twoAdic_leaf_uniqueness`, `root_prefix_localization`, `leaf_suffix_localization_core`, `leaf_suffix_localization`, `leaf_suffix_disjoint_root_prefix`, `mitm_split_iff`, `frozen_top_digit` | `2`-adic leaf congruence & uniqueness $\bmod 2^{V+1}$, `3`-adic prefix localization, `2`-adic suffix localization on odd roots, disjoint window separation (`s >= r + K`), exact `MitM` split characterization, and frozen top base-`3` digit | `propext`, `Quot.sound` |
| `primitivity_a1_head_ge4`, `primitivity_a1_invState_iff`, `primitivity_a1_iff`, `mod6_guard`, `padding_invariance_a1` | Characterization of primitive root-`1` stopping time (`u_1 >= 4` / odd-step states $> 1$), exact mod-`6` parity guard preventing trailing-`1` collapse, and prefix-padding invariance | `propext`, `Quot.sound` |
| `K_r_iter_eq_foldedWordWeightK`, `foldedWordWeight_eq_K_r_iter` | Finite `H010` bridge proving `foldedWordWeight s a = H010.K_r_iter s s m a` for all `s >= 1`, `m`, and `a < 3^s` (zero `Classical.choice` across all `52` public theorems) | `propext`, `Quot.sound` |
| `witness_h011_s1`, `witness_h011_s2`, `witness_h011_duality_and_primitivity` | Kernel `decide` witnesses for `s = 1, 2` folded-weight bridge, `2`/`3`-adic duality, and `a = 1` primitivity | **None** (`[]`) |

### Module 11 — `CollatzLab.H012GeneralizedAffine`

`66` public theorems (`121` total theorems across `163` declarations, `2,984` lines, `0` `Classical.choice`, `8` zero-axiom `[]` public theorems):

| Theorem / Witness | Mathematical Content | Axioms Used |
| :--- | :--- | :--- |
| `sigmaQ_iter_conj`, `pow_lift_order`, `ord_q_pow2`, `sigmaQ_exact_period_iff`, `sigmaQ_orbit_injective`, `sigmaQ_orbit_surjective` | Generalized `(q, c)` spine odometer conjugacy, LTE lifting under $e_q = 1$, exact order $q^{r-1} \bmod q^r$, and single-orbit periodicity | `propext`, `Quot.sound` |
| `phi_c_fin_bijective`, `K_r_gen_conj`, `K_r_gen_conj_neg_one`, `neg_one_int_congr_iff`, `isStationaryGen_conj`, `conj_preserves_sum_pow`, `K_r_gen_eq_H010` | Constructive Bézout `c`-conjugacy bijection $\phi_c(y) = cy \bmod q^r$, non-truncating `3n - 1` encoding, stationarity and `L^2` preservation, and specialization matching `H010` | `propext`, `Quot.sound` |
| `K_r_gen_row_sum`, `K_r_gen_nilpotent`, `K_r_gen_stationary_unique`, `w_dead_leaf`, `w_doubling`, `w_spine_step_d`, `w_l2_coset_nat_identity`, `four_pow_lt_q_pow`, `q_gt_3_supercritical_l2_step`, `w_m_star_lower_bound`, `w_m_star_spine_bound` | Generalized `r`-step nilpotency, doubling symmetry, cleared-denominator `Nat` `L^2` identity (`q = 3` critical vs. `q >= 5` supercritical, non-strict `<=` form covering `w = 0`), and `v = 1` fixed point $`m_{\ast}`$ lower bounds | `propext`, `Quot.sound` |
| `invWordDGen_append`, `invWordDGen_odd`, `root_prefix_localization_gen`, `leaf_suffix_localization_gen`, `frozen_top_digit_gen`, `positivity_of_c_le_q_sub_2`, `positivity_of_c_neg_one`, `neg_counterexample_of_c_ge_q_add_2`, `cycle_sign_pos_pos`, `cycle_sign_opp`, `cycle_sign_neg_neg` | Generalized inverse-word duality, sharp inductive positivity for `1 <= c <= q - 2` (plus single-step `c = -1`), universal odd-root counterexample `y_1 = -1` for odd `c >= q + 2`, and cycle sign-dichotomy (taking `(2^W - q^L) n_min = c C_val` as premise) | `propext`, `Quot.sound` |
| `witness_h012_mod9`, `witness_h012_mod25`, `witness_h012_mod49` | Zero-axiom kernel `decide` witnesses for unified mod `9` (`0/2`), mod `25` (`d1_d1 = [11, 22]`, `2/4`), and mod `49` (`D0 = [0, 3, 5, 6]`, `6/12` `c1 in D0`, `b2_b2 = [9, 11, 18, 29, 36]`, `triple = [9, 11, 18, 29]`) | **None** (`[]`) |

---

## 3. Stage 4 Adversarial Critic Resolutions

An adversarial `pro` critic (`6b7bf267-53f5-49cd-8458-f6dc03819a4a`) flagged two structural gaps in the initial Lean pilot, both resolved before this checkpoint:

1. **End-to-End Soundness Composition (`H003Soundness.lean`):** Previously, `strong_induction_sieve`, `contraction_cutoff_lt`, `slope1_translation_lt`, `applyWord_affine`, and `ternary_precision_iff` stood as separate blocks (plus an unused `_hjk` binder). Added forward congruence invariance (`terrasForward`, `T_iter_forward_affine`, `T_iter_mod_pow2`, `terrasForward_mod_pow2`), ternary `ValidWord` invariance (`ValidWord_congr_pow3`), `backward_coalescence_step`, `contraction_certificate_sound`, `slope1_certificate_sound`, and top-level `certificate_sieve_soundness` uniting all lemmas inside `strong_induction_sieve`. Note how positivity $`1 \le n'`$ under downward slope-1 comes cleanly from `applyWord_pos` on $`\mathbb{N}`$ rather than the generic $`\mathbb{Z}`$ division lemma.
2. **Residue-Set Plateau Theorem & Active Drops (`H003Plateau.lean`):** Previously, `plateau_no_minimal_word` proved non-existence of minimal abstract words rather than equivalence of valid residue sets $`S_{\mathrm{pre}}(r) = S_{\mathrm{pre}}(r - 1)`$, and concrete checks omitted active drops. Added `exists_minimal_contract_prefix`, `CoveredByPre`, `coveredByPre_contraction`, `coveredByPre_mod_pow3`, `plateau_residue_set_invariant` proving exact residue-set equality $`\forall x,\ \mathrm{CoveredByPre}(r, x) \iff \mathrm{CoveredByPre}(r - 1, x)`$ at plateaus, and `witness_active_drops_up_to_20`.

### Honest Scope & Limitations

- **Abstract Certificates vs. Verified Decision Procedure (`[OPEN]`):** This pilot certifies the mathematical soundness of the `H003` sieve rules, congruence invariance, and `pre(r)` plateau criterion, rather than compiling and running the Rust bitmask search inside Lean via proof by reflection.

---

## 4. Reproduction

```bash
# Build all Lean modules cleanly (zero warnings/errors, 26 jobs)
cd formal && lake build

# Verify zero sorry, axiom, native_decide, or unsafe declarations in source code
rg -n "\b(sorry|axiom|native_decide|unsafe|implemented_by)\b" formal/CollatzLab/

# Inspect exact axiom footprints of every exported theorem
lake --dir formal env lean --stdin <<'EOF'
import CollatzLab
open CollatzLab CollatzLab.H005 CollatzLab.H006 CollatzLab.H007 CollatzLab.H008 CollatzLab.H009 CollatzLab.H010 CollatzLab.H011 CollatzLab.H012
#print axioms certificate_sieve_soundness
#print axioms plateau_residue_set_invariant
#print axioms deterministic_2adic_escape
#print axioms telescoping_contraction
#print axioms binomial_central_lower_bound
#print axioms pf_cert_rowsum_bound
#print axioms witness_pf_p13
#print axioms caWord_injective_fixed_weight
#print axioms phase_sum_eq_caWord_rev
#print axioms affine_shift_fixed_point_unique
#print axioms affine_fixed_point_unique
#print axioms step_preserves_gcd_and_coset
#print axioms wavepacket_distinct_and_small
#print axioms witness_h006_collision_free_p83
#print axioms step0_odd_exits
#print axioms step1_odd_exits
#print axioms step0_even_halves
#print axioms step1_even_mul
#print axioms ass_step_v2_decr
#print axioms ass_nilpotent_walk_exact
#print axioms ass_nilpotent_walk_bound
#print axioms sharpness_cycle_a_plus_2
#print axioms witness_h007_d5_cycle
#print axioms witness_h007_p19_cycle
#print axioms caWord_append_general
#print axioms smooth_anchor_split_mod
#print axioms witness_h007_anchor_243_d6487
#print axioms loose_denom_bounds
#print axioms ballot_diamond_even_and_small
#print axioms step0_vstar_no_shortcut
#print axioms ballot_bridge_disjoint_and_no_shortcuts
#print axioms raney_ballot_lower_bound
#print axioms witness_h008_d3367_loose
#print axioms witness_h008_d45853_loose
#print axioms tent_sum_sq
#print axioms tent_diff_sq_sum
#print axioms tent_box_injective_and_nowrap
#print axioms dyadic_bridge_shadow
#print axioms odd_residue_pi_flip
#print axioms conjugate_mirror_steps
#print axioms graded_gauge_laws
#print axioms cylinder_injectivity_radius
#print axioms witness_h009_d3367_multi
#print axioms witness_h009_d45853_multi
#print axioms sigmaIter_zero
#print axioms sigmaIter_succ
#print axioms sigmaIter_add
#print axioms sigmaIter_succ_inside
#print axioms sigma_iter_conj
#print axioms pow4_three_pow_mod
#print axioms pow4_three_pow_mod_one
#print axioms pow4_mod_pow3_eq_one_iff
#print axioms sigma_period_mod
#print axioms sigma_exact_period_iff
#print axioms sigma_orbit_injective
#print axioms sigma_orbit_surjective
#print axioms c0_affine
#print axioms c0_mul2_eq
#print axioms c0_mul4_eq_sigma
#print axioms c0_mod_lift
#print axioms c0_mul4_mod_eq_sigma
#print axioms c0_mul2_mod_eq
#print axioms c0_three_mul_add_one
#print axioms pow4_mod_pow3_eq_sigmaIter
#print axioms c0_pow4_mod_eq_sigmaIter
#print axioms c0_minus_one_mod
#print axioms P_r_pos
#print axioms P_r_ge_two
#print axioms P_r_even
#print axioms D_r_pos
#print axioms pow2_P_r_mod
#print axioms ord3_pow2
#print axioms K_r_mod_prev
#print axioms K_r_pos
#print axioms K_r_row_sum
#print axioms K_r_iter_mod
#print axioms K_r_nilpotent
#print axioms K_r_iter_row_sum
#print axioms K_r_nilpotent_stationary
#print axioms K_r_stationary_unique
#print axioms w_dead_leaf
#print axioms K_r_mul2_eq
#print axioms w_mul2_eq
#print axioms K_r_spine_step_mod2
#print axioms w_spine_step_mod2
#print axioms w_spine_step
#print axioms w_l2_coset_sum
#print axioms w_l2_nat_identity
#print axioms w_l2_full_nat_identity
#print axioms w_minus_one_eq
#print axioms w_minus_one_lower_bound
#print axioms w_pos_of_nonzero_mass
#print axioms w_minus_one_strict
#print axioms mod9_dead_leaf_iff
#print axioms mod9_spine_children_cases
#print axioms mod9_dead_shadow_anticorrelation
#print axioms mod9_dead_shadow_c0_anticorrelation
#print axioms checkStationaryBool_sound
#print axioms w1_isStationary
#print axioms w2_isStationary
#print axioms witness_h010_r1
#print axioms witness_h010_r2
#print axioms witness_h010_nilpotency_r2
#print axioms witness_h010_l2_growth
#print axioms witness_h010_mod9
#print axioms prefix_odd_integrality
#print axioms leaf_suffix_localization
#print axioms primitivity_a1_iff
#print axioms foldedWordWeight_eq_K_r_iter
#print axioms witness_h011_duality_and_primitivity
#print axioms sigmaQ_iter_conj
#print axioms K_r_gen_conj
#print axioms K_r_gen_nilpotent
#print axioms w_l2_coset_nat_identity
#print axioms positivity_of_c_le_q_sub_2
#print axioms neg_counterexample_of_c_ge_q_add_2
#print axioms witness_h012_mod9
#print axioms witness_h012_mod25
#print axioms witness_h012_mod49
EOF
```
