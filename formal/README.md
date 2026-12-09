# Collatz Lab — Pure Lean 4 Formal Verification Pilot (`H003`)

**Status:** `CLOSED` (PI-approved; pure Lean 4 pilot under [Workflow v2](../research/WORKFLOW.md))
**Toolchain:** `leanprover/lean4:v4.36.0` (installed via `elan`, **pure `Init` only — zero Mathlib**, zero third-party packages)
**Axiom Guarantee:** Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`.

---

## 1. Overview & Motivation

This standalone Lean 4 package (`formal/`) machine-checks the algebraic core of **Hypothesis `H003` (Joint Modular Sieving `mod 2^k * 3^r` with Algebraic Coalescence)** inside Lean's minimal kernel (`Init` only). Rather than relying solely on empirical assertions in Python or Rust, every soundness step connecting forward Terras iteration, backward inverse trees, congruence-class invariance, strong induction without circularity, and the `pre(r)` Plateau Theorem is checked directly by Lean's type theory kernel.

### Directory Layout

```text
formal/
├── lean-toolchain               # leanprover/lean4:v4.36.0
├── lakefile.toml                # pure Lean 4 library target CollatzLab
├── CollatzLab.lean              # umbrella module exporting Basic, H003Soundness, H003Plateau
└── CollatzLab/
    ├── Basic.lean               # Terras map T, T_iter, U0/U1 inverses, ValidWord, coalescence
    ├── H003Soundness.lean       # Congruence invariance, cutoff/slope-1 lemmas, end-to-end sieve soundness
    └── H003Plateau.lean         # aMaxPre, MinimalContractPre, CoveredByPre residue-set Plateau Theorem & decide witnesses
```

---

## 2. Verified Theorem Catalog (`#print axioms`)

Every theorem below compiles cleanly with **zero warnings** and **zero errors** (`lake --dir formal build`, 10 jobs). Running `#print axioms` confirms that concrete kernel witnesses use **no axioms at all**, while general universally quantified theorems depend strictly on Lean's built-in constructive/classical kernel foundations (`propext`, `Classical.choice`, `Quot.sound`).

### Module 1 — `CollatzLab.Basic`

| Symbol | Mathematical Content (`[PROVEN]`) | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `T`, `T_iter`, `T_pos`, `T_iter_pos` | Accelerated Terras map $T(n)$ preserving $n \ge 1$ under $k$-fold iteration | Kernel definition (`[propext]` for pos) |
| `reachesOne_of_coalescence` | If $T^j(n) = T^L(m)$ and $m$ reaches $1$, then $n$ reaches $1$ (covering $L \le s$ and $s < L$ via $\{1, 2\}$) | Standard kernel |
| `T_U0`, `T_U1`, `U1_pos_lt` | Inverse step correctness $T(U_0(y)) = y$, $T(U_1(y)) = y$, and $1 \le U_1(y) < y$ when $y \equiv 2 \pmod 3$ | Standard kernel |
| `T_iter_applyWord`, `applyWord_pos` | Applying any valid inverse word $w$ of length $L$ satisfies $T^L(\text{applyWord}(w, y)) = y$ and positivity | Standard kernel |

### Module 2 — `CollatzLab.H003Soundness`

| Symbol | Mathematical Content (`[PROVEN]`) | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `strong_induction_sieve` | Eliminating every $n > \text{thr}$ via $1 \le n' < n$ with $T^j(n) = T^L(n')$ proves $\forall n \ge 1, \text{ReachesOne}(n)$ | `[propext]` |
| `contraction_cutoff_lt` | For $0 \le A < Q$ and $Q \mid (An + B)$, $n > \max(0, \lfloor B / (Q - A) \rfloor) \implies (An + B)/Q < n$ | `[propext, Quot.sound]` |
| `slope1_translation_lt` | Downward slope-1 ($A = Q > 0$, $B < 0$) strictly decreases every divisible integer: $(Qn + B)/Q < n$ | `[propext, Quot.sound]` |
| `backtracking_not_lt` | Trivial backtracking ($A = Q$, $B = 0$) satisfies $\neg ((Qn + 0)/Q < n)$, ruling out self-loops | `[propext]` |
| `dead_leaf_no_u1` | Multiples of $3$ are closed under $U_0$ and never admit $U_1$ (`dead_leaf_no_u1`) | `[propext, Quot.sound]` |
| `applyWord_affine` | Exact backward affine identity $3^{b(w)} \cdot \text{applyWord}(w, y) + D_w = 2^{\lvert w \rvert} \cdot y$ | `[propext, Quot.sound]` |
| `ternary_precision_iff` | Necessary and sufficient ternary precision: $3^b \mid 2^e \cdot 3^{m + r} \iff b \le m + r$ | `[propext, Classical.choice, Quot.sound]` |
| `branch_and_bound_necessary` | Exact integer pruning inequality $b \le m + r \land 2^{a+b} 3^m \le 2^j 3^b \implies 2^{a+m+r} \le 2^j 3^r$ | `[propext, Quot.sound]` |
| `T_iter_forward_affine` | Exact forward Terras affine identity $2^j T^j(x) = 3^m x + C$ for `(m, C) = terrasForward j x` | `[propext, Quot.sound]` |
| `T_iter_mod_pow2` | $x \equiv y \pmod{2^{j + d}} \implies T^j(x) \equiv T^j(y) \pmod{2^d}$ | `[propext, Quot.sound]` |
| `terrasForward_mod_pow2` | Forward $(m, C)$ signature depends only on $x \bmod 2^j$ | `[propext, Classical.choice, Quot.sound]` |
| `ValidWord_congr_pow3` | `ValidWord w y` is uniquely determined by $y \bmod 3^{b(w)}$ | `[propext, Quot.sound]` |
| `backward_coalescence_step` | Composes forward affine, `applyWord_affine`, `applyWord_pos`, and `T_iter_applyWord` into $Q n' = A n + B$ | `[propext, Classical.choice, Quot.sound]` |
| `contraction_certificate_sound` | Composes `backward_coalescence_step` with `contraction_cutoff_lt` to emit $1 \le n' < n$ and coalescence | `[propext, Classical.choice, Quot.sound]` |
| `slope1_certificate_sound` | Composes `backward_coalescence_step` with `slope1_translation_lt` (positivity from `applyWord_pos`) | `[propext, Classical.choice, Quot.sound]` |
| `certificate_sieve_soundness` | End-to-end sieve soundness theorem uniting base check, contraction/slope-1 certificates, and strong induction | `[propext, Classical.choice, Quot.sound]` |

### Module 3 — `CollatzLab.H003Plateau`

| Symbol | Mathematical Content (`[PROVEN]`) | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `aMaxPre_spec` | Exact equivalence $2^{a + r} < 3^r \iff a \le \text{aMaxPre}(r)$ for all $r \ge 1$ | `[propext, Classical.choice, Quot.sound]` |
| `aMaxPre_step` | $\text{aMaxPre}(r + 1) \in \{\text{aMaxPre}(r), \text{aMaxPre}(r) + 1\}$ for all $r \ge 1$ | `[propext, Classical.choice, Quot.sound]` |
| `minimal_ends_in_u1` | Every minimal contracting inverse word at $j = 0$ ends with `U1` | `[propext, Quot.sound]` |
| `plateau_no_minimal_word` | When $\text{aMaxPre}(r) = \text{aMaxPre}(r - 1)$, zero minimal contracting words of weight $r$ exist | `[propext, Classical.choice, Quot.sound]` |
| `active_drop_pins_a` | When $\text{aMaxPre}(r) = \text{aMaxPre}(r - 1) + 1$, any minimal word of weight $r$ pins $a = \text{aMaxPre}(r)$ | `[propext, Classical.choice, Quot.sound]` |
| `coveredByPre_contraction` | Every $x \ge 1$ satisfying `CoveredByPre r x` strictly contracts to $1 \le n' < x$ | `[propext, Classical.choice, Quot.sound]` |
| `coveredByPre_mod_pow3` | `CoveredByPre r x` depends solely on $x \bmod 3^r$ (exact characterization of $S_{\text{pre}}(r)$) | `[propext, Quot.sound]` |
| `plateau_residue_set_invariant` | Whenever $\text{aMaxPre}(r) = \text{aMaxPre}(r - 1)$ ($r \ge 2$), $\forall x,\ \text{CoveredByPre}(r, x) \iff \text{CoveredByPre}(r - 1, x)$ | `[propext, Classical.choice, Quot.sound]` |

### Kernel-Checked Concrete Witnesses (`decide` only)

| Witness | Statement Checked Directly by Kernel Reduction | Axioms (`#print axioms`) |
| :--- | :--- | :--- |
| `witness_pre1_5` | `pre(1)` coalescence at $n = 5$: $T(3) = 5$ and $3 < 5$ | **None** (`[]`) |
| `witness_pre2_13` | `pre(2)` coalescence at $n = 13$: $T^3(11) = 13$ and $11 < 13$ | **None** (`[]`) |
| `witness_B6_15_79` | `B(6)` coalescence on $15 \equiv 79 \pmod{64}$ ($3 \mid 15$, $T^6(15)=T(13)$, $T^6(79)=T(67)$) | **None** (`[]`) |
| `witness_D44_dead_leaf_rescue` | `D(4, 4)` dead-leaf rescue: $3 \mid 1275$, $1007 < 1275$, and $T^4(1275) = T^{10}(1007) = 2153$ | **None** (`[]`) |
| `witness_plateaus_up_to_20` | Exact verification of all 8 plateaus $r \in \{3, 5, 8, 10, 13, 15, 17, 20\}$ | **None** (`[]`) |
| `witness_active_drops_up_to_20` | Exact verification of all 11 active drops $r \in \{2, 4, 6, 7, 9, 11, 12, 14, 16, 18, 19\}$ and $\text{aMaxPre}(19) = 11$ | **None** (`[]`) |

---

## 3. Stage 4 Adversarial Critic Resolutions

An adversarial `pro` critic (`6b7bf267-53f5-49cd-8458-f6dc03819a4a`) flagged two structural gaps in the initial Lean pilot, both resolved before this checkpoint:

1. **End-to-End Soundness Composition (`H003Soundness.lean`):** Previously, `strong_induction_sieve`, `contraction_cutoff_lt`, `slope1_translation_lt`, `applyWord_affine`, and `ternary_precision_iff` stood as separate blocks (plus an unused `_hjk` binder). Added forward congruence invariance (`terrasForward`, `T_iter_forward_affine`, `T_iter_mod_pow2`, `terrasForward_mod_pow2`), ternary `ValidWord` invariance (`ValidWord_congr_pow3`), `backward_coalescence_step`, `contraction_certificate_sound`, `slope1_certificate_sound`, and top-level `certificate_sieve_soundness` uniting all lemmas inside `strong_induction_sieve`. Note how positivity $1 \le n'$ under downward slope-1 comes cleanly from `applyWord_pos` on $\mathbb{N}$ rather than the generic $\mathbb{Z}$ division lemma.
2. **Residue-Set Plateau Theorem & Active Drops (`H003Plateau.lean`):** Previously, `plateau_no_minimal_word` proved non-existence of minimal abstract words rather than equivalence of valid residue sets $S_{\text{pre}}(r) = S_{\text{pre}}(r - 1)$, and concrete checks omitted active drops. Added `exists_minimal_contract_prefix`, `CoveredByPre`, `coveredByPre_contraction`, `coveredByPre_mod_pow3`, `plateau_residue_set_invariant` proving exact residue-set equality $\forall x,\ \text{CoveredByPre}(r, x) \iff \text{CoveredByPre}(r - 1, x)$ at plateaus, and `witness_active_drops_up_to_20`.

### Honest Scope & Limitations

- **Abstract Certificates vs. Verified Decision Procedure (`[OPEN]`):** This pilot certifies the mathematical soundness of the `H003` sieve rules, congruence invariance, and `pre(r)` plateau criterion, rather than compiling and running the Rust bitmask search inside Lean via proof by reflection.

---

## 4. Reproduction

```bash
# Build all Lean modules cleanly (zero warnings/errors, 10 jobs)
lake --dir formal build

# Verify zero sorry, axiom, native_decide, or unsafe declarations in source code
rg -n "\b(sorry|axiom|native_decide|unsafe|implemented_by)\b" formal/CollatzLab/

# Inspect exact axiom footprints of every exported theorem
lake --dir formal env lean --stdin <<'EOF'
import CollatzLab
open CollatzLab
#print axioms certificate_sieve_soundness
#print axioms plateau_residue_set_invariant
#print axioms witness_D44_dead_leaf_rescue
EOF
```
