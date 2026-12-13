import CollatzLab.H008BallotBridge

/-!
# CollatzLab.H009MultiBridge

Pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`,
zero `Classical.choice`) machine-checked formalization of the algebraic core of Hypothesis `H009`:

1. Tent quasimode norm and finite-difference sums (`tent_sum_sq`, `tent_diff_sq_sum`):
   For every `L : Nat`,
   - `3 * sumRange (2 * L + 1) (fun x => (min x (2 * L - x)) ^ 2) = 2 * L ^ 3 + L`
   - `sumRange (2 * L) (fun x => tentDiffSq L x) = 2 * L`
2. Tent box injectivity & zero-wrapping preimage closure (`tent_box_injective_and_nowrap`):
   For odd `d` coprime to `3` with `2 ^ (2 * L) * 3 ^ (2 * L) < d`, pairs `(u, w) ∈ [0, 2L]^2`
   map injectively into `Z / dZ`, and interior preimage inputs `(u + 1, w)` and `(u + 1, w - 1)`
   (`1 ≤ u, w ≤ 2 * L - 1`) stay strictly below `d`, are even, and close exactly under `step0` and `step1`.
3. Dyadic bridge-shadow coupling (`dyadic_bridge_shadow`):
   With `inv2 := (d + 1) / 2`, `bridgeVert d m (c + 1) j = (inv2 * bridgeVert d m c (j - 1)) % d`
   for all `1 ≤ j ≤ c + 1 ≤ m` and `Nat.gcd d 6 = 1`.
4. Odd-residue `π`-flip parity law (`odd_residue_pi_flip`):
   For odd `d` and `1 ≤ z < d`, `2 * halfMod d z = if z % 2 = 0 then z else z + d`, and
   `((d + 1) / 2 * z) % d = halfMod d z`.
5. Conjugate mirror symmetry (`conjugate_mirror_steps`):
   For `d % 2 = 1`, `d % 3 ≠ 0`, `1 ≤ z < d`,
   `halfMod d (d - z) = d - halfMod d z` and `step1Mod d (d - z) = d - step1Mod d z`.
6. Graded gauge invariance laws (`graded_gauge_laws`):
   For `h x y := m * x - k * y` on `Int`,
   `h (a + k) (b + m) = h a b`, `h (a + 1) b - h a b = m`, and `h (a + 1) (b + 1) - h a b = m - k`.
7. Linear-in-`k` cylinder injectivity radius (`cylinder_injectivity_radius`):
   For `1 ≤ k`, `3 ^ m < 2 ^ (k - 1)`, and `d := 2 ^ k - 3 ^ m`,
   `(2 ^ a * 3 ^ b) % d ≠ 1` for `0 < a + b ≤ m`, and `(2 ^ a) % d ≠ (3 ^ y) % d`
   for `a < k`, `y ≤ m`, `(a ≠ 0 ∨ y ≠ 0)`.
8. Axiom-free `decide` witnesses for `k = 12` (`m = 6, c = 6, d = 3367`) and
   `k = 16` (`m = 9, c = 7, d = 45853`).
-/

namespace CollatzLab.H009

open CollatzLab.H007 CollatzLab.H008

/-! ## Section 1 — Tent Quasimode Norm & Difference Sums -/

/-- Sum of `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

private theorem sumRange_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ x, x < n → f x = g x) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun x hx => h x (by omega))
    have hk := h k (by omega)
    simp only [sumRange, ih', hk]

private theorem sumRange_add (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [← Nat.add_assoc, sumRange, sumRange, ih, Nat.add_assoc]

private theorem sumRange_succ_front (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [sumRange, ih, sumRange]
    omega

private theorem sumRange_rev (n : Nat) (f : Nat → Nat) :
    sumRange n (fun i => f (n - 1 - i)) = sumRange n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumRange_succ_front]
    have h0 : k + 1 - 1 - 0 = k := by omega
    have hsub : sumRange k (fun i => f (k + 1 - 1 - (i + 1))) =
        sumRange k (fun i => f (k - 1 - i)) := by
      apply sumRange_congr
      intro i _
      have heq : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
      rw [heq]
    rw [h0, hsub, ih, sumRange]
    omega

private theorem sq_sum_pair_formula : ∀ L : Nat,
    3 * (sumRange (L + 1) (fun x => x ^ 2) + sumRange L (fun x => x ^ 2)) = 2 * L ^ 3 + L
  | 0 => by decide
  | n + 1 => by
    have ih := sq_sum_pair_formula n
    have hsplit : sumRange (n + 2) (fun x => x ^ 2) + sumRange (n + 1) (fun x => x ^ 2) =
        (sumRange (n + 1) (fun x => x ^ 2) + sumRange n (fun x => x ^ 2)) +
          (n + 1) ^ 2 + n ^ 2 := by
      rw [sumRange, sumRange]
      omega
    rw [hsplit, Nat.mul_add, Nat.mul_add, ih]
    have hsq1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
      omega
    have hcub : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by
      have h3 : n ^ 3 = n ^ 2 * n := Nat.pow_succ n 2
      have h2 : n ^ 2 = n * n := by simp [Nat.pow_succ]
      have h2nn : 2 * n * n = 2 * (n * n) := by ac_rfl
      calc
        (n + 1) ^ 3 = (n + 1) ^ 2 * (n + 1) := Nat.pow_succ (n + 1) 2
        _ = (n ^ 2 + 2 * n + 1) * (n + 1) := by rw [hsq1]
        _ = (n ^ 2 + 2 * n + 1) * n + (n ^ 2 + 2 * n + 1) * 1 := Nat.mul_add _ n 1
        _ = (n ^ 2 * n + 2 * n * n + 1 * n) + (n ^ 2 + 2 * n + 1) := by
            rw [Nat.add_mul, Nat.add_mul]
            omega
        _ = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by
            rw [h2nn, ← h2, ← h3]
            omega
    rw [hsq1, hcub]
    omega

/-- Exact tent squared-norm identity:
`3 * ∑_{x=0}^{2L} (min x (2L - x))^2 = 2L^3 + L`. -/
theorem tent_sum_sq (L : Nat) :
    3 * sumRange (2 * L + 1) (fun x => (min x (2 * L - x)) ^ 2) = 2 * L ^ 3 + L := by
  have hlen : 2 * L + 1 = (L + 1) + L := by omega
  rw [hlen, sumRange_add]
  have hleft : sumRange (L + 1) (fun x => (min x (2 * L - x)) ^ 2) =
      sumRange (L + 1) (fun x => x ^ 2) := by
    apply sumRange_congr
    intro x hx
    have hle : x ≤ 2 * L - x := by omega
    rw [Nat.min_eq_left hle]
  have hright : sumRange L (fun i => (min (L + 1 + i) (2 * L - (L + 1 + i))) ^ 2) =
      sumRange L (fun x => x ^ 2) := by
    have hc : sumRange L (fun i => (min (L + 1 + i) (2 * L - (L + 1 + i))) ^ 2) =
        sumRange L (fun i => (L - 1 - i) ^ 2) := by
      apply sumRange_congr
      intro i hi
      have hge : 2 * L - (L + 1 + i) ≤ L + 1 + i := by omega
      rw [Nat.min_eq_right hge]
      have hsub : 2 * L - (L + 1 + i) = L - 1 - i := by omega
      rw [hsub]
    rw [hc, sumRange_rev L (fun x => x ^ 2)]
  rw [hleft, hright]
  exact sq_sum_pair_formula L

/-- Signed unit step of the tent function on `[0, 2L]`. -/
def tentDiff (L x : Nat) : Int :=
  ((min x (2 * L - x) : Nat) : Int) - ((min (x + 1) (2 * L - (x + 1)) : Nat) : Int)

/-- Squared tent difference at position `x`. -/
def tentDiffSq (L x : Nat) : Nat :=
  (tentDiff L x).natAbs ^ 2

theorem tentDiff_eq_pm_one {L x : Nat} (hx : x < 2 * L) :
    tentDiff L x = -1 ∨ tentDiff L x = 1 := by
  unfold tentDiff
  by_cases hxl : x < L
  · have h1 : x ≤ 2 * L - x := by omega
    have h2 : x + 1 ≤ 2 * L - (x + 1) := by omega
    rw [Nat.min_eq_left h1, Nat.min_eq_left h2]
    left
    omega
  · have h1 : 2 * L - x ≤ x := by omega
    have h2 : 2 * L - (x + 1) ≤ x + 1 := by omega
    rw [Nat.min_eq_right h1, Nat.min_eq_right h2]
    right
    omega

theorem tentDiffSq_eq_one {L x : Nat} (hx : x < 2 * L) : tentDiffSq L x = 1 := by
  unfold tentDiffSq
  rcases tentDiff_eq_pm_one hx with h | h <;> rw [h] <;> decide

theorem tentDiffSq_eq_int_sq (L x : Nat) :
    ((tentDiffSq L x : Nat) : Int) = tentDiff L x ^ 2 := by
  unfold tentDiffSq
  rw [Int.natCast_pow]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [← Int.natCast_mul]
  exact Int.natAbs_mul_self' (tentDiff L x)

private theorem sumRange_const_one : ∀ n : Nat, sumRange n (fun _ => 1) = n
  | 0 => rfl
  | n + 1 => by rw [sumRange, sumRange_const_one n]

/-- Exact squared finite-difference sum of the tent function:
`∑_{x=0}^{2L-1} (T_L(x) - T_L(x+1))^2 = 2L`. -/
theorem tent_diff_sq_sum (L : Nat) :
    sumRange (2 * L) (fun x => tentDiffSq L x) = 2 * L := by
  have hc : sumRange (2 * L) (fun x => tentDiffSq L x) = sumRange (2 * L) (fun _ => 1) := by
    apply sumRange_congr
    intro x hx
    exact tentDiffSq_eq_one hx
  rw [hc, sumRange_const_one]

/-! ## Section 2 — Tent Box Injectivity & Zero-Wrapping Preimage Closure -/

private theorem pow_pos_local {a : Nat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (pow_pos_local ha n) ha

private theorem pow_le_pow_local {a : Nat} (ha : 1 ≤ a) : ∀ {x y : Nat}, x ≤ y → a ^ x ≤ a ^ y := by
  intro x y hxy
  induction y with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0
    exact Nat.le_refl 1
  | succ n ih =>
    by_cases hxn : x = n + 1
    · subst hxn; exact Nat.le_refl _
    · have hxle : x ≤ n := by omega
      have h1 : a ^ x ≤ a ^ n := ih hxle
      have h2 : a ^ n ≤ a ^ (n + 1) := by
        rw [Nat.pow_succ]
        exact Nat.le_mul_of_pos_right (a ^ n) ha
      exact Nat.le_trans h1 h2

private theorem pow2_mul_pow3_mono {u1 u2 w1 w2 : Nat} (hu : u1 ≤ u2) (hw : w1 ≤ w2) :
    2 ^ u1 * 3 ^ w1 ≤ 2 ^ u2 * 3 ^ w2 :=
  Nat.mul_le_mul (pow_le_pow_local (by omega) hu) (pow_le_pow_local (by omega) hw)

private theorem inv2_mul_two_mod {d : Nat} (hd2 : d % 2 = 1) (hd1 : 1 < d) :
    (((d + 1) / 2) * 2) % d = 1 := by
  have hmul : ((d + 1) / 2) * 2 = d + 1 := by omega
  rw [hmul]
  have h1 : (d + 1) % d = 1 % d := Nat.add_mod_left d 1
  rw [h1, Nat.mod_eq_of_lt hd1]

/-- Injectivity of `[0, 2L]^2` under `(u, w) ↦ 2^u 3^w mod d` and zero-wrapping preimage
closure for interior vertices `1 ≤ u, w ≤ 2L - 1`. -/
theorem tent_box_injective_and_nowrap {L d : Nat}
    (hd2 : d % 2 = 1) (_hd3 : d % 3 ≠ 0) (hbox : 2 ^ (2 * L) * 3 ^ (2 * L) < d) :
    (∀ u1 u2 w1 w2 : Nat, u1 ≤ 2 * L → u2 ≤ 2 * L → w1 ≤ 2 * L → w2 ≤ 2 * L →
      (2 ^ u1 * 3 ^ w1) % d = (2 ^ u2 * 3 ^ w2) % d → u1 = u2 ∧ w1 = w2) ∧
    (∀ u w : Nat, 1 ≤ u → u ≤ 2 * L - 1 → 1 ≤ w → w ≤ 2 * L - 1 →
      2 ^ (u + 1) * 3 ^ w < d ∧
      2 ^ (u + 1) * 3 ^ (w - 1) < d ∧
      (2 ^ (u + 1) * 3 ^ w) % 2 = 0 ∧
      step0 ((d + 1) / 2) d (2 ^ (u + 1) * 3 ^ w) = 2 ^ u * 3 ^ w ∧
      step1 ((d + 1) / 2) 3 d (2 ^ (u + 1) * 3 ^ (w - 1)) = 2 ^ u * 3 ^ w) := by
  have hd_gt1 : 1 < d := by
    have hpos : 0 < 2 ^ (2 * L) * 3 ^ (2 * L) :=
      Nat.mul_pos (pow_pos_local (by omega) _) (pow_pos_local (by omega) _)
    omega
  refine ⟨?_, ?_⟩
  · intro u1 u2 w1 w2 hu1 hu2 hw1 hw2 heq
    have h1 : 2 ^ u1 * 3 ^ w1 < d := Nat.lt_of_le_of_lt (pow2_mul_pow3_mono hu1 hw1) hbox
    have h2 : 2 ^ u2 * 3 ^ w2 < d := Nat.lt_of_le_of_lt (pow2_mul_pow3_mono hu2 hw2) hbox
    exact pow2_mul_pow3_inj h1 h2 heq
  · intro u w hu1 hu2 hw1 hw2
    have hL1 : 1 ≤ L := by omega
    have hu_succ : u + 1 ≤ 2 * L := by omega
    have hw_le : w ≤ 2 * L := by omega
    have hw_sub : w - 1 ≤ 2 * L := by omega
    have hlt1 : 2 ^ (u + 1) * 3 ^ w < d :=
      Nat.lt_of_le_of_lt (pow2_mul_pow3_mono hu_succ hw_le) hbox
    have hlt2 : 2 ^ (u + 1) * 3 ^ (w - 1) < d :=
      Nat.lt_of_le_of_lt (pow2_mul_pow3_mono hu_succ hw_sub) hbox
    have hlt0 : 2 ^ u * 3 ^ w < d :=
      Nat.lt_of_le_of_lt (pow2_mul_pow3_mono (by omega) hw_le) hbox
    have heven : (2 ^ (u + 1) * 3 ^ w) % 2 = 0 := by
      rw [Nat.pow_succ]
      have : (2 ^ u * 2) * 3 ^ w = 2 * (2 ^ u * 3 ^ w) := by ac_rfl
      rw [this]
      omega
    have hinv : (((d + 1) / 2) * 2) % d = 1 := inv2_mul_two_mod hd2 hd_gt1
    have hstep0 : step0 ((d + 1) / 2) d (2 ^ (u + 1) * 3 ^ w) = 2 ^ u * 3 ^ w := by
      unfold step0
      calc
        ((d + 1) / 2 * (2 ^ (u + 1) * 3 ^ w)) % d
            = (((d + 1) / 2 * 2) * (2 ^ u * 3 ^ w)) % d := by
                rw [Nat.pow_succ]
                have : (d + 1) / 2 * (2 ^ u * 2 * 3 ^ w) = ((d + 1) / 2 * 2) * (2 ^ u * 3 ^ w) := by
                  ac_rfl
                rw [this]
        _ = ((((d + 1) / 2 * 2) % d) * ((2 ^ u * 3 ^ w) % d)) % d := Nat.mul_mod _ _ d
        _ = (1 * ((2 ^ u * 3 ^ w) % d)) % d := by rw [hinv]
        _ = (2 ^ u * 3 ^ w) % d := by simp
        _ = 2 ^ u * 3 ^ w := Nat.mod_eq_of_lt hlt0
    have hstep1 : step1 ((d + 1) / 2) 3 d (2 ^ (u + 1) * 3 ^ (w - 1)) = 2 ^ u * 3 ^ w := by
      unfold step1
      have hw_eq : w = (w - 1) + 1 := by omega
      have hrearr : (d + 1) / 2 * 3 * (2 ^ (u + 1) * 3 ^ (w - 1)) =
          ((d + 1) / 2 * 2) * (2 ^ u * 3 ^ w) := by
        rw [Nat.pow_succ]
        have h3 : 3 * 3 ^ (w - 1) = 3 ^ w := by
          calc
            3 * 3 ^ (w - 1) = 3 ^ (w - 1) * 3 := Nat.mul_comm _ _
            _ = 3 ^ ((w - 1) + 1) := (Nat.pow_succ 3 (w - 1)).symm
            _ = 3 ^ w := by rw [← hw_eq]
        calc
          (d + 1) / 2 * 3 * (2 ^ u * 2 * 3 ^ (w - 1))
              = ((d + 1) / 2 * 2) * (2 ^ u * (3 * 3 ^ (w - 1))) := by ac_rfl
          _ = ((d + 1) / 2 * 2) * (2 ^ u * 3 ^ w) := by rw [h3]
      rw [hrearr]
      calc
        (((d + 1) / 2 * 2) * (2 ^ u * 3 ^ w)) % d
            = ((((d + 1) / 2 * 2) % d) * ((2 ^ u * 3 ^ w) % d)) % d := Nat.mul_mod _ _ d
        _ = (1 * ((2 ^ u * 3 ^ w) % d)) % d := by rw [hinv]
        _ = (2 ^ u * 3 ^ w) % d := by simp
        _ = 2 ^ u * 3 ^ w := Nat.mod_eq_of_lt hlt0
    exact ⟨hlt1, hlt2, heven, hstep0, hstep1⟩

/-! ## Section 3 — Dyadic Bridge-Shadow Coupling, `π`-Flip Parity & Mirror Symmetry -/

/-- Modular inverse of `2` for odd modulus `d`. -/
def inv2Of (d : Nat) : Nat := (d + 1) / 2

/-- `2⁻¹ * 3 mod d`. -/
def inv2aOf (d : Nat) : Nat := (3 * inv2Of d) % d

/-- Fast iterative modular exponentiation `a^e mod d`. -/
def powMod (d a : Nat) : Nat → Nat
  | 0 => 1 % d
  | e + 1 => (a * powMod d a e) % d

/-- Canonical bridge vertex `b_j^(c) = 2^{-j} 3^{m - c + j} mod d`. -/
def bridgeVert (d m c j : Nat) : Nat :=
  (powMod d (inv2Of d) j * powMod d 3 (m - c + j)) % d

theorem powMod_eq_pow_mod (d a : Nat) : ∀ e : Nat, powMod d a e = (a ^ e) % d
  | 0 => by simp [powMod]
  | e + 1 => by
    rw [powMod, powMod_eq_pow_mod d a e, Nat.pow_succ, Nat.mul_comm (a ^ e) a]
    calc
      (a * (a ^ e % d)) % d = ((a % d) * ((a ^ e % d) % d)) % d := Nat.mul_mod _ _ d
      _ = ((a % d) * (a ^ e % d)) % d := by rw [Nat.mod_mod]
      _ = (a * a ^ e) % d := (Nat.mul_mod _ _ d).symm

/-- Dyadic bridge-shadow law: `b_j^(c+1) ≡ 2⁻¹ b_{j-1}^(c) (mod d)` for all `1 ≤ j ≤ c + 1 ≤ m`. -/
theorem dyadic_bridge_shadow {d m c j : Nat}
    (_hd : Nat.gcd d 6 = 1) (hj1 : 1 ≤ j) (_hjc : j ≤ c + 1) (hcm : c + 1 ≤ m) :
    bridgeVert d m (c + 1) j = (inv2Of d * bridgeVert d m c (j - 1)) % d := by
  have hexp3 : m - (c + 1) + j = m - c + (j - 1) := by omega
  have hj_eq : j = (j - 1) + 1 := by omega
  have hpow : powMod d (inv2Of d) j = (inv2Of d * powMod d (inv2Of d) (j - 1)) % d := by
    rw [hj_eq]
    rfl
  unfold bridgeVert
  rw [hexp3, hpow]
  calc
    (((inv2Of d * powMod d (inv2Of d) (j - 1)) % d) * powMod d 3 (m - c + (j - 1))) % d
        = ((((inv2Of d * powMod d (inv2Of d) (j - 1)) % d) % d) *
            (powMod d 3 (m - c + (j - 1)) % d)) % d := Nat.mul_mod _ _ d
    _ = (((inv2Of d * powMod d (inv2Of d) (j - 1)) % d) *
            (powMod d 3 (m - c + (j - 1)) % d)) % d := by rw [Nat.mod_mod]
    _ = ((inv2Of d * powMod d (inv2Of d) (j - 1)) * powMod d 3 (m - c + (j - 1))) % d :=
        (Nat.mul_mod _ _ d).symm
    _ = (inv2Of d * (powMod d (inv2Of d) (j - 1) * powMod d 3 (m - c + (j - 1)))) % d := by
        rw [Nat.mul_assoc]
    _ = ((inv2Of d % d) *
          ((powMod d (inv2Of d) (j - 1) * powMod d 3 (m - c + (j - 1))) % d)) % d :=
        Nat.mul_mod _ _ d
    _ = ((inv2Of d % d) *
          (((powMod d (inv2Of d) (j - 1) * powMod d 3 (m - c + (j - 1))) % d) % d)) % d := by
        rw [Nat.mod_mod]
    _ = (inv2Of d * ((powMod d (inv2Of d) (j - 1) * powMod d 3 (m - c + (j - 1))) % d)) % d :=
        (Nat.mul_mod _ _ d).symm

/-- Exact scaling relation `(2 ^ j * bridgeVert d m c j) % d = (3 ^ (m - c + j)) % d`. -/
theorem bridgeVert_scale {d m c j : Nat} (hd2 : d % 2 = 1) (hd1 : 1 < d) :
    (2 ^ j * bridgeVert d m c j) % d = (3 ^ (m - c + j)) % d := by
  unfold bridgeVert
  rw [powMod_eq_pow_mod, powMod_eq_pow_mod]
  have hinv : (inv2Of d * 2) % d = 1 := inv2_mul_two_mod hd2 hd1
  have h2inv : ((2 * inv2Of d) ^ j) % d = 1 % d := by
    induction j with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, Nat.mul_comm 2 (inv2Of d), hinv]
      simp
  have hprod : ((inv2Of d ^ j % d) * (3 ^ (m - c + j) % d)) % d =
      (inv2Of d ^ j * 3 ^ (m - c + j)) % d := (Nat.mul_mod _ _ d).symm
  calc
    (2 ^ j * (((inv2Of d ^ j % d) * (3 ^ (m - c + j) % d)) % d)) % d
        = (2 ^ j * ((inv2Of d ^ j * 3 ^ (m - c + j)) % d)) % d := by rw [hprod]
    _ = ((2 ^ j % d) * (((inv2Of d ^ j * 3 ^ (m - c + j)) % d) % d)) % d := Nat.mul_mod _ _ d
    _ = ((2 ^ j % d) * ((inv2Of d ^ j * 3 ^ (m - c + j)) % d)) % d := by rw [Nat.mod_mod]
    _ = (2 ^ j * (inv2Of d ^ j * 3 ^ (m - c + j))) % d := (Nat.mul_mod _ _ d).symm
    _ = ((2 * inv2Of d) ^ j * 3 ^ (m - c + j)) % d := by
          rw [← Nat.mul_assoc, ← Nat.mul_pow]
    _ = ((((2 * inv2Of d) ^ j) % d) * ((3 ^ (m - c + j)) % d)) % d := Nat.mul_mod _ _ d
    _ = ((1 % d) * ((3 ^ (m - c + j)) % d)) % d := by rw [h2inv]
    _ = (1 * ((3 ^ (m - c + j)) % d)) % d := by rw [Nat.mod_eq_of_lt hd1]
    _ = (3 ^ (m - c + j)) % d := by simp

/-- Balanced halving map `z ↦ 2⁻¹ z mod d` for odd `d` and `0 ≤ z < d`. -/
def halfMod (d z : Nat) : Nat :=
  if z % 2 = 0 then z / 2 else (z + d) / 2

/-- Odd-residue `π`-flip parity law: doubling `halfMod d z` gives `z` when `z` is even and
`z + d` when `z` is odd, and `halfMod d z = ((d + 1) / 2 * z) % d`. -/
theorem odd_residue_pi_flip (d z : Nat) (hd : d % 2 = 1) (hz1 : 1 ≤ z) (hz2 : z < d) :
    2 * halfMod d z = (if z % 2 = 0 then z else z + d) ∧
    ((d + 1) / 2 * z) % d = halfMod d z := by
  unfold halfMod
  let k := d / 2
  have hk_def : d = 2 * k + 1 := by omega
  have hinv_eq : (d + 1) / 2 = k + 1 := by omega
  by_cases hze : z % 2 = 0
  · simp only [hze, ↓reduceIte]
    let q := z / 2
    have hq_def : z = 2 * q := by omega
    have hq_lt : q < d := by omega
    have hdouble : 2 * (z / 2) = z := by omega
    have hmul_eq : (d + 1) / 2 * z = d * q + q := by
      rw [hinv_eq, hq_def, hk_def]
      calc
        (k + 1) * (2 * q) = 2 * k * q + 2 * q := by
          rw [Nat.add_mul, Nat.one_mul]
          ac_rfl
        _ = (2 * k + 1) * q + q := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
    have hmod_eq : ((d + 1) / 2 * z) % d = z / 2 := by
      rw [hmul_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hq_lt]
    exact ⟨hdouble, hmod_eq⟩
  · simp only [hze, ↓reduceIte]
    let q := z / 2
    have hq_def : z = 2 * q + 1 := by omega
    have hsum_even : (z + d) % 2 = 0 := by omega
    have hdouble : 2 * ((z + d) / 2) = z + d := by omega
    have hhalf_eq : (z + d) / 2 = q + k + 1 := by omega
    have hhalf_lt : q + k + 1 < d := by omega
    have hmul_eq : (d + 1) / 2 * z = d * q + (q + k + 1) := by
      rw [hinv_eq, hq_def, hk_def]
      calc
        (k + 1) * (2 * q + 1) = (k + 1) * (2 * q) + (k + 1) * 1 := Nat.mul_add _ _ 1
        _ = 2 * k * q + 2 * q + k + 1 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_one]
          ac_rfl
        _ = (2 * k + 1) * q + (q + k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
    have hmod_eq : ((d + 1) / 2 * z) % d = (z + d) / 2 := by
      rw [hmul_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hhalf_lt, hhalf_eq]
    exact ⟨hdouble, hmod_eq⟩

/-- Odd-branch map `z ↦ 3 · 2⁻¹ z mod d`. -/
def step1Mod (d x : Nat) : Nat :=
  (3 * halfMod d x) % d

private theorem step1Mod_ne_zero {d z : Nat} (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    (hz1 : 1 ≤ z) (hz2 : z < d) : step1Mod d z ≠ 0 := by
  intro hzero
  unfold step1Mod at hzero
  let r := halfMod d z
  have hr1 : 1 ≤ r := by
    change 1 ≤ halfMod d z
    unfold halfMod
    by_cases hze : z % 2 = 0
    · simp only [hze, ↓reduceIte]; omega
    · simp only [hze, ↓reduceIte]; omega
  have hrd : r < d := by
    change halfMod d z < d
    unfold halfMod
    by_cases hze : z % 2 = 0
    · simp only [hze, ↓reduceIte]; omega
    · simp only [hze, ↓reduceIte]; omega
  have hmul : ((3 * r) / d) * d = 3 * r := by
    have hda := Nat.div_add_mod (3 * r) d
    change (3 * r) % d = 0 at hzero
    rw [hzero, Nat.add_zero, Nat.mul_comm] at hda
    exact hda
  cases hq : (3 * r) / d with
  | zero =>
    rw [hq, Nat.zero_mul] at hmul
    omega
  | succ q1 =>
    cases q1 with
    | zero =>
      rw [hq, Nat.one_mul] at hmul
      exact hd3 (by rw [hmul]; exact Nat.mul_mod_right 3 r)
    | succ q2 =>
      cases q2 with
      | zero =>
        rw [hq] at hmul
        have h3half : 3 * (r / 2) = d := by omega
        exact hd3 (by rw [← h3half]; exact Nat.mul_mod_right 3 (r / 2))
      | succ q3 =>
        have h3le : 3 ≤ q3 + 1 + 1 + 1 := by omega
        have hle : 3 * d ≤ (q3 + 1 + 1 + 1) * d := Nat.mul_le_mul_right d h3le
        rw [← hq, hmul] at hle
        omega

/-- Conjugate mirror law: the involution `z ↦ d - z` commutes with `halfMod` and `step1Mod`. -/
theorem conjugate_mirror_steps (d z : Nat) (hd2 : d % 2 = 1) (hd3 : d % 3 ≠ 0)
    (hz1 : 1 ≤ z) (hz2 : z < d) :
    halfMod d (d - z) = d - halfMod d z ∧ step1Mod d (d - z) = d - step1Mod d z := by
  have hhalf : halfMod d (d - z) = d - halfMod d z := by
    unfold halfMod
    by_cases hze : z % 2 = 0
    · have hdz_odd : (d - z) % 2 ≠ 0 := by omega
      simp only [hze, hdz_odd, ↓reduceIte]
      omega
    · have hdz_even : (d - z) % 2 = 0 := by omega
      simp only [hze, hdz_even, ↓reduceIte]
      omega
  have hstep1 : step1Mod d (d - z) = d - step1Mod d z := by
    have hnz : step1Mod d z ≠ 0 := step1Mod_ne_zero hd2 hd3 hz1 hz2
    have hlt_a : step1Mod d (d - z) < d := Nat.mod_lt _ (by omega)
    have hlt_b : step1Mod d z < d := Nat.mod_lt _ (by omega)
    have hr_le : halfMod d z ≤ d := by
      unfold halfMod
      by_cases hze' : z % 2 = 0
      · simp only [hze', ↓reduceIte]; omega
      · simp only [hze', ↓reduceIte]; omega
    have hsum_mod : (step1Mod d (d - z) + step1Mod d z) % d = 0 := by
      unfold step1Mod
      rw [hhalf, ← Nat.add_mod, ← Nat.mul_add, Nat.sub_add_cancel hr_le, Nat.mul_mod_left]
    have hsum_eq : step1Mod d (d - z) + step1Mod d z = d := by
      by_cases hlt_d : step1Mod d (d - z) + step1Mod d z < d
      · rw [Nat.mod_eq_of_lt hlt_d] at hsum_mod
        omega
      · have hsub_lt : step1Mod d (d - z) + step1Mod d z - d < d := by omega
        have hadd : d + (step1Mod d (d - z) + step1Mod d z - d) =
            step1Mod d (d - z) + step1Mod d z := by omega
        rw [← hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hsub_lt] at hsum_mod
        omega
    omega
  exact ⟨hhalf, hstep1⟩

/-! ## Section 4 — Graded Gauge Laws & Linear Cylinder Injectivity Radius -/

/-- Graded gauge laws for `h x y := m * x - k * y` on `Int`:
periodicity under `(k, m)`, `+m` along `step0` `(a + 1, b)`, and `+(m - k)` along `step1` `(a + 1, b + 1)`. -/
theorem graded_gauge_laws (k m a b : Int) :
    let h := fun x y : Int => m * x - k * y
    h (a + k) (b + m) = h a b ∧
    h (a + 1) b - h a b = m ∧
    h (a + 1) (b + 1) - h a b = m - k := by
  intro h
  have h1 : m * (a + k) - k * (b + m) = m * a - k * b := by
    rw [Int.mul_add, Int.mul_add, Int.mul_comm m k]
    omega
  have h2 : (m * (a + 1) - k * b) - (m * a - k * b) = m := by
    rw [Int.mul_add, Int.mul_one]
    omega
  have h3 : (m * (a + 1) - k * (b + 1)) - (m * a - k * b) = m - k := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]
    omega
  exact ⟨h1, h2, h3⟩

private theorem pow2_le_pow3_local : ∀ n : Nat, 2 ^ n ≤ 3 ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (pow2_le_pow3_local n) (by omega)

private theorem odd_pow3_local : ∀ n : Nat, (3 ^ n) % 2 = 1
  | 0 => by decide
  | n + 1 => by
    have ih := odd_pow3_local n
    rw [Nat.pow_succ]
    omega

/-- Linear-in-`k` cylinder injectivity radius on loose denominators `d := 2 ^ k - 3 ^ m`. -/
theorem cylinder_injectivity_radius (k m a b y : Nat) (hk : 1 ≤ k)
    (hloose : 3 ^ m < 2 ^ (k - 1)) :
    let d := 2 ^ k - 3 ^ m
    (0 < a + b → a + b ≤ m → (2 ^ a * 3 ^ b) % d ≠ 1) ∧
    (a < k → y ≤ m → (a ≠ 0 ∨ y ≠ 0) → (2 ^ a) % d ≠ (3 ^ y) % d) := by
  intro d
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    calc
      2 ^ k = 2 ^ ((k - 1) + 1) := by
        congr 1
        omega
      _ = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
      _ = 2 * 2 ^ (k - 1) := Nat.mul_comm _ _
  have hd_gt_half : 2 ^ (k - 1) < d := by
    change 2 ^ (k - 1) < 2 ^ k - 3 ^ m
    omega
  refine ⟨?_, ?_⟩
  · intro hab_pos hab_le heq
    have hprod_le : 2 ^ a * 3 ^ b ≤ 3 ^ m := by
      have h1 : 2 ^ a * 3 ^ b ≤ 3 ^ a * 3 ^ b :=
        Nat.mul_le_mul_right (3 ^ b) (pow2_le_pow3_local a)
      have h2 : 3 ^ a * 3 ^ b = 3 ^ (a + b) := (Nat.pow_add 3 a b).symm
      have h3 : 3 ^ (a + b) ≤ 3 ^ m := pow_le_pow_local (by omega) hab_le
      omega
    have hprod_lt_d : 2 ^ a * 3 ^ b < d := Nat.lt_of_le_of_lt hprod_le (Nat.lt_trans hloose hd_gt_half)
    rw [Nat.mod_eq_of_lt hprod_lt_d] at heq
    have hgt1 : 1 < 2 ^ a * 3 ^ b := by
      by_cases ha0 : a = 0
      · have hb1 : 1 ≤ b := by omega
        have h3b : 3 ≤ 3 ^ b := by
          have : 3 ^ 1 ≤ 3 ^ b := pow_le_pow_local (by omega) hb1
          simpa using this
        rw [ha0, Nat.pow_zero, Nat.one_mul]
        omega
      · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        have h2a : 2 ≤ 2 ^ a := by
          have : 2 ^ 1 ≤ 2 ^ a := pow_le_pow_local (by omega) ha1
          simpa using this
        have h3b_pos : 0 < 3 ^ b := pow_pos_local (by omega) b
        have : 2 * 1 ≤ 2 ^ a * 3 ^ b := Nat.mul_le_mul h2a h3b_pos
        omega
    omega
  · intro ha_lt hy_le hne heq
    have h2a_lt_d : 2 ^ a < d := by
      have hle : 2 ^ a ≤ 2 ^ (k - 1) := pow_le_pow_local (by omega) (by omega)
      omega
    have h3y_lt_d : 3 ^ y < d := by
      have hle : 3 ^ y ≤ 3 ^ m := pow_le_pow_local (by omega) hy_le
      omega
    rw [Nat.mod_eq_of_lt h2a_lt_d, Nat.mod_eq_of_lt h3y_lt_d] at heq
    by_cases ha0 : a = 0
    · have hy1 : 1 ≤ y := by
        rcases hne with h | h
        · exact absurd ha0 h
        · exact Nat.pos_of_ne_zero h
      have h3y : 3 ≤ 3 ^ y := by
        have : 3 ^ 1 ≤ 3 ^ y := pow_le_pow_local (by omega) hy1
        simpa using this
      rw [ha0, Nat.pow_zero] at heq
      omega
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      have heven : (2 ^ a) % 2 = 0 := by
        have ha_eq : a = (a - 1) + 1 := by omega
        rw [ha_eq, Nat.pow_succ]
        omega
      have hodd : (3 ^ y) % 2 = 1 := odd_pow3_local y
      omega

/-! ## Section 5 — Kernel-Checked `decide` Witnesses (`k = 12` & `k = 16`) -/

private def s0Tagged (k m : Nat) : List (Nat × (Nat × Nat)) :=
  let d := 2 ^ k - 3 ^ m
  (List.range (k + 1)).flatMap fun u =>
    (List.range (m + 1)).filterMap fun w =>
      let z := 2 ^ u * 3 ^ w
      if 5 * z < d then
        some (z, (0, m * u + k * w))
      else
        none

private def cMinOf (k m : Nat) : Nat :=
  let d := 2 ^ k - 3 ^ m
  let found := (List.range m).find? fun idx =>
    let c := idx + 1
    5 * 2 ^ (k - c) < d && 5 * 3 ^ (m - c) < d
  match found with
  | some idx => idx + 1
  | none => m

private def multiBridgeTagged (k m cMin cMax : Nat) : List (Nat × (Nat × Nat)) :=
  let d := 2 ^ k - 3 ^ m
  (List.range (cMax + 1 - cMin)).flatMap fun idx =>
    let c := cMin + idx
    (List.range (c - 1)).map fun jdx =>
      let j := jdx + 1
      let v := bridgeVert d m c j
      (v, (m * j, k * (m - c + j)))

private def hEq (a b : Nat × Nat) : Bool :=
  a.1 + b.2 == b.1 + a.2

private def lookupResidue (z : Nat) : List (Nat × (Nat × Nat)) → Option (Nat × Nat)
  | [] => none
  | (r, h) :: rest => if r == z then some h else lookupResidue z rest

private def dedupTaggedAcc (acc : List (Nat × (Nat × Nat))) :
    List (Nat × (Nat × Nat)) → Option (List (Nat × (Nat × Nat)))
  | [] => some acc
  | (z, hz) :: rest =>
    match lookupResidue z acc with
    | none => dedupTaggedAcc ((z, hz) :: acc) rest
    | some hprev => if hEq hprev hz then dedupTaggedAcc acc rest else none

private def allDistinctResidues : List (Nat × (Nat × Nat)) → Bool
  | [] => true
  | (z, _) :: rest =>
    match lookupResidue z rest with
    | none => allDistinctResidues rest
    | some _ => false

private def zeroHBreaks (k m : Nat) (verts : List (Nat × (Nat × Nat))) : Bool :=
  let d := 2 ^ k - 3 ^ m
  let inv2 := inv2Of d
  verts.all fun (z, hz) =>
    let z0 := (inv2 * z) % d
    let z1 := (inv2 * 3 * z) % d
    let ok0 := match lookupResidue z0 verts with
      | none => true
      | some h0 => hEq h0 (hz.1 + m, hz.2)
    let ok1 := match lookupResidue z1 verts with
      | none => true
      | some h1 => hEq h1 (hz.1 + m, hz.2 + k)
    ok0 && ok1

private def bridgeShadowOk (k m cMin cMax : Nat) : Bool :=
  let d := 2 ^ k - 3 ^ m
  let inv2 := inv2Of d
  (List.range (cMax - cMin)).all fun idx =>
    let c := cMin + idx
    (List.range (c + 1)).all fun jdx =>
      let j := jdx + 1
      bridgeVert d m (c + 1) j == (inv2 * bridgeVert d m c (j - 1)) % d

private def b0DiamondResidues (k m c : Nat) : List Nat :=
  (List.range (k - c + 1)).flatMap fun t =>
    (List.range (m - c + 1)).filterMap fun w =>
      if t - w ≤ k - m && 3 ^ w ≤ 2 ^ t then some (2 ^ (k - c - t) * 3 ^ w) else none

private def bkClosureOk (k m c : Nat) : Bool :=
  let d := 2 ^ k - 3 ^ m
  let inv2 := inv2Of d
  let br := (List.range c).map fun j => bridgeVert d m c j
  let b0 := b0DiamondResidues k m c
  let b0Check := br.all fun b =>
    let b0step := (inv2 * b) % d
    !b0.contains b0step && !br.contains b0step
  let stepRec := (List.range (c - 1)).all fun jdx =>
    let j := jdx + 1
    bridgeVert d m c j == (inv2 * 3 * bridgeVert d m c (j - 1)) % d
  b0Check && stepRec

private def multiWitnessOk (k m cMin cMax expectedS0 expectedMB : Nat) : Bool :=
  let s0 := s0Tagged k m
  let mb := multiBridgeTagged k m cMin cMax
  let allTagged := s0 ++ mb
  match dedupTaggedAcc [] allTagged with
  | none => false
  | some dedup =>
    cMinOf k m == cMin &&
    s0.length == expectedS0 &&
    mb.length == expectedMB &&
    allDistinctResidues s0 &&
    allDistinctResidues mb &&
    dedup.length == expectedS0 + expectedMB &&
    zeroHBreaks k m dedup &&
    bridgeShadowOk k m cMin cMax &&
    bkClosureOk k m cMax

/-- Kernel `decide` witness for `k = 12, m = 6, c = 6, d = 3367`:
verifies `c_min = 3`, `S_0(12)` size `36`, multi-bridge size `14`, total disjoint `S_multi(12)` size `50`
with `0` `h`-breaks, all `bridgeVert` shadow transitions across `c = 3..6`, and `B_12` closure. -/
theorem witness_h009_d3367_multi :
    let k := 12
    let m := 6
    let d := 2 ^ k - 3 ^ m
    d = 3367 ∧
    Nat.gcd d 6 = 1 ∧
    inv2Of d = 1684 ∧
    (inv2Of d * 2) % d = 1 ∧
    multiWitnessOk k m 3 6 36 14 = true := by
  decide

/-- Kernel `decide` witness for `k = 16, m = 9, c = 7, d = 45853`:
verifies `c_min = 3`, `S_0(16)` size `66`, multi-bridge size `20`, total disjoint `S_multi(16)` size `86`
with `0` `h`-breaks, all `bridgeVert` shadow transitions across `c = 3..7`, and `B_16` closure. -/
theorem witness_h009_d45853_multi :
    let k := 16
    let m := 9
    let d := 2 ^ k - 3 ^ m
    d = 45853 ∧
    Nat.gcd d 6 = 1 ∧
    inv2Of d = 22927 ∧
    (inv2Of d * 2) % d = 1 ∧
    multiWitnessOk k m 3 7 66 20 = true := by
  decide

end CollatzLab.H009
