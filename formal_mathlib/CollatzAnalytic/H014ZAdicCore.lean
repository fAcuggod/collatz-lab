module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal Classical

namespace CollatzAnalytic

/-!
# H014 Module 1: `q`-Adic Ring `ZAdic q`, Ultrametric, Digit Homeomorphism, and Haar Measure

This module builds the foundational `q`-adic ring `ℤ_q = lim← ℤ/q^r ℤ` for every integer `q ≥ 2`
(in particular every odd `q ≥ 3`, prime or composite):
* `zAdicSubring`, `ZAdic`, `proj`: projective-limit subring, inherited `CommRing`, and level-`r`
  ring homomorphisms `proj q r : ZAdic q →+* ZMod (q ^ r)`.
* `isUnit_two_zmod`, `inv2`, `two_mul_inv2`, `isUnit_two_zadic`, `isUnit_four_zadic`:
  units `2, 4, 2⁻¹` in `ZAdic q` for every odd `q`.
* `ofDigits`, `toDigits`, `proj_eq_iff_digits_eq`: canonical base-`q` digit bijection.
* `firstDiff`, `MetricSpace (ZAdic q)`, `IsUltrametricDist (ZAdic q)`, `toDigitsHomeomorph`,
  `CompactSpace`, `SecondCountableTopology`, `BorelSpace`, and `ediam_cylinder_le`.
* `uniformFin`, `haarZAdic`, `haarZAdic_cylinder`, `haarZAdic_measure_eq_of_cylinders`,
  `measurePreserving_add_const`, `measurePreserving_mul_unit`, `measurePreserving_spine`,
  and exact affine pushforward scaling `haarZAdic_map_psi` / `haarZAdic_map_two_psi`.
-/

/-! ## 1. Projective-limit ring `ZAdic q` and projections -/

/-- Projective-limit subring `{x : ∀ r, ZMod (q^r) | ∀ r, castHom (x (r+1)) = x r}`. -/
def zAdicSubring (q : ℕ) : Subring (∀ r : ℕ, ZMod (q ^ r)) where
  carrier := {x | ∀ r : ℕ,
    ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r)) (x (r + 1)) = x r}
  mul_mem' {x y} hx hy r := by
    change ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r))
      (x (r + 1) * y (r + 1)) = x r * y r
    rw [map_mul, hx r, hy r]
  one_mem' r := by
    change ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r)) 1 = 1
    exact map_one _
  add_mem' {x y} hx hy r := by
    change ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r))
      (x (r + 1) + y (r + 1)) = x r + y r
    rw [map_add, hx r, hy r]
  zero_mem' r := by
    change ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r)) 0 = 0
    exact map_zero _
  neg_mem' {x} hx r := by
    change ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r)) (-x (r + 1)) = -x r
    rw [map_neg, hx r]

/-- The `q`-adic integer ring `ℤ_q` as the projective limit of `ZMod (q ^ r)`. -/
def ZAdic (q : ℕ) : Type := zAdicSubring q

instance instCommRingZAdic (q : ℕ) : CommRing (ZAdic q) :=
  inferInstanceAs (CommRing (zAdicSubring q))

namespace ZAdic

@[ext]
theorem ext {q : ℕ} {x y : ZAdic q} (h : ∀ r : ℕ, x.1 r = y.1 r) : x = y :=
  Subtype.ext (funext h)

@[simp]
lemma zero_val {q : ℕ} (r : ℕ) : (0 : ZAdic q).1 r = 0 := rfl

@[simp]
lemma one_val {q : ℕ} (r : ℕ) : (1 : ZAdic q).1 r = 1 := rfl

@[simp]
lemma add_val {q : ℕ} (x y : ZAdic q) (r : ℕ) : (x + y).1 r = x.1 r + y.1 r := rfl

@[simp]
lemma neg_val {q : ℕ} (x : ZAdic q) (r : ℕ) : (-x).1 r = -x.1 r := rfl

@[simp]
lemma sub_val {q : ℕ} (x y : ZAdic q) (r : ℕ) : (x - y).1 r = x.1 r - y.1 r := rfl

@[simp]
lemma mul_val {q : ℕ} (x y : ZAdic q) (r : ℕ) : (x * y).1 r = x.1 r * y.1 r := rfl

@[simp]
lemma pow_val {q : ℕ} (x : ZAdic q) (n r : ℕ) : (x ^ n).1 r = (x.1 r) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[simp]
lemma natCast_val {q : ℕ} (n r : ℕ) : ((n : ZAdic q)).1 r = (n : ZMod (q ^ r)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, ih]

lemma subsingleton_zmod_pow_zero (q : ℕ) : Subsingleton (ZMod (q ^ 0)) := by
  rw [pow_zero]
  infer_instance

lemma val_zero_eq {q : ℕ} (x y : ZAdic q) : x.1 0 = y.1 0 :=
  have := subsingleton_zmod_pow_zero q
  Subsingleton.elim (x.1 0) (y.1 0)

/-- Canonical projection `ℤ_q →+* ℤ/q^r ℤ`. -/
def proj (q : ℕ) (r : ℕ) : ZAdic q →+* ZMod (q ^ r) where
  toFun x := x.1 r
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
lemma proj_apply {q : ℕ} (r : ℕ) (x : ZAdic q) : proj q r x = x.1 r := rfl

lemma compat {q : ℕ} (x : ZAdic q) (r : ℕ) :
    ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r)) (x.1 (r + 1)) = x.1 r :=
  x.2 r

/-- General projective compatibility `castHom (x.1 r) = x.1 k` for all `k ≤ r`. -/
lemma compat_le {q : ℕ} (x : ZAdic q) {k r : ℕ} (h : k ≤ r) :
    ZMod.castHom (pow_dvd_pow q h) (ZMod (q ^ k)) (x.1 r) = x.1 k := by
  induction r, h using Nat.le_induction with
  | base =>
    simp
  | succ m hkm ih =>
    have hcomp := ZMod.castHom_comp (n := q ^ k) (m := q ^ m) (d := q ^ (m + 1))
      (pow_dvd_pow q hkm) (pow_dvd_pow q (Nat.le_succ m))
    have hstep := RingHom.congr_fun hcomp (x.1 (m + 1))
    dsimp only [RingHom.comp_apply] at hstep
    rw [← hstep, x.compat m, ih]

lemma val_eq_of_le {q : ℕ} {x y : ZAdic q} {k r : ℕ} (h : k ≤ r) (hxy : x.1 r = y.1 r) :
    x.1 k = y.1 k := by
  rw [← x.compat_le h, ← y.compat_le h, hxy]

lemma neZero_of_one_le {q : ℕ} (hq : 1 ≤ q) : NeZero q := ⟨by omega⟩

lemma neZero_pow_of_one_le {q : ℕ} (hq : 1 ≤ q) (r : ℕ) : NeZero (q ^ r) :=
  ⟨Nat.ne_of_gt (pow_pos (by omega : 0 < q) r)⟩

lemma neZero_pow_of_three_le {q : ℕ} (hq3 : 3 ≤ q) (r : ℕ) : NeZero (q ^ r) :=
  neZero_pow_of_one_le (by omega) r

/-! ## 2. Units `2`, `4`, and `inv2` in `ZAdic q` for odd `q` -/

lemma coprime_two_pow {q : ℕ} (hq : Odd q) (r : ℕ) : Nat.Coprime 2 (q ^ r) :=
  (Nat.coprime_two_left.mpr hq).pow_right r

/-- For odd `q`, `2` is a unit in `ZMod (q ^ r)` for every `r`. -/
theorem isUnit_two_zmod {q : ℕ} (hq : Odd q) (r : ℕ) : IsUnit (2 : ZMod (q ^ r)) := by
  have h : IsUnit ((2 : ℕ) : ZMod (q ^ r)) :=
    (ZMod.isUnit_iff_coprime 2 (q ^ r)).mpr (coprime_two_pow hq r)
  simpa using h

/-- Canonical inverse of `2` in `ZMod (q ^ r)`. -/
def inv2Mod (q r : ℕ) : ZMod (q ^ r) := (2 : ZMod (q ^ r))⁻¹

lemma two_mul_inv2Mod {q : ℕ} (hq : Odd q) (r : ℕ) :
    (2 : ZMod (q ^ r)) * inv2Mod q r = 1 := by
  unfold inv2Mod
  exact ZMod.mul_inv_of_unit 2 (isUnit_two_zmod hq r)

lemma inv2Mod_mul_two {q : ℕ} (hq : Odd q) (r : ℕ) :
    inv2Mod q r * (2 : ZMod (q ^ r)) = 1 := by
  rw [mul_comm]
  exact two_mul_inv2Mod hq r

lemma inv2Mod_compat {q : ℕ} (hq : Odd q) (r : ℕ) :
    ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r)) (inv2Mod q (r + 1)) =
      inv2Mod q r := by
  set f := ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r))
  have h1 : (2 : ZMod (q ^ r)) * f (inv2Mod q (r + 1)) = 1 := by
    have h := congrArg f (two_mul_inv2Mod hq (r + 1))
    rw [map_mul, map_ofNat, map_one] at h
    exact h
  calc
    f (inv2Mod q (r + 1)) = 1 * f (inv2Mod q (r + 1)) := (one_mul _).symm
    _ = (inv2Mod q r * 2) * f (inv2Mod q (r + 1)) := by rw [inv2Mod_mul_two hq r]
    _ = inv2Mod q r * (2 * f (inv2Mod q (r + 1))) := by rw [mul_assoc]
    _ = inv2Mod q r := by rw [h1, mul_one]

/-- The element `2⁻¹ ∈ ZAdic q` (equals `0` when `q` is even). -/
def inv2 (q : ℕ) : ZAdic q :=
  if hq : Odd q then
    ⟨fun r => inv2Mod q r, inv2Mod_compat hq⟩
  else 0

lemma inv2_val {q : ℕ} (hq : Odd q) (r : ℕ) : (inv2 q).1 r = inv2Mod q r := by
  have h : inv2 q = ⟨fun r => inv2Mod q r, inv2Mod_compat hq⟩ := by
    unfold inv2
    exact dite_eq_left hq
  rw [h]

theorem two_mul_inv2 {q : ℕ} (hq : Odd q) : (2 : ZAdic q) * inv2 q = 1 := by
  ext r
  simp only [mul_val, one_val, inv2_val hq]
  have h2 : (2 : ZAdic q).1 r = (2 : ZMod (q ^ r)) := by
    simpa using natCast_val (q := q) 2 r
  rw [h2]
  exact two_mul_inv2Mod hq r

theorem inv2_mul_two {q : ℕ} (hq : Odd q) : inv2 q * (2 : ZAdic q) = 1 := by
  rw [mul_comm]
  exact two_mul_inv2 hq

theorem isUnit_two_zadic {q : ℕ} (hq : Odd q) : IsUnit (2 : ZAdic q) :=
  ⟨⟨2, inv2 q, two_mul_inv2 hq, inv2_mul_two hq⟩, rfl⟩

theorem isUnit_inv2_zadic {q : ℕ} (hq : Odd q) : IsUnit (inv2 q) :=
  ⟨⟨inv2 q, 2, inv2_mul_two hq, two_mul_inv2 hq⟩, rfl⟩

theorem isUnit_four_zadic {q : ℕ} (hq : Odd q) : IsUnit (4 : ZAdic q) := by
  have h4 : (4 : ZAdic q) = (2 : ZAdic q) * (2 : ZAdic q) := by norm_num
  rw [h4]
  exact (isUnit_two_zadic hq).mul (isUnit_two_zadic hq)

/-! ## 3. Base-`q` digit bijection `toDigits` and `ofDigits` -/

/-- Natural-number base-`q` prefix sum `∑_{i < r} d(i) q^i`. -/
def natPrefix {q : ℕ} (d : ℕ → Fin q) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, (d i).val * q ^ i

lemma natPrefix_lt {q : ℕ} [NeZero q] (d : ℕ → Fin q) (r : ℕ) :
    natPrefix d r < q ^ r := by
  induction r with
  | zero =>
    simp [natPrefix]
  | succ r ih =>
    unfold natPrefix
    rw [Finset.sum_range_succ]
    change natPrefix d r + (d r).val * q ^ r < q ^ (r + 1)
    have hd : (d r).val + 1 ≤ q := Nat.succ_le_of_lt (d r).isLt
    have hpow : q ^ (r + 1) = q * q ^ r := by rw [pow_succ, mul_comm]
    have hmul : ((d r).val + 1) * q ^ r ≤ q * q ^ r := Nat.mul_le_mul_right _ hd
    calc
      natPrefix d r + (d r).val * q ^ r < q ^ r + (d r).val * q ^ r := by omega
      _ = ((d r).val + 1) * q ^ r := by ring
      _ ≤ q * q ^ r := hmul
      _ = q ^ (r + 1) := hpow.symm

lemma natPrefix_cast {q : ℕ} (d : ℕ → Fin q) (r : ℕ) :
    (natPrefix d r : ZMod (q ^ r)) =
      ∑ i ∈ Finset.range r, ((d i).val : ZMod (q ^ r)) * (q : ZMod (q ^ r)) ^ i := by
  unfold natPrefix
  push_cast
  rfl

/-- Assemble a `q`-adic integer from a stream of base-`q` digits. -/
def ofDigits (q : ℕ) (d : ℕ → Fin q) : ZAdic q :=
  ⟨fun r => ∑ i ∈ Finset.range r, ((d i).val : ZMod (q ^ r)) * (q : ZMod (q ^ r)) ^ i, by
    intro r
    dsimp only
    rw [Finset.sum_range_succ, map_add, map_sum]
    have hlast :
        ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r))
          (((d r).val : ZMod (q ^ (r + 1))) * (q : ZMod (q ^ (r + 1))) ^ r) = 0 := by
      rw [map_mul, map_pow, map_natCast, map_natCast]
      have hqr : ((q : ZMod (q ^ r)) ^ r) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hqr, mul_zero]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_natCast, map_natCast]⟩

@[simp]
lemma ofDigits_val {q : ℕ} (d : ℕ → Fin q) (r : ℕ) :
    (ofDigits q d).1 r =
      ∑ i ∈ Finset.range r, ((d i).val : ZMod (q ^ r)) * (q : ZMod (q ^ r)) ^ i := rfl

lemma ofDigits_val_eq_natPrefix {q : ℕ} (d : ℕ → Fin q) (r : ℕ) :
    (ofDigits q d).1 r = (natPrefix d r : ZMod (q ^ r)) :=
  (natPrefix_cast d r).symm

lemma ofDigits_zmod_val {q : ℕ} [NeZero q] (d : ℕ → Fin q) (r : ℕ) :
    ((ofDigits q d).1 r).val = natPrefix d r := by
  have : NeZero (q ^ r) := ⟨pow_ne_zero r (NeZero.ne q)⟩
  rw [ofDigits_val_eq_natPrefix, ZMod.val_natCast_of_lt (natPrefix_lt d r)]

lemma val_mod_compat {q : ℕ} [NeZero q] (x : ZAdic q) (r : ℕ) :
    (x.1 (r + 1)).val % q ^ r = (x.1 r).val := by
  have : NeZero (q ^ r) := ⟨pow_ne_zero r (NeZero.ne q)⟩
  have h := x.compat r
  have hcast : ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r)) (x.1 (r + 1)) =
      ((x.1 (r + 1)).val : ZMod (q ^ r)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (x.1 (r + 1))]
    rw [map_natCast]
  rw [hcast] at h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast] at hval
  exact hval

/-- Extract the `i`-th base-`q` digit of `x : ZAdic q`. -/
def digit {q : ℕ} [NeZero q] (x : ZAdic q) (i : ℕ) : Fin q :=
  ⟨(x.1 (i + 1)).val / q ^ i, by
    have : NeZero (q ^ (i + 1)) := ⟨pow_ne_zero (i + 1) (NeZero.ne q)⟩
    have hlt : (x.1 (i + 1)).val < q ^ (i + 1) := ZMod.val_lt (x.1 (i + 1))
    have hpow : q ^ (i + 1) = q * q ^ i := by rw [pow_succ, mul_comm]
    exact Nat.div_lt_of_lt_mul (by linarith)⟩

lemma val_eq_natPrefix_digit {q : ℕ} [NeZero q] (x : ZAdic q) (r : ℕ) :
    (x.1 r).val = natPrefix (digit x) r := by
  induction r with
  | zero =>
    have : NeZero (q ^ 0) := ⟨by simp⟩
    have h0 : (x.1 0).val < 1 := by
      simpa [pow_zero] using ZMod.val_lt (x.1 0)
    simp only [natPrefix, Finset.range_zero, Finset.sum_empty]
    omega
  | succ r ih =>
    unfold natPrefix
    rw [Finset.sum_range_succ]
    change (x.1 (r + 1)).val = natPrefix (digit x) r + (digit x r).val * q ^ r
    rw [← ih, ← val_mod_compat x r]
    unfold digit
    dsimp only
    have hdm := Nat.div_add_mod (x.1 (r + 1)).val (q ^ r)
    linarith

lemma ofDigits_digit {q : ℕ} [NeZero q] (x : ZAdic q) :
    ofDigits q (digit x) = x := by
  ext r
  rw [ofDigits_val_eq_natPrefix, ← val_eq_natPrefix_digit x r, ZMod.natCast_zmod_val]

lemma digit_ofDigits {q : ℕ} [NeZero q] (d : ℕ → Fin q) :
    digit (ofDigits q d) = d := by
  funext i
  apply Fin.ext
  unfold digit
  dsimp only
  rw [ofDigits_zmod_val d (i + 1)]
  unfold natPrefix
  rw [Finset.sum_range_succ]
  change (natPrefix d i + (d i).val * q ^ i) / q ^ i = (d i).val
  have hpos : 0 < q ^ i := pow_pos (NeZero.pos q) i
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (natPrefix_lt d i), zero_add]

/-- Canonical base-`q` digit bijection `ZAdic q ≃ (ℕ → Fin q)`. -/
def toDigits (q : ℕ) [NeZero q] : ZAdic q ≃ (ℕ → Fin q) where
  toFun := digit
  invFun := ofDigits q
  left_inv := ofDigits_digit
  right_inv := digit_ofDigits

@[simp]
lemma toDigits_symm_apply {q : ℕ} [NeZero q] (d : ℕ → Fin q) :
    (toDigits q).symm d = ofDigits q d := rfl

lemma proj_eq_iff_digits_eq {q : ℕ} [NeZero q] (x y : ZAdic q) (r : ℕ) :
    x.1 r = y.1 r ↔ ∀ i < r, toDigits q x i = toDigits q y i := by
  constructor
  · intro h i hi
    have hsucc : x.1 (i + 1) = y.1 (i + 1) := val_eq_of_le (Nat.succ_le_of_lt hi) h
    apply Fin.ext
    change (x.1 (i + 1)).val / q ^ i = (y.1 (i + 1)).val / q ^ i
    rw [hsucc]
  · intro h
    rw [← (toDigits q).symm_apply_apply x, ← (toDigits q).symm_apply_apply y]
    simp only [toDigits_symm_apply, ofDigits_val]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h i (Finset.mem_range.mp hi)]

/-! ## 4. Canonical `q`-adic ultrametric `MetricSpace`, topology, and cylinders -/

/-- Metric scale base (`q` for `q ≥ 2`, defaulting to `2` for degenerate `q < 2`). -/
def qBase (q : ℕ) : ℝ := if 2 ≤ q then (q : ℝ) else 2

lemma two_le_qBase (q : ℕ) : (2 : ℝ) ≤ qBase q := by
  unfold qBase
  split_ifs with h
  · exact_mod_cast h
  · exact le_rfl

lemma one_lt_qBase (q : ℕ) : (1 : ℝ) < qBase q := by
  linarith [two_le_qBase q]

lemma qBase_pos (q : ℕ) : (0 : ℝ) < qBase q := by
  linarith [two_le_qBase q]

lemma qBase_inv_pos (q : ℕ) : (0 : ℝ) < (qBase q)⁻¹ :=
  inv_pos.mpr (qBase_pos q)

lemma qBase_inv_lt_one (q : ℕ) : (qBase q)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_qBase q)

@[simp]
lemma qBase_eq_of_two_le {q : ℕ} (hq : 2 ≤ q) : qBase q = (q : ℝ) := by
  unfold qBase
  simp [hq]

/-- The maximum level `n` where `x.1 n = y.1 n` (equivalently the least index `n` where
`toDigits q x n ≠ toDigits q y n`) when `x ≠ y`, and `0` if `x = y`. -/
def firstDiff {q : ℕ} (x y : ZAdic q) : ℕ :=
  if h : ∃ r : ℕ, x.1 r ≠ y.1 r then Nat.find h - 1 else 0

lemma exists_val_ne_of_ne {q : ℕ} {x y : ZAdic q} (hxy : x ≠ y) :
    ∃ r : ℕ, x.1 r ≠ y.1 r := by
  by_contra h
  push Not at h
  exact hxy (ext h)

lemma firstDiff_val_eq {q : ℕ} {x y : ZAdic q} (hxy : x ≠ y) :
    x.1 (firstDiff x y) = y.1 (firstDiff x y) := by
  have hex := exists_val_ne_of_ne hxy
  unfold firstDiff
  rw [dite_eq_left hex]
  have hpos : 0 < Nat.find hex := by
    by_contra h0
    have hzero : Nat.find hex = 0 := by omega
    have hspec := Nat.find_spec hex
    rw [hzero] at hspec
    exact hspec (val_zero_eq x y)
  have hlt : Nat.find hex - 1 < Nat.find hex := by omega
  by_contra hne
  exact Nat.find_min hex hlt hne

lemma firstDiff_succ_val_ne {q : ℕ} {x y : ZAdic q} (hxy : x ≠ y) :
    x.1 (firstDiff x y + 1) ≠ y.1 (firstDiff x y + 1) := by
  have hex := exists_val_ne_of_ne hxy
  unfold firstDiff
  rw [dite_eq_left hex]
  have hpos : 0 < Nat.find hex := by
    by_contra h0
    have hzero : Nat.find hex = 0 := by omega
    have hspec := Nat.find_spec hex
    rw [hzero] at hspec
    exact hspec (val_zero_eq x y)
  have heq : Nat.find hex - 1 + 1 = Nat.find hex := by omega
  rw [heq]
  exact Nat.find_spec hex

lemma val_eq_iff_le_firstDiff {q : ℕ} {x y : ZAdic q} (hxy : x ≠ y) (r : ℕ) :
    x.1 r = y.1 r ↔ r ≤ firstDiff x y := by
  constructor
  · intro hr
    by_contra hgt
    have hle : firstDiff x y + 1 ≤ r := by omega
    exact firstDiff_succ_val_ne hxy (val_eq_of_le hle hr)
  · intro hle
    exact val_eq_of_le hle (firstDiff_val_eq hxy)

lemma firstDiff_comm {q : ℕ} (x y : ZAdic q) : firstDiff x y = firstDiff y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := Ne.symm hxy
    apply le_antisymm
    · exact (val_eq_iff_le_firstDiff hyx _).mp (firstDiff_val_eq hxy).symm
    · exact (val_eq_iff_le_firstDiff hxy _).mp (firstDiff_val_eq hyx).symm

lemma min_firstDiff_le {q : ℕ} {x y z : ZAdic q} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    min (firstDiff x y) (firstDiff y z) ≤ firstDiff x z := by
  rw [← val_eq_iff_le_firstDiff hxz]
  have h1 : x.1 (min (firstDiff x y) (firstDiff y z)) =
      y.1 (min (firstDiff x y) (firstDiff y z)) :=
    (val_eq_iff_le_firstDiff hxy _).mpr (min_le_left _ _)
  have h2 : y.1 (min (firstDiff x y) (firstDiff y z)) =
      z.1 (min (firstDiff x y) (firstDiff y z)) :=
    (val_eq_iff_le_firstDiff hyz _).mpr (min_le_right _ _)
  exact h1.trans h2

lemma firstDiff_digit_ne {q : ℕ} [NeZero q] {x y : ZAdic q} (hxy : x ≠ y) :
    toDigits q x (firstDiff x y) ≠ toDigits q y (firstDiff x y) := by
  intro heq
  have hall : ∀ i < firstDiff x y + 1, toDigits q x i = toDigits q y i := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact (proj_eq_iff_digits_eq x y (firstDiff x y)).mp (firstDiff_val_eq hxy) i hlt
    · exact heq
  exact firstDiff_succ_val_ne hxy ((proj_eq_iff_digits_eq x y (firstDiff x y + 1)).mpr hall)

lemma firstDiff_digit_eq_of_lt {q : ℕ} [NeZero q] {x y : ZAdic q} (hxy : x ≠ y) {i : ℕ}
    (hi : i < firstDiff x y) :
    toDigits q x i = toDigits q y i :=
  (proj_eq_iff_digits_eq x y (firstDiff x y)).mp (firstDiff_val_eq hxy) i hi

/-- Canonical `q`-adic ultrametric distance on `ZAdic q`. -/
def zDist {q : ℕ} (x y : ZAdic q) : ℝ :=
  if x = y then 0 else ((qBase q)⁻¹) ^ (firstDiff x y)

lemma zDist_self {q : ℕ} (x : ZAdic q) : zDist x x = 0 := by
  simp [zDist]

lemma zDist_comm {q : ℕ} (x y : ZAdic q) : zDist x y = zDist y x := by
  unfold zDist
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h', firstDiff_comm]

lemma zDist_nonneg {q : ℕ} (x y : ZAdic q) : 0 ≤ zDist x y := by
  unfold zDist
  split_ifs
  · exact le_rfl
  · exact pow_nonneg (le_of_lt (qBase_inv_pos q)) _

lemma eq_of_zDist_eq_zero {q : ℕ} {x y : ZAdic q} (h : zDist x y = 0) : x = y := by
  by_contra hxy
  unfold zDist at h
  rw [ite_eq_right hxy] at h
  have hpos : (0 : ℝ) < ((qBase q)⁻¹) ^ (firstDiff x y) := pow_pos (qBase_inv_pos q) _
  linarith

lemma zDist_triangle_max {q : ℕ} (x y z : ZAdic q) :
    zDist x z ≤ max (zDist x y) (zDist y z) := by
  by_cases hxz : x = z
  · subst hxz
    rw [zDist_self]
    exact le_max_of_le_left (zDist_nonneg x y)
  · by_cases hxy : x = y
    · subst hxy
      exact le_max_right _ _
    · by_cases hyz : y = z
      · subst hyz
        exact le_max_left _ _
      · unfold zDist
        rw [ite_eq_right hxz, ite_eq_right hxy, ite_eq_right hyz]
        have hmin := min_firstDiff_le hxy hyz hxz
        have h0 : (0 : ℝ) < (qBase q)⁻¹ := qBase_inv_pos q
        have h1 : (qBase q)⁻¹ ≤ 1 := le_of_lt (qBase_inv_lt_one q)
        rcases le_total (firstDiff x y) (firstDiff y z) with hle | hle
        · rw [min_eq_left hle] at hmin
          exact le_max_of_le_left (pow_le_pow_of_le_one (le_of_lt h0) h1 hmin)
        · rw [min_eq_right hle] at hmin
          exact le_max_of_le_right (pow_le_pow_of_le_one (le_of_lt h0) h1 hmin)

instance instMetricSpaceZAdic (q : ℕ) : MetricSpace (ZAdic q) where
  dist := zDist
  dist_self := zDist_self
  dist_comm := zDist_comm
  dist_triangle x y z := by
    have hmax := zDist_triangle_max x y z
    have h1 := zDist_nonneg x y
    have h2 := zDist_nonneg y z
    have hle : max (zDist x y) (zDist y z) ≤ zDist x y + zDist y z :=
      max_le (by linarith) (by linarith)
    exact hmax.trans hle
  eq_of_dist_eq_zero := eq_of_zDist_eq_zero

instance instIsUltrametricDistZAdic (q : ℕ) : IsUltrametricDist (ZAdic q) :=
  ⟨zDist_triangle_max⟩

instance instMeasurableSpaceZAdic (q : ℕ) : MeasurableSpace (ZAdic q) :=
  borel (ZAdic q)

instance instBorelSpaceZAdic (q : ℕ) : BorelSpace (ZAdic q) := ⟨rfl⟩

lemma dist_def {q : ℕ} (x y : ZAdic q) :
    dist x y = if x = y then 0 else ((qBase q)⁻¹) ^ (firstDiff x y) := rfl

/-- Explicit distance formula `dist x y = if x = y then 0 else ((q : ℝ)⁻¹) ^ (firstDiff x y)`
for every `q ≥ 2`. -/
theorem dist_eq {q : ℕ} (hq : 2 ≤ q) (x y : ZAdic q) :
    dist x y = if x = y then 0 else ((q : ℝ)⁻¹) ^ (firstDiff x y) := by
  simp [dist_def, qBase_eq_of_two_le hq]

lemma val_eq_iff_dist_le {q : ℕ} (x y : ZAdic q) (r : ℕ) :
    x.1 r = y.1 r ↔ dist x y ≤ ((qBase q)⁻¹) ^ r := by
  by_cases hxy : x = y
  · subst hxy
    simp only [dist_self, true_iff]
    exact pow_nonneg (le_of_lt (qBase_inv_pos q)) r
  · rw [val_eq_iff_le_firstDiff hxy, dist_def, ite_eq_right hxy]
    exact (pow_le_pow_iff_right_of_lt_one₀ (qBase_inv_pos q) (qBase_inv_lt_one q)).symm

lemma val_succ_eq_iff_dist_lt {q : ℕ} (x y : ZAdic q) (r : ℕ) :
    x.1 (r + 1) = y.1 (r + 1) ↔ dist x y < ((qBase q)⁻¹) ^ r := by
  by_cases hxy : x = y
  · subst hxy
    simp only [dist_self, true_iff]
    exact pow_pos (qBase_inv_pos q) r
  · rw [val_eq_iff_le_firstDiff hxy, dist_def, ite_eq_right hxy]
    rw [pow_lt_pow_iff_right_of_lt_one₀ (qBase_inv_pos q) (qBase_inv_lt_one q)]
    omega

/-! ## 5. Digit homeomorphism, compactness, second-countability, and cylinders -/

lemma continuous_toDigits (q : ℕ) [NeZero q] : Continuous (toDigits q) := by
  rw [continuous_pi_iff]
  intro i
  rw [continuous_discrete_rng]
  intro a
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨((qBase q)⁻¹) ^ i, pow_pos (qBase_inv_pos q) i, ?_⟩
  intro y hy
  have hlt : dist y x < ((qBase q)⁻¹) ^ i := hy
  have hval : y.1 (i + 1) = x.1 (i + 1) := (val_succ_eq_iff_dist_lt y x i).mpr hlt
  have hdig : toDigits q y i = toDigits q x i :=
    (proj_eq_iff_digits_eq y x (i + 1)).mp hval i (Nat.lt_succ_self i)
  simpa [Set.mem_preimage, Set.mem_singleton_iff, hdig] using hx

lemma continuous_ofDigits (q : ℕ) [NeZero q] : Continuous (ofDigits q) := by
  rw [continuous_iff_continuousAt]
  intro d
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (qBase_inv_lt_one q)
  have hU_open : IsOpen {d' : ℕ → Fin q | ∀ i ∈ Finset.range r, d' i = d i} := by
    have heq : {d' : ℕ → Fin q | ∀ i ∈ Finset.range r, d' i = d i} =
        ⋂ i ∈ Finset.range r, (fun d' : ℕ → Fin q => d' i) ⁻¹' {d i} := by
      ext d'; simp
    rw [heq]
    exact isOpen_biInter_finset fun i _ =>
      (isOpen_discrete {d i}).preimage (continuous_apply i)
  have hd_mem : d ∈ {d' : ℕ → Fin q | ∀ i ∈ Finset.range r, d' i = d i} := fun _ _ => rfl
  refine Filter.mem_of_superset (hU_open.mem_nhds hd_mem) ?_
  intro d' hd'
  have hval : (ofDigits q d').1 r = (ofDigits q d).1 r := by
    rw [proj_eq_iff_digits_eq]
    intro i hi
    change digit (ofDigits q d') i = digit (ofDigits q d) i
    rw [digit_ofDigits, digit_ofDigits]
    exact hd' i (Finset.mem_range.mpr hi)
  have hle : dist (ofDigits q d') (ofDigits q d) ≤ ((qBase q)⁻¹) ^ r :=
    (val_eq_iff_dist_le _ _ r).mp hval
  exact lt_of_le_of_lt hle hr

/-- Canonical homeomorphism `ZAdic q ≃ₜ (ℕ → Fin q)` with `Fin q` discrete. -/
def toDigitsHomeomorph (q : ℕ) [NeZero q] : ZAdic q ≃ₜ (ℕ → Fin q) where
  toEquiv := toDigits q
  continuous_toFun := continuous_toDigits q
  continuous_invFun := continuous_ofDigits q

instance instCompactSpaceZAdic (q : ℕ) [NeZero q] : CompactSpace (ZAdic q) :=
  (toDigitsHomeomorph q).symm.compactSpace

instance instSecondCountableTopologyZAdic (q : ℕ) [NeZero q] :
    SecondCountableTopology (ZAdic q) :=
  (toDigitsHomeomorph q).secondCountableTopology

lemma measurable_toDigits (q : ℕ) [NeZero q] : Measurable (toDigits q) :=
  (continuous_toDigits q).measurable

lemma measurable_ofDigits (q : ℕ) [NeZero q] : Measurable (ofDigits q) :=
  (continuous_ofDigits q).measurable

/-- Level-`r` cylinder `{x : ZAdic q | proj q r x = a}`. -/
def cylinder (q : ℕ) (r : ℕ) (a : ZMod (q ^ r)) : Set (ZAdic q) :=
  {x : ZAdic q | proj q r x = a}

@[simp]
lemma mem_cylinder {q : ℕ} {r : ℕ} {a : ZMod (q ^ r)} {x : ZAdic q} :
    x ∈ cylinder q r a ↔ x.1 r = a := Iff.rfl

lemma cylinder_zero {q : ℕ} (a : ZMod (q ^ 0)) : cylinder q 0 a = Set.univ := by
  have := subsingleton_zmod_pow_zero q
  ext x
  simp only [mem_cylinder, Set.mem_univ, iff_true]
  exact Subsingleton.elim (x.1 0) a

lemma continuous_proj (q : ℕ) (r : ℕ) : Continuous (proj q r) := by
  rw [continuous_discrete_rng]
  intro a
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨((qBase q)⁻¹) ^ r, pow_pos (qBase_inv_pos q) r, ?_⟩
  intro y hy
  have hle : dist y x ≤ ((qBase q)⁻¹) ^ r := le_of_lt hy
  have hval : y.1 r = x.1 r := (val_eq_iff_dist_le y x r).mpr hle
  simpa [Set.mem_preimage, Set.mem_singleton_iff, hval] using hx

lemma isClopen_cylinder (q : ℕ) (r : ℕ) (a : ZMod (q ^ r)) :
    IsClopen (cylinder q r a) := by
  have hpre : cylinder q r a = (proj q r) ⁻¹' {a} := rfl
  rw [hpre]
  exact (isClopen_discrete {a}).preimage (continuous_proj q r)

lemma isOpen_cylinder (q : ℕ) (r : ℕ) (a : ZMod (q ^ r)) :
    IsOpen (cylinder q r a) :=
  (isClopen_cylinder q r a).isOpen

lemma isClosed_cylinder (q : ℕ) (r : ℕ) (a : ZMod (q ^ r)) :
    IsClosed (cylinder q r a) :=
  (isClopen_cylinder q r a).isClosed

lemma measurableSet_cylinder (q : ℕ) (r : ℕ) (a : ZMod (q ^ r)) :
    MeasurableSet (cylinder q r a) :=
  (isOpen_cylinder q r a).measurableSet

lemma measurable_proj (q : ℕ) (r : ℕ) : Measurable (proj q r) :=
  (continuous_proj q r).measurable

/-- Exact diameter bound `ediam (cylinder q r a) ≤ ((q : ℝ≥0∞)⁻¹) ^ r` for every `q ≥ 2`. -/
theorem ediam_cylinder_le {q : ℕ} (hq : 2 ≤ q) (r : ℕ) (a : ZMod (q ^ r)) :
    Metric.ediam (cylinder q r a) ≤ ((q : ℝ≥0∞)⁻¹) ^ r := by
  rw [Metric.ediam_le_iff]
  intro x hx y hy
  have hval : x.1 r = y.1 r := hx.trans hy.symm
  have hdist : dist x y ≤ ((q : ℝ)⁻¹) ^ r := by
    have h := (val_eq_iff_dist_le x y r).mp hval
    rwa [qBase_eq_of_two_le hq] at h
  rw [edist_dist]
  calc
    ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal (((q : ℝ)⁻¹) ^ r) :=
      ENNReal.ofReal_le_ofReal hdist
    _ = ((q : ℝ≥0∞)⁻¹) ^ r := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
      simp

/-! ## 6. Cylinder `π`-system and uniqueness of finite Borel measures -/

/-- The family of all level-`r` cylinders in `ZAdic q`. -/
def cylinderSystem (q : ℕ) : Set (Set (ZAdic q)) :=
  {S | ∃ (r : ℕ) (a : ZMod (q ^ r)), S = cylinder q r a}

lemma isPiSystem_cylinderSystem (q : ℕ) : IsPiSystem (cylinderSystem q) := by
  rintro S₁ ⟨r₁, a₁, rfl⟩ S₂ ⟨r₂, a₂, rfl⟩ ⟨x, hx₁, hx₂⟩
  rcases le_total r₁ r₂ with hle | hle
  · refine ⟨r₂, a₂, ?_⟩
    ext y
    constructor
    · exact fun hy => hy.2
    · intro hy2
      refine ⟨?_, hy2⟩
      change y.1 r₁ = a₁
      rw [← hx₁]
      exact val_eq_of_le hle (hy2.trans hx₂.symm)
  · refine ⟨r₁, a₁, ?_⟩
    ext y
    constructor
    · exact fun hy => hy.1
    · intro hy1
      refine ⟨hy1, ?_⟩
      change y.1 r₂ = a₂
      rw [← hx₂]
      exact val_eq_of_le hle (hy1.trans hx₁.symm)

lemma countable_zmod (n : ℕ) : Countable (ZMod n) := by
  cases n with
  | zero => exact inferInstanceAs (Countable ℤ)
  | succ n => infer_instance

lemma countable_cylinderSystem (q : ℕ) : (cylinderSystem q).Countable := by
  have : ∀ r : ℕ, Countable (ZMod (q ^ r)) := fun r => countable_zmod (q ^ r)
  have hsub : cylinderSystem q ⊆
      Set.range (fun p : Σ r : ℕ, ZMod (q ^ r) => cylinder q p.1 p.2) := by
    rintro S ⟨r, a, rfl⟩
    exact ⟨⟨r, a⟩, rfl⟩
  exact (Set.countable_range _).mono hsub

lemma borel_eq_generateFrom_cylinderSystem (q : ℕ) :
    (inferInstance : MeasurableSpace (ZAdic q)) =
      MeasurableSpace.generateFrom (cylinderSystem q) := by
  apply le_antisymm
  · change borel (ZAdic q) ≤ MeasurableSpace.generateFrom (cylinderSystem q)
    refine MeasurableSpace.generateFrom_le ?_
    intro U hU
    have hU_eq : U = ⋃ S ∈ {S ∈ cylinderSystem q | S ⊆ U}, S := by
      ext x
      constructor
      · intro hx
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
        obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (qBase_inv_lt_one q)
        refine Set.mem_iUnion₂.mpr ⟨cylinder q r (x.1 r), ⟨⟨r, x.1 r, rfl⟩, ?_⟩, rfl⟩
        intro y hy
        apply hball
        show dist y x < ε
        exact lt_of_le_of_lt ((val_eq_iff_dist_le y x r).mp hy) hr
      · intro hx
        rcases Set.mem_iUnion₂.mp hx with ⟨S, ⟨_, hSU⟩, hxS⟩
        exact hSU hxS
    rw [hU_eq]
    refine MeasurableSet.biUnion ((countable_cylinderSystem q).mono (fun _ h => h.1)) ?_
    intro S hS
    exact MeasurableSpace.measurableSet_generateFrom hS.1
  · refine MeasurableSpace.generateFrom_le ?_
    rintro S ⟨r, a, rfl⟩
    exact measurableSet_cylinder q r a

/-- Reusable uniqueness lemma: two Borel measures on `ZAdic q` (with the first finite)
agree if they assign equal mass to every cylinder `cylinder q r a`. -/
theorem haarZAdic_measure_eq_of_cylinders {q : ℕ} {μ ν : Measure (ZAdic q)}
    [IsFiniteMeasure μ]
    (h : ∀ (r : ℕ) (a : ZMod (q ^ r)), μ (cylinder q r a) = ν (cylinder q r a)) :
    μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion (cylinderSystem q)
    (fun _ => cylinder q 0 0) (borel_eq_generateFrom_cylinderSystem q)
    (isPiSystem_cylinderSystem q) ?_ ?_ ?_ ?_
  · simp [cylinder_zero, Set.iUnion_const]
  · intro _; exact ⟨0, 0, rfl⟩
  · intro _; exact measure_ne_top μ _
  · rintro S ⟨r, a, rfl⟩
    exact h r a

/-! ## 7. Uniform measure `uniformFin`, Haar measure `haarZAdic`, and invariances -/

/-- Uniform probability measure on `Fin q`. -/
def uniformFin (q : ℕ) : Measure (Fin q) :=
  ((q : ℝ≥0∞)⁻¹) • Measure.count

@[simp]
lemma uniformFin_singleton (q : ℕ) (a : Fin q) :
    uniformFin q {a} = (q : ℝ≥0∞)⁻¹ := by
  simp [uniformFin]

instance instIsProbabilityMeasureUniformFin (q : ℕ) [NeZero q] :
    IsProbabilityMeasure (uniformFin q) := by
  constructor
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqtop : (q : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top q
  simp only [uniformFin, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel hq0 hqtop

/-- Normalized Haar probability measure on `ZAdic q` via the base-`q` digit homeomorphism. -/
def haarZAdic (q : ℕ) : Measure (ZAdic q) :=
  Measure.map (ofDigits q) (Measure.infinitePi (fun _ : ℕ => uniformFin q))

instance instIsProbabilityMeasureHaarZAdic (q : ℕ) [NeZero q] :
    IsProbabilityMeasure (haarZAdic q) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_ofDigits q).aemeasurable).mpr inferInstance

lemma natPrefix_digits_of_val {q : ℕ} [NeZero q] {r m : ℕ} (hm : m < q ^ r) :
    natPrefix (fun i : ℕ => (⟨(m / q ^ i) % q, Nat.mod_lt _ (NeZero.pos q)⟩ : Fin q)) r = m := by
  induction r generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    simp [natPrefix]
    omega
  | succ r ih =>
    unfold natPrefix
    rw [Finset.sum_range_succ]
    change natPrefix (fun i : ℕ => (⟨(m / q ^ i) % q, _⟩ : Fin q)) r +
      ((m / q ^ r) % q) * q ^ r = m
    have hqpos : 0 < q := NeZero.pos q
    have hmod_lt : m % q ^ r < q ^ r := Nat.mod_lt m (pow_pos hqpos r)
    have hdiv_lt : m / q ^ r < q := by
      have hpow : q ^ (r + 1) = q * q ^ r := by rw [pow_succ, mul_comm]
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hcong :
        natPrefix (fun i : ℕ => (⟨(m / q ^ i) % q, Nat.mod_lt _ hqpos⟩ : Fin q)) r =
          natPrefix (fun i : ℕ => (⟨((m % q ^ r) / q ^ i) % q, Nat.mod_lt _ hqpos⟩ : Fin q)) r := by
      unfold natPrefix
      refine Finset.sum_congr rfl fun i hi => ?_
      have hir : i < r := Finset.mem_range.mp hi
      have hpow_dvd : q ^ (i + 1) ∣ q ^ r := pow_dvd_pow q (Nat.succ_le_of_lt hir)
      have hdiv_mod : (m % q ^ r) / q ^ i % q = (m / q ^ i) % q := by
        obtain ⟨t, ht⟩ := hpow_dvd
        have hdm := Nat.div_add_mod m (q ^ r)
        set c := m / q ^ r
        set rem := m % q ^ r
        have hm_eq : m = rem + (c * t * q) * q ^ i := by
          have : q ^ r = q ^ i * (q * t) := by
            rw [ht, pow_succ]
            ring
          calc
            m = q ^ r * c + rem := hdm.symm
            _ = rem + (c * t * q) * q ^ i := by rw [this]; ring
        rw [hm_eq, Nat.add_mul_div_right _ _ (pow_pos hqpos i)]
        have hmul_q : (c * t * q) = (c * t) * q := rfl
        rw [hmul_q, Nat.add_mul_mod_self_right]
      simp [hdiv_mod]
    rw [hcong, ih hmod_lt, Nat.mod_eq_of_lt hdiv_lt]
    have hdm := Nat.div_add_mod m (q ^ r)
    linarith

lemma ofDigits_preimage_cylinder {q : ℕ} [NeZero q] (r : ℕ) (a : ZMod (q ^ r)) :
    ofDigits q ⁻¹' cylinder q r a =
      Set.pi (Finset.range r : Set ℕ)
        (fun i => {(⟨(a.val / q ^ i) % q, Nat.mod_lt _ (NeZero.pos q)⟩ : Fin q)}) := by
  have : NeZero (q ^ r) := ⟨pow_ne_zero r (NeZero.ne q)⟩
  let d₀ : ℕ → Fin q := fun i => ⟨(a.val / q ^ i) % q, Nat.mod_lt _ (NeZero.pos q)⟩
  have hd₀_val : (ofDigits q d₀).1 r = a := by
    rw [ofDigits_val_eq_natPrefix, natPrefix_digits_of_val (ZMod.val_lt a), ZMod.natCast_zmod_val]
  ext d
  simp only [Set.mem_preimage, mem_cylinder, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
    Set.mem_singleton_iff]
  conv_lhs => rw [← hd₀_val]
  rw [proj_eq_iff_digits_eq]
  simp only [toDigits, Equiv.coe_fn_mk, digit_ofDigits]
  rfl

/-- Exact Haar measure of every level-`r` cylinder: `haarZAdic q (cylinder q r a) = (q⁻¹)^r`. -/
theorem haarZAdic_cylinder {q : ℕ} (hq : 1 ≤ q) (r : ℕ) (a : ZMod (q ^ r)) :
    haarZAdic q (cylinder q r a) = ((q : ℝ≥0∞)⁻¹) ^ r := by
  have : NeZero q := neZero_of_one_le hq
  rw [haarZAdic, Measure.map_apply (measurable_ofDigits q) (measurableSet_cylinder q r a),
    ofDigits_preimage_cylinder r a,
    Measure.infinitePi_pi (fun _ => uniformFin q) (fun _ _ => measurableSet_singleton _)]
  simp

lemma continuous_add_const {q : ℕ} (c : ZAdic q) : Continuous (fun z : ZAdic q => z + c) := by
  refine Isometry.continuous ?_
  intro x y
  change edist (x + c) (y + c) = edist x y
  rw [edist_dist, edist_dist]
  congr 1
  by_cases hxy : x = y
  · subst hxy; simp
  · have hxy' : x + c ≠ y + c := fun h => hxy (add_right_cancel h)
    simp only [dist_def, ite_eq_right hxy, ite_eq_right hxy']
    congr 1
    apply le_antisymm
    · rw [← val_eq_iff_le_firstDiff hxy]
      have h := firstDiff_val_eq hxy'
      simp only [add_val] at h
      exact add_right_cancel h
    · rw [← val_eq_iff_le_firstDiff hxy']
      simp only [add_val]
      rw [firstDiff_val_eq hxy]

lemma continuous_mul_const {q : ℕ} (c : ZAdic q) : Continuous (fun z : ZAdic q => c * z) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (qBase_inv_lt_one q)
  refine ⟨((qBase q)⁻¹) ^ r, pow_pos (qBase_inv_pos q) r, ?_⟩
  intro y hy
  have hval : y.1 r = x.1 r := (val_eq_iff_dist_le y x r).mpr (le_of_lt hy)
  have hmul : (c * y).1 r = (c * x).1 r := by simp [hval]
  exact lt_of_le_of_lt ((val_eq_iff_dist_le _ _ r).mp hmul) hr

/-- Translation invariance of `haarZAdic q`. -/
theorem measurePreserving_add_const {q : ℕ} (hq : 1 ≤ q) (c : ZAdic q) :
    MeasurePreserving (fun z : ZAdic q => z + c) (haarZAdic q) (haarZAdic q) := by
  have : NeZero q := neZero_of_one_le hq
  have hm : Measurable (fun z : ZAdic q => z + c) := (continuous_add_const c).measurable
  refine ⟨hm, ?_⟩
  have : IsProbabilityMeasure (Measure.map (fun z : ZAdic q => z + c) (haarZAdic q)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine haarZAdic_measure_eq_of_cylinders fun r a => ?_
  rw [Measure.map_apply hm (measurableSet_cylinder q r a)]
  have hpre : (fun z : ZAdic q => z + c) ⁻¹' cylinder q r a = cylinder q r (a - c.1 r) := by
    ext z
    simp only [Set.mem_preimage, mem_cylinder, add_val]
    exact eq_sub_iff_add_eq.symm
  rw [hpre, haarZAdic_cylinder hq r (a - c.1 r), haarZAdic_cylinder hq r a]

/-- Unit-scaling invariance of `haarZAdic q` for every unit `u ∈ (ZAdic q)ˣ`. -/
theorem measurePreserving_mul_unit {q : ℕ} (hq : 1 ≤ q) {u : ZAdic q} (hu : IsUnit u) :
    MeasurePreserving (fun z : ZAdic q => u * z) (haarZAdic q) (haarZAdic q) := by
  have : NeZero q := neZero_of_one_le hq
  have hm : Measurable (fun z : ZAdic q => u * z) := (continuous_mul_const u).measurable
  refine ⟨hm, ?_⟩
  have : IsProbabilityMeasure (Measure.map (fun z : ZAdic q => u * z) (haarZAdic q)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have hv' : u * v = 1 := by rwa [mul_comm] at hv
  refine haarZAdic_measure_eq_of_cylinders fun r a => ?_
  rw [Measure.map_apply hm (measurableSet_cylinder q r a)]
  have hpre : (fun z : ZAdic q => u * z) ⁻¹' cylinder q r a = cylinder q r (v.1 r * a) := by
    ext z
    simp only [Set.mem_preimage, mem_cylinder, mul_val]
    constructor
    · intro h
      have h1 : v.1 r * (u.1 r * z.1 r) = v.1 r * a := congrArg (v.1 r * ·) h
      have hvu : v.1 r * u.1 r = 1 := by
        simpa [mul_val, one_val] using congrArg (fun w : ZAdic q => w.1 r) hv
      rw [← mul_assoc, hvu, one_mul] at h1
      exact h1
    · intro h
      have h1 : u.1 r * z.1 r = u.1 r * (v.1 r * a) := congrArg (u.1 r * ·) h
      have huv : u.1 r * v.1 r = 1 := by
        simpa [mul_val, one_val] using congrArg (fun w : ZAdic q => w.1 r) hv'
      rw [← mul_assoc, huv, one_mul] at h1
      exact h1
  rw [hpre, haarZAdic_cylinder hq r (v.1 r * a), haarZAdic_cylinder hq r a]

theorem measurePreserving_mul_two {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    MeasurePreserving (fun z : ZAdic q => (2 : ZAdic q) * z) (haarZAdic q) (haarZAdic q) :=
  measurePreserving_mul_unit (by omega) (isUnit_two_zadic hq)

theorem measurePreserving_mul_four {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    MeasurePreserving (fun z : ZAdic q => (4 : ZAdic q) * z) (haarZAdic q) (haarZAdic q) :=
  measurePreserving_mul_unit (by omega) (isUnit_four_zadic hq)

theorem measurePreserving_mul_inv2 {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    MeasurePreserving (fun z : ZAdic q => inv2 q * z) (haarZAdic q) (haarZAdic q) :=
  measurePreserving_mul_unit (by omega) (isUnit_inv2_zadic hq)

/-- Measure preservation of the spine map `z ↦ 4 * z + 1` on `ZAdic q` for every odd `q ≥ 3`. -/
theorem measurePreserving_spine {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    MeasurePreserving (fun z : ZAdic q => (4 : ZAdic q) * z + 1) (haarZAdic q) (haarZAdic q) :=
  (measurePreserving_add_const (by omega) 1).comp (measurePreserving_mul_four hq hq3)

/-! ## 8. Exact affine pushforward scaling `ψ(z) = q z + 1` and `2(q z + 1)` -/

lemma continuous_psi (q : ℕ) : Continuous (fun z : ZAdic q => (q : ZAdic q) * z + 1) :=
  (continuous_add_const 1).comp (continuous_mul_const (q : ZAdic q))

lemma measurable_psi (q : ℕ) : Measurable (fun z : ZAdic q => (q : ZAdic q) * z + 1) :=
  (continuous_psi q).measurable

lemma psi_preimage_cylinder_of_mod_ne_one {q r : ℕ} (hq : 2 ≤ q) (a : ZMod (q ^ (r + 1)))
    (h : a.val % q ≠ 1) :
    (fun z : ZAdic q => (q : ZAdic q) * z + 1) ⁻¹' cylinder q (r + 1) a = ∅ := by
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ (r + 1)) := neZero_pow_of_one_le (by omega) (r + 1)
  have hdvd : q ∣ q ^ (r + 1) := by
    have := pow_dvd_pow q (by omega : 1 ≤ r + 1)
    rwa [pow_one] at this
  ext z
  simp only [Set.mem_preimage, mem_cylinder, add_val, mul_val, natCast_val, one_val,
    Set.mem_empty_iff_false, iff_false]
  intro hz
  have h1 := congrArg (ZMod.castHom hdvd (ZMod q)) hz
  rw [map_add, map_mul, map_natCast, map_one, ZMod.natCast_self, zero_mul, zero_add] at h1
  have hcast : ZMod.castHom hdvd (ZMod q) a = (a.val : ZMod q) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [map_natCast]
  rw [hcast] at h1
  have hval := congrArg ZMod.val h1.symm
  rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at hval
  exact h hval

lemma psi_preimage_cylinder_of_mod_eq_one {q r : ℕ} (hq : 2 ≤ q) (a : ZMod (q ^ (r + 1)))
    (h : a.val % q = 1) :
    (fun z : ZAdic q => (q : ZAdic q) * z + 1) ⁻¹' cylinder q (r + 1) a =
      cylinder q r ((a.val / q : ℕ) : ZMod (q ^ r)) := by
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ r) := neZero_pow_of_one_le (by omega) r
  have : NeZero (q ^ (r + 1)) := neZero_pow_of_one_le (by omega) (r + 1)
  have ha_lt : a.val < q ^ (r + 1) := ZMod.val_lt a
  have hpow : q ^ (r + 1) = q * q ^ r := by rw [pow_succ, mul_comm]
  have hadiv_lt : a.val / q < q ^ r :=
    Nat.div_lt_of_lt_mul (by rwa [← hpow])
  have ha_eq : q * (a.val / q) + 1 = a.val := by
    have := Nat.div_add_mod a.val q
    omega
  ext z
  simp only [Set.mem_preimage, mem_cylinder, add_val, mul_val, natCast_val, one_val]
  have hz_dm : (z.1 (r + 1)).val = q ^ r * ((z.1 (r + 1)).val / q ^ r) + (z.1 r).val := by
    rw [← val_mod_compat z r]
    exact (Nat.div_add_mod _ _).symm
  have hqmul : (q : ZMod (q ^ (r + 1))) * z.1 (r + 1) + 1 =
      ((q * (z.1 r).val + 1 : ℕ) : ZMod (q ^ (r + 1))) := by
    rw [← ZMod.natCast_zmod_val (z.1 (r + 1)), hz_dm]
    push_cast
    have hqpow : (q : ZMod (q ^ (r + 1))) * (q : ZMod (q ^ (r + 1))) ^ r = 0 := by
      rw [← pow_succ', ← Nat.cast_pow, ZMod.natCast_self]
    calc
      (q : ZMod (q ^ (r + 1))) *
          ((q : ZMod (q ^ (r + 1))) ^ r * (((z.1 (r + 1)).val / q ^ r : ℕ) : ZMod (q ^ (r + 1))) +
            ((z.1 r).val : ZMod (q ^ (r + 1)))) + 1
        = ((q : ZMod (q ^ (r + 1))) * (q : ZMod (q ^ (r + 1))) ^ r) *
            (((z.1 (r + 1)).val / q ^ r : ℕ) : ZMod (q ^ (r + 1))) +
            ((q : ZMod (q ^ (r + 1))) * ((z.1 r).val : ZMod (q ^ (r + 1))) + 1) := by ring
      _ = (q : ZMod (q ^ (r + 1))) * ((z.1 r).val : ZMod (q ^ (r + 1))) + 1 := by
        rw [hqpow, zero_mul, zero_add]
  have hzr_lt : (z.1 r).val < q ^ r := ZMod.val_lt (z.1 r)
  have hlhs_lt : q * (z.1 r).val + 1 < q ^ (r + 1) := by
    have hle : (z.1 r).val + 1 ≤ q ^ r := Nat.succ_le_of_lt hzr_lt
    have hmul : q * ((z.1 r).val + 1) ≤ q * q ^ r := Nat.mul_le_mul_left q hle
    rw [mul_add, mul_one] at hmul
    omega
  rw [hqmul]
  constructor
  · intro heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlhs_lt] at hval
    have hdiv_eq : (z.1 r).val = a.val / q := by
      have : q * (z.1 r).val = q * (a.val / q) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) this
    rw [← ZMod.natCast_zmod_val (z.1 r), hdiv_eq]
  · intro heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hadiv_lt] at hval
    rw [hval, ha_eq, ZMod.natCast_zmod_val]

/-- Exact affine pushforward scaling of Haar measure under `ψ(z) = q * z + 1`. -/
theorem haarZAdic_map_psi {q : ℕ} (hq : 2 ≤ q) :
    Measure.map (fun z : ZAdic q => (q : ZAdic q) * z + 1) (haarZAdic q) =
      (q : ℝ≥0∞) • (haarZAdic q).restrict {y : ZAdic q | proj q 1 y = 1} := by
  have : NeZero q := neZero_of_one_le (by omega)
  have hm := measurable_psi q
  have : IsProbabilityMeasure (Measure.map (fun z : ZAdic q => (q : ZAdic q) * z + 1) (haarZAdic q)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine haarZAdic_measure_eq_of_cylinders fun r a => ?_
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqtop : (q : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top q
  cases r with
  | zero =>
    rw [cylinder_zero, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      measure_univ, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
    change 1 = (q : ℝ≥0∞) * haarZAdic q (cylinder q 1 1)
    rw [haarZAdic_cylinder (by omega) 1 1, pow_one, ENNReal.mul_inv_cancel hq0 hqtop]
  | succ m =>
    have : NeZero (q ^ (m + 1)) := neZero_pow_of_one_le (by omega) (m + 1)
    rw [Measure.map_apply hm (measurableSet_cylinder q (m + 1) a),
      smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_cylinder q (m + 1) a)]
    by_cases hmod : a.val % q = 1
    · rw [psi_preimage_cylinder_of_mod_eq_one hq a hmod,
        haarZAdic_cylinder (by omega) m _]
      have hsub : cylinder q (m + 1) a ⊆ {y : ZAdic q | proj q 1 y = 1} := by
        intro y hy
        rw [mem_cylinder] at hy
        change y.1 1 = (1 : ZMod (q ^ 1))
        have hcomp := y.compat_le (k := 1) (r := m + 1) (by omega)
        rw [hy] at hcomp
        rw [← hcomp]
        have hcast : ZMod.castHom (pow_dvd_pow q (by omega : 1 ≤ m + 1)) (ZMod (q ^ 1)) a =
            (a.val : ZMod (q ^ 1)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val a]
          rw [map_natCast]
        rw [hcast]
        have ha_eq : a.val = q * (a.val / q) + 1 := by
          have := Nat.div_add_mod a.val q; omega
        rw [ha_eq]
        push_cast
        have hqz : (q : ZMod (q ^ 1)) = 0 := by
          have h1 : ((q ^ 1 : ℕ) : ZMod (q ^ 1)) = 0 := ZMod.natCast_self (q ^ 1)
          simpa [pow_one] using h1
        rw [hqz, zero_mul, zero_add]
      rw [Set.inter_eq_left.mpr hsub, haarZAdic_cylinder (by omega) (m + 1) a,
        pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel hq0 hqtop, one_mul]
    · rw [psi_preimage_cylinder_of_mod_ne_one hq a hmod, measure_empty]
      have hemp : cylinder q (m + 1) a ∩ {y : ZAdic q | proj q 1 y = 1} = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, mem_cylinder, Set.mem_ofPred_eq, proj_apply,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hy hy1
        have hcomp := y.compat_le (k := 1) (r := m + 1) (by omega)
        rw [hy, hy1] at hcomp
        have hcast : ZMod.castHom (pow_dvd_pow q (by omega : 1 ≤ m + 1)) (ZMod (q ^ 1)) a =
            (a.val : ZMod (q ^ 1)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val a]
          rw [map_natCast]
        rw [hcast] at hcomp
        have : NeZero (q ^ 1) := neZero_pow_of_one_le (by omega) 1
        have hval := congrArg ZMod.val hcomp
        rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, pow_one,
          Nat.mod_eq_of_lt (by omega : 1 < q)] at hval
        exact hmod hval
      rw [hemp, measure_empty, mul_zero]

/-- Exact affine pushforward scaling of Haar measure under `z ↦ 2 * (q * z + 1)`
for every odd `q ≥ 3`. -/
theorem haarZAdic_map_two_psi {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    Measure.map (fun z : ZAdic q => (2 : ZAdic q) * ((q : ZAdic q) * z + 1)) (haarZAdic q) =
      (q : ℝ≥0∞) • (haarZAdic q).restrict {y : ZAdic q | proj q 1 y = 2} := by
  have : NeZero q := neZero_of_one_le (by omega)
  have hm2 : Measurable (fun z : ZAdic q => (2 : ZAdic q) * z) :=
    (continuous_mul_const (2 : ZAdic q)).measurable
  have hmpsi := measurable_psi q
  have hcomp :
      (fun z : ZAdic q => (2 : ZAdic q) * ((q : ZAdic q) * z + 1)) =
        (fun y : ZAdic q => (2 : ZAdic q) * y) ∘ (fun z : ZAdic q => (q : ZAdic q) * z + 1) := rfl
  rw [hcomp, ← Measure.map_map hm2 hmpsi, haarZAdic_map_psi (by omega),
    Measure.map_smul (hf := hm2.aemeasurable)]
  congr 1
  have : IsFiniteMeasure (Measure.map (fun y : ZAdic q => (2 : ZAdic q) * y)
      ((haarZAdic q).restrict {y : ZAdic q | proj q 1 y = 1})) :=
    Measure.isFiniteMeasure_map _ _
  refine haarZAdic_measure_eq_of_cylinders fun r a => ?_
  have hmp := measurePreserving_mul_two hq hq3
  rw [Measure.map_apply hm2 (measurableSet_cylinder q r a),
    Measure.restrict_apply (hm2 (measurableSet_cylinder q r a)),
    Measure.restrict_apply (measurableSet_cylinder q r a)]
  have hpre_eq :
      (fun y : ZAdic q => (2 : ZAdic q) * y) ⁻¹' (cylinder q r a ∩ {y : ZAdic q | proj q 1 y = 2}) =
        ((fun y : ZAdic q => (2 : ZAdic q) * y) ⁻¹' cylinder q r a) ∩
          {y : ZAdic q | proj q 1 y = 1} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, proj_apply, mul_val]
    have h2 : (2 : ZAdic q).1 1 = (2 : ZMod (q ^ 1)) := by
      simpa using natCast_val (q := q) 2 1
    rw [h2]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      have hmul := congrArg (inv2Mod q 1 * ·) h
      rw [← mul_assoc, inv2Mod_mul_two hq 1, one_mul] at hmul
      exact hmul
    · intro h
      rw [h, mul_one]
  rw [← hpre_eq]
  have hset : {y : ZAdic q | proj q 1 y = 2} = cylinder q 1 2 := rfl
  rw [hset]
  exact hmp.measure_preimage
    ((measurableSet_cylinder q r a).inter (measurableSet_cylinder q 1 2)).nullMeasurableSet

end ZAdic

end CollatzAnalytic
