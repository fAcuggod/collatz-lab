module

public import CollatzAnalytic.H014ProjectiveSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.IntervalCases

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory Finset
open scoped ENNReal NNReal Classical

namespace CollatzAnalytic

open ZAdic

/-!
# H014 Module 3 (Lemma A3): Fourier Functional Equation, Exact `d_q`-Orthogonality, and Sharp Shell Bounds

This module formalizes Lemma A3 for every odd `q ≥ 3` (prime or composite):
* `eChar`, `phiQ`, `shell`, `deltaL`: additive characters on `ZMod M`, level-`r` Fourier
  coefficients `φ_r(a)` of `piFin q r`, projective compatibility `phiQ_compat`, shells
  `S_r = {a : a % q ≠ 0}`, and shell energy `ΔL_r(q) = ∑_{a ∈ S_r} ‖φ_r(a)‖²`.
* **`fourier_functional_eq`**: exact functional equation
  `φ_r(a) - (1/2) φ_r(a/2) = (1/2) eChar(a/2) φ_r(q · (a/2))`.
* **`parseval_L_energy`**, **`parseval_shell_deltaL`**: Parseval identity
  `L_r(q) = ∑_a ‖φ_r(a)‖²` and `L_r(q) - L_{r-1}(q) = ΔL_r(q)`.
* **`shell_bounds_triangle`**, `deltaL_pos`: coarse triangle bounds
  `[(q-1)/9, q-1]` at `r = 1` and `[q/9, q]` for `r ≥ 2`, plus strict positivity `ΔL_r(q) > 0`.
* **`shellIP_eq_zero_of_not_dvd_ord`**, **`shellIP_eq_prev_shell_of_dvd_ord`**: exact
  vanishing of the `k`-shifted shell inner product whenever `d_q ∤ k` (`d_q = ord_q(2)`),
  and exact reduction to the `(r - 1)`-shell whenever `d_q ∣ k`.
* **`shell_neumann_expansion`**, **`abs_epsDefect_le`**, **`shell_bounds_sharp`**:
  Neumann series expansion `ΔL_r(q) = (q/3) ΔL_{r-1}(q) (1 + ε_r)` with sharp defect bound
  `|ε_r| ≤ 2 / (2^{d_q} - 1)`.
* `shell_bounds_three` (`[1/3, 5/3]`), `shell_bounds_five` (`[13/9, 17/9]`),
  `shell_bounds_seven` (`[5/3, 3]`), **`shell_exponential_growth_ge_five`** (`≥ 25/21`),
  and **`renyi2_upper_bound_ge_five`**.
-/

/-! ## 0. Level-`r` density `fLevel`, energy `L_energy`, and universal `L_r ≥ (q/3)^r` bound -/

/-- Level-`r` Radon–Nikodym density `f_r(z) = q^r * piFin q r (ZAdic.proj q r z)` on `ZAdic q`. -/
def fLevel (q r : ℕ) (z : ZAdic q) : ℝ :=
  (q : ℝ) ^ r * piFin q r (ZAdic.proj q r z)

/-- Level-`r` quadratic energy `L_r(q) = ∫ (f_r z)^2 ∂(haarZAdic q)`. -/
def L_energy (q r : ℕ) : ℝ :=
  ∫ z, (fLevel q r z) ^ 2 ∂(haarZAdic q)

lemma fLevel_nonneg (q r : ℕ) (z : ZAdic q) : 0 ≤ fLevel q r z :=
  mul_nonneg (by positivity) (piFin_nonneg q r _)

lemma piFin_le_one (q r : ℕ) (a : ZMod (q ^ r)) : piFin q r a ≤ 1 := by
  unfold piFin
  have hle : piInf q (cylinder q r a) ≤ piInf q Set.univ := measure_mono (Set.subset_univ _)
  rw [measure_univ] at hle
  have := ENNReal.toReal_mono ENNReal.one_ne_top hle
  simpa using this

lemma fLevel_le_pow (q r : ℕ) (z : ZAdic q) : fLevel q r z ≤ (q : ℝ) ^ r := by
  unfold fLevel
  calc
    (q : ℝ) ^ r * piFin q r (ZAdic.proj q r z) ≤ (q : ℝ) ^ r * 1 :=
      mul_le_mul_of_nonneg_left (piFin_le_one q r _) (by positivity)
    _ = (q : ℝ) ^ r := mul_one _

lemma continuous_comp_proj {q : ℕ} (r : ℕ) {α : Type*} [TopologicalSpace α]
    (g : ZMod (q ^ r) → α) :
    Continuous (fun z : ZAdic q => g (ZAdic.proj q r z)) :=
  continuous_of_discreteTopology.comp (continuous_proj q r)

lemma continuous_fLevel (q r : ℕ) : Continuous (fLevel q r) :=
  continuous_const.mul (continuous_comp_proj r (piFin q r))

lemma measurable_fLevel (q r : ℕ) : Measurable (fLevel q r) :=
  (continuous_fLevel q r).measurable

lemma memLp_fLevel {q : ℕ} (hq : 1 ≤ q) (r : ℕ) (p : ℝ≥0∞) :
    MemLp (fLevel q r) p (haarZAdic q) := by
  have : NeZero q := neZero_of_one_le hq
  refine MemLp.of_bound (continuous_fLevel q r).aestronglyMeasurable ((q : ℝ) ^ r) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (fLevel_nonneg q r z)]
  exact fLevel_le_pow q r z

lemma integrable_fLevel {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    Integrable (fLevel q r) (haarZAdic q) := by
  have : NeZero q := neZero_of_one_le hq
  exact (memLp_fLevel hq r 1).integrable le_rfl

lemma integrable_fLevel_sq {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    Integrable (fun z => (fLevel q r z) ^ 2) (haarZAdic q) := by
  have : NeZero q := neZero_of_one_le hq
  exact (memLp_fLevel hq r 2).integrable_sq

lemma fLevel_zero (q : ℕ) (z : ZAdic q) : fLevel q 0 z = 1 := by
  unfold fLevel piFin
  rw [pow_zero, one_mul, cylinder_zero, measure_univ]
  simp

lemma pairwiseDisjoint_cylinder (q r : ℕ) [NeZero (q ^ r)] :
    Set.PairwiseDisjoint (Finset.univ : Finset (ZMod (q ^ r))) (fun a => cylinder q r a) := by
  intro a _ b _ hab
  change Disjoint (cylinder q r a) (cylinder q r b)
  rw [Set.disjoint_left]
  intro x ha hb
  exact hab (ha.symm.trans hb)

lemma iUnion_cylinder_eq_univ (q r : ℕ) [NeZero (q ^ r)] :
    (⋃ a ∈ (Finset.univ : Finset (ZMod (q ^ r))), cylinder q r a) = Set.univ := by
  ext x
  simp

lemma haarZAdic_cylinder_toReal {q : ℕ} (hq : 1 ≤ q) (r : ℕ) (a : ZMod (q ^ r)) :
    (haarZAdic q (cylinder q r a)).toReal = ((q : ℝ) ^ r)⁻¹ := by
  rw [haarZAdic_cylinder hq r a, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    inv_pow]

/-- Exact integration formula for any function depending only on `ZAdic.proj q r z`. -/
lemma integral_comp_proj_haarZAdic {q : ℕ} (hq : 1 ≤ q) (r : ℕ) [NeZero (q ^ r)]
    (g : ZMod (q ^ r) → ℝ) :
    ∫ z, g (ZAdic.proj q r z) ∂(haarZAdic q) =
      ((q : ℝ) ^ r)⁻¹ * ∑ y : ZMod (q ^ r), g y := by
  have : NeZero q := neZero_of_one_le hq
  have hint : Integrable (fun z : ZAdic q => g (ZAdic.proj q r z)) (haarZAdic q) := by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : ZMod (q ^ r), ‖g y‖ ≤ C :=
      ⟨∑ y : ZMod (q ^ r), ‖g y‖, fun y =>
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ y)⟩
    exact (MemLp.of_bound (continuous_comp_proj r g).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z => hC (ZAdic.proj q r z))).integrable le_rfl
  rw [← setIntegral_univ, ← iUnion_cylinder_eq_univ q r]
  rw [integral_biUnion_finset (Finset.univ : Finset (ZMod (q ^ r)))
    (fun y _ => measurableSet_cylinder q r y) (pairwiseDisjoint_cylinder q r)
    (fun y _ => hint.integrableOn)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have heq : Set.EqOn (fun z : ZAdic q => g (ZAdic.proj q r z)) (fun _ => g y) (cylinder q r y) := by
    intro z hz
    simp only [ZAdic.mem_cylinder] at hz
    simp [hz]
  rw [setIntegral_congr_fun (measurableSet_cylinder q r y) heq, setIntegral_const,
    Measure.real, haarZAdic_cylinder_toReal hq r y, smul_eq_mul]

/-- The level-`r` density integrates to `1` against Haar measure. -/
theorem integral_fLevel {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    ∫ z, fLevel q r z ∂(haarZAdic q) = 1 := by
  have : NeZero q := neZero_of_one_le hq
  have : NeZero (q ^ r) := neZero_pow_of_one_le hq r
  have hqpow : ((q : ℝ) ^ r) ≠ 0 := by positivity
  unfold fLevel
  rw [integral_comp_proj_haarZAdic hq r (fun y => (q : ℝ) ^ r * piFin q r y),
    ← Finset.mul_sum, piFin_sum_one r, mul_one, inv_mul_cancel₀ hqpow]

/-- Exact finite-sum formula `L_energy q r = q^r * ∑ y, (piFin q r y)^2`. -/
theorem L_energy_eq_sum {q : ℕ} (hq : 1 ≤ q) (r : ℕ) [NeZero (q ^ r)] :
    L_energy q r = (q : ℝ) ^ r * ∑ y : ZMod (q ^ r), (piFin q r y) ^ 2 := by
  have hqpow : ((q : ℝ) ^ r) ≠ 0 := by positivity
  unfold L_energy fLevel
  rw [integral_comp_proj_haarZAdic hq r (fun y => ((q : ℝ) ^ r * piFin q r y) ^ 2)]
  have hsq : ∑ y : ZMod (q ^ r), ((q : ℝ) ^ r * piFin q r y) ^ 2 =
      ((q : ℝ) ^ r) ^ 2 * ∑ y : ZMod (q ^ r), (piFin q r y) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hsq]
  field_simp [hqpow]

theorem L_energy_zero {q : ℕ} (hq : 1 ≤ q) : L_energy q 0 = 1 := by
  have : NeZero q := neZero_of_one_le hq
  unfold L_energy
  simp [fLevel_zero]

lemma L_energy_nonneg (q r : ℕ) : 0 ≤ L_energy q r :=
  integral_nonneg fun z => sq_nonneg (fLevel q r z)

/-! ## 2. Projective consistency for `s ≤ r`, martingale orthogonality, and `L²` upper bound -/

/-- Base-`q` digit right-shift `w ↦ (w - w₀) / q` on `ZAdic q`. When `ZAdic.proj q 1 w = 1`,
this is the exact left inverse of `ψ(z) = q * z + 1`. -/
def divQSubOne (q : ℕ) (w : ZAdic q) : ZAdic q :=
  if h : 1 ≤ q then
    letI : NeZero q := neZero_of_one_le h
    ofDigits q (fun i => toDigits q w (i + 1))
  else 0

lemma continuous_divQSubOne (q : ℕ) : Continuous (divQSubOne q) := by
  unfold divQSubOne
  split_ifs with h
  · have : NeZero q := neZero_of_one_le h
    exact (continuous_ofDigits q).comp
      ((continuous_pi fun i => continuous_apply (i + 1)).comp (continuous_toDigits q))
  · exact continuous_const

lemma measurable_divQSubOne (q : ℕ) : Measurable (divQSubOne q) :=
  (continuous_divQSubOne q).measurable

lemma divQSubOne_val_eq_div {q : ℕ} (hq : 1 ≤ q) (w : ZAdic q) (m : ℕ) :
    (divQSubOne q w).1 m = (((w.1 (m + 1)).val / q : ℕ) : ZMod (q ^ m)) := by
  have : NeZero q := neZero_of_one_le hq
  have : NeZero (q ^ (m + 1)) := neZero_pow_of_one_le hq (m + 1)
  have hdef : divQSubOne q w = ofDigits q (fun i => toDigits q w (i + 1)) := by
    simp [divQSubOne, hq]
  rw [hdef, ofDigits_val_eq_natPrefix]
  congr 1
  have hwval : (w.1 (m + 1)).val = natPrefix (toDigits q w) (m + 1) :=
    val_eq_natPrefix_digit w (m + 1)
  have hdecomp : natPrefix (toDigits q w) (m + 1) =
      (toDigits q w 0).val + q * natPrefix (fun i => toDigits q w (i + 1)) m := by
    unfold natPrefix
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    rw [add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']
    ring
  rw [hwval, hdecomp, mul_comm q, Nat.add_mul_div_right _ _ (by omega : 0 < q),
    Nat.div_eq_of_lt (toDigits q w 0).isLt, zero_add]

lemma divQSubOne_psi {q : ℕ} (hq : 2 ≤ q) (z : ZAdic q) :
    divQSubOne q ((q : ZAdic q) * z + 1) = z := by
  have : NeZero q := neZero_of_one_le (by omega)
  apply ZAdic.ext
  intro m
  have : NeZero (q ^ (m + 1)) := neZero_pow_of_one_le (by omega) (m + 1)
  rw [divQSubOne_val_eq_div (by omega) ((q : ZAdic q) * z + 1) m]
  set a : ZMod (q ^ (m + 1)) := ((q : ZAdic q) * z + 1).1 (m + 1)
  have hmem : z ∈ (fun x : ZAdic q => (q : ZAdic q) * x + 1) ⁻¹' cylinder q (m + 1) a := rfl
  have hmod : a.val % q = 1 := by
    by_contra hne
    rw [psi_preimage_cylinder_of_mod_ne_one hq a hne] at hmem
    exact hmem
  rw [psi_preimage_cylinder_of_mod_eq_one hq a hmod, ZAdic.mem_cylinder] at hmem
  exact hmem.symm

lemma proj_one_eq_one_iff_mod {q : ℕ} (hq : 2 ≤ q) {r : ℕ} (hr : 1 ≤ r) (w : ZAdic q) :
    ZAdic.proj q 1 w = 1 ↔ (w.1 r).val % q = 1 := by
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ 1) := neZero_pow_of_one_le (by omega) 1
  have : NeZero (q ^ r) := neZero_pow_of_one_le (by omega) r
  have hcomp : ZMod.castHom (pow_dvd_pow q hr) (ZMod (q ^ 1)) (w.1 r) = w.1 1 :=
    w.compat_le hr
  have hcast : ZMod.castHom (pow_dvd_pow q hr) (ZMod (q ^ 1)) (w.1 r) =
      ((w.1 r).val : ZMod (q ^ 1)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (w.1 r)]
    rw [map_natCast]
  have hw1 : w.1 1 = ((w.1 r).val : ZMod (q ^ 1)) := by rw [← hcomp, hcast]
  change w.1 1 = 1 ↔ (w.1 r).val % q = 1
  rw [hw1]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, pow_one,
      Nat.mod_eq_of_lt (by omega : 1 < q)] at hv
    exact hv
  · intro hmod
    have heq : (w.1 r).val = q * ((w.1 r).val / q) + 1 := by
      have := Nat.div_add_mod (w.1 r).val q
      omega
    rw [heq]
    push_cast
    have hqz : (q : ZMod (q ^ 1)) = 0 := by
      have h1 := ZMod.natCast_self (q ^ 1)
      simpa [pow_one] using h1
    rw [hqz, zero_mul, zero_add]

lemma proj_one_psi {q : ℕ} (z : ZAdic q) : ZAdic.proj q 1 ((q : ZAdic q) * z + 1) = 1 := by
  change ((q : ZAdic q) * z + 1).1 1 = 1
  simp only [add_val, mul_val, natCast_val, one_val]
  have hqz : (q : ZMod (q ^ 1)) = 0 := by
    have h1 := ZMod.natCast_self (q ^ 1)
    simpa [pow_one] using h1
  rw [hqz, zero_mul, zero_add]

/-- **Universal level-`r` density recurrence** for all odd `q ≥ 3` and `r ≥ 1`. -/
theorem fLevel_recurrence {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (w : ZAdic q) :
    fLevel q r (inv2 q * w) =
      (1 / 2 : ℝ) * fLevel q r w +
        if ZAdic.proj q 1 w = 1 then (q / 2 : ℝ) * fLevel q (r - 1) (divQSubOne q w) else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  unfold fLevel
  have h2y : (2 : ZMod (q ^ (m + 1))) * ZAdic.proj q (m + 1) (inv2 q * w) =
      ZAdic.proj q (m + 1) w := by
    simp only [ZAdic.proj_apply, mul_val, inv2_val hq]
    rw [← mul_assoc, two_mul_inv2Mod hq (m + 1), one_mul]
  rw [piFin_recurrence hq hq3 (by omega : 1 ≤ m + 1) (ZAdic.proj q (m + 1) (inv2 q * w)), h2y]
  rw [mul_add]
  have h1 : (q : ℝ) ^ (m + 1) * ((1 / 2 : ℝ) * piFin q (m + 1) (ZAdic.proj q (m + 1) w)) =
      (1 / 2 : ℝ) * ((q : ℝ) ^ (m + 1) * piFin q (m + 1) (ZAdic.proj q (m + 1) w)) := by ring
  rw [h1]
  congr 1
  have hiff := proj_one_eq_one_iff_mod (by omega : 2 ≤ q) (by omega : 1 ≤ m + 1) w
  by_cases hp : ZAdic.proj q 1 w = 1
  · have hmod : (ZAdic.proj q (m + 1) w).val % q = 1 := hiff.mp hp
    have hmod' : (w.1 (m + 1)).val % q = 1 := hmod
    rw [ite_eq_left hp, ite_eq_left hmod]
    have hdiv : ((w.1 (m + 1)).val - 1) / q = (w.1 (m + 1)).val / q := by
      have hdm := Nat.div_add_mod (w.1 (m + 1)).val q
      have hsub : (w.1 (m + 1)).val - 1 = q * ((w.1 (m + 1)).val / q) := by omega
      rw [hsub, Nat.mul_div_right _ (by omega : 0 < q)]
    have hproj : ((((ZAdic.proj q (m + 1) w).val - 1) / q : ℕ) : ZMod (q ^ m)) =
        ZAdic.proj q m (divQSubOne q w) := by
      change ((((w.1 (m + 1)).val - 1) / q : ℕ) : ZMod (q ^ m)) = (divQSubOne q w).1 m
      rw [hdiv]
      exact (divQSubOne_val_eq_div (by omega) w m).symm
    change (q : ℝ) ^ (m + 1) *
        ((1 / 2 : ℝ) * piFin q m ((((ZAdic.proj q (m + 1) w).val - 1) / q : ℕ) : ZMod (q ^ m))) =
      (q / 2 : ℝ) * ((q : ℝ) ^ m * piFin q m (ZAdic.proj q m (divQSubOne q w)))
    rw [hproj, pow_succ']
    ring
  · have hmod : (ZAdic.proj q (m + 1) w).val % q ≠ 1 := fun h => hp (hiff.mpr h)
    rw [ite_eq_right hp, ite_eq_right hmod, mul_zero]

/-- Specialization of `fLevel_recurrence` at `w = q * z + 1`. -/
theorem fLevel_recurrence_psi {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (z : ZAdic q) :
    fLevel q r (inv2 q * ((q : ZAdic q) * z + 1)) =
      (1 / 2 : ℝ) * fLevel q r ((q : ZAdic q) * z + 1) +
        (q / 2 : ℝ) * fLevel q (r - 1) z := by
  rw [fLevel_recurrence hq hq3 hr ((q : ZAdic q) * z + 1), ite_eq_left (proj_one_psi z),
    divQSubOne_psi (by omega)]



private lemma integral_comp_of_measurePreserving {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {T : α → α} (hT : MeasurePreserving T μ μ)
    {g : α → ℝ} (hg : AEStronglyMeasurable g μ) :
    ∫ x, g (T x) ∂μ = ∫ y, g y ∂μ := by
  have hae : AEStronglyMeasurable g (Measure.map T μ) := by
    rwa [hT.map_eq]
  rw [← integral_map hT.measurable.aemeasurable hae, hT.map_eq]

lemma integral_comp_psi_haarZAdic {q : ℕ} (hq : 2 ≤ q) {h : ZAdic q → ℝ}
    (hh : Integrable h (haarZAdic q)) :
    ∫ z, h ((q : ZAdic q) * z + 1) ∂(haarZAdic q) =
      (q : ℝ) * ∫ w in cylinder q 1 1, h w ∂(haarZAdic q) := by
  have hm := measurable_psi q
  have hmap := haarZAdic_map_psi hq
  have hae : AEStronglyMeasurable h (Measure.map (fun z : ZAdic q => (q : ZAdic q) * z + 1)
      (haarZAdic q)) := by
    rw [hmap]
    exact (hh.aestronglyMeasurable.mono_measure Measure.restrict_le_self).smul_measure _
  rw [← integral_map hm.aemeasurable hae, hmap, integral_smul_measure, ENNReal.toReal_natCast,
    smul_eq_mul]
  rfl

/-- **Exact universal cross-identity** for all odd `q ≥ 3` and `r ≥ 1`:
`L_r(q) - (q/3) L_{r-1}(q) = (2/3) ∫ f_{r-1}(z) * f_r(q z + 1) dμ_q`. -/
theorem L_energy_cross_identity {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r) :
    L_energy q r - (q / 3 : ℝ) * L_energy q (r - 1) =
      (2 / 3 : ℝ) * ∫ z, fLevel q (r - 1) z * fLevel q r ((q : ZAdic q) * z + 1) ∂(haarZAdic q) := by
  have : NeZero q := neZero_of_one_le (by omega)
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  let S : Set (ZAdic q) := cylinder q 1 1
  have hS_meas : MeasurableSet S := measurableSet_cylinder q 1 1
  let g : ZAdic q → ℝ :=
    S.indicator (fun w => (q / 2 : ℝ) * fLevel q (r - 1) (divQSubOne q w))
  have hrec_sq : ∀ w : ZAdic q,
      (fLevel q r (inv2 q * w)) ^ 2 =
        ((1 / 4 : ℝ) * (fLevel q r w) ^ 2 + fLevel q r w * g w) + (g w) ^ 2 := by
    intro w
    have hrec := fLevel_recurrence hq hq3 hr w
    have hg_eq : g w = if ZAdic.proj q 1 w = 1 then
        (q / 2 : ℝ) * fLevel q (r - 1) (divQSubOne q w) else 0 := by
      by_cases hw : ZAdic.proj q 1 w = 1
      · have hwS : w ∈ S := hw
        rw [ite_eq_left hw]
        exact Set.indicator_of_mem hwS _
      · have hwS : w ∉ S := hw
        rw [ite_eq_right hw]
        exact Set.indicator_of_notMem hwS _
    rw [← hg_eq] at hrec
    rw [hrec]
    ring
  have hdiv_memLp : MemLp (fun w => fLevel q (r - 1) (divQSubOne q w)) 2 (haarZAdic q) := by
    refine MemLp.of_bound
      ((continuous_fLevel q (r - 1)).comp (continuous_divQSubOne q)).aestronglyMeasurable
      ((q : ℝ) ^ (r - 1)) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (fLevel_nonneg q (r - 1) _)]
    exact fLevel_le_pow q (r - 1) _
  have hg_memLp : MemLp g 2 (haarZAdic q) :=
    (hdiv_memLp.const_mul (q / 2 : ℝ)).indicator hS_meas.nullMeasurableSet
  have hterm1 : Integrable (fun w => (1 / 4 : ℝ) * (fLevel q r w) ^ 2) (haarZAdic q) :=
    (integrable_fLevel_sq (by omega) r).const_mul _
  have hterm2 : Integrable (fun w => fLevel q r w * g w) (haarZAdic q) :=
    (memLp_fLevel (by omega) r 2).integrable_mul hg_memLp
  have hterm12 : Integrable (fun w => (1 / 4 : ℝ) * (fLevel q r w) ^ 2 + fLevel q r w * g w)
      (haarZAdic q) :=
    hterm1.add hterm2
  have hterm3 : Integrable (fun w => (g w) ^ 2) (haarZAdic q) :=
    hg_memLp.integrable_sq
  -- LHS integral = L_energy q r by unit-scaling invariance under inv2
  have hlhs : ∫ w, (fLevel q r (inv2 q * w)) ^ 2 ∂(haarZAdic q) = L_energy q r :=
    integral_comp_of_measurePreserving (measurePreserving_mul_inv2 hq hq3)
      (integrable_fLevel_sq (by omega) r).aestronglyMeasurable
  -- Integral of g^2 = (q / 4) * L_energy q (r - 1)
  have hint_g2 : ∫ w, (g w) ^ 2 ∂(haarZAdic q) = (q / 4 : ℝ) * L_energy q (r - 1) := by
    have hfun : (fun w => (g w) ^ 2) =
        S.indicator (fun w => ((q / 2 : ℝ) ^ 2) * (fLevel q (r - 1) (divQSubOne q w)) ^ 2) := by
      funext w
      by_cases hw : w ∈ S
      · simp [g, hw]; ring
      · simp [g, hw]
    rw [hfun, integral_indicator hS_meas, integral_const_mul]
    have hpsi := integral_comp_psi_haarZAdic (by omega : 2 ≤ q) hdiv_memLp.integrable_sq
    simp only [divQSubOne_psi (by omega : 2 ≤ q)] at hpsi
    have hset : ∫ w in S, (fLevel q (r - 1) (divQSubOne q w)) ^ 2 ∂(haarZAdic q) =
        (q : ℝ)⁻¹ * L_energy q (r - 1) := by
      change ∫ w in cylinder q 1 1, (fLevel q (r - 1) (divQSubOne q w)) ^ 2 ∂(haarZAdic q) =
        (q : ℝ)⁻¹ * ∫ z, (fLevel q (r - 1) z) ^ 2 ∂(haarZAdic q)
      rw [hpsi]
      field_simp [hq0]
    rw [hset]
    field_simp [hq0]
    ring
  -- Cross integral ∫ f_r * g = (1 / 2) * ∫ f_{r-1}(z) * f_r(q z + 1)
  have hint_cross : ∫ w, fLevel q r w * g w ∂(haarZAdic q) =
      (1 / 2 : ℝ) * ∫ z, fLevel q (r - 1) z * fLevel q r ((q : ZAdic q) * z + 1) ∂(haarZAdic q) := by
    have hfun : (fun w => fLevel q r w * g w) =
        S.indicator (fun w => (q / 2 : ℝ) * (fLevel q (r - 1) (divQSubOne q w) * fLevel q r w)) := by
      funext w
      by_cases hw : w ∈ S
      · simp [g, hw]; ring
      · simp [g, hw]
    rw [hfun, integral_indicator hS_meas, integral_const_mul]
    have hprod_int : Integrable (fun w => fLevel q (r - 1) (divQSubOne q w) * fLevel q r w)
        (haarZAdic q) :=
      hdiv_memLp.integrable_mul (memLp_fLevel (by omega) r 2)
    have hpsi := integral_comp_psi_haarZAdic (by omega : 2 ≤ q) hprod_int
    simp only [divQSubOne_psi (by omega : 2 ≤ q)] at hpsi
    have hset : ∫ w in S, fLevel q (r - 1) (divQSubOne q w) * fLevel q r w ∂(haarZAdic q) =
        (q : ℝ)⁻¹ * ∫ z, fLevel q (r - 1) z * fLevel q r ((q : ZAdic q) * z + 1) ∂(haarZAdic q) := by
      change ∫ w in cylinder q 1 1,
        fLevel q (r - 1) (divQSubOne q w) * fLevel q r w ∂(haarZAdic q) = _
      rw [hpsi]
      field_simp [hq0]
    rw [hset]
    field_simp [hq0]
  -- Combine into the identity
  have hmain : L_energy q r = (1 / 4 : ℝ) * L_energy q r +
      (1 / 2 : ℝ) * ∫ z, fLevel q (r - 1) z * fLevel q r ((q : ZAdic q) * z + 1) ∂(haarZAdic q) +
      (q / 4 : ℝ) * L_energy q (r - 1) := by
    calc
      L_energy q r = ∫ w, (fLevel q r (inv2 q * w)) ^ 2 ∂(haarZAdic q) := hlhs.symm
      _ = ∫ w, (((1 / 4 : ℝ) * (fLevel q r w) ^ 2 + fLevel q r w * g w) + (g w) ^ 2) ∂(haarZAdic q) :=
          integral_congr_ae (Filter.Eventually.of_forall hrec_sq)
      _ = (∫ w, (1 / 4 : ℝ) * (fLevel q r w) ^ 2 ∂(haarZAdic q)) +
            (∫ w, fLevel q r w * g w ∂(haarZAdic q)) +
            (∫ w, (g w) ^ 2 ∂(haarZAdic q)) := by
          rw [integral_add hterm12 hterm3, integral_add hterm1 hterm2]
      _ = (1 / 4 : ℝ) * L_energy q r +
            (1 / 2 : ℝ) * ∫ z, fLevel q (r - 1) z * fLevel q r ((q : ZAdic q) * z + 1) ∂(haarZAdic q) +
            (q / 4 : ℝ) * L_energy q (r - 1) := by
          rw [integral_const_mul, hint_cross, hint_g2]
          rfl
  linarith

/-- Immediate corollary: `L_energy q r ≥ (q / 3) * L_energy q (r - 1)` for all odd `q ≥ 3`, `r ≥ 1`. -/
theorem L_energy_ge_mul_third {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r) :
    (q / 3 : ℝ) * L_energy q (r - 1) ≤ L_energy q r := by
  have hcross := L_energy_cross_identity hq hq3 hr
  have hnn : 0 ≤ ∫ z, fLevel q (r - 1) z * fLevel q r ((q : ZAdic q) * z + 1) ∂(haarZAdic q) :=
    integral_nonneg fun z => mul_nonneg (fLevel_nonneg _ _ _) (fLevel_nonneg _ _ _)
  linarith

/-- Exponential lower bound `L_energy q r ≥ (q / 3) ^ r` for all odd `q ≥ 3` and `r : ℕ`. -/
theorem L_energy_ge_pow_third {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (r : ℕ) :
    ((q : ℝ) / 3) ^ r ≤ L_energy q r := by
  induction r with
  | zero =>
    rw [pow_zero, L_energy_zero (by omega)]
  | succ m ih =>
    calc
      ((q : ℝ) / 3) ^ (m + 1) = (q / 3 : ℝ) * ((q : ℝ) / 3) ^ m := by rw [pow_succ']
      _ ≤ (q / 3 : ℝ) * L_energy q m :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ L_energy q (m + 1) := by
        simpa using L_energy_ge_mul_third hq hq3 (by omega : 1 ≤ m + 1)


/-! ## 1. Additive characters `eChar` on `ZMod M` and orthogonality -/

/-- Canonical additive character `k ↦ exp(2πi k / M)` on `ZMod M`. -/
def eChar (M : ℕ) (k : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (M : ℂ))

@[simp]
lemma eChar_zero (M : ℕ) : eChar M 0 = 1 := by
  simp [eChar]

lemma eChar_natCast {M : ℕ} [NeZero M] (n : ℕ) :
    eChar M (n : ZMod M) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (M : ℂ)) := by
  unfold eChar
  rw [ZMod.val_natCast]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hdm : (n : ℂ) = ((n % M : ℕ) : ℂ) + ((n / M : ℕ) : ℂ) * (M : ℂ) := by
    have h := Nat.div_add_mod n M
    have h' : (n : ℂ) = ((M * (n / M) + n % M : ℕ) : ℂ) := by rw [h]
    push_cast at h'
    linear_combination h'
  have harg : 2 * ↑Real.pi * Complex.I * (n : ℂ) / (M : ℂ) =
      2 * ↑Real.pi * Complex.I * ((n % M : ℕ) : ℂ) / (M : ℂ) +
        ((n / M : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [hdm]
    field_simp [hM]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma eChar_add {M : ℕ} [NeZero M] (a b : ZMod M) :
    eChar M (a + b) = eChar M a * eChar M b := by
  have hab : a + b = ((a.val + b.val : ℕ) : ZMod M) := by
    push_cast
    simp
  rw [hab, eChar_natCast]
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eChar_neg {M : ℕ} [NeZero M] (a : ZMod M) :
    eChar M (-a) = (eChar M a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← eChar_add, neg_add_cancel, eChar_zero]

lemma star_eChar {M : ℕ} [NeZero M] (a : ZMod M) :
    starRingEnd ℂ (eChar M a) = eChar M (-a) := by
  rw [eChar_neg]
  unfold eChar
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma norm_eChar (M : ℕ) (k : ZMod M) : ‖eChar M k‖ = 1 := by
  unfold eChar
  have harg : 2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (M : ℂ) =
      ((2 * Real.pi * (k.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma eChar_eq_one_iff {M : ℕ} [NeZero M] (a : ZMod M) :
    eChar M a = 1 ↔ a = 0 := by
  constructor
  · intro h
    unfold eChar at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hmul : (2 * ↑Real.pi * Complex.I) * (a.val : ℂ) =
        (2 * ↑Real.pi * Complex.I) * ((n : ℂ) * (M : ℂ)) := by
      have h1 := congrArg (· * (M : ℂ)) hn
      rw [div_mul_cancel₀ _ hM] at h1
      calc
        (2 * ↑Real.pi * Complex.I) * (a.val : ℂ) = (n : ℂ) * (2 * ↑Real.pi * Complex.I) * (M : ℂ) := h1
        _ = (2 * ↑Real.pi * Complex.I) * ((n : ℂ) * (M : ℂ)) := by ring
    have hvalC : (a.val : ℂ) = (n : ℂ) * (M : ℂ) := mul_left_cancel₀ h2piI hmul
    have hvalZ : (a.val : ℤ) = n * (M : ℤ) := by
      exact_mod_cast hvalC
    have halt : (a.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt a)
    have hann : (0 : ℤ) ≤ (a.val : ℤ) := Int.natCast_nonneg _
    have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr (NeZero.pos M)
    have hn0 : n = 0 := by nlinarith
    rw [hn0, zero_mul] at hvalZ
    have ha0 : a.val = 0 := by omega
    rw [← ZMod.natCast_zmod_val a, ha0, Nat.cast_zero]
  · rintro rfl
    exact eChar_zero M

/-- Character orthogonality on `ZMod M`: `∑ y, eChar M (a * y) = if a = 0 then M else 0`. -/
theorem sum_eChar_mul {M : ℕ} [NeZero M] (a : ZMod M) :
    ∑ y : ZMod M, eChar M (a * y) = if a = 0 then (M : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.card]
  · rw [ite_eq_right ha]
    set S : ℂ := ∑ y : ZMod M, eChar M (a * y)
    have hshift : S = eChar M a * S := by
      calc
        S = ∑ y : ZMod M, eChar M (a * (y + 1)) :=
          (Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _ fun _ => rfl).symm
        _ = ∑ y : ZMod M, eChar M a * eChar M (a * y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_add, mul_one, eChar_add, mul_comm (eChar M a)]
        _ = eChar M a * S := (Finset.mul_sum _ _ _).symm
    have hne : eChar M a ≠ 1 := fun h => ha ((eChar_eq_one_iff a).mp h)
    have hprod : (1 - eChar M a) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne.symm)

lemma eChar_mul_q {q r : ℕ} [NeZero q] [NeZero (q ^ r)] [NeZero (q ^ (r + 1))]
    (x : ZMod (q ^ (r + 1))) :
    eChar (q ^ (r + 1)) ((q : ZMod (q ^ (r + 1))) * x) =
      eChar (q ^ r) (ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r)) x) := by
  have hqx : (q : ZMod (q ^ (r + 1))) * x = ((q * x.val : ℕ) : ZMod (q ^ (r + 1))) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hcast : ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r)) x =
      (x.val : ZMod (q ^ r)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hqx, hcast, eChar_natCast, eChar_natCast]
  congr 1
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqr0 : ((q ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (q ^ r))
  have hpow : ((q ^ (r + 1) : ℕ) : ℂ) = (q : ℂ) * ((q ^ r : ℕ) : ℂ) := by
    rw [pow_succ']; push_cast; rfl
  rw [hpow]
  push_cast
  field_simp [hq0, hqr0]

lemma dvd_pow_of_pos (q : ℕ) {r : ℕ} (hr : 1 ≤ r) : q ∣ q ^ r := by
  have h := pow_dvd_pow q hr
  rwa [pow_one] at h

lemma eChar_mul_pow_top {q m : ℕ} [NeZero q] [NeZero (q ^ (m + 1))]
    (x : ZMod (q ^ (m + 1))) (j : ZMod q) :
    eChar (q ^ (m + 1)) (x * ((j.val * q ^ m : ℕ) : ZMod (q ^ (m + 1)))) =
      eChar q (ZMod.castHom (dvd_pow_of_pos q (by omega : 1 ≤ m + 1)) (ZMod q) x * j) := by
  have hlhs : x * ((j.val * q ^ m : ℕ) : ZMod (q ^ (m + 1))) =
      ((x.val * j.val * q ^ m : ℕ) : ZMod (q ^ (m + 1))) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have hcast : ZMod.castHom (dvd_pow_of_pos q (by omega : 1 ≤ m + 1)) (ZMod q) x * j =
      ((x.val * j.val : ℕ) : ZMod q) := by
    have hx : ZMod.castHom (dvd_pow_of_pos q (by omega : 1 ≤ m + 1)) (ZMod q) x =
        (x.val : ZMod q) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]
    rw [hx]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hlhs, hcast, eChar_natCast, eChar_natCast]
  congr 1
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqm0 : ((q ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m (NeZero.ne q))
  have hpow : ((q ^ (m + 1) : ℕ) : ℂ) = (q : ℂ) * ((q ^ m : ℕ) : ℂ) := by
    rw [pow_succ']; push_cast; rfl
  rw [hpow]
  push_cast
  field_simp [hq0, hqm0]

/-! ## 2. Level-`r` Fourier coefficients `phiQ`, compatibility, and functional equation -/

/-- Level-`r` Fourier coefficient `φ_r(a) = ∑ y : ZMod (q^r), piFin q r y * eChar (q^r) (a * y)`. -/
def phiQ (q r : ℕ) (a : ZMod (q ^ r)) : ℂ :=
  if h : 1 ≤ q then
    letI : NeZero (q ^ r) := neZero_pow_of_one_le h r
    ∑ y : ZMod (q ^ r), (piFin q r y : ℂ) * eChar (q ^ r) (a * y)
  else 0

lemma phiQ_eq_sum {q : ℕ} (hq : 1 ≤ q) (r : ℕ) [NeZero (q ^ r)] (a : ZMod (q ^ r)) :
    phiQ q r a = ∑ y : ZMod (q ^ r), (piFin q r y : ℂ) * eChar (q ^ r) (a * y) := by
  unfold phiQ
  rw [dite_eq_left hq]

lemma phiQ_zero {q : ℕ} (hq : 1 ≤ q) (a : ZMod (q ^ 0)) : phiQ q 0 a = 1 := by
  have : NeZero (q ^ 0) := neZero_pow_of_one_le hq 0
  have : NeZero q := neZero_of_one_le hq
  rw [phiQ_eq_sum hq 0 a]
  have hsub := subsingleton_zmod_pow_zero q
  have ha0 : a = 0 := Subsingleton.elim a 0
  subst ha0
  simp only [zero_mul, eChar_zero, mul_one]
  rw [← Complex.ofReal_sum, piFin_sum_one 0, Complex.ofReal_one]

lemma norm_phiQ_le_one {q : ℕ} (hq : 1 ≤ q) (r : ℕ) (a : ZMod (q ^ r)) :
    ‖phiQ q r a‖ ≤ 1 := by
  have : NeZero q := neZero_of_one_le hq
  have : NeZero (q ^ r) := neZero_pow_of_one_le hq r
  rw [phiQ_eq_sum hq r a]
  calc
    ‖∑ y : ZMod (q ^ r), (piFin q r y : ℂ) * eChar (q ^ r) (a * y)‖
      ≤ ∑ y : ZMod (q ^ r), ‖(piFin q r y : ℂ) * eChar (q ^ r) (a * y)‖ := norm_sum_le _ _
    _ = ∑ y : ZMod (q ^ r), piFin q r y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (piFin_nonneg q r y),
          norm_eChar, mul_one]
    _ = 1 := piFin_sum_one r

/-- Exact projection identity `phiQ q (r + 1) (q * b) = phiQ q r (castHom b)`. -/
theorem phiQ_mul_q {q : ℕ} (hq : 1 ≤ q) (r : ℕ) (b : ZMod (q ^ (r + 1))) :
    phiQ q (r + 1) ((q : ZMod (q ^ (r + 1))) * b) =
      phiQ q r (ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r)) b) := by
  have : NeZero q := neZero_of_one_le hq
  have : NeZero (q ^ r) := neZero_pow_of_one_le hq r
  have : NeZero (q ^ (r + 1)) := neZero_pow_of_one_le hq (r + 1)
  rw [phiQ_eq_sum hq (r + 1), phiQ_eq_sum hq r]
  let cast : ZMod (q ^ (r + 1)) →+* ZMod (q ^ r) :=
    ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r))
  have hterm : ∀ y : ZMod (q ^ (r + 1)),
      eChar (q ^ (r + 1)) (((q : ZMod (q ^ (r + 1))) * b) * y) =
        eChar (q ^ r) (cast b * cast y) := by
    intro y
    rw [mul_assoc, eChar_mul_q (b * y), map_mul]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := cast) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hcongr : ∑ y ∈ Finset.univ.filter (fun y => cast y = z),
      (piFin q (r + 1) y : ℂ) * eChar (q ^ r) (cast b * cast y) =
      (∑ y ∈ Finset.univ.filter (fun y => cast y = z), (piFin q (r + 1) y : ℂ)) *
        eChar (q ^ r) (cast b * z) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.mp hy).2]
  rw [hcongr, ← Complex.ofReal_sum, piFin_consistent r z]

/-- Projective compatibility on `ℤ[1/q]/ℤ`: lifting `a : ZMod (q^r)` to `q * a` at level `r + 1`
preserves `phiQ`. -/
theorem phiQ_compat {q : ℕ} (hq : 1 ≤ q) (r : ℕ) (a : ZMod (q ^ r)) :
    phiQ q (r + 1) ((q : ZMod (q ^ (r + 1))) * (a.val : ZMod (q ^ (r + 1)))) =
      phiQ q r a := by
  have : NeZero (q ^ r) := neZero_pow_of_one_le hq r
  rw [phiQ_mul_q hq r (a.val : ZMod (q ^ (r + 1)))]
  congr 1
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- **Fourier Functional Equation** (for all odd `q ≥ 3`, `r ≥ 1`, `a : ZMod (q^r)`):
`φ_r(a) - (1/2) φ_r(a/2) = (1/2) eChar(a/2) φ_r(q · (a/2))`. -/
theorem fourier_functional_eq {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (a : ZMod (q ^ r)) :
    phiQ q r a - (1 / 2 : ℂ) * phiQ q r (inv2Mod q r * a) =
      (1 / 2 : ℂ) * eChar (q ^ r) (inv2Mod q r * a) *
        phiQ q r ((q : ZMod (q ^ r)) * (inv2Mod q r * a)) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ m) := neZero_pow_of_one_le (by omega) m
  have : NeZero (q ^ (m + 1)) := neZero_pow_of_one_le (by omega) (m + 1)
  set a_half : ZMod (q ^ (m + 1)) := inv2Mod q (m + 1) * a
  -- Equiv y ↦ 2 * y on ZMod (q^(m+1))
  let mul2Equiv : ZMod (q ^ (m + 1)) ≃ ZMod (q ^ (m + 1)) :=
    { toFun := fun y => 2 * y
      invFun := fun w => inv2Mod q (m + 1) * w
      left_inv := fun y => by dsimp only; rw [← mul_assoc, inv2Mod_mul_two hq (m + 1), one_mul]
      right_inv := fun w => by dsimp only; rw [← mul_assoc, two_mul_inv2Mod hq (m + 1), one_mul] }
  have hay_eq : ∀ y : ZMod (q ^ (m + 1)), a * y = a_half * (2 * y) := by
    intro y
    simp only [a_half]
    calc
      a * y = a * ((inv2Mod q (m + 1) * 2) * y) := by rw [inv2Mod_mul_two hq (m + 1), one_mul]
      _ = inv2Mod q (m + 1) * a * (2 * y) := by ring
  rw [phiQ_eq_sum (by omega) (m + 1) a]
  -- Expand piFin via piFin_recurrence
  have hsplit : ∑ y : ZMod (q ^ (m + 1)), (piFin q (m + 1) y : ℂ) * eChar (q ^ (m + 1)) (a * y) =
      (1 / 2 : ℂ) * ∑ y : ZMod (q ^ (m + 1)),
          (piFin q (m + 1) (2 * y) : ℂ) * eChar (q ^ (m + 1)) (a * y) +
      (1 / 2 : ℂ) * ∑ y : ZMod (q ^ (m + 1)),
          (if (2 * y).val % q = 1 then
            (piFin q m ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ m)) : ℂ) else 0) *
            eChar (q ^ (m + 1)) (a * y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hrec : piFin q (m + 1) y =
        (1 / 2 : ℝ) * piFin q (m + 1) (2 * y) +
          if (2 * y).val % q = 1 then
            (1 / 2 : ℝ) * piFin q m ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ m))
          else 0 :=
      piFin_recurrence hq hq3 (by omega : 1 ≤ m + 1) y
    rw [hrec]
    by_cases hmod : (2 * y).val % q = 1
    · rw [ite_eq_left hmod, ite_eq_left hmod]
      push_cast
      ring
    · rw [ite_eq_right hmod, ite_eq_right hmod]
      push_cast
      ring
  rw [hsplit]
  -- Part 1: reindex w = 2 * y to get (1/2) * phiQ q (m+1) a_half
  have hpart1 : ∑ y : ZMod (q ^ (m + 1)),
      (piFin q (m + 1) (2 * y) : ℂ) * eChar (q ^ (m + 1)) (a * y) =
      phiQ q (m + 1) a_half := by
    rw [phiQ_eq_sum (by omega) (m + 1) a_half]
    refine Fintype.sum_equiv mul2Equiv _ _ fun y => ?_
    change (piFin q (m + 1) (2 * y) : ℂ) * eChar (q ^ (m + 1)) (a * y) =
      (piFin q (m + 1) (2 * y) : ℂ) * eChar (q ^ (m + 1)) (a_half * (2 * y))
    rw [hay_eq y]
  -- Part 2: reindex w = 2 * y, then parameterize {w | w.val % q = 1} by z : ZMod (q^m)
  have hpart2 : ∑ y : ZMod (q ^ (m + 1)),
      (if (2 * y).val % q = 1 then
        (piFin q m ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ m)) : ℂ) else 0) *
        eChar (q ^ (m + 1)) (a * y) =
      eChar (q ^ (m + 1)) a_half * phiQ q (m + 1) ((q : ZMod (q ^ (m + 1))) * a_half) := by
    have hreidx : ∑ y : ZMod (q ^ (m + 1)),
        (if (2 * y).val % q = 1 then
          (piFin q m ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ m)) : ℂ) else 0) *
          eChar (q ^ (m + 1)) (a * y) =
        ∑ w : ZMod (q ^ (m + 1)),
          if w.val % q = 1 then
            (piFin q m (((w.val - 1) / q : ℕ) : ZMod (q ^ m)) : ℂ) *
              eChar (q ^ (m + 1)) (a_half * w)
          else 0 := by
      refine Fintype.sum_equiv mul2Equiv _ _ fun y => ?_
      change (if (2 * y).val % q = 1 then
          (piFin q m ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ m)) : ℂ) else 0) *
          eChar (q ^ (m + 1)) (a * y) =
        if (2 * y).val % q = 1 then
          (piFin q m ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ m)) : ℂ) *
            eChar (q ^ (m + 1)) (a_half * (2 * y))
        else 0
      rw [hay_eq y]
      split_ifs <;> simp
    have hq_mul_lt : ∀ z : ZMod (q ^ m), q * z.val + 1 < q ^ (m + 1) := by
      intro z
      have hz := ZMod.val_lt z
      have hpow : q ^ (m + 1) = q * q ^ m := by rw [pow_succ']
      have hle : q * (z.val + 1) ≤ q * q ^ m := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hz)
      have hexp : q * (z.val + 1) = q * z.val + q := by ring
      omega
    rw [hreidx, ← Finset.sum_filter, phiQ_mul_q (by omega) m a_half, phiQ_eq_sum (by omega) m,
      Finset.mul_sum]
    refine Finset.sum_bij'
      (fun w _ => (((w.val - 1) / q : ℕ) : ZMod (q ^ m)))
      (fun z _ => ((q * z.val + 1 : ℕ) : ZMod (q ^ (m + 1))))
      ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro z _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt (hq_mul_lt z), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · intro w hw
      have hmod : w.val % q = 1 := (Finset.mem_filter.mp hw).2
      have hlt : (w.val - 1) / q < q ^ m := by
        have hwlt : w.val < q * q ^ m := by simpa [pow_succ'] using ZMod.val_lt w
        exact Nat.div_lt_of_lt_mul (by omega)
      rw [ZMod.val_natCast_of_lt hlt]
      have hdm := Nat.div_add_mod w.val q
      have hdiv : (w.val - 1) / q = w.val / q := by
        have hsub : w.val - 1 = q * (w.val / q) := by omega
        rw [hsub, Nat.mul_div_right _ (by omega : 0 < q)]
      have heq : q * ((w.val - 1) / q) + 1 = w.val := by rw [hdiv]; omega
      rw [heq, ZMod.natCast_zmod_val]
    · intro z _
      rw [ZMod.val_natCast_of_lt (hq_mul_lt z), Nat.add_sub_cancel,
        Nat.mul_div_right _ (by omega : 0 < q), ZMod.natCast_zmod_val]
    · intro w hw
      have hmod : w.val % q = 1 := (Finset.mem_filter.mp hw).2
      set z : ZMod (q ^ m) := (((w.val - 1) / q : ℕ) : ZMod (q ^ m))
      have hz_lt : (w.val - 1) / q < q ^ m := by
        have hwlt : w.val < q * q ^ m := by simpa [pow_succ'] using ZMod.val_lt w
        exact Nat.div_lt_of_lt_mul (by omega)
      have hz_val : z.val = (w.val - 1) / q := ZMod.val_natCast_of_lt hz_lt
      have hw_eq : w = (q : ZMod (q ^ (m + 1))) * (z.val : ZMod (q ^ (m + 1))) + 1 := by
        have hdm := Nat.div_add_mod w.val q
        have hdiv : (w.val - 1) / q = w.val / q := by
          have hsub : w.val - 1 = q * (w.val / q) := by omega
          rw [hsub, Nat.mul_div_right _ (by omega : 0 < q)]
        have hnat : w.val = q * z.val + 1 := by rw [hz_val, hdiv]; omega
        conv_lhs => rw [← ZMod.natCast_zmod_val w, hnat]
        push_cast
        rfl
      have hec : eChar (q ^ (m + 1)) (a_half * w) =
          eChar (q ^ (m + 1)) a_half *
            eChar (q ^ m) (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m)) a_half * z) := by
        have harg : a_half * w =
            a_half + (q : ZMod (q ^ (m + 1))) * (a_half * (z.val : ZMod (q ^ (m + 1)))) := by
          rw [hw_eq]; ring
        rw [harg, eChar_add, eChar_mul_q, map_mul, map_natCast, ZMod.natCast_zmod_val]
      rw [hec]
      ring
  rw [hpart1, hpart2]
  ring

/-! ## 3. Parseval identity, Fourier shells `shell q r`, and shell energy `deltaL q r` -/

/-- Level-`r` Fourier shell `S_r = {a : ZMod (q^r) | a.val % q ≠ 0}`. -/
def shell (q r : ℕ) : Finset (ZMod (q ^ r)) :=
  if h : 1 ≤ q then
    letI : NeZero (q ^ r) := neZero_pow_of_one_le h r
    Finset.univ.filter (fun a : ZMod (q ^ r) => a.val % q ≠ 0)
  else ∅

lemma shell_eq_filter {q : ℕ} (hq : 1 ≤ q) (r : ℕ) [NeZero (q ^ r)] :
    shell q r = Finset.univ.filter (fun a : ZMod (q ^ r) => a.val % q ≠ 0) := by
  unfold shell
  rw [dite_eq_left hq]

lemma mem_shell_iff {q : ℕ} (hq : 1 ≤ q) (r : ℕ) (a : ZMod (q ^ r)) :
    a ∈ shell q r ↔ a.val % q ≠ 0 := by
  have : NeZero (q ^ r) := neZero_pow_of_one_le hq r
  rw [shell_eq_filter hq r, Finset.mem_filter]
  simp

/-- Level-`r` Fourier shell energy `ΔL_r(q) = ∑_{a ∈ shell q r} ‖φ_r(a)‖²`. -/
def deltaL (q r : ℕ) : ℝ :=
  ∑ a ∈ shell q r, ‖phiQ q r a‖ ^ 2

lemma deltaL_nonneg (q r : ℕ) : 0 ≤ deltaL q r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Parseval identity**: `L_energy q r = ∑ a : ZMod (q^r), ‖phiQ q r a‖²`. -/
theorem parseval_L_energy {q : ℕ} (hq : 1 ≤ q) (r : ℕ) [NeZero (q ^ r)] :
    L_energy q r = ∑ a : ZMod (q ^ r), ‖phiQ q r a‖ ^ 2 := by
  rw [L_energy_eq_sum hq r]
  have hC : (((q : ℝ) ^ r * ∑ y : ZMod (q ^ r), (piFin q r y) ^ 2 : ℝ) : ℂ) =
      ((∑ a : ZMod (q ^ r), ‖phiQ q r a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ a : ZMod (q ^ r),
        (‖phiQ q r a‖ : ℂ) ^ 2 = phiQ q r a * starRingEnd ℂ (phiQ q r a) := by
      intro a
      exact (Complex.mul_conj' (phiQ q r a)).symm
    simp_rw [hnorm, phiQ_eq_sum hq r, map_sum, map_mul, Complex.conj_ofReal, star_eChar]
    calc
      (q : ℂ) ^ r * ∑ y : ZMod (q ^ r), (piFin q r y : ℂ) ^ 2
        = ∑ y : ZMod (q ^ r), ∑ z : ZMod (q ^ r),
            (piFin q r y : ℂ) * (piFin q r z : ℂ) *
              (if y - z = 0 then ((q ^ r : ℕ) : ℂ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hinner : ∑ z : ZMod (q ^ r),
              (piFin q r y : ℂ) * (piFin q r z : ℂ) *
                (if y - z = 0 then ((q ^ r : ℕ) : ℂ) else 0) =
              (piFin q r y : ℂ) * (piFin q r y : ℂ) * ((q ^ r : ℕ) : ℂ) := by
            rw [Finset.sum_eq_single y]
            · simp
            · intro z _ hzy
              have hne : y - z ≠ 0 := sub_ne_zero.mpr hzy.symm
              rw [ite_eq_right hne, mul_zero]
            · intro hy; exact absurd (Finset.mem_univ y) hy
          rw [hinner]
          push_cast
          ring
      _ = ∑ y : ZMod (q ^ r), ∑ z : ZMod (q ^ r),
            (piFin q r y : ℂ) * (piFin q r z : ℂ) *
              ∑ a : ZMod (q ^ r), eChar (q ^ r) ((y - z) * a) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          rw [sum_eChar_mul (y - z)]
      _ = ∑ a : ZMod (q ^ r),
            (∑ y : ZMod (q ^ r), (piFin q r y : ℂ) * eChar (q ^ r) (a * y)) *
            (∑ z : ZMod (q ^ r), (piFin q r z : ℂ) * eChar (q ^ r) (-(a * z))) := by
          have hrhs : ∀ a : ZMod (q ^ r),
              (∑ y : ZMod (q ^ r), (piFin q r y : ℂ) * eChar (q ^ r) (a * y)) *
              (∑ z : ZMod (q ^ r), (piFin q r z : ℂ) * eChar (q ^ r) (-(a * z))) =
              ∑ y : ZMod (q ^ r), ∑ z : ZMod (q ^ r),
                (piFin q r y : ℂ) * (piFin q r z : ℂ) * eChar (q ^ r) ((y - z) * a) := by
            intro a
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hec : eChar (q ^ r) ((y - z) * a) =
                eChar (q ^ r) (a * y) * eChar (q ^ r) (-(a * z)) := by
              rw [← eChar_add]
              congr 1
              ring
            rw [hec]
            ring
          simp_rw [hrhs]
          conv_lhs =>
            arg 2; ext y
            arg 2; ext z
            rw [Finset.mul_sum]
          conv_lhs =>
            arg 2; ext y
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
  exact Complex.ofReal_injective hC

/-- **Parseval shell increment**: for `1 ≤ q` and `r ≥ 1`,
`L_energy q r - L_energy q (r - 1) = deltaL q r`. -/
theorem parseval_shell_deltaL {q : ℕ} (hq : 1 ≤ q) {r : ℕ} (hr : 1 ≤ r) :
    L_energy q r - L_energy q (r - 1) = deltaL q r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have : NeZero q := neZero_of_one_le hq
  have : NeZero (q ^ m) := neZero_pow_of_one_le hq m
  have : NeZero (q ^ (m + 1)) := neZero_pow_of_one_le hq (m + 1)
  simp only [Nat.add_sub_cancel]
  rw [parseval_L_energy hq (m + 1), parseval_L_energy hq m]
  unfold deltaL
  rw [shell_eq_filter hq (m + 1)]
  have hsplit : ∑ a : ZMod (q ^ (m + 1)), ‖phiQ q (m + 1) a‖ ^ 2 =
      (∑ a ∈ Finset.univ.filter (fun a : ZMod (q ^ (m + 1)) => a.val % q = 0),
        ‖phiQ q (m + 1) a‖ ^ 2) +
      (∑ a ∈ Finset.univ.filter (fun a : ZMod (q ^ (m + 1)) => a.val % q ≠ 0),
        ‖phiQ q (m + 1) a‖ ^ 2) := by
    simpa [not_not] using (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun a : ZMod (q ^ (m + 1)) => a.val % q = 0)
      (f := fun a => ‖phiQ q (m + 1) a‖ ^ 2)).symm
  have hlow : ∑ a ∈ Finset.univ.filter (fun a : ZMod (q ^ (m + 1)) => a.val % q = 0),
      ‖phiQ q (m + 1) a‖ ^ 2 =
      ∑ b : ZMod (q ^ m), ‖phiQ q m b‖ ^ 2 := by
    refine Finset.sum_bij'
      (fun a _ => ((a.val / q : ℕ) : ZMod (q ^ m)))
      (fun b _ => ((q * b.val : ℕ) : ZMod (q ^ (m + 1))))
      ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro b _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlt : q * b.val < q ^ (m + 1) := by
        rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b) (by omega)
      rw [ZMod.val_natCast_of_lt hlt, Nat.mul_mod_right]
    · intro a ha
      have hmod : a.val % q = 0 := (Finset.mem_filter.mp ha).2
      have hlt : a.val / q < q ^ m := by
        have halt : a.val < q * q ^ m := by simpa [pow_succ'] using ZMod.val_lt a
        exact Nat.div_lt_of_lt_mul halt
      rw [ZMod.val_natCast_of_lt hlt]
      have hdm := Nat.div_add_mod a.val q
      have heq : q * (a.val / q) = a.val := by omega
      rw [heq, ZMod.natCast_zmod_val]
    · intro b _
      have hlt : q * b.val < q ^ (m + 1) := by
        rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b) (by omega)
      rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ (by omega : 0 < q),
        ZMod.natCast_zmod_val]
    · intro a ha
      have hmod : a.val % q = 0 := (Finset.mem_filter.mp ha).2
      set b : ZMod (q ^ m) := ((a.val / q : ℕ) : ZMod (q ^ m))
      have hlt : a.val / q < q ^ m := by
        have halt : a.val < q * q ^ m := by simpa [pow_succ'] using ZMod.val_lt a
        exact Nat.div_lt_of_lt_mul halt
      have hb_val : b.val = a.val / q := ZMod.val_natCast_of_lt hlt
      have ha_eq : a = (q : ZMod (q ^ (m + 1))) * (b.val : ZMod (q ^ (m + 1))) := by
        have hdm := Nat.div_add_mod a.val q
        have hnat : a.val = q * b.val := by rw [hb_val]; omega
        conv_lhs => rw [← ZMod.natCast_zmod_val a, hnat]
        push_cast
        rfl
      rw [ha_eq, phiQ_compat hq m b]
  linarith

/-! ## 4. Unitary shift on `shell q r`, `hShell`, and coarse triangle bounds -/

/-- Source term `hShell q r a = eChar(a/2) * phiQ q r (q * (a/2))` in the functional equation. -/
def hShell (q r : ℕ) (a : ZMod (q ^ r)) : ℂ :=
  eChar (q ^ r) (inv2Mod q r * a) * phiQ q r ((q : ZMod (q ^ r)) * (inv2Mod q r * a))

private lemma mod_q_eq_zero_iff_cast_eq_zero {q r : ℕ} (hr : 1 ≤ r)
    [NeZero q] [NeZero (q ^ r)] (a : ZMod (q ^ r)) :
    a.val % q = 0 ↔
      ZMod.castHom (dvd_pow_of_pos q hr) (ZMod q) a = 0 := by
  have hcast : ZMod.castHom (dvd_pow_of_pos q hr) (ZMod q) a = (a.val : ZMod q) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [map_natCast]
  rw [hcast, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_iff_mod_eq_zero.symm

lemma mul_inv2Mod_mem_shell_iff {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (a : ZMod (q ^ r)) :
    inv2Mod q r * a ∈ shell q r ↔ a ∈ shell q r := by
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ r) := neZero_pow_of_one_le (by omega) r
  rw [mem_shell_iff (by omega), mem_shell_iff (by omega),
    not_iff_not, mod_q_eq_zero_iff_cast_eq_zero hr,
    mod_q_eq_zero_iff_cast_eq_zero hr, map_mul]
  have hdvd : q ∣ q ^ r := dvd_pow_of_pos q hr
  have hinv_u : IsUnit (ZMod.castHom hdvd (ZMod q) (inv2Mod q r)) := by
    have hmul : ZMod.castHom hdvd (ZMod q) (inv2Mod q r) * (2 : ZMod q) = 1 := by
      have h := congrArg (ZMod.castHom hdvd (ZMod q)) (inv2Mod_mul_two hq r)
      simpa only [map_mul, map_ofNat, map_one] using h
    exact isUnit_iff_exists_inv.mpr ⟨2, hmul⟩
  exact hinv_u.mul_right_eq_zero

lemma mul_inv2Mod_pow_mem_shell_iff {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (k : ℕ) (a : ZMod (q ^ r)) :
    (inv2Mod q r) ^ k * a ∈ shell q r ↔ a ∈ shell q r := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, mul_inv2Mod_mem_shell_iff hq hq3 hr, ih]

lemma sum_shell_mul_inv2Mod_pow {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    {β : Type*} [AddCommMonoid β] (k : ℕ) (g : ZMod (q ^ r) → β) :
    ∑ a ∈ shell q r, g ((inv2Mod q r) ^ k * a) = ∑ a ∈ shell q r, g a := by
  have h2inv : (2 : ZMod (q ^ r)) ^ k * (inv2Mod q r) ^ k = 1 := by
    rw [← mul_pow, two_mul_inv2Mod hq r, one_pow]
  have hinv2 : (inv2Mod q r) ^ k * (2 : ZMod (q ^ r)) ^ k = 1 := by
    rw [← mul_pow, inv2Mod_mul_two hq r, one_pow]
  refine Finset.sum_bij'
    (fun a _ => (inv2Mod q r) ^ k * a)
    (fun b _ => (2 : ZMod (q ^ r)) ^ k * b)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact (mul_inv2Mod_pow_mem_shell_iff hq hq3 hr k a).mpr ha
  · intro b hb
    rw [← mul_inv2Mod_pow_mem_shell_iff hq hq3 hr k, ← mul_assoc, hinv2, one_mul]
    exact hb
  · intro a _
    rw [← mul_assoc, h2inv, one_mul]
  · intro b _
    rw [← mul_assoc, hinv2, one_mul]
  · intro _ _; rfl

/-- Exact shell norm-squared of `hShell` at level `r = 1`: `∑_{a ∈ S_1} ‖hShell a‖² = q - 1`. -/
lemma sum_norm_sq_hShell_one {q : ℕ} (hq3 : 3 ≤ q) :
    ∑ a ∈ shell q 1, ‖hShell q 1 a‖ ^ 2 = (q : ℝ) - 1 := by
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ 1) := neZero_pow_of_one_le (by omega) 1
  have hterm : ∀ a : ZMod (q ^ 1), ‖hShell q 1 a‖ ^ 2 = 1 := by
    intro a
    unfold hShell
    rw [norm_mul, norm_eChar, one_mul, phiQ_mul_q (by omega) 0, phiQ_zero (by omega), norm_one,
      one_pow]
  simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [shell_eq_filter (by omega) 1]
  have hfilter : Finset.univ.filter (fun a : ZMod (q ^ 1) => a.val % q ≠ 0) =
      Finset.univ.erase (0 : ZMod (q ^ 1)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    have halt : a.val < q := by simpa [pow_one] using ZMod.val_lt a
    rw [Nat.mod_eq_of_lt halt]
    constructor
    · intro h ha; subst ha; exact h ZMod.val_zero
    · intro h ha; apply h; rw [← ZMod.natCast_zmod_val a, ha, Nat.cast_zero]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, pow_one]
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]

/-- Exact shell norm-squared of `hShell` for `r ≥ 2`: `∑_{a ∈ S_r} ‖hShell a‖² = q * deltaL q (r - 1)`. -/
lemma sum_norm_sq_hShell {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 2 ≤ r) :
    ∑ a ∈ shell q r, ‖hShell q r a‖ ^ 2 = (q : ℝ) * deltaL q (r - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ m) := neZero_pow_of_one_le (by omega) m
  have : NeZero (q ^ (m + 1)) := neZero_pow_of_one_le (by omega) (m + 1)
  simp only [Nat.add_sub_cancel]
  have hnorm : ∀ a : ZMod (q ^ (m + 1)),
      ‖hShell q (m + 1) a‖ ^ 2 =
        ‖phiQ q m (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m))
          (inv2Mod q (m + 1) * a))‖ ^ 2 := by
    intro a
    unfold hShell
    rw [norm_mul, norm_eChar, one_mul, phiQ_mul_q (by omega) m]
  simp_rw [hnorm]
  -- Reindex b = inv2Mod * a
  have hreidx : ∑ a ∈ shell q (m + 1),
      ‖phiQ q m (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m))
        (inv2Mod q (m + 1) * a))‖ ^ 2 =
      ∑ b ∈ shell q (m + 1),
        ‖phiQ q m (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m)) b)‖ ^ 2 := by
    have := sum_shell_mul_inv2Mod_pow hq hq3 (r := m + 1) (by omega) 1
      (fun b => ‖phiQ q m (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m)) b)‖ ^ 2)
    simpa [pow_one] using this
  rw [hreidx]
  unfold deltaL
  rw [Finset.mul_sum]
  -- Bijection (s, j) ∈ shell q m ×ˢ Finset.univ (ZMod q) ↦ s.val + j.val * q^m ∈ shell q (m+1)
  have hprod : ∑ b ∈ shell q (m + 1),
      ‖phiQ q m (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m)) b)‖ ^ 2 =
      ∑ p ∈ shell q m ×ˢ (Finset.univ : Finset (ZMod q)), ‖phiQ q m p.1‖ ^ 2 := by
    refine Finset.sum_bij'
      (fun b _ => (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m)) b,
        ((b.val / q ^ m : ℕ) : ZMod q)))
      (fun p _ => ((p.1.val + p.2.val * q ^ m : ℕ) : ZMod (q ^ (m + 1))))
      ?_ ?_ ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      rw [mem_shell_iff (by omega)] at hb ⊢
      have hcast : (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m)) b).val =
          b.val % q ^ m := by
        have hc : ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m)) b =
            (b.val : ZMod (q ^ m)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val b]
          rw [map_natCast]
        rw [hc, ZMod.val_natCast]
      rw [hcast]
      rwa [Nat.mod_mod_of_dvd _ (dvd_pow_of_pos q hm)]
    · intro p hp
      rw [Finset.mem_product] at hp
      have hs : p.1.val % q ≠ 0 := (mem_shell_iff (by omega) m p.1).mp hp.1
      rw [mem_shell_iff (by omega)]
      have hlt : p.1.val + p.2.val * q ^ m < q ^ (m + 1) := by
        have h1 := ZMod.val_lt p.1
        have h2 := ZMod.val_lt p.2
        have hpow : q ^ (m + 1) = q * q ^ m := by rw [pow_succ']
        have hle : (p.2.val + 1) * q ^ m ≤ q * q ^ m :=
          Nat.mul_le_mul_right (q ^ m) (Nat.succ_le_of_lt h2)
        nlinarith
      rw [ZMod.val_natCast_of_lt hlt]
      have hmod : (p.1.val + p.2.val * q ^ m) % q = p.1.val % q := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_of_pos q hm), mul_zero,
          Nat.zero_mod, add_zero, Nat.mod_mod]
      rwa [hmod]
    · intro b _
      have hcast : (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m)) b).val =
          b.val % q ^ m := by
        have hc : ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m)) b =
            (b.val : ZMod (q ^ m)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val b]
          rw [map_natCast]
        rw [hc, ZMod.val_natCast]
      have hdiv_lt : b.val / q ^ m < q := by
        have hblt : b.val < q ^ m * q := by simpa [pow_succ] using ZMod.val_lt b
        exact Nat.div_lt_of_lt_mul hblt
      rw [hcast, ZMod.val_natCast_of_lt hdiv_lt]
      have hdm := Nat.div_add_mod b.val (q ^ m)
      have heq : b.val % q ^ m + b.val / q ^ m * q ^ m = b.val := by linarith
      rw [heq, ZMod.natCast_zmod_val]
    · intro p _
      have hlt : p.1.val + p.2.val * q ^ m < q ^ (m + 1) := by
        have h1 := ZMod.val_lt p.1
        have h2 := ZMod.val_lt p.2
        have hpow : q ^ (m + 1) = q * q ^ m := by rw [pow_succ']
        have hle : (p.2.val + 1) * q ^ m ≤ q * q ^ m :=
          Nat.mul_le_mul_right (q ^ m) (Nat.succ_le_of_lt h2)
        nlinarith
      ext
      · rw [map_natCast]
        push_cast
        have hqm : (q : ZMod (q ^ m)) ^ m = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
        rw [hqm, mul_zero, add_zero, ZMod.natCast_zmod_val]
      · rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_right _ _ (NeZero.pos (q ^ m)),
          Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add, ZMod.natCast_zmod_val]
    · intro _ _; rfl
  rw [hprod, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- Elementary complex Cauchy–Schwarz on a finite set:
`‖∑ a ∈ S, f a * conj (g a)‖ ≤ √(∑ a ∈ S, ‖f a‖²) * √(∑ a ∈ S, ‖g a‖²)`. -/
private lemma norm_sum_mul_conj_le {ι : Type*} (S : Finset ι) (f g : ι → ℂ) :
    ‖∑ a ∈ S, f a * starRingEnd ℂ (g a)‖ ≤
      Real.sqrt (∑ a ∈ S, ‖f a‖ ^ 2) * Real.sqrt (∑ a ∈ S, ‖g a‖ ^ 2) := by
  have h1 : ‖∑ a ∈ S, f a * starRingEnd ℂ (g a)‖ ≤ ∑ a ∈ S, ‖f a‖ * ‖g a‖ := by
    calc
      ‖∑ a ∈ S, f a * starRingEnd ℂ (g a)‖
        ≤ ∑ a ∈ S, ‖f a * starRingEnd ℂ (g a)‖ := norm_sum_le _ _
      _ = ∑ a ∈ S, ‖f a‖ * ‖g a‖ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_mul, Complex.norm_conj]
  have hcs : (∑ a ∈ S, ‖f a‖ * ‖g a‖) ^ 2 ≤
      (∑ a ∈ S, ‖f a‖ ^ 2) * (∑ a ∈ S, ‖g a‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun a => ‖f a‖) (fun a => ‖g a‖)
  have hsq : ∑ a ∈ S, ‖f a‖ * ‖g a‖ ≤
      Real.sqrt (∑ a ∈ S, ‖f a‖ ^ 2) * Real.sqrt (∑ a ∈ S, ‖g a‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  exact h1.trans hsq

/-- Elementary Euclidean triangle inequality for finite sums of squared norms in `ℂ`. -/
private lemma sqrt_sum_norm_add_sq_le {ι : Type*} (S : Finset ι) (f g : ι → ℂ) :
    Real.sqrt (∑ a ∈ S, ‖f a + g a‖ ^ 2) ≤
      Real.sqrt (∑ a ∈ S, ‖f a‖ ^ 2) + Real.sqrt (∑ a ∈ S, ‖g a‖ ^ 2) := by
  have hf_nn : 0 ≤ ∑ a ∈ S, ‖f a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg_nn : 0 ≤ ∑ a ∈ S, ‖g a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hexp : ∑ a ∈ S, ‖f a + g a‖ ^ 2 ≤
      (∑ a ∈ S, ‖f a‖ ^ 2) + 2 * (∑ a ∈ S, ‖f a‖ * ‖g a‖) + (∑ a ∈ S, ‖g a‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have htri := norm_add_le (f a) (g a)
    nlinarith [norm_nonneg (f a), norm_nonneg (g a), norm_nonneg (f a + g a)]
  have hcs : ∑ a ∈ S, ‖f a‖ * ‖g a‖ ≤
      Real.sqrt (∑ a ∈ S, ‖f a‖ ^ 2) * Real.sqrt (∑ a ∈ S, ‖g a‖ ^ 2) := by
    rw [← Real.sqrt_mul hf_nn]
    exact Real.le_sqrt_of_sq_le
      (Finset.sum_mul_sq_le_sq_mul_sq S (fun a => ‖f a‖) (fun a => ‖g a‖))
  have hsq : (Real.sqrt (∑ a ∈ S, ‖f a‖ ^ 2) + Real.sqrt (∑ a ∈ S, ‖g a‖ ^ 2)) ^ 2 =
      (∑ a ∈ S, ‖f a‖ ^ 2) +
        2 * (Real.sqrt (∑ a ∈ S, ‖f a‖ ^ 2) * Real.sqrt (∑ a ∈ S, ‖g a‖ ^ 2)) +
        (∑ a ∈ S, ‖g a‖ ^ 2) := by
    ring_nf
    rw [Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]
  linarith

private lemma shell_triangle_core {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r) :
    (∑ a ∈ shell q r, ‖hShell q r a‖ ^ 2) / 9 ≤ deltaL q r ∧
      deltaL q r ≤ ∑ a ∈ shell q r, ‖hShell q r a‖ ^ 2 := by
  set X : ℝ := Real.sqrt (deltaL q r)
  set Y : ℝ := Real.sqrt (∑ a ∈ shell q r, ‖hShell q r a‖ ^ 2)
  have hX_nn : 0 ≤ X := Real.sqrt_nonneg _
  have hY_nn : 0 ≤ Y := Real.sqrt_nonneg _
  have hX2 : X ^ 2 = deltaL q r := Real.sq_sqrt (deltaL_nonneg q r)
  have hY2 : Y ^ 2 = ∑ a ∈ shell q r, ‖hShell q r a‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hshift_norm : ∑ a ∈ shell q r, ‖phiQ q r (inv2Mod q r * a)‖ ^ 2 = deltaL q r := by
    have := sum_shell_mul_inv2Mod_pow hq hq3 hr 1 (fun a => ‖phiQ q r a‖ ^ 2)
    simpa [pow_one, deltaL] using this
  -- Upper bound: X ≤ (1/2) X + (1/2) Y, hence X ≤ Y
  have hupper : X ≤ Y := by
    have hfun : ∀ a : ZMod (q ^ r),
        phiQ q r a = (1 / 2 : ℂ) * phiQ q r (inv2Mod q r * a) + (1 / 2 : ℂ) * hShell q r a := by
      intro a
      have hf := fourier_functional_eq hq hq3 hr a
      unfold hShell
      linear_combination hf
    have hsum_eq : deltaL q r = ∑ a ∈ shell q r,
        ‖(1 / 2 : ℂ) * phiQ q r (inv2Mod q r * a) + (1 / 2 : ℂ) * hShell q r a‖ ^ 2 := by
      unfold deltaL
      refine Finset.sum_congr rfl fun a _ => by rw [← hfun a]
    have htri := sqrt_sum_norm_add_sq_le (shell q r)
      (fun a => (1 / 2 : ℂ) * phiQ q r (inv2Mod q r * a))
      (fun a => (1 / 2 : ℂ) * hShell q r a)
    rw [← hsum_eq] at htri
    have h1 : Real.sqrt (∑ a ∈ shell q r, ‖(1 / 2 : ℂ) * phiQ q r (inv2Mod q r * a)‖ ^ 2) =
        (1 / 2 : ℝ) * X := by
      have hs : ∑ a ∈ shell q r, ‖(1 / 2 : ℂ) * phiQ q r (inv2Mod q r * a)‖ ^ 2 =
          (1 / 4 : ℝ) * deltaL q r := by
        rw [← hshift_norm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_mul]
        norm_num
        ring
      rw [hs, Real.sqrt_mul (by norm_num)]
      have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      rw [h4]
    have h2 : Real.sqrt (∑ a ∈ shell q r, ‖(1 / 2 : ℂ) * hShell q r a‖ ^ 2) = (1 / 2 : ℝ) * Y := by
      have hs : ∑ a ∈ shell q r, ‖(1 / 2 : ℂ) * hShell q r a‖ ^ 2 =
          (1 / 4 : ℝ) * ∑ a ∈ shell q r, ‖hShell q r a‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_mul]
        norm_num
        ring
      rw [hs, Real.sqrt_mul (by norm_num)]
      have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      rw [h4]
    rw [h1, h2] at htri
    linarith
  -- Lower bound: (1/2) Y ≤ X + (1/2) X = (3/2) X, hence Y ≤ 3 X
  have hlower : Y ≤ 3 * X := by
    have hfun : ∀ a : ZMod (q ^ r),
        (1 / 2 : ℂ) * hShell q r a =
          phiQ q r a + (-(1 / 2 : ℂ) * phiQ q r (inv2Mod q r * a)) := by
      intro a
      have hf := fourier_functional_eq hq hq3 hr a
      unfold hShell
      linear_combination -hf
    have htri := sqrt_sum_norm_add_sq_le (shell q r)
      (fun a => phiQ q r a)
      (fun a => -(1 / 2 : ℂ) * phiQ q r (inv2Mod q r * a))
    have hlhs : Real.sqrt (∑ a ∈ shell q r,
        ‖phiQ q r a + (-(1 / 2 : ℂ) * phiQ q r (inv2Mod q r * a))‖ ^ 2) = (1 / 2 : ℝ) * Y := by
      have hs : ∑ a ∈ shell q r, ‖phiQ q r a + (-(1 / 2 : ℂ) * phiQ q r (inv2Mod q r * a))‖ ^ 2 =
          (1 / 4 : ℝ) * ∑ a ∈ shell q r, ‖hShell q r a‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hfun a, norm_mul]
        norm_num
        ring
      rw [hs, Real.sqrt_mul (by norm_num)]
      have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      rw [h4]
    have h2 : Real.sqrt (∑ a ∈ shell q r, ‖-(1 / 2 : ℂ) * phiQ q r (inv2Mod q r * a)‖ ^ 2) =
        (1 / 2 : ℝ) * X := by
      have hs : ∑ a ∈ shell q r, ‖-(1 / 2 : ℂ) * phiQ q r (inv2Mod q r * a)‖ ^ 2 =
          (1 / 4 : ℝ) * deltaL q r := by
        rw [← hshift_norm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_mul]
        norm_num
        ring
      rw [hs, Real.sqrt_mul (by norm_num)]
      have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      rw [h4]
    rw [hlhs, h2] at htri
    change (1 / 2 : ℝ) * Y ≤ X + (1 / 2 : ℝ) * X at htri
    linarith
  constructor
  · rw [← hX2, ← hY2]; nlinarith
  · rw [← hX2, ← hY2]; nlinarith

/-- **Coarse triangle shell bounds** at `r = 1`: `(q - 1) / 9 ≤ deltaL q 1 ≤ q - 1`. -/
theorem shell_bounds_triangle_one {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    ((q : ℝ) - 1) / 9 ≤ deltaL q 1 ∧ deltaL q 1 ≤ (q : ℝ) - 1 := by
  have h := shell_triangle_core hq hq3 (r := 1) le_rfl
  rwa [sum_norm_sq_hShell_one hq3] at h

/-- **Coarse triangle shell bounds** for `r ≥ 2`: `(q / 9) * deltaL q (r - 1) ≤ deltaL q r ≤ q * deltaL q (r - 1)`. -/
theorem shell_bounds_triangle {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) / 9 * deltaL q (r - 1) ≤ deltaL q r ∧ deltaL q r ≤ (q : ℝ) * deltaL q (r - 1) := by
  have h := shell_triangle_core hq hq3 (r := r) (by omega)
  rw [sum_norm_sq_hShell hq hq3 hr] at h
  exact ⟨by linarith [h.1], h.2⟩

/-- Strict positivity of shell energy `deltaL q r > 0` for all odd `q ≥ 3` and `r ≥ 1`. -/
theorem deltaL_pos {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r) :
    0 < deltaL q r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m with
  | zero =>
    have h1 := (shell_bounds_triangle_one hq hq3).1
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  | succ m ih =>
    have h2 : (q : ℝ) / 9 * deltaL q (m + 1) ≤ deltaL q (m + 2) :=
      (shell_bounds_triangle hq hq3 (r := m + 2) (by omega)).1
    have hqpos : (0 : ℝ) < (q : ℝ) / 9 := by positivity
    linarith [mul_pos hqpos ih]

/-! ## 5. Shifted shell inner product `shellIP` and exact `d_q`-orthogonality -/

/-- Shifted shell inner product `⟨U^k hShell, hShell⟩_{S_r}` (linear in first slot, conjugate-linear in second). -/
def shellIP (q r k : ℕ) : ℂ :=
  ∑ a ∈ shell q r, hShell q r ((inv2Mod q r) ^ k * a) * starRingEnd ℂ (hShell q r a)

lemma norm_shellIP_le {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    ‖shellIP q r k‖ ≤ (q : ℝ) * deltaL q (r - 1) := by
  unfold shellIP
  have hcs := norm_sum_mul_conj_le (shell q r)
    (fun a => hShell q r ((inv2Mod q r) ^ k * a))
    (fun a => hShell q r a)
  have h1 : ∑ a ∈ shell q r, ‖hShell q r ((inv2Mod q r) ^ k * a)‖ ^ 2 =
      ∑ a ∈ shell q r, ‖hShell q r a‖ ^ 2 :=
    sum_shell_mul_inv2Mod_pow hq hq3 (by omega) k (fun a => ‖hShell q r a‖ ^ 2)
  rw [h1, sum_norm_sq_hShell hq hq3 hr,
    Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg q) (deltaL_nonneg q (r - 1)))] at hcs
  exact hcs

lemma dvd_two_pow_sub_one_of_ord_dvd {q k : ℕ} (hq3 : 3 ≤ q)
    (hdvd : orderOf (2 : ZMod q) ∣ k) :
    q ∣ 2 ^ k - 1 := by
  have : NeZero q := neZero_of_one_le (by omega)
  have hpow : (2 : ZMod q) ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
  rw [← ZMod.natCast_eq_zero_iff]
  have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]

/-- Master reduction of `shellIP q (m + 1) k` after reindexing `b = inv2Mod * a` and
splitting `b = s + j * q^m` over `s ∈ shell q m` and `j : ZMod q`. -/
private lemma shellIP_factor_top_digit {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {m : ℕ}
    (hm : 1 ≤ m) (k : ℕ) :
    shellIP q (m + 1) k =
      (∑ j : ZMod q,
          eChar q (ZMod.castHom (dvd_pow_of_pos q (by omega : 1 ≤ m + 1))
            (ZMod q) ((inv2Mod q (m + 1)) ^ k - 1) * j)) *
      ∑ s ∈ shell q m,
        eChar (q ^ (m + 1)) (((inv2Mod q (m + 1)) ^ k - 1) * (s.val : ZMod (q ^ (m + 1)))) *
          phiQ q m ((inv2Mod q m) ^ k * s) *
          starRingEnd ℂ (phiQ q m s) := by
  have : NeZero (q ^ m) := neZero_pow_of_one_le (by omega) m
  have : NeZero (q ^ (m + 1)) := neZero_pow_of_one_le (by omega) (m + 1)
  let cast : ZMod (q ^ (m + 1)) →+* ZMod (q ^ m) :=
    ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m))
  let u : ZMod (q ^ (m + 1)) := inv2Mod q (m + 1)
  let um : ZMod (q ^ m) := inv2Mod q m
  have hcast_u : cast u = um := inv2Mod_compat hq m
  -- Simplify summand of shellIP
  have hterm : ∀ a : ZMod (q ^ (m + 1)),
      hShell q (m + 1) (u ^ k * a) * starRingEnd ℂ (hShell q (m + 1) a) =
        eChar (q ^ (m + 1)) ((u ^ k - 1) * (u * a)) *
          phiQ q m (um ^ k * cast (u * a)) *
          starRingEnd ℂ (phiQ q m (cast (u * a))) := by
    intro a
    unfold hShell
    rw [map_mul, star_eChar, phiQ_mul_q (by omega) m, phiQ_mul_q (by omega) m]
    have harg1 : u * (u ^ k * a) = u ^ k * (u * a) := by ring
    have hec : eChar (q ^ (m + 1)) (u * (u ^ k * a)) * eChar (q ^ (m + 1)) (-(u * a)) =
        eChar (q ^ (m + 1)) ((u ^ k - 1) * (u * a)) := by
      rw [← eChar_add]
      congr 1
      ring
    have hcast1 : cast (u * (u ^ k * a)) = um ^ k * cast (u * a) := by
      rw [harg1, map_mul, map_pow, hcast_u]
    rw [hcast1]
    calc
      eChar (q ^ (m + 1)) (u * (u ^ k * a)) * phiQ q m (um ^ k * cast (u * a)) *
          (eChar (q ^ (m + 1)) (-(u * a)) * starRingEnd ℂ (phiQ q m (cast (u * a))))
        = (eChar (q ^ (m + 1)) (u * (u ^ k * a)) * eChar (q ^ (m + 1)) (-(u * a))) *
            phiQ q m (um ^ k * cast (u * a)) * starRingEnd ℂ (phiQ q m (cast (u * a))) := by ring
      _ = eChar (q ^ (m + 1)) ((u ^ k - 1) * (u * a)) *
            phiQ q m (um ^ k * cast (u * a)) * starRingEnd ℂ (phiQ q m (cast (u * a))) := by
          rw [hec]
  unfold shellIP
  change ∑ a ∈ shell q (m + 1),
      hShell q (m + 1) (u ^ k * a) * starRingEnd ℂ (hShell q (m + 1) a) = _
  simp_rw [hterm]
  -- Reindex b = u * a
  have hreidx : ∑ a ∈ shell q (m + 1),
      eChar (q ^ (m + 1)) ((u ^ k - 1) * (u * a)) *
        phiQ q m (um ^ k * cast (u * a)) * starRingEnd ℂ (phiQ q m (cast (u * a))) =
      ∑ b ∈ shell q (m + 1),
        eChar (q ^ (m + 1)) ((u ^ k - 1) * b) *
          phiQ q m (um ^ k * cast b) * starRingEnd ℂ (phiQ q m (cast b)) := by
    have := sum_shell_mul_inv2Mod_pow hq hq3 (r := m + 1) (by omega) 1
      (fun b => eChar (q ^ (m + 1)) ((u ^ k - 1) * b) *
        phiQ q m (um ^ k * cast b) * starRingEnd ℂ (phiQ q m (cast b)))
    simpa [pow_one, u] using this
  rw [hreidx]
  -- Bijection (s, j) ∈ shell q m ×ˢ Finset.univ (ZMod q) ↦ s.val + j.val * q^m ∈ shell q (m+1)
  have hprod : ∑ b ∈ shell q (m + 1),
      eChar (q ^ (m + 1)) ((u ^ k - 1) * b) *
        phiQ q m (um ^ k * cast b) * starRingEnd ℂ (phiQ q m (cast b)) =
      ∑ p ∈ shell q m ×ˢ (Finset.univ : Finset (ZMod q)),
        eChar (q ^ (m + 1)) ((u ^ k - 1) * ((p.1.val + p.2.val * q ^ m : ℕ) : ZMod (q ^ (m + 1)))) *
          phiQ q m (um ^ k * p.1) * starRingEnd ℂ (phiQ q m p.1) := by
    refine Finset.sum_bij'
      (fun b _ => (cast b, ((b.val / q ^ m : ℕ) : ZMod q)))
      (fun p _ => ((p.1.val + p.2.val * q ^ m : ℕ) : ZMod (q ^ (m + 1))))
      ?_ ?_ ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      rw [mem_shell_iff (by omega)] at hb ⊢
      have hcast_val : (cast b).val = b.val % q ^ m := by
        have hc : cast b = (b.val : ZMod (q ^ m)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val b]
          rw [map_natCast]
        rw [hc, ZMod.val_natCast]
      rw [hcast_val]
      rwa [Nat.mod_mod_of_dvd _ (dvd_pow_of_pos q hm)]
    · intro p hp
      rw [Finset.mem_product] at hp
      have hs : p.1.val % q ≠ 0 := (mem_shell_iff (by omega) m p.1).mp hp.1
      rw [mem_shell_iff (by omega)]
      have hlt : p.1.val + p.2.val * q ^ m < q ^ (m + 1) := by
        have h1 := ZMod.val_lt p.1
        have h2 := ZMod.val_lt p.2
        have hpow : q ^ (m + 1) = q * q ^ m := by rw [pow_succ']
        have hle : (p.2.val + 1) * q ^ m ≤ q * q ^ m :=
          Nat.mul_le_mul_right (q ^ m) (Nat.succ_le_of_lt h2)
        nlinarith
      rw [ZMod.val_natCast_of_lt hlt]
      have hmod : (p.1.val + p.2.val * q ^ m) % q = p.1.val % q := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_of_pos q hm), mul_zero,
          Nat.zero_mod, add_zero, Nat.mod_mod]
      rwa [hmod]
    · intro b _
      have hcast_val : (cast b).val = b.val % q ^ m := by
        have hc : cast b = (b.val : ZMod (q ^ m)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val b]
          rw [map_natCast]
        rw [hc, ZMod.val_natCast]
      have hdiv_lt : b.val / q ^ m < q := by
        have hblt : b.val < q ^ m * q := by simpa [pow_succ] using ZMod.val_lt b
        exact Nat.div_lt_of_lt_mul hblt
      rw [hcast_val, ZMod.val_natCast_of_lt hdiv_lt]
      have hdm := Nat.div_add_mod b.val (q ^ m)
      have heq : b.val % q ^ m + b.val / q ^ m * q ^ m = b.val := by linarith
      rw [heq, ZMod.natCast_zmod_val]
    · intro p _
      have hlt : p.1.val + p.2.val * q ^ m < q ^ (m + 1) := by
        have h1 := ZMod.val_lt p.1
        have h2 := ZMod.val_lt p.2
        have hpow : q ^ (m + 1) = q * q ^ m := by rw [pow_succ']
        have hle : (p.2.val + 1) * q ^ m ≤ q * q ^ m :=
          Nat.mul_le_mul_right (q ^ m) (Nat.succ_le_of_lt h2)
        nlinarith
      ext
      · rw [map_natCast]
        push_cast
        have hqm : (q : ZMod (q ^ m)) ^ m = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
        rw [hqm, mul_zero, add_zero, ZMod.natCast_zmod_val]
      · rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_right _ _ (NeZero.pos (q ^ m)),
          Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add, ZMod.natCast_zmod_val]
    · intro b _
      have hcast_val : (cast b).val = b.val % q ^ m := by
        have hc : cast b = (b.val : ZMod (q ^ m)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val b]
          rw [map_natCast]
        rw [hc, ZMod.val_natCast]
      have hdiv_lt : b.val / q ^ m < q := by
        have hblt : b.val < q ^ m * q := by simpa [pow_succ] using ZMod.val_lt b
        exact Nat.div_lt_of_lt_mul hblt
      have hb_rec : (((cast b).val + (((b.val / q ^ m : ℕ) : ZMod q)).val * q ^ m : ℕ) :
          ZMod (q ^ (m + 1))) = b := by
        rw [hcast_val, ZMod.val_natCast_of_lt hdiv_lt]
        have hdm := Nat.div_add_mod b.val (q ^ m)
        have heq : b.val % q ^ m + b.val / q ^ m * q ^ m = b.val := by linarith
        rw [heq, ZMod.natCast_zmod_val]
      rw [hb_rec]
  rw [hprod, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hec : eChar (q ^ (m + 1)) ((u ^ k - 1) * ((s.val + j.val * q ^ m : ℕ) : ZMod (q ^ (m + 1)))) =
      eChar (q ^ (m + 1)) ((u ^ k - 1) * (s.val : ZMod (q ^ (m + 1)))) *
        eChar q (ZMod.castHom (dvd_pow_of_pos q (by omega : 1 ≤ m + 1))
          (ZMod q) (u ^ k - 1) * j) := by
    have hsplit : ((s.val + j.val * q ^ m : ℕ) : ZMod (q ^ (m + 1))) =
        (s.val : ZMod (q ^ (m + 1))) + ((j.val * q ^ m : ℕ) : ZMod (q ^ (m + 1))) := by
      push_cast; rfl
    rw [hsplit, mul_add, eChar_add, eChar_mul_pow_top]
  rw [hec]
  ring

private lemma cast_inv2Mod_pow_sub_one_eq_zero_iff {q m k : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    ZMod.castHom (dvd_pow_of_pos q (by omega : 1 ≤ m + 1))
        (ZMod q) ((inv2Mod q (m + 1)) ^ k - 1) = 0 ↔
      orderOf (2 : ZMod q) ∣ k := by
  have : NeZero q := neZero_of_one_le (by omega)
  have hdvd : q ∣ q ^ (m + 1) := dvd_pow_of_pos q (by omega : 1 ≤ m + 1)
  have hcast2 : (2 : ZMod q) * ZMod.castHom hdvd (ZMod q) (inv2Mod q (m + 1)) = 1 := by
    have h := congrArg (ZMod.castHom hdvd (ZMod q)) (two_mul_inv2Mod hq (m + 1))
    simpa only [map_mul, map_ofNat, map_one] using h
  set v : ZMod q := ZMod.castHom hdvd (ZMod q) (inv2Mod q (m + 1))
  have h2v : (2 : ZMod q) ^ k * v ^ k = 1 := by rw [← mul_pow, hcast2, one_pow]
  rw [map_sub, map_pow, map_one, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro hv
    rw [hv, mul_one] at h2v
    exact h2v
  · intro h2
    rw [h2, one_mul] at h2v
    exact h2v

/-- **Exact `d_q`-orthogonality vanishing**: for every odd `q ≥ 3`, `r ≥ 2`, `k ≥ 1`,
if `orderOf (2 : ZMod q) ∤ k`, then `shellIP q r k = 0`. -/
theorem shellIP_eq_zero_of_not_dvd_ord {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 2 ≤ r)
    {k : ℕ} (_hk : 1 ≤ k) (hndvd : ¬ (orderOf (2 : ZMod q) ∣ k)) :
    shellIP q r k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have : NeZero q := neZero_of_one_le (by omega)
  rw [shellIP_factor_top_digit hq hq3 (by omega) k, sum_eChar_mul]
  have hne : ZMod.castHom (dvd_pow_of_pos q (by omega : 1 ≤ m + 1))
      (ZMod q) ((inv2Mod q (m + 1)) ^ k - 1) ≠ 0 := by
    intro h0
    exact hndvd ((cast_inv2Mod_pow_sub_one_eq_zero_iff hq hq3).mp h0)
  rw [ite_eq_right hne, zero_mul]

/-- **Exact reduction to level `r - 1` when `orderOf (2 : ZMod q) ∣ k`**:
for every odd `q ≥ 3`, `r ≥ 2`, `k ≥ 1` with `d_q ∣ k`, letting `b_k = (2^k - 1) / q`,
`shellIP q r k = q * ∑_{s ∈ S_{r-1}} eChar_{q^{r-1}}(-(inv2^k * b_k * s)) * φ_{r-1}(inv2^k * s) * conj(φ_{r-1}(s))`. -/
theorem shellIP_eq_prev_shell_of_dvd_ord {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 2 ≤ r)
    {k : ℕ} (_hk : 1 ≤ k) (hdvd : orderOf (2 : ZMod q) ∣ k) :
    shellIP q r k =
      (q : ℂ) * ∑ s ∈ shell q (r - 1),
        eChar (q ^ (r - 1))
            (-((inv2Mod q (r - 1)) ^ k * (((2 ^ k - 1) / q : ℕ) : ZMod (q ^ (r - 1))) * s)) *
          phiQ q (r - 1) ((inv2Mod q (r - 1)) ^ k * s) *
          starRingEnd ℂ (phiQ q (r - 1) s) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ m) := neZero_pow_of_one_le (by omega) m
  have : NeZero (q ^ (m + 1)) := neZero_pow_of_one_le (by omega) (m + 1)
  change shellIP q (m + 1) k =
    (q : ℂ) * ∑ s ∈ shell q m,
      eChar (q ^ m) (-((inv2Mod q m) ^ k * (((2 ^ k - 1) / q : ℕ) : ZMod (q ^ m)) * s)) *
        phiQ q m ((inv2Mod q m) ^ k * s) *
        starRingEnd ℂ (phiQ q m s)
  rw [shellIP_factor_top_digit hq hq3 (by omega) k, sum_eChar_mul]
  have hzero : ZMod.castHom (dvd_pow_of_pos q (by omega : 1 ≤ m + 1))
      (ZMod q) ((inv2Mod q (m + 1)) ^ k - 1) = 0 :=
    (cast_inv2Mod_pow_sub_one_eq_zero_iff hq hq3).mpr hdvd
  rw [ite_eq_left hzero]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 2
  set bk : ℕ := (2 ^ k - 1) / q
  have hq_dvd : q ∣ 2 ^ k - 1 := dvd_two_pow_sub_one_of_ord_dvd hq3 hdvd
  have hqb : q * bk = 2 ^ k - 1 := Nat.mul_div_cancel' hq_dvd
  have h2pow : (q * bk : ℕ) + 1 = 2 ^ k := by
    have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hsub_eq : (inv2Mod q (m + 1)) ^ k - 1 =
      (q : ZMod (q ^ (m + 1))) * (-((inv2Mod q (m + 1)) ^ k * (bk : ZMod (q ^ (m + 1))))) := by
    have h1 : (1 : ZMod (q ^ (m + 1))) - (2 : ZMod (q ^ (m + 1))) ^ k =
        -((q : ZMod (q ^ (m + 1))) * (bk : ZMod (q ^ (m + 1)))) := by
      have hcast : ((q * bk : ℕ) : ZMod (q ^ (m + 1))) + 1 = (2 : ZMod (q ^ (m + 1))) ^ k := by
        have h := congrArg (fun n : ℕ => (n : ZMod (q ^ (m + 1)))) h2pow
        simpa using h
      push_cast at hcast
      linear_combination hcast
    have hu2 : (inv2Mod q (m + 1)) ^ k * (2 : ZMod (q ^ (m + 1))) ^ k = 1 := by
      rw [← mul_pow, inv2Mod_mul_two hq (m + 1), one_pow]
    calc
      (inv2Mod q (m + 1)) ^ k - 1
        = (inv2Mod q (m + 1)) ^ k * (1 - (2 : ZMod (q ^ (m + 1))) ^ k) := by
          rw [mul_sub, mul_one, hu2]
      _ = (inv2Mod q (m + 1)) ^ k * (-((q : ZMod (q ^ (m + 1))) * (bk : ZMod (q ^ (m + 1))))) := by
          rw [h1]
      _ = (q : ZMod (q ^ (m + 1))) * (-((inv2Mod q (m + 1)) ^ k * (bk : ZMod (q ^ (m + 1))))) := by
          ring
  rw [hsub_eq, mul_assoc, eChar_mul_q]
  congr 1
  rw [map_mul, map_neg, map_mul, map_pow, map_natCast, map_natCast, inv2Mod_compat hq m,
    ZMod.natCast_zmod_val]
  ring

/-! ## 6. Neumann series expansion, defect bound `abs_epsDefect_le`, and sharp shell bounds -/

/-- Exact relative defect `ε_r(q)` in the Neumann shell expansion
`ΔL_r(q) = (q/3) ΔL_{r-1}(q) (1 + ε_r(q))`. -/
def epsDefect (q r : ℕ) : ℝ :=
  2 * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
    ((shellIP q r (k + 1)).re / ((q : ℝ) * deltaL q (r - 1)))

private def natDist (i j : ℕ) : ℕ := (i - j) + (j - i)

private lemma partial_neumann_identity {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (N : ℕ) (a : ZMod (q ^ r)) :
    phiQ q r a =
      (∑ j ∈ Finset.range N, (1 / 2 : ℂ) ^ (j + 1) * hShell q r ((inv2Mod q r) ^ j * a)) +
        (1 / 2 : ℂ) ^ N * phiQ q r ((inv2Mod q r) ^ N * a) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    conv_lhs => rw [ih]
    congr 1
    have hstep := fourier_functional_eq hq hq3 hr ((inv2Mod q r) ^ N * a)
    have hpow : inv2Mod q r * ((inv2Mod q r) ^ N * a) = (inv2Mod q r) ^ (N + 1) * a := by
      rw [pow_succ']; ring
    rw [hpow] at hstep
    have hrec : phiQ q r ((inv2Mod q r) ^ N * a) =
        (1 / 2 : ℂ) * hShell q r ((inv2Mod q r) ^ N * a) +
          (1 / 2 : ℂ) * phiQ q r ((inv2Mod q r) ^ (N + 1) * a) := by
      unfold hShell
      rw [hpow]
      linear_combination hstep
    rw [hrec, mul_add]
    have h1 : (1 / 2 : ℂ) ^ N * ((1 / 2 : ℂ) * hShell q r ((inv2Mod q r) ^ N * a)) =
        (1 / 2 : ℂ) ^ (N + 1) * hShell q r ((inv2Mod q r) ^ N * a) := by
      rw [pow_succ]; ring
    have h2 : (1 / 2 : ℂ) ^ N * ((1 / 2 : ℂ) * phiQ q r ((inv2Mod q r) ^ (N + 1) * a)) =
        (1 / 2 : ℂ) ^ (N + 1) * phiQ q r ((inv2Mod q r) ^ (N + 1) * a) := by
      rw [pow_succ]; ring
    rw [h1, h2]

private lemma neumann_double_sum_identity (c : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (1 / 2 : ℝ) ^ (i + j + 2) * c (natDist i j)) =
      (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) * c 0 +
        ∑ k ∈ Finset.range N,
          (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N - (k + 1))) * (1 / 2 : ℝ) ^ (k + 1) * c (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    -- Expand LHS by Finset.sum_range_succ on both indices
    have hlhs : (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (1 / 2 : ℝ) ^ (i + j + 2) * c (natDist i j)) =
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (1 / 2 : ℝ) ^ (i + j + 2) * c (natDist i j)) +
        (1 / 4 : ℝ) ^ (N + 1) * c 0 +
        2 * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (N + j + 2) * c (N - j) := by
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
      have hdiag : (1 / 2 : ℝ) ^ (N + N + 2) * c (natDist N N) = (1 / 4 : ℝ) ^ (N + 1) * c 0 := by
        have hd0 : natDist N N = 0 := by simp [natDist]
        rw [hd0]
        congr 1
        have h2 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        rw [h2, ← pow_mul]
        congr 1
        omega
      have hsymm : ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + N + 2) * c (natDist i N) =
          ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (N + j + 2) * c (N - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < N := Finset.mem_range.mp hj
        have hd : natDist j N = N - j := by unfold natDist; omega
        rw [hd, add_comm j N]
      have hsymm2 : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (N + j + 2) * c (natDist N j) =
          ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (N + j + 2) * c (N - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < N := Finset.mem_range.mp hj
        have hd : natDist N j = N - j := by unfold natDist; omega
        rw [hd]
      rw [hdiag, hsymm, hsymm2]
      ring
    -- Reflect j ↦ N - 1 - j in the cross sum
    have hreflect : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (N + j + 2) * c (N - j) =
        ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ (N - k) * (1 / 2 : ℝ) ^ (k + 1) * c (k + 1) := by
      refine Finset.sum_bij'
        (fun j _ => N - 1 - j)
        (fun k _ => N - 1 - k)
        ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro j hj; rw [Finset.mem_range] at hj; omega
      · intro k hk; rw [Finset.mem_range] at hk; omega
      · intro j hj
        have hjlt : j < N := Finset.mem_range.mp hj
        have h1 : N - j = (N - 1 - j) + 1 := by omega
        have h2 : N - (N - 1 - j) = j + 1 := by omega
        rw [h1, h2]
        congr 1
        have h4 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        rw [h4, ← pow_mul, ← pow_add]
        congr 1
        omega
    -- Expand RHS at N + 1
    rw [hlhs, ih, hreflect, Finset.sum_range_succ]
    have hlast : (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N + 1 - (N + 1))) *
        (1 / 2 : ℝ) ^ (N + 1) * c (N + 1) = 0 := by
      simp
    rw [hlast, add_zero]
    have hc0 : (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) * c 0 + (1 / 4 : ℝ) ^ (N + 1) * c 0 =
        (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N + 1)) * c 0 := by
      rw [pow_succ]; ring
    have hsum_step : (∑ k ∈ Finset.range N,
          (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N - (k + 1))) * (1 / 2 : ℝ) ^ (k + 1) * c (k + 1)) +
        2 * ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ (N - k) * (1 / 2 : ℝ) ^ (k + 1) * c (k + 1) =
        ∑ k ∈ Finset.range N,
          (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N + 1 - (k + 1))) * (1 / 2 : ℝ) ^ (k + 1) * c (k + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < N := Finset.mem_range.mp hk
      have hsub : N + 1 - (k + 1) = (N - (k + 1)) + 1 := by omega
      have hsub2 : N - k = (N - (k + 1)) + 1 := by omega
      rw [hsub, hsub2, pow_succ]
      ring
    linarith

/-- **Neumann series shell expansion** for all odd `q ≥ 3` and `r ≥ 2`:
`deltaL q r = (q / 3) * deltaL q (r - 1) * (1 + epsDefect q r)`. -/
theorem shell_neumann_expansion {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 2 ≤ r) :
    deltaL q r = ((q : ℝ) / 3) * deltaL q (r - 1) * (1 + epsDefect q r) := by
  have hdel_pos : 0 < deltaL q (r - 1) := deltaL_pos hq hq3 (by omega)
  have hqdel_pos : 0 < (q : ℝ) * deltaL q (r - 1) := by positivity
  have hqdel_ne : (q : ℝ) * deltaL q (r - 1) ≠ 0 := ne_of_gt hqdel_pos
  -- Partial Neumann sums S N a → phiQ q r a
  let S : ℕ → ZMod (q ^ r) → ℂ := fun N a =>
    ∑ j ∈ Finset.range N, (1 / 2 : ℂ) ^ (j + 1) * hShell q r ((inv2Mod q r) ^ j * a)
  have hS_tend : ∀ a : ZMod (q ^ r), Tendsto (fun N => S N a) atTop (𝓝 (phiQ q r a)) := by
    intro a
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm]
    have hdiff : S N a - phiQ q r a = -((1 / 2 : ℂ) ^ N * phiQ q r ((inv2Mod q r) ^ N * a)) := by
      have hp := partial_neumann_identity hq hq3 (by omega) N a
      change phiQ q r a = S N a + (1 / 2 : ℂ) ^ N * phiQ q r ((inv2Mod q r) ^ N * a) at hp
      linear_combination -hp
    rw [hdiff, norm_neg, norm_mul, norm_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    have hle : (1 / 2 : ℝ) ^ N * ‖phiQ q r ((inv2Mod q r) ^ N * a)‖ ≤ (1 / 2 : ℝ) ^ N := by
      calc
        (1 / 2 : ℝ) ^ N * ‖phiQ q r ((inv2Mod q r) ^ N * a)‖
          ≤ (1 / 2 : ℝ) ^ N * 1 :=
            mul_le_mul_of_nonneg_left (norm_phiQ_le_one (by omega) r _) (by positivity)
        _ = (1 / 2 : ℝ) ^ N := mul_one _
    have hN' := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    exact lt_of_le_of_lt hle hN'
  -- Hence ∑ a ∈ shell q r, ‖S N a‖² → deltaL q r
  have hnorm_tend : Tendsto (fun N => ∑ a ∈ shell q r, ‖S N a‖ ^ 2) atTop (𝓝 (deltaL q r)) := by
    unfold deltaL
    refine tendsto_finsetSum (shell q r) fun a _ => ?_
    exact ((hS_tend a).norm).pow 2
  -- Expand ∑ a ∈ shell q r, ‖S N a‖² via shellIP and neumann_double_sum_identity
  let c : ℕ → ℝ := fun k => (shellIP q r k).re
  have hc0 : c 0 = (q : ℝ) * deltaL q (r - 1) := by
    simp only [c, shellIP, pow_zero, one_mul]
    have hterm : ∀ a : ZMod (q ^ r),
        (hShell q r a * starRingEnd ℂ (hShell q r a)).re = ‖hShell q r a‖ ^ 2 := by
      intro a
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.re_sum]
    simp_rw [hterm]
    exact sum_norm_sq_hShell hq hq3 hr
  have hinner_re : ∀ i j : ℕ,
      (∑ a ∈ shell q r,
        hShell q r ((inv2Mod q r) ^ i * a) *
          starRingEnd ℂ (hShell q r ((inv2Mod q r) ^ j * a))).re = c (natDist i j) := by
    intro i j
    rcases le_total j i with hji | hij
    · set k := i - j
      have hi : i = k + j := by omega
      have hdist : natDist i j = k := by unfold natDist; omega
      rw [hdist, hi]
      have hre : ∑ a ∈ shell q r,
          hShell q r ((inv2Mod q r) ^ (k + j) * a) *
            starRingEnd ℂ (hShell q r ((inv2Mod q r) ^ j * a)) =
          shellIP q r k := by
        unfold shellIP
        have hpow : ∀ a : ZMod (q ^ r),
            (inv2Mod q r) ^ (k + j) * a = (inv2Mod q r) ^ k * ((inv2Mod q r) ^ j * a) := by
          intro a; rw [pow_add, mul_assoc]
        simp_rw [hpow]
        exact sum_shell_mul_inv2Mod_pow hq hq3 (by omega) j
          (fun b => hShell q r ((inv2Mod q r) ^ k * b) * starRingEnd ℂ (hShell q r b))
      rw [hre]
    · set k := j - i
      have hj : j = k + i := by omega
      have hdist : natDist i j = k := by unfold natDist; omega
      rw [hdist, hj]
      have hre : ∑ a ∈ shell q r,
          hShell q r ((inv2Mod q r) ^ i * a) *
            starRingEnd ℂ (hShell q r ((inv2Mod q r) ^ (k + i) * a)) =
          starRingEnd ℂ (shellIP q r k) := by
        unfold shellIP
        rw [map_sum]
        have hpow : ∀ a : ZMod (q ^ r),
            (inv2Mod q r) ^ (k + i) * a = (inv2Mod q r) ^ k * ((inv2Mod q r) ^ i * a) := by
          intro a; rw [pow_add, mul_assoc]
        simp_rw [hpow]
        have hsum := sum_shell_mul_inv2Mod_pow hq hq3 (by omega) i
          (fun b => hShell q r b * starRingEnd ℂ (hShell q r ((inv2Mod q r) ^ k * b)))
        rw [hsum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [hre, Complex.conj_re]
  have hS_norm_eq : ∀ N : ℕ,
      ∑ a ∈ shell q r, ‖S N a‖ ^ 2 =
        (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) * c 0 +
          ∑ k ∈ Finset.range N,
            (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N - (k + 1))) * (1 / 2 : ℝ) ^ (k + 1) * c (k + 1) := by
    intro N
    rw [← neumann_double_sum_identity c N]
    have hC : ∑ a ∈ shell q r, S N a * starRingEnd ℂ (S N a) =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          ((1 / 2 : ℂ) ^ (i + j + 2)) *
            ∑ a ∈ shell q r,
              hShell q r ((inv2Mod q r) ^ i * a) *
                starRingEnd ℂ (hShell q r ((inv2Mod q r) ^ j * a)) := by
      have hterm : ∀ a : ZMod (q ^ r),
          S N a * starRingEnd ℂ (S N a) =
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              (1 / 2 : ℂ) ^ (i + j + 2) *
                (hShell q r ((inv2Mod q r) ^ i * a) *
                  starRingEnd ℂ (hShell q r ((inv2Mod q r) ^ j * a))) := by
        intro a
        simp only [S, map_sum, map_mul, map_pow]
        have hhalf_conj : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
          simp only [one_div, map_inv₀, map_ofNat]
        simp_rw [hhalf_conj]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpow : (1 / 2 : ℂ) ^ (i + 1) * (1 / 2 : ℂ) ^ (j + 1) = (1 / 2 : ℂ) ^ (i + j + 2) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          (1 / 2 : ℂ) ^ (i + 1) * hShell q r ((inv2Mod q r) ^ i * a) *
              ((1 / 2 : ℂ) ^ (j + 1) * starRingEnd ℂ (hShell q r ((inv2Mod q r) ^ j * a)))
            = ((1 / 2 : ℂ) ^ (i + 1) * (1 / 2 : ℂ) ^ (j + 1)) *
                (hShell q r ((inv2Mod q r) ^ i * a) *
                  starRingEnd ℂ (hShell q r ((inv2Mod q r) ^ j * a))) := by ring
          _ = _ := by rw [hpow]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    have hre := congrArg Complex.re hC
    have hlhs_re : (∑ a ∈ shell q r, S N a * starRingEnd ℂ (S N a)).re =
        ∑ a ∈ shell q r, ‖S N a‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hlhs_re] at hre
    rw [hre, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hreal : ((1 / 2 : ℂ) ^ (i + j + 2)) = (((1 / 2 : ℝ) ^ (i + j + 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.re_ofReal_mul, hinner_re i j]
  -- Pass N → ∞ via dominated convergence
  let bound : ℕ → ℝ := fun k => (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * ((q : ℝ) * deltaL q (r - 1))
  have hbound_sum : Summable bound := by
    have hg : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h1 : Summable (fun k : ℕ => (2 / 3 : ℝ) * (1 / 2 : ℝ) * ((q : ℝ) * deltaL q (r - 1)) *
        (1 / 2 : ℝ) ^ k) := hg.mul_left _
    refine h1.congr fun k => ?_
    simp only [bound, pow_succ']
    ring
  let fN : ℕ → ℕ → ℝ := fun N k =>
    if k < N then (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N - (k + 1))) * (1 / 2 : ℝ) ^ (k + 1) * c (k + 1)
    else 0
  let gLim : ℕ → ℝ := fun k => (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * c (k + 1)
  have hfN_tsum : ∀ N : ℕ, ∑' k : ℕ, fN N k =
      ∑ k ∈ Finset.range N,
        (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N - (k + 1))) * (1 / 2 : ℝ) ^ (k + 1) * c (k + 1) := by
    intro N
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp [fN, Finset.mem_range.mp hk]
    · intro k hk
      simp [fN, Finset.mem_range.not.mp hk]
  have hfN_tend : Tendsto (fun N => ∑' k : ℕ, fN N k) atTop (𝓝 (∑' k : ℕ, gLim k)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum ?_ ?_
    · intro k
      have hpow : Tendsto (fun N : ℕ => (1 / 4 : ℝ) ^ (N - (k + 1))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m : ℕ => (1 / 4 : ℝ) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        exact h0.comp (tendsto_sub_atTop_nat (k + 1))
      have h1 : Tendsto (fun N : ℕ =>
          (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N - (k + 1))) * (1 / 2 : ℝ) ^ (k + 1) * c (k + 1))
          atTop (𝓝 (gLim k)) := by
        have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul (2 / 3 : ℝ)).mul_const
          ((1 / 2 : ℝ) ^ (k + 1) * c (k + 1))
        simpa [gLim, mul_assoc] using this
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop k] with N hN
      simp [fN, hN]
    · refine Filter.Eventually.of_forall fun N k => ?_
      simp only [fN, Real.norm_eq_abs]
      by_cases hk : k < N
      · rw [ite_eq_left hk]
        have hfac_nn : 0 ≤ 1 - (1 / 4 : ℝ) ^ (N - (k + 1)) := by
          have : (1 / 4 : ℝ) ^ (N - (k + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        have hfac_le : 1 - (1 / 4 : ℝ) ^ (N - (k + 1)) ≤ 1 := by
          have : 0 ≤ (1 / 4 : ℝ) ^ (N - (k + 1)) := by positivity
          linarith
        have hc_le : |c (k + 1)| ≤ (q : ℝ) * deltaL q (r - 1) := by
          calc
            |c (k + 1)| = |(shellIP q r (k + 1)).re| := rfl
            _ ≤ ‖shellIP q r (k + 1)‖ := Complex.abs_re_le_norm _
            _ ≤ (q : ℝ) * deltaL q (r - 1) := norm_shellIP_le hq hq3 hr (k + 1)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
          abs_of_nonneg hfac_nn, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1))]
        calc
          (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N - (k + 1))) * (1 / 2 : ℝ) ^ (k + 1) * |c (k + 1)|
            ≤ (2 / 3 : ℝ) * 1 * (1 / 2 : ℝ) ^ (k + 1) * ((q : ℝ) * deltaL q (r - 1)) := by
              gcongr
          _ = bound k := by simp only [bound, mul_one]
      · rw [ite_eq_right hk, abs_zero]
        dsimp only [bound]
        positivity
  have hdiag_tend : Tendsto (fun N : ℕ => (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) * c 0)
      atTop (𝓝 ((1 / 3 : ℝ) * c 0)) := by
    have h0 : Tendsto (fun N : ℕ => (1 / 4 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (1 / 3 : ℝ)).mul_const (c 0)
  have hrhs_tend : Tendsto (fun N => ∑ a ∈ shell q r, ‖S N a‖ ^ 2)
      atTop (𝓝 ((1 / 3 : ℝ) * c 0 + ∑' k : ℕ, gLim k)) := by
    have heq : (fun N => ∑ a ∈ shell q r, ‖S N a‖ ^ 2) =
        fun N => (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) * c 0 + ∑' k : ℕ, fN N k := by
      funext N
      rw [hS_norm_eq N, hfN_tsum N]
    rw [heq]
    exact hdiag_tend.add hfN_tend
  have hdel_eq : deltaL q r = (1 / 3 : ℝ) * c 0 + ∑' k : ℕ, gLim k :=
    tendsto_nhds_unique hnorm_tend hrhs_tend
  rw [hdel_eq, hc0]
  unfold epsDefect
  have htsum_eq : ∑' k : ℕ, gLim k =
      ((q : ℝ) / 3) * deltaL q (r - 1) *
        (2 * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (c (k + 1) / ((q : ℝ) * deltaL q (r - 1)))) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [gLim]
    field_simp [hqdel_ne]
  rw [htsum_eq]
  ring

private lemma isOfFinOrder_two_zmod {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    IsOfFinOrder (2 : ZMod q) := by
  have : NeZero q := neZero_of_one_le (by omega)
  have hcop : Nat.Coprime 2 q := by simpa [pow_one] using coprime_two_pow hq 1
  have hu : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop
  obtain ⟨u, hu_eq⟩ := hu
  have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
  rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
  obtain ⟨n, hn, hpow⟩ := hfin
  refine ⟨n, hn, ?_⟩
  rw [← hu_eq, ← Units.val_pow_eq_pow_val, hpow, Units.val_one]

/-- For every odd `q ≥ 3`, `2 ≤ orderOf (2 : ZMod q)`. -/
lemma two_le_orderOf_two {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    2 ≤ orderOf (2 : ZMod q) := by
  have hpos : 0 < orderOf (2 : ZMod q) := orderOf_pos_iff.mpr (isOfFinOrder_two_zmod hq hq3)
  have hne1 : orderOf (2 : ZMod q) ≠ 1 := by
    intro h1
    have h2 : (2 : ZMod q) ^ 1 = 1 := by
      have hp := pow_orderOf_eq_one (2 : ZMod q)
      rwa [h1] at hp
    rw [pow_one] at h2
    have hsub : (1 : ZMod q) = 0 := by linear_combination h2
    have : NeZero q := neZero_of_one_le (by omega)
    have hv := congrArg ZMod.val hsub
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 1 < q)] at hv
    omega
  omega

/-- For every odd `q ≥ 5`, `3 ≤ orderOf (2 : ZMod q)`. -/
lemma three_le_orderOf_two {q : ℕ} (hq : Odd q) (hq5 : 5 ≤ q) :
    3 ≤ orderOf (2 : ZMod q) := by
  have h2 := two_le_orderOf_two hq (by omega)
  have hne2 : orderOf (2 : ZMod q) ≠ 2 := by
    intro h2eq
    have hdvd : q ∣ 2 ^ 2 - 1 := dvd_two_pow_sub_one_of_ord_dvd (by omega) (by rw [h2eq])
    have h3 : q ∣ 3 := by simpa using hdvd
    have hle := Nat.le_of_dvd (by omega) h3
    omega
  omega

/-- **Sharp defect bound**: for all odd `q ≥ 3` and `r ≥ 2`,
`|epsDefect q r| ≤ 2 / (2^{d_q} - 1)` where `d_q = orderOf (2 : ZMod q)`. -/
theorem abs_epsDefect_le {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 2 ≤ r) :
    |epsDefect q r| ≤ 2 / ((2 : ℝ) ^ (orderOf (2 : ZMod q)) - 1) := by
  set d : ℕ := orderOf (2 : ZMod q)
  have hd2 : 2 ≤ d := two_le_orderOf_two hq hq3
  have hd_pos : 0 < d := by omega
  have hdel_pos : 0 < deltaL q (r - 1) := deltaL_pos hq hq3 (by omega)
  have hqdel_pos : 0 < (q : ℝ) * deltaL q (r - 1) := by positivity
  let term : ℕ → ℝ := fun k =>
    (1 / 2 : ℝ) ^ (k + 1) * ((shellIP q r (k + 1)).re / ((q : ℝ) * deltaL q (r - 1)))
  let dom : ℕ → ℝ := fun k => if d ∣ k + 1 then (1 / 2 : ℝ) ^ (k + 1) else 0
  have hdom_sum : Summable dom := by
    have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun _ _ h => Nat.succ.inj h)
    refine Summable.of_nonneg_of_le (fun k => by dsimp only [dom]; split_ifs <;> positivity)
      ?_ hgeom
    intro k
    by_cases hk : d ∣ k + 1
    · simp [dom, hk]
    · simp only [dom, ite_eq_right hk]; positivity
  have hterm_le : ∀ k : ℕ, ‖term k‖ ≤ dom k := by
    intro k
    rw [Real.norm_eq_abs]
    by_cases hk : d ∣ k + 1
    · simp only [dom, ite_eq_left hk, term]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1)),
        abs_div, abs_of_pos hqdel_pos]
      have hre_le : |(shellIP q r (k + 1)).re| ≤ (q : ℝ) * deltaL q (r - 1) :=
        (Complex.abs_re_le_norm _).trans (norm_shellIP_le hq hq3 hr (k + 1))
      have hdiv_le : |(shellIP q r (k + 1)).re| / ((q : ℝ) * deltaL q (r - 1)) ≤ 1 :=
        (div_le_one hqdel_pos).mpr hre_le
      calc
        (1 / 2 : ℝ) ^ (k + 1) * (|(shellIP q r (k + 1)).re| / ((q : ℝ) * deltaL q (r - 1)))
          ≤ (1 / 2 : ℝ) ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) := mul_one _
    · simp only [dom, ite_eq_right hk, term]
      rw [shellIP_eq_zero_of_not_dvd_ord hq hq3 hr (by omega) hk]
      simp
  have hterm_sum : Summable (fun k => ‖term k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hdom_sum
  have habs_le : |∑' k : ℕ, term k| ≤ ∑' k : ℕ, dom k := by
    calc
      |∑' k : ℕ, term k| = ‖∑' k : ℕ, term k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖term k‖ := norm_tsum_le_tsum_norm hterm_sum
      _ ≤ ∑' k : ℕ, dom k := hterm_sum.tsum_le_tsum hterm_le hdom_sum
  -- Evaluate ∑' k, dom k = 1 / (2^d - 1)
  have hdom_eval : ∑' k : ℕ, dom k = 1 / ((2 : ℝ) ^ d - 1) := by
    let emb : ℕ → ℕ := fun m => (m + 1) * d - 1
    have hemb_inj : Function.Injective emb := by
      intro m₁ m₂ h
      simp only [emb] at h
      have h1 : (m₁ + 1) * d ≥ 1 := Nat.mul_pos (Nat.succ_pos m₁) hd_pos
      have h2 : (m₂ + 1) * d ≥ 1 := Nat.mul_pos (Nat.succ_pos m₂) hd_pos
      have hmul : (m₁ + 1) * d = (m₂ + 1) * d := by omega
      have := Nat.eq_of_mul_eq_mul_right hd_pos hmul
      omega
    have hsupp : Function.support dom ⊆ Set.range emb := by
      intro k hk
      have hdvd_k : d ∣ k + 1 := by
        by_contra hnd
        exact hk (by simp [dom, hnd])
      obtain ⟨t, ht⟩ := hdvd_k
      have ht_pos : 1 ≤ t := by
        by_contra ht0
        have : t = 0 := by omega
        subst this; omega
      refine ⟨t - 1, ?_⟩
      simp only [emb]
      have h1 : t - 1 + 1 = t := by omega
      rw [h1, mul_comm]
      omega
    rw [← hemb_inj.tsum_eq hsupp]
    have hterm_emb : ∀ m : ℕ, dom (emb m) = (1 / 2 : ℝ) ^ d * ((1 / 2 : ℝ) ^ d) ^ m := by
      intro m
      have hge : 1 ≤ (m + 1) * d := Nat.mul_pos (Nat.succ_pos m) hd_pos
      have hadd : emb m + 1 = (m + 1) * d := by simp only [emb]; omega
      have hdvd_m : d ∣ emb m + 1 := ⟨m + 1, by rw [hadd, mul_comm]⟩
      simp only [dom, ite_eq_left hdvd_m, hadd]
      rw [← pow_mul, mul_comm d m, ← pow_add]
      congr 1
      ring
    simp_rw [hterm_emb]
    rw [tsum_mul_left,
      tsum_geometric_of_lt_one (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))]
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have h2d_gt : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
    have h2d_ne : (2 : ℝ) ^ d ≠ 0 := ne_of_gt h2d_pos
    have hsub_ne : (2 : ℝ) ^ d - 1 ≠ 0 := by linarith
    rw [one_div, inv_pow]
    field_simp [h2d_ne, hsub_ne]
  unfold epsDefect
  change |2 * ∑' k : ℕ, term k| ≤ 2 / ((2 : ℝ) ^ d - 1)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    2 * |∑' k : ℕ, term k| ≤ 2 * (1 / ((2 : ℝ) ^ d - 1)) := by
      linarith [habs_le, hdom_eval]
    _ = 2 / ((2 : ℝ) ^ d - 1) := by ring

/-- **Sharp `d_q`-dependent shell bounds** (for all odd `q ≥ 3` and `r ≥ 2`):
`(q/3)(1 - 2/(2^{d_q} - 1)) ΔL_{r-1} ≤ ΔL_r ≤ (q/3)(1 + 2/(2^{d_q} - 1)) ΔL_{r-1}`. -/
theorem shell_bounds_sharp {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 2 ≤ r) :
    ((q : ℝ) / 3) * (1 - 2 / ((2 : ℝ) ^ (orderOf (2 : ZMod q)) - 1)) * deltaL q (r - 1) ≤
        deltaL q r ∧
      deltaL q r ≤
        ((q : ℝ) / 3) * (1 + 2 / ((2 : ℝ) ^ (orderOf (2 : ZMod q)) - 1)) * deltaL q (r - 1) := by
  have hexp := shell_neumann_expansion hq hq3 hr
  have habs := abs_epsDefect_le hq hq3 hr
  rw [abs_le] at habs
  have hdel_pos : 0 < deltaL q (r - 1) := deltaL_pos hq hq3 (by omega)
  have hfac_pos : 0 < ((q : ℝ) / 3) * deltaL q (r - 1) := by positivity
  rw [hexp]
  constructor
  · have h1 : 1 - 2 / ((2 : ℝ) ^ (orderOf (2 : ZMod q)) - 1) ≤ 1 + epsDefect q r := by
      linarith [habs.1]
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hfac_pos)
    linarith
  · have h2 : 1 + epsDefect q r ≤ 1 + 2 / ((2 : ℝ) ^ (orderOf (2 : ZMod q)) - 1) := by
      linarith [habs.2]
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt hfac_pos)
    linarith

/-! ## 7. Concrete orders (`q = 3, 5, 7`), exponential shell growth for `q ≥ 5`, and Rényi-2 bound -/

private lemma orderOf_eq_of_lt {G : Type*} [Monoid G] {x : G} {d : ℕ} (hd : 0 < d)
    (h1 : x ^ d = 1) (h2 : ∀ k, 0 < k → k < d → x ^ k ≠ 1) : orderOf x = d := by
  have hdvd : orderOf x ∣ d := orderOf_dvd_iff_pow_eq_one.mpr h1
  have hpos : 0 < orderOf x := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, h1⟩)
  have hle : orderOf x ≤ d := Nat.le_of_dvd hd hdvd
  by_contra hne
  exact h2 (orderOf x) hpos (lt_of_le_of_ne hle hne) (pow_orderOf_eq_one x)

lemma orderOf_two_zmod_three : orderOf (2 : ZMod 3) = 2 :=
  orderOf_eq_of_lt (by omega) (by decide) (fun k hk1 hk2 => by interval_cases k; decide)

lemma orderOf_two_zmod_five : orderOf (2 : ZMod 5) = 4 :=
  orderOf_eq_of_lt (by omega) (by decide) (fun k hk1 hk2 => by interval_cases k <;> decide)

lemma orderOf_two_zmod_seven : orderOf (2 : ZMod 7) = 3 :=
  orderOf_eq_of_lt (by omega) (by decide) (fun k hk1 hk2 => by interval_cases k <;> decide)

/-- Sharp shell bounds at `q = 3` (`d_3 = 2`): `[1/3, 5/3]`. -/
theorem shell_bounds_three {r : ℕ} (hr : 2 ≤ r) :
    (1 / 3 : ℝ) * deltaL 3 (r - 1) ≤ deltaL 3 r ∧
      deltaL 3 r ≤ (5 / 3 : ℝ) * deltaL 3 (r - 1) := by
  have h := shell_bounds_sharp (q := 3) ⟨1, rfl⟩ le_rfl hr
  rw [orderOf_two_zmod_three] at h
  norm_num at h
  exact h

/-- Sharp shell bounds at `q = 5` (`d_5 = 4`): `[13/9, 17/9]`. -/
theorem shell_bounds_five {r : ℕ} (hr : 2 ≤ r) :
    (13 / 9 : ℝ) * deltaL 5 (r - 1) ≤ deltaL 5 r ∧
      deltaL 5 r ≤ (17 / 9 : ℝ) * deltaL 5 (r - 1) := by
  have h := shell_bounds_sharp (q := 5) ⟨2, rfl⟩ (by omega) hr
  rw [orderOf_two_zmod_five] at h
  norm_num at h
  exact h

/-- Sharp shell bounds at `q = 7` (`d_7 = 3`): `[5/3, 3]`. -/
theorem shell_bounds_seven {r : ℕ} (hr : 2 ≤ r) :
    (5 / 3 : ℝ) * deltaL 7 (r - 1) ≤ deltaL 7 r ∧
      deltaL 7 r ≤ 3 * deltaL 7 (r - 1) := by
  have h := shell_bounds_sharp (q := 7) ⟨3, rfl⟩ (by omega) hr
  rw [orderOf_two_zmod_seven] at h
  norm_num at h
  exact h

/-- **Universal exponential shell growth for all odd `q ≥ 5`**:
`(25 / 21) * deltaL q (r - 1) ≤ deltaL q r` for every `r ≥ 2`. -/
theorem shell_exponential_growth_ge_five {q : ℕ} (hq : Odd q) (hq5 : 5 ≤ q)
    {r : ℕ} (hr : 2 ≤ r) :
    (25 / 21 : ℝ) * deltaL q (r - 1) ≤ deltaL q r := by
  have hsharp := (shell_bounds_sharp hq (by omega) hr).1
  have hd3 : 3 ≤ orderOf (2 : ZMod q) := three_le_orderOf_two hq hq5
  have h2d : (8 : ℝ) ≤ (2 : ℝ) ^ (orderOf (2 : ZMod q)) := by
    calc
      (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ (orderOf (2 : ZMod q)) := pow_le_pow_right₀ (by norm_num) hd3
  have hfrac : 2 / ((2 : ℝ) ^ (orderOf (2 : ZMod q)) - 1) ≤ 2 / 7 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (orderOf (2 : ZMod q)) - 1 := by linarith
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hdel_nn : 0 ≤ deltaL q (r - 1) := deltaL_nonneg q (r - 1)
  have hcoef : (25 / 21 : ℝ) ≤
      ((q : ℝ) / 3) * (1 - 2 / ((2 : ℝ) ^ (orderOf (2 : ZMod q)) - 1)) := by
    have h1 : (5 / 7 : ℝ) ≤ 1 - 2 / ((2 : ℝ) ^ (orderOf (2 : ZMod q)) - 1) := by linarith
    have h2 : (5 / 3 : ℝ) ≤ (q : ℝ) / 3 := by linarith
    nlinarith
  exact (mul_le_mul_of_nonneg_right hcoef hdel_nn).trans hsharp

/-- **Rényi-2 correlation dimension upper bound** for all odd `q ≥ 5` and `r ≥ 1`:
`1 - (log(L_energy q r) / log q) / r ≤ log 3 / log q`. -/
theorem renyi2_upper_bound_ge_five {q : ℕ} (hq : Odd q) (hq5 : 5 ≤ q)
    {r : ℕ} (hr : 1 ≤ r) :
    1 - (Real.log (L_energy q r) / Real.log q) / (r : ℝ) ≤ Real.log 3 / Real.log q := by
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < ((q : ℝ) / 3) ^ r := by positivity
  have hL_ge := L_energy_ge_pow_third hq (by omega) r
  have hlog_le : Real.log (((q : ℝ) / 3) ^ r) ≤ Real.log (L_energy q r) :=
    Real.log_le_log hpow_pos hL_ge
  rw [Real.log_pow, Real.log_div (ne_of_gt hq_pos) (by norm_num)] at hlog_le
  have hdiv : Real.log (q : ℝ) - Real.log 3 ≤ Real.log (L_energy q r) / (r : ℝ) := by
    rw [le_div_iff₀ hr_pos]
    linarith
  have hdiv2 : (Real.log (q : ℝ) - Real.log 3) / Real.log (q : ℝ) ≤
      (Real.log (L_energy q r) / Real.log (q : ℝ)) / (r : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hdiv (le_of_lt hlogq_pos)
    have h2 : (Real.log (L_energy q r) / (r : ℝ)) / Real.log (q : ℝ) =
        (Real.log (L_energy q r) / Real.log (q : ℝ)) / (r : ℝ) := by ring
    linarith
  have hsplit : (Real.log (q : ℝ) - Real.log 3) / Real.log (q : ℝ) =
      1 - Real.log 3 / Real.log (q : ℝ) := by
    rw [sub_div, div_self (ne_of_gt hlogq_pos)]
  linarith

end CollatzAnalytic
