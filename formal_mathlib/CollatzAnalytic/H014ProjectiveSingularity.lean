module

public import CollatzAnalytic.H014ZAdicCore
public import CollatzAnalytic.H013H010Unification
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory Finset
open scoped ENNReal NNReal Classical

namespace CollatzAnalytic

open ZAdic

/-!
# H014 Module 2 (Theorem A1): Projective Stationary Measure `π_∞`, Syracuse Uniqueness, and Singularity

This module formalizes Theorem A1 for every odd `q ≥ 3` (prime or composite), and the
mutual-singularity + Hausdorff-dimension theorem for every odd `q ≥ 5`:
* `geomPMF`, `geomPMF_mean`, `geomPMF_var`, `geomProd`: geometric gap law `P(k) = 2^{-(k+1)}`
  with `E[k + 1] = 2`, `Var(k + 1) = 2`, and i.i.d. product measure on `ℕ → ℕ`.
* `Phi`, `continuous_Phi`, `measurable_Phi`, `Phi_hasSum`, `piInf`: projective coding map
  `Φ_q : (ℕ → ℕ) → ZAdic q` and pushforward stationary probability measure `π_∞ = (Φ_q)_* geomProd`.
* `step`, `Phi_cons`, `piInf_stationary`: exact affine stationarity under
  `x ↦ (q x + 1) · 2^{-(k+1)}`.
* `piFin`, `piFin_consistent`, `piFin_sum_one`, `piFin_recurrence`, `IsSyracuseFixedPoint`,
  `syracuseFixedPoint_unique`, `piFin_three_eq_piH010`: finite-level marginal laws, exact
  Syracuse recurrence, uniqueness for all odd `q ≥ 3` (prime or composite), and bridge to
  `H013`'s `piH010` at `q = 3`.
* `typicalPrefixes`, `card_typicalPrefixes_le`, `geomProd_chebyshev`,
  **`piInf_mutuallySingular_haar`**, **`exists_full_measure_dimH_le`**,
  **`dimH_bound_five`**, **`dimH_bound_seven`**.
-/

/-! ## 1. Geometric gap distribution `geomPMF` and i.i.d. product `geomProd` -/

/-- Geometric probability measure on `ℕ` assigning mass `2^{-(k+1)}` to `k` (representing gap `g = k + 1 ≥ 1`). -/
def geomPMF : Measure ℕ :=
  Measure.sum fun k : ℕ => (((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) • Measure.dirac k

@[simp]
lemma geomPMF_singleton (k : ℕ) : geomPMF {k} = ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
  unfold geomPMF
  rw [Measure.sum_apply _ (measurableSet_singleton k)]
  have hterm : ∀ j : ℕ,
      ((((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) • Measure.dirac j) {k} =
        if j = k then ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) else 0 := by
    intro j
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton k)]
    by_cases hjk : j = k
    · subst hjk
      rw [Set.indicator_of_mem (Set.mem_singleton j), Pi.one_apply, mul_one, ite_eq_left rfl]
    · rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hjk),
        mul_zero, ite_eq_right hjk]
  rw [tsum_congr hterm, tsum_eq_single k (fun j hjk => ite_eq_right hjk), ite_eq_left rfl]

lemma geomPMF_singleton_toReal (k : ℕ) :
    (geomPMF {k}).toReal = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [geomPMF_singleton, ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num

lemma lintegral_geomPMF (f : ℕ → ℝ≥0∞) :
    ∫⁻ k, f k ∂geomPMF = ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * f k := by
  unfold geomPMF
  rw [lintegral_sum_measure]
  congr 1 with k
  rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable f), smul_eq_mul]

lemma tsum_inv_two_pow_ennreal :
    (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k) = 2 := by
  rw [ENNReal.tsum_geometric]
  have h : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_one, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one]; norm_num,
      ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  rw [h, inv_inv]

instance instIsProbabilityMeasureGeomPMF : IsProbabilityMeasure geomPMF := by
  constructor
  rw [← lintegral_one, lintegral_geomPMF]
  simp only [mul_one, pow_succ']
  rw [ENNReal.tsum_mul_left, tsum_inv_two_pow_ennreal]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma summable_half_pow : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma summable_nat_mul_half_pow (p : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) ^ p * (1 / 2 : ℝ) ^ k) :=
  summable_pow_mul_geometric_of_norm_lt_one p (by norm_num)

lemma tsum_half_pow : (∑' k : ℕ, (1 / 2 : ℝ) ^ k) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma tsum_nat_mul_half_pow : (∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k) = 2 := by
  have hs1 : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    simpa using summable_nat_mul_half_pow 1
  have hs0 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) := summable_half_pow
  have hsplit := hs1.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_mul, zero_add] at hsplit
  have hshift : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
      (1 / 2 : ℝ) * ((∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k) + (∑' k : ℕ, (1 / 2 : ℝ) ^ k)) := by
    rw [← hs1.tsum_add hs0, ← tsum_mul_left]
    congr 1 with k
    push_cast
    rw [pow_succ']
    ring
  rw [hshift, tsum_half_pow] at hsplit
  linarith

lemma tsum_nat_sq_mul_half_pow : (∑' k : ℕ, (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) = 6 := by
  have hs2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) :=
    summable_nat_mul_half_pow 2
  have hs1 : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    simpa using summable_nat_mul_half_pow 1
  have hs0 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) := summable_half_pow
  have hsplit := hs2.tsum_eq_zero_add
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_add] at hsplit
  have h12 : Summable (fun k : ℕ => (2 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k)) := hs1.mul_left 2
  have hshift : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) =
      (1 / 2 : ℝ) * ((∑' k : ℕ, (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) +
        (2 * (∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k) + (∑' k : ℕ, (1 / 2 : ℝ) ^ k))) := by
    rw [← tsum_mul_left, ← h12.tsum_add hs0, ← hs2.tsum_add (h12.add hs0), ← tsum_mul_left]
    congr 1 with k
    push_cast
    rw [pow_succ']
    ring
  rw [hshift, tsum_nat_mul_half_pow, tsum_half_pow] at hsplit
  linarith

lemma integrable_geomPMF_of_summable {f : ℕ → ℝ}
    (hf : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * ‖f k‖)) :
    Integrable f geomPMF := by
  unfold geomPMF
  refine integrable_sum_dirac (fun k => ENNReal.pow_ne_top (by norm_num)) ?_
  convert hf using 1
  funext k
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num

lemma integral_geomPMF_eq_tsum {f : ℕ → ℝ}
    (hf : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * ‖f k‖)) :
    ∫ k : ℕ, f k ∂geomPMF = ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * f k := by
  unfold geomPMF
  rw [integral_sum_dirac_eq_tsum (fun k => ENNReal.pow_ne_top (by norm_num))]
  · congr 1 with k
    rw [smul_eq_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]
    norm_num
  · convert hf using 1
    funext k
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
    norm_num

lemma summable_geomPMF_gap_norm :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * ‖((k : ℝ) + 1)‖) := by
  have h1 : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    simpa using summable_nat_mul_half_pow 1
  have h0 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) := summable_half_pow
  convert (h1.add h0).mul_left (1 / 2 : ℝ) using 1
  funext k
  rw [Real.norm_of_nonneg (by positivity), pow_succ']
  ring

lemma summable_geomPMF_centered_norm :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * ‖(((k : ℝ) + 1) - 2)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) summable_geomPMF_gap_norm
  gcongr
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  rw [abs_le]
  constructor <;> linarith

lemma summable_geomPMF_var_norm :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * ‖(((k : ℝ) + 1) - 2) ^ 2‖) := by
  have h2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) := summable_nat_mul_half_pow 2
  have h1 : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    simpa using summable_nat_mul_half_pow 1
  have h0 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) := summable_half_pow
  have hdom : Summable (fun k : ℕ => (1 / 2 : ℝ) *
      ((k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k + (2 * ((k : ℝ) * (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) ^ k))) :=
    (h2.add ((h1.mul_left 2).add h0)).mul_left (1 / 2 : ℝ)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hdom
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_succ']
  have hsq : (((k : ℝ) + 1) - 2) ^ 2 ≤ (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 := by nlinarith
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
  calc
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * (((k : ℝ) + 1) - 2) ^ 2
      ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hsq hpos
    _ = (1 / 2 : ℝ) *
        ((k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k + (2 * ((k : ℝ) * (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) ^ k)) := by
        ring

/-- Mean of the geometric gap `g = k + 1`: `E[k + 1] = 2`. -/
theorem geomPMF_mean : ∫ k : ℕ, ((k : ℝ) + 1) ∂geomPMF = 2 := by
  rw [integral_geomPMF_eq_tsum summable_geomPMF_gap_norm]
  have hs1 : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    simpa using summable_nat_mul_half_pow 1
  have hs0 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) := summable_half_pow
  have hrew : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1)) =
      (1 / 2 : ℝ) * ((∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k) + (∑' k : ℕ, (1 / 2 : ℝ) ^ k)) := by
    rw [← hs1.tsum_add hs0, ← tsum_mul_left]
    congr 1 with k
    rw [pow_succ']
    ring
  rw [hrew, tsum_nat_mul_half_pow, tsum_half_pow]
  norm_num

lemma geomPMF_centered_mean : ∫ k : ℕ, (((k : ℝ) + 1) - 2) ∂geomPMF = 0 := by
  have hint : Integrable (fun k : ℕ => ((k : ℝ) + 1)) geomPMF :=
    integrable_geomPMF_of_summable summable_geomPMF_gap_norm
  rw [integral_sub hint (integrable_const 2), geomPMF_mean, integral_const]
  simp

/-- Variance of the geometric gap `g = k + 1`: `E[((k + 1) - 2)^2] = 2`. -/
theorem geomPMF_var : ∫ k : ℕ, (((k : ℝ) + 1) - 2) ^ 2 ∂geomPMF = 2 := by
  rw [integral_geomPMF_eq_tsum summable_geomPMF_var_norm]
  have hs2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) := summable_nat_mul_half_pow 2
  have hs1 : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    simpa using summable_nat_mul_half_pow 1
  have hs0 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) := summable_half_pow
  have h12 : Summable (fun k : ℕ => (2 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k)) := hs1.mul_left 2
  have hrew : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) - 2) ^ 2) =
      (1 / 2 : ℝ) * (((∑' k : ℕ, (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) -
        (2 * (∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k))) + (∑' k : ℕ, (1 / 2 : ℝ) ^ k)) := by
    rw [← tsum_mul_left, ← hs2.tsum_sub h12, ← (hs2.sub h12).tsum_add hs0, ← tsum_mul_left]
    congr 1 with k
    rw [pow_succ']
    ring
  rw [hrew, tsum_nat_sq_mul_half_pow, tsum_nat_mul_half_pow, tsum_half_pow]
  norm_num

/-- Infinite i.i.d. geometric product measure on `ℕ → ℕ`. -/
def geomProd : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ => geomPMF)

instance instIsProbabilityMeasureGeomProd : IsProbabilityMeasure geomProd := by
  unfold geomProd
  infer_instance

/-! ## 2. Coding map `Phi q`, series identity, `piInf q`, and exact affine stationarity -/

/-- Cumulative gap sum `∑_{i ≤ n} (k(i) + 1)`. -/
def gapSum (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (k i + 1)

/-- Projective coding map `Φ_q : (ℕ → ℕ) → ZAdic q` with level-`r` projection
`∑_{n < r} q^n · (2⁻¹)^{∑_{i ≤ n} (k(i) + 1)} mod q^r`. -/
def Phi (q : ℕ) (k : ℕ → ℕ) : ZAdic q :=
  ⟨fun r => ∑ n ∈ Finset.range r,
      (q : ZMod (q ^ r)) ^ n * ((inv2 q).1 r) ^ (gapSum k n), by
    intro r
    dsimp only
    rw [Finset.sum_range_succ, map_add, map_sum]
    have hlast :
        ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r))
          ((q : ZMod (q ^ (r + 1))) ^ r * ((inv2 q).1 (r + 1)) ^ gapSum k r) = 0 := by
      rw [map_mul, map_pow, map_natCast]
      have hqr : ((q : ZMod (q ^ r)) ^ r) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hqr, zero_mul]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, map_pow, map_natCast, (inv2 q).compat r]⟩

@[simp]
lemma Phi_val (q : ℕ) (k : ℕ → ℕ) (r : ℕ) :
    (Phi q k).1 r =
      ∑ n ∈ Finset.range r, (q : ZMod (q ^ r)) ^ n * ((inv2 q).1 r) ^ (gapSum k n) := rfl

lemma Phi_val_odd {q : ℕ} (hq : Odd q) (k : ℕ → ℕ) (r : ℕ) :
    (Phi q k).1 r =
      ∑ n ∈ Finset.range r, (q : ZMod (q ^ r)) ^ n * (inv2Mod q r) ^ (gapSum k n) := by
  simp only [Phi_val, inv2_val hq]

lemma Phi_val_eq_of_prefix_eq (q : ℕ) {k₁ k₂ : ℕ → ℕ} {r : ℕ}
    (h : ∀ i < r, k₁ i = k₂ i) :
    (Phi q k₁).1 r = (Phi q k₂).1 r := by
  simp only [Phi_val]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnr : n < r := Finset.mem_range.mp hn
  congr 2
  unfold gapSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have hir : i < r := by
    have := Finset.mem_range.mp hi
    omega
  rw [h i hir]

theorem continuous_Phi (q : ℕ) : Continuous (Phi q) := by
  rw [continuous_iff_continuousAt]
  intro k
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (qBase_inv_lt_one q)
  have hU_open : IsOpen {k' : ℕ → ℕ | ∀ i ∈ Finset.range r, k' i = k i} := by
    have heq : {k' : ℕ → ℕ | ∀ i ∈ Finset.range r, k' i = k i} =
        ⋂ i ∈ Finset.range r, (fun k' : ℕ → ℕ => k' i) ⁻¹' {k i} := by
      ext k'; simp
    rw [heq]
    exact isOpen_biInter_finset fun i _ =>
      (isOpen_discrete {k i}).preimage (continuous_apply i)
  have hk_mem : k ∈ {k' : ℕ → ℕ | ∀ i ∈ Finset.range r, k' i = k i} := fun _ _ => rfl
  refine Filter.mem_of_superset (hU_open.mem_nhds hk_mem) ?_
  intro k' hk'
  have hval : (Phi q k').1 r = (Phi q k).1 r :=
    Phi_val_eq_of_prefix_eq q fun i hi => hk' i (Finset.mem_range.mpr hi)
  exact lt_of_le_of_lt ((val_eq_iff_dist_le _ _ r).mp hval) hr

theorem measurable_Phi (q : ℕ) : Measurable (Phi q) :=
  (continuous_Phi q).measurable

/-- `q`-adic series convergence identity for `Phi q k`. -/
theorem Phi_hasSum (q : ℕ) (k : ℕ → ℕ) :
    HasSum (fun n : ℕ => (q : ZAdic q) ^ n * (inv2 q) ^ (gapSum k n)) (Phi q k) := by
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (qBase_inv_lt_one q)
  refine Filter.mem_of_superset (Filter.mem_atTop (Finset.range r)) ?_
  intro s hs
  have hval : (∑ n ∈ s, (q : ZAdic q) ^ n * (inv2 q) ^ (gapSum k n)).1 r = (Phi q k).1 r := by
    have hproj := map_sum (ZAdic.proj q r)
      (fun n : ℕ => (q : ZAdic q) ^ n * (inv2 q) ^ (gapSum k n)) s
    change (ZAdic.proj q r) (∑ n ∈ s, (q : ZAdic q) ^ n * (inv2 q) ^ (gapSum k n)) = (Phi q k).1 r
    rw [hproj, ← Finset.sum_sdiff hs]
    have htail : ∑ n ∈ s \ Finset.range r,
        ZAdic.proj q r ((q : ZAdic q) ^ n * (inv2 q) ^ (gapSum k n)) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hge : r ≤ n := by
        have hnot : n ∉ Finset.range r := (Finset.mem_sdiff.mp hn).2
        simp only [Finset.mem_range, not_lt] at hnot
        exact hnot
      simp only [ZAdic.proj_apply, mul_val, pow_val, natCast_val]
      have hqn : (q : ZMod (q ^ r)) ^ n = 0 := by
        have hsplit : n = r + (n - r) := by omega
        rw [hsplit, pow_add, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
      rw [hqn, zero_mul]
    rw [htail, zero_add, Phi_val]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [ZAdic.proj_apply]
  exact lt_of_le_of_lt ((val_eq_iff_dist_le _ _ r).mp hval) hr

/-- Projective stationary Syracuse measure `π_∞ = (Φ_q)_* geomProd` on `ZAdic q`. -/
def piInf (q : ℕ) : Measure (ZAdic q) :=
  Measure.map (Phi q) geomProd

instance instIsProbabilityMeasurePiInf (q : ℕ) : IsProbabilityMeasure (piInf q) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_Phi q).aemeasurable).mpr inferInstance

/-- Random affine Syracuse step `x ↦ (q x + 1) · 2^{-(k+1)}` on `ZAdic q`. -/
def step (q : ℕ) (k : ℕ) (x : ZAdic q) : ZAdic q :=
  ((q : ZAdic q) * x + 1) * (inv2 q) ^ (k + 1)

lemma continuous_step (q : ℕ) : Continuous (fun p : ℕ × ZAdic q => step q p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨k, x⟩
  have hslice : Continuous (fun y : ZAdic q => step q k y) := by
    have hmul : Continuous (fun y : ZAdic q => (inv2 q) ^ (k + 1) * ((q : ZAdic q) * y + 1)) :=
      (continuous_mul_const ((inv2 q) ^ (k + 1))).comp (continuous_psi q)
    convert hmul using 1
    funext y
    unfold step
    ring
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hslice x ε hε
  have hmem : ({k} : Set ℕ) ×ˢ Metric.ball x δ ∈ 𝓝 (k, x) :=
    prod_mem_nhds (isOpen_discrete {k} |>.mem_nhds rfl) (Metric.ball_mem_nhds x hδ)
  refine Filter.mem_of_superset hmem ?_
  rintro ⟨k', y⟩ ⟨hk', hy⟩
  have hk_eq : k' = k := hk'
  subst hk_eq
  exact hball y hy

lemma measurable_step (q : ℕ) : Measurable (fun p : ℕ × ZAdic q => step q p.1 p.2) :=
  (continuous_step q).measurable

/-- Stream cons map `(k, ω) ↦ (k, ω 0, ω 1, ...)`. -/
def streamCons (p : ℕ × (ℕ → ℕ)) : ℕ → ℕ :=
  fun n => match n with
    | 0 => p.1
    | n + 1 => p.2 n

lemma measurable_streamCons : Measurable streamCons := by
  rw [measurable_pi_iff]
  intro n
  cases n with
  | zero => exact measurable_fst
  | succ m => exact (measurable_pi_apply m).comp measurable_snd

/-- Exact shift-equivariance of the coding map `Phi q`. -/
theorem Phi_cons (q : ℕ) (k : ℕ) (ω : ℕ → ℕ) :
    Phi q (fun n => match n with | 0 => k | n + 1 => ω n) = step q k (Phi q ω) := by
  ext r
  cases r with
  | zero =>
    exact val_zero_eq _ _
  | succ m =>
    let ω' : ℕ → ℕ := fun n => match n with | 0 => k | n + 1 => ω n
    have hgap0 : gapSum ω' 0 = k + 1 := by
      simp [gapSum, ω']
    have hgap_succ : ∀ n : ℕ, gapSum ω' (n + 1) = (k + 1) + gapSum ω n := by
      intro n
      unfold gapSum
      rw [Finset.sum_range_succ']
      dsimp only [ω']
      omega
    change (Phi q ω').1 (m + 1) = (step q k (Phi q ω)).1 (m + 1)
    rw [Phi_val, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, hgap0]
    simp only [step, mul_val, add_val, natCast_val, one_val, pow_val, Phi_val]
    rw [Finset.sum_range_succ]
    have hlast :
        (q : ZMod (q ^ (m + 1))) *
          ((q : ZMod (q ^ (m + 1))) ^ m * ((inv2 q).1 (m + 1)) ^ gapSum ω m) = 0 := by
      have hqm : (q : ZMod (q ^ (m + 1))) * (q : ZMod (q ^ (m + 1))) ^ m = 0 := by
        rw [← pow_succ', ← Nat.cast_pow, ZMod.natCast_self]
      rw [← mul_assoc, hqm, zero_mul]
    rw [mul_add, hlast, add_zero, Finset.mul_sum, add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hgap_succ n, pow_add ((inv2 q).1 (m + 1)), pow_succ' (q : ZMod (q ^ (m + 1))) n]
    ring

lemma geomProd_map_streamCons :
    Measure.map streamCons (geomPMF.prod geomProd) = geomProd := by
  unfold geomProd
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_streamCons
    (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi)]
  let s' : Finset ℕ := (s.erase 0).image (fun n => n - 1)
  have hpre : streamCons ⁻¹' ((s : Set ℕ).pi t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ ((s' : Set ℕ).pi (fun n => t (n + 1))) := by
    ext ⟨k, ω⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s', Finset.mem_image,
      Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · split_ifs with h0
        · exact h 0 h0
        · trivial
      · rintro n ⟨m, ⟨hm0, hms⟩, rfl⟩
        have hpos : m - 1 + 1 = m := by omega
        have hm := h m hms
        rw [← hpos] at hm
        exact hm
    · rintro ⟨hk, hω⟩ i hi
      cases i with
      | zero =>
        simp only [hi, ↓reduceIte] at hk
        exact hk
      | succ n =>
        exact hω n ⟨n + 1, ⟨Nat.succ_ne_zero n, hi⟩, by omega⟩
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi (fun _ => geomPMF)
    (fun n hn => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      have ⟨hm0, hms⟩ := Finset.mem_erase.mp hm
      have hpos : m - 1 + 1 = m := by omega
      rw [hpos]
      exact ht m hms)]
  have hprod_s' : ∏ n ∈ s', geomPMF (t (n + 1)) = ∏ m ∈ s.erase 0, geomPMF (t m) := by
    refine Finset.prod_nbij (fun n => n + 1) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      have ⟨hm0, hms⟩ := Finset.mem_erase.mp hm
      have hpos : m - 1 + 1 = m := by omega
      rw [hpos]
      exact Finset.mem_erase.mpr ⟨hm0, hms⟩
    · intro a _ b _ hab
      dsimp only at hab
      omega
    · intro m hm
      have ⟨hm0, hms⟩ := Finset.mem_erase.mp hm
      refine ⟨m - 1, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨hm0, hms⟩, rfl⟩)
      · dsimp only
        omega
    · intro _ _; rfl
  rw [hprod_s']
  by_cases h0 : 0 ∈ s
  · rw [ite_eq_left h0, Finset.mul_prod_erase s (fun i => geomPMF (t i)) h0]
  · rw [ite_eq_right h0, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

/-- **Exact affine stationarity of `piInf q`** for every `q : ℕ`. -/
theorem piInf_stationary (q : ℕ) :
    Measure.map (fun p : ℕ × ZAdic q => step q p.1 p.2) (geomPMF.prod (piInf q)) = piInf q := by
  have hprod : geomPMF.prod (piInf q) =
      Measure.map (Prod.map id (Phi q)) (geomPMF.prod geomProd) := by
    unfold piInf
    conv_lhs => rw [← Measure.map_id (μ := geomPMF)]
    exact Measure.map_prod_map geomPMF geomProd measurable_id (measurable_Phi q)
  rw [hprod, Measure.map_map (measurable_step q) (measurable_id.prodMap (measurable_Phi q))]
  have hcomp :
      (fun p : ℕ × ZAdic q => step q p.1 p.2) ∘ Prod.map id (Phi q) =
        Phi q ∘ streamCons := by
    funext ⟨k, ω⟩
    exact (Phi_cons q k ω).symm
  rw [hcomp, ← Measure.map_map (measurable_Phi q) measurable_streamCons, geomProd_map_streamCons]
  rfl

/-! ## 3. Finite-level marginal `piFin q r`, Syracuse recurrence, uniqueness, and `H013` bridge -/

/-- Level-`r` marginal mass function of `piInf q` on `ZMod (q ^ r)`. -/
def piFin (q r : ℕ) (a : ZMod (q ^ r)) : ℝ :=
  (piInf q (cylinder q r a)).toReal

/-- Level-`r` marginal measure of `piInf q` on `ZMod (q ^ r)`. -/
def piFinMeasure (q r : ℕ) : Measure (ZMod (q ^ r)) :=
  Measure.map (ZAdic.proj q r) (piInf q)

lemma piFin_eq_measure_singleton (q r : ℕ) (a : ZMod (q ^ r)) :
    piFin q r a = (piFinMeasure q r {a}).toReal := by
  unfold piFin piFinMeasure
  rw [Measure.map_apply (measurable_proj q r) (measurableSet_singleton a)]
  rfl

lemma piFin_nonneg (q r : ℕ) (a : ZMod (q ^ r)) : 0 ≤ piFin q r a :=
  ENNReal.toReal_nonneg

/-- Projective marginal consistency of `piFin`: summing `piFin q (r+1)` over the fiber
above `a : ZMod (q^r)` recovers `piFin q r a`. -/
theorem piFin_consistent {q : ℕ} [NeZero q] (r : ℕ) (a : ZMod (q ^ r)) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (q ^ (r + 1)) =>
        ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r)) b = a),
      piFin q (r + 1) b = piFin q r a := by
  unfold piFin
  rw [← ENNReal.toReal_sum (fun b _ => measure_ne_top (piInf q) _)]
  congr 1
  set s := Finset.univ.filter (fun b : ZMod (q ^ (r + 1)) =>
    ZMod.castHom (pow_dvd_pow q (Nat.le_succ r)) (ZMod (q ^ r)) b = a)
  have hunion : cylinder q r a = ⋃ b ∈ s, cylinder q (r + 1) b := by
    ext x
    simp only [ZAdic.mem_cylinder, Set.mem_iUnion, s, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨x.1 (r + 1), ?_, rfl⟩
      rw [x.compat r, hx]
    · rintro ⟨b, hb, hxb⟩
      rw [← x.compat r, hxb, hb]
  rw [hunion, measure_biUnion_finset]
  · intro b₁ _ b₂ _ hne
    change Disjoint (cylinder q (r + 1) b₁) (cylinder q (r + 1) b₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  · intro b _
    exact measurableSet_cylinder q (r + 1) b

/-- Normalization `∑ y : ZMod (q^r), piFin q r y = 1`. -/
theorem piFin_sum_one {q : ℕ} [NeZero q] (r : ℕ) :
    ∑ y : ZMod (q ^ r), piFin q r y = 1 := by
  unfold piFin
  rw [← ENNReal.toReal_sum (fun y _ => measure_ne_top (piInf q) _)]
  have hunion : (Set.univ : Set (ZAdic q)) = ⋃ y ∈ (Finset.univ : Finset (ZMod (q ^ r))),
      cylinder q r y := by
    ext x
    simp
  rw [← measure_biUnion_finset (μ := piInf q)
    (fun a _ b _ hab => by
      change Disjoint (cylinder q r a) (cylinder q r b)
      rw [Set.disjoint_left]
      intro x ha hb
      exact hab (ha.symm.trans hb))
    (fun y _ => measurableSet_cylinder q r y), ← hunion, measure_univ]
  simp

lemma piInf_cylinder_disint (q r : ℕ) (a : ZMod (q ^ r)) :
    piInf q (cylinder q r a) =
      ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) *
        piInf q {x : ZAdic q | step q k x ∈ cylinder q r a} := by
  have hmeas_pre :
      MeasurableSet ((fun p : ℕ × ZAdic q => step q p.1 p.2) ⁻¹' cylinder q r a) :=
    (measurable_step q) (measurableSet_cylinder q r a)
  have h := congrArg (fun μ : Measure (ZAdic q) => μ (cylinder q r a)) (piInf_stationary q).symm
  rw [h, Measure.map_apply (measurable_step q) (measurableSet_cylinder q r a),
    Measure.prod_apply hmeas_pre, lintegral_geomPMF]
  refine tsum_congr fun k => ?_
  rfl

lemma step_succ_preimage_cylinder {q : ℕ} (hq : Odd q) (r k : ℕ) (y : ZMod (q ^ r)) :
    {x : ZAdic q | step q (k + 1) x ∈ cylinder q r y} =
      {x : ZAdic q | step q k x ∈ cylinder q r (2 * y)} := by
  ext x
  simp only [Set.mem_ofPred_eq, ZAdic.mem_cylinder, step, mul_val, pow_val, pow_succ,
    inv2_val hq]
  constructor
  · intro hx
    calc
      ((q : ZAdic q) * x + 1).1 r * (inv2Mod q r ^ k * inv2Mod q r)
        = (((q : ZAdic q) * x + 1).1 r * (inv2Mod q r ^ k * inv2Mod q r * inv2Mod q r)) * 2 := by
          rw [mul_assoc, mul_assoc, inv2Mod_mul_two hq r, mul_one]
      _ = y * 2 := by rw [hx]
      _ = 2 * y := mul_comm y 2
  · intro hx
    calc
      ((q : ZAdic q) * x + 1).1 r * (inv2Mod q r ^ k * inv2Mod q r * inv2Mod q r)
        = (((q : ZAdic q) * x + 1).1 r * (inv2Mod q r ^ k * inv2Mod q r)) * inv2Mod q r := by
          ring
      _ = (2 * y) * inv2Mod q r := by rw [hx]
      _ = y * (2 * inv2Mod q r) := by ring
      _ = y := by rw [two_mul_inv2Mod hq r, mul_one]

lemma step_zero_preimage_cylinder {q : ℕ} (hq : Odd q) (r : ℕ) (y : ZMod (q ^ r)) :
    {x : ZAdic q | step q 0 x ∈ cylinder q r y} =
      (fun x : ZAdic q => (q : ZAdic q) * x + 1) ⁻¹' cylinder q r (2 * y) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, ZAdic.mem_cylinder, step, zero_add, pow_one,
    mul_val, inv2_val hq]
  constructor
  · intro hx
    calc
      ((q : ZAdic q) * x + 1).1 r
        = (((q : ZAdic q) * x + 1).1 r * inv2Mod q r) * 2 := by
          rw [mul_assoc, inv2Mod_mul_two hq r, mul_one]
      _ = y * 2 := by rw [hx]
      _ = 2 * y := mul_comm y 2
  · intro hx
    calc
      ((q : ZAdic q) * x + 1).1 r * inv2Mod q r
        = (2 * y) * inv2Mod q r := by rw [hx]
      _ = y * (2 * inv2Mod q r) := by ring
      _ = y := by rw [two_mul_inv2Mod hq r, mul_one]

lemma piInf_cylinder_recurrence_succ {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (m : ℕ)
    (y : ZMod (q ^ (m + 1))) :
    piInf q (cylinder q (m + 1) y) =
      (2 : ℝ≥0∞)⁻¹ * piInf q (cylinder q (m + 1) (2 * y)) +
        if (2 * y).val % q = 1 then
          (2 : ℝ≥0∞)⁻¹ * piInf q (cylinder q m ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ m)))
        else 0 := by
  rw [piInf_cylinder_disint q (m + 1) y, tsum_eq_zero_add' CompleteLattice.summable]
  have htail_eq :
      (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1 + 1) *
          piInf q {x : ZAdic q | step q (k + 1) x ∈ cylinder q (m + 1) y}) =
        (2 : ℝ≥0∞)⁻¹ * piInf q (cylinder q (m + 1) (2 * y)) := by
    rw [piInf_cylinder_disint q (m + 1) (2 * y), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_succ', mul_assoc, step_succ_preimage_cylinder hq (m + 1) k y]
  rw [htail_eq, add_comm]
  congr 1
  rw [zero_add, pow_one, step_zero_preimage_cylinder hq (m + 1) y]
  by_cases hmod : (2 * y).val % q = 1
  · rw [ite_eq_left hmod, psi_preimage_cylinder_of_mod_eq_one (by omega) (2 * y) hmod]
    have hdiv : ((2 * y).val - 1) / q = (2 * y).val / q := by
      have hdm := Nat.div_add_mod (2 * y).val q
      have hsub : (2 * y).val - 1 = q * ((2 * y).val / q) := by omega
      rw [hsub, Nat.mul_div_right _ (by omega : 0 < q)]
    rw [hdiv]
  · rw [ite_eq_right hmod, psi_preimage_cylinder_of_mod_ne_one (by omega) (2 * y) hmod,
      measure_empty, mul_zero]

lemma piInf_cylinder_recurrence {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (y : ZMod (q ^ r)) :
    piInf q (cylinder q r y) =
      (2 : ℝ≥0∞)⁻¹ * piInf q (cylinder q r (2 * y)) +
        if (2 * y).val % q = 1 then
          (2 : ℝ≥0∞)⁻¹ * piInf q (cylinder q (r - 1) ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ (r - 1))))
        else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  exact piInf_cylinder_recurrence_succ hq hq3 m y

/-- **Exact level-`r` Syracuse recurrence** for `piFin q r` for every odd `q ≥ 3` and `r ≥ 1`. -/
theorem piFin_recurrence {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (y : ZMod (q ^ r)) :
    piFin q r y =
      (1 / 2 : ℝ) * piFin q r (2 * y) +
        if (2 * y).val % q = 1 then
          (1 / 2 : ℝ) * piFin q (r - 1) ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ (r - 1)))
        else 0 := by
  unfold piFin
  rw [piInf_cylinder_recurrence hq hq3 hr y]
  have h1 : (2 : ℝ≥0∞)⁻¹ * piInf q (cylinder q r (2 * y)) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  have h2 : (if (2 * y).val % q = 1 then
      (2 : ℝ≥0∞)⁻¹ * piInf q (cylinder q (r - 1) ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ (r - 1))))
      else 0) ≠ ∞ := by
    split_ifs
    · exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
    · simp
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul]
  have hhalf : ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_inv]; norm_num
  rw [hhalf]
  congr 1
  split_ifs
  · rw [ENNReal.toReal_mul, hhalf]
  · simp

/-- Level-`(r - 1)` marginal of a function `μ : ZMod (q ^ r) → ℝ`. -/
def zmodMarginal (q r : ℕ) [NeZero (q ^ r)] (μ : ZMod (q ^ r) → ℝ)
    (a : ZMod (q ^ (r - 1))) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : ZMod (q ^ r) =>
      ZMod.castHom (pow_dvd_pow q (Nat.sub_le r 1)) (ZMod (q ^ (r - 1))) z = a), μ z

/-- Level-`r` Syracuse Markov fixed-point predicate on `ZMod (q ^ r) → ℝ`. -/
def IsSyracuseFixedPoint (q r : ℕ) [NeZero (q ^ r)] (μ : ZMod (q ^ r) → ℝ) : Prop :=
  ∀ y : ZMod (q ^ r),
    μ y = (1 / 2 : ℝ) * μ (2 * y) +
      if (2 * y).val % q = 1 then
        (1 / 2 : ℝ) * zmodMarginal q r μ ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ (r - 1)))
      else 0

theorem piFin_isSyracuseFixedPoint {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ}
    (hr : 1 ≤ r) :
    IsSyracuseFixedPoint q r (piFin q r) := by
  intro y
  rw [piFin_recurrence hq hq3 hr y]
  congr 1
  split_ifs with hmod
  · congr 1
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    exact (piFin_consistent (q := q) m _).symm
  · rfl

lemma eq_zero_of_mul_two_contraction {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (r : ℕ)
    (f : ZMod (q ^ r) → ℝ) (hf : ∀ y : ZMod (q ^ r), f y = (1 / 2 : ℝ) * f (2 * y)) :
    ∀ y : ZMod (q ^ r), f y = 0 := by
  have : NeZero (q ^ r) := neZero_pow_of_one_le (by omega) r
  have hbij : Function.Bijective (fun y : ZMod (q ^ r) => (2 : ZMod (q ^ r)) * y) := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h := congrArg (inv2Mod q r * ·) hab
      rw [← mul_assoc, ← mul_assoc, inv2Mod_mul_two hq r, one_mul, one_mul] at h
      exact h
    · intro b
      refine ⟨inv2Mod q r * b, ?_⟩
      dsimp only
      rw [← mul_assoc, two_mul_inv2Mod hq r, one_mul]
  have hsum_abs : ∑ y : ZMod (q ^ r), |f y| = (1 / 2 : ℝ) * ∑ y : ZMod (q ^ r), |f y| := by
    calc
      ∑ y : ZMod (q ^ r), |f y|
        = ∑ y : ZMod (q ^ r), |(1 / 2 : ℝ) * f (2 * y)| := by
          refine Finset.sum_congr rfl fun y _ => by rw [hf y]
      _ = ∑ y : ZMod (q ^ r), (1 / 2 : ℝ) * |f (2 * y)| := by
          refine Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_pos (by norm_num)]
      _ = (1 / 2 : ℝ) * ∑ y : ZMod (q ^ r), |f (2 * y)| := by rw [← Finset.mul_sum]
      _ = (1 / 2 : ℝ) * ∑ y : ZMod (q ^ r), |f y| := by
          congr 1
          exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
  have hzero : ∑ y : ZMod (q ^ r), |f y| = 0 := by linarith
  intro y
  have hle : |f y| ≤ ∑ z : ZMod (q ^ r), |f z| :=
    Finset.single_le_sum (fun z _ => abs_nonneg (f z)) (Finset.mem_univ y)
  have habs0 : |f y| = 0 := le_antisymm (hzero ▸ hle) (abs_nonneg _)
  exact abs_eq_zero.mp habs0

lemma isSyracuseFixedPoint_sub {q r : ℕ} [NeZero (q ^ r)] {μ ν : ZMod (q ^ r) → ℝ}
    (hμ : IsSyracuseFixedPoint q r μ) (hν : IsSyracuseFixedPoint q r ν) :
    IsSyracuseFixedPoint q r (fun y => μ y - ν y) := by
  intro y
  have h1 := hμ y
  have h2 := hν y
  simp only [zmodMarginal, Finset.sum_sub_distrib] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> linarith

lemma zmodMarginal_sum {q : ℕ} [NeZero q] (m : ℕ) (Δ : ZMod (q ^ (m + 1)) → ℝ) :
    ∑ a : ZMod (q ^ m), zmodMarginal q (m + 1) Δ a = ∑ y : ZMod (q ^ (m + 1)), Δ y := by
  unfold zmodMarginal
  exact Finset.sum_fiberwise_of_maps_to
    (t := (Finset.univ : Finset (ZMod (q ^ m))))
    (g := ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m)))
    (fun _ _ => Finset.mem_univ _) Δ

lemma zmodMarginal_isSyracuseFixedPoint {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {m : ℕ}
    (hm : 1 ≤ m) (Δ : ZMod (q ^ (m + 1)) → ℝ)
    (hΔ : IsSyracuseFixedPoint q (m + 1) Δ) :
    IsSyracuseFixedPoint q m (zmodMarginal q (m + 1) Δ) := by
  intro a
  set f := ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m))
  set g := ZMod.castHom (pow_dvd_pow q (Nat.sub_le m 1)) (ZMod (q ^ (m - 1)))
  set fib : ZMod (q ^ m) → Finset (ZMod (q ^ (m + 1))) :=
    fun c => Finset.univ.filter (fun y => f y = c)
  change ∑ y ∈ fib a, Δ y =
    (1 / 2 : ℝ) * (∑ z ∈ fib (2 * a), Δ z) +
      if (2 * a).val % q = 1 then
        (1 / 2 : ℝ) * zmodMarginal q m (zmodMarginal q (m + 1) Δ)
          ((((2 * a).val - 1) / q : ℕ) : ZMod (q ^ (m - 1)))
      else 0
  have hsum_step :
      ∑ y ∈ fib a, Δ y =
        (1 / 2 : ℝ) * (∑ y ∈ fib a, Δ (2 * y)) +
        ∑ y ∈ fib a,
          (if (2 * y).val % q = 1 then
            (1 / 2 : ℝ) * zmodMarginal q (m + 1) Δ
              ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ m))
          else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => hΔ y
  rw [hsum_step]
  have hmul2_fib : ∑ y ∈ fib a, Δ (2 * y) = ∑ z ∈ fib (2 * a), Δ z := by
    refine Finset.sum_nbij (fun y => (2 : ZMod (q ^ (m + 1))) * y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [map_mul, map_ofNat, hy]
    · intro y₁ _ y₂ _ heq
      have h := congrArg (inv2Mod q (m + 1) * ·) heq
      rw [← mul_assoc, ← mul_assoc, inv2Mod_mul_two hq (m + 1), one_mul, one_mul] at h
      exact h
    · intro z hz
      simp only [fib, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨inv2Mod q (m + 1) * z, ?_, ?_⟩
      · simp only [fib, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_mul, inv2Mod_compat hq m, hz, ← mul_assoc, inv2Mod_mul_two hq m, one_mul]
      · dsimp only
        rw [← mul_assoc, two_mul_inv2Mod hq (m + 1), one_mul]
    · intro _ _; rfl
  rw [hmul2_fib]
  congr 1
  have hmod_eq : ∀ y ∈ fib a, (2 * y).val % q = (2 * a).val % q := by
    intro y hy
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have h2 : f (2 * y) = 2 * a := by rw [map_mul, map_ofNat, hy]
    have hcast : f (2 * y) = ((2 * y).val : ZMod (q ^ m)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (2 * y)]
      rw [map_natCast]
    rw [hcast] at h2
    have hval := congrArg ZMod.val h2
    rw [ZMod.val_natCast] at hval
    have hdvd : q ∣ q ^ m := by
      have := pow_dvd_pow q hm
      rwa [pow_one] at this
    rw [← hval, Nat.mod_mod_of_dvd _ hdvd]
  by_cases hmod : (2 * a).val % q = 1
  · rw [ite_eq_left hmod]
    have hsum_eq :
        ∑ y ∈ fib a,
          (if (2 * y).val % q = 1 then
            (1 / 2 : ℝ) * zmodMarginal q (m + 1) Δ ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ m))
          else 0) =
        (1 / 2 : ℝ) * ∑ z ∈ fib (2 * a),
          zmodMarginal q (m + 1) Δ ((((z.val - 1) / q : ℕ) : ZMod (q ^ m))) := by
      rw [Finset.mul_sum]
      calc
        ∑ y ∈ fib a,
            (if (2 * y).val % q = 1 then
              (1 / 2 : ℝ) * zmodMarginal q (m + 1) Δ ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ m))
            else 0)
          = ∑ y ∈ fib a,
              (1 / 2 : ℝ) * zmodMarginal q (m + 1) Δ ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ m)) := by
            refine Finset.sum_congr rfl fun y hy => by rw [ite_eq_left ((hmod_eq y hy).trans hmod)]
        _ = ∑ z ∈ fib (2 * a),
              (1 / 2 : ℝ) * zmodMarginal q (m + 1) Δ (((z.val - 1) / q : ℕ) : ZMod (q ^ m)) := by
            refine Finset.sum_nbij (fun y => (2 : ZMod (q ^ (m + 1))) * y) ?_ ?_ ?_ ?_
            · intro y hy
              simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              rw [map_mul, map_ofNat, hy]
            · intro y₁ _ y₂ _ heq
              have h := congrArg (inv2Mod q (m + 1) * ·) heq
              rw [← mul_assoc, ← mul_assoc, inv2Mod_mul_two hq (m + 1), one_mul, one_mul] at h
              exact h
            · intro z hz
              simp only [fib, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              refine ⟨inv2Mod q (m + 1) * z, ?_, ?_⟩
              · simp only [fib, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [map_mul, inv2Mod_compat hq m, hz, ← mul_assoc, inv2Mod_mul_two hq m, one_mul]
              · dsimp only
                rw [← mul_assoc, two_mul_inv2Mod hq (m + 1), one_mul]
            · intro _ _; rfl
    rw [hsum_eq]
    congr 1
    unfold zmodMarginal
    have hqpow : q * q ^ (m - 1) = q ^ m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, pow_succ, mul_comm]
    have hqpow1 : q * q ^ m = q ^ (m + 1) := by rw [pow_succ, mul_comm]
    refine Finset.sum_nbij (fun z : ZMod (q ^ (m + 1)) => (((z.val - 1) / q : ℕ) : ZMod (q ^ m)))
      ?_ ?_ ?_ ?_
    · intro z hz
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have hcast_z : f z = (z.val : ZMod (q ^ m)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val z]
        rw [map_natCast]
      rw [hcast_z] at hz
      have hval_z := congrArg ZMod.val hz
      rw [ZMod.val_natCast] at hval_z
      have hdm := Nat.div_add_mod z.val (q ^ m)
      have hz_eq : z.val = (2 * a).val + (z.val / q ^ m) * q ^ m := by
        rw [← hval_z]; linarith
      have ha_sub : (2 * a).val - 1 = q * (((2 * a).val - 1) / q) := by
        have h1 := Nat.div_add_mod (2 * a).val q
        have hsub : (2 * a).val - 1 = q * ((2 * a).val / q) := by omega
        have hdiv : ((2 * a).val - 1) / q = (2 * a).val / q := by
          rw [hsub, Nat.mul_div_right _ (by omega : 0 < q)]
        rw [hdiv]; exact hsub
      have ha_pos : 1 ≤ (2 * a).val := by
        by_contra h0
        have hzero : (2 * a).val = 0 := by omega
        rw [hzero, Nat.zero_mod] at hmod
        omega
      have hz_sub : (z.val - 1) / q = ((2 * a).val - 1) / q + (z.val / q ^ m) * q ^ (m - 1) := by
        have hnum : z.val - 1 = q * (((2 * a).val - 1) / q + (z.val / q ^ m) * q ^ (m - 1)) := by
          calc
            z.val - 1 = (2 * a).val - 1 + (z.val / q ^ m) * q ^ m := by omega
            _ = q * (((2 * a).val - 1) / q) + (z.val / q ^ m) * (q * q ^ (m - 1)) := by
              conv_lhs => rw [ha_sub]
              rw [hqpow]
            _ = q * (((2 * a).val - 1) / q + (z.val / q ^ m) * q ^ (m - 1)) := by ring
        rw [hnum, Nat.mul_div_right _ (by omega : 0 < q)]
      rw [hz_sub, map_natCast]
      push_cast
      rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero]
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [fib, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      have hlt₁ : (z₁.val - 1) / q < q ^ m := by
        have hzlt := ZMod.val_lt z₁
        exact Nat.div_lt_of_lt_mul (by omega)
      have hlt₂ : (z₂.val - 1) / q < q ^ m := by
        have hzlt := ZMod.val_lt z₂
        exact Nat.div_lt_of_lt_mul (by omega)
      have hdiv_eq : (z₁.val - 1) / q = (z₂.val - 1) / q := by
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      have hmod_z : ∀ z : ZMod (q ^ (m + 1)), f z = 2 * a → z.val % q = 1 := by
        intro z hz
        have hcast_z : f z = (z.val : ZMod (q ^ m)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val z]
          rw [map_natCast]
        rw [hcast_z] at hz
        have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast] at hv
        have hdvd : q ∣ q ^ m := by
          have := pow_dvd_pow q hm
          rwa [pow_one] at this
        calc
          z.val % q = (z.val % q ^ m) % q := (Nat.mod_mod_of_dvd _ hdvd).symm
          _ = (2 * a).val % q := by rw [hv]
          _ = 1 := hmod
      have hm1 := hmod_z z₁ hz₁
      have hm2 := hmod_z z₂ hz₂
      have hval_eq : z₁.val = z₂.val := by
        have h1_dm := Nat.div_add_mod z₁.val q
        have h2_dm := Nat.div_add_mod z₂.val q
        have h1_sub : z₁.val - 1 = q * (z₁.val / q) := by omega
        have h2_sub : z₂.val - 1 = q * (z₂.val / q) := by omega
        have h1_div : (z₁.val - 1) / q = z₁.val / q := by
          rw [h1_sub, Nat.mul_div_right _ (by omega : 0 < q)]
        have h2_div : (z₂.val - 1) / q = z₂.val / q := by
          rw [h2_sub, Nat.mul_div_right _ (by omega : 0 < q)]
        have hq_eq : z₁.val / q = z₂.val / q := by omega
        rw [← h1_dm, ← h2_dm, hq_eq, hm1, hm2]
      rw [← ZMod.natCast_zmod_val z₁, ← ZMod.natCast_zmod_val z₂, hval_eq]
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hcast_w : g w = (w.val : ZMod (q ^ (m - 1))) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val w]
        rw [map_natCast]
      rw [hcast_w] at hw
      have hw_val := congrArg ZMod.val hw
      have ha_div_lt : ((2 * a).val - 1) / q < q ^ (m - 1) := by
        have halt := ZMod.val_lt (2 * a)
        exact Nat.div_lt_of_lt_mul (by omega)
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt ha_div_lt] at hw_val
      have hw_lt : w.val < q ^ m := ZMod.val_lt w
      have hz_lt : q * w.val + 1 < q ^ (m + 1) := by
        have hle : w.val + 1 ≤ q ^ m := Nat.succ_le_of_lt hw_lt
        have hmul := Nat.mul_le_mul_left q hle
        rw [mul_add, mul_one] at hmul
        omega
      let z : ZMod (q ^ (m + 1)) := ((q * w.val + 1 : ℕ) : ZMod (q ^ (m + 1)))
      have hz_val : z.val = q * w.val + 1 := ZMod.val_natCast_of_lt hz_lt
      refine ⟨z, ?_, ?_⟩
      · simp only [fib, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [z]
        rw [map_natCast]
        have hdm := Nat.div_add_mod w.val (q ^ (m - 1))
        have hw_eq : w.val = ((2 * a).val - 1) / q + (w.val / q ^ (m - 1)) * q ^ (m - 1) := by
          rw [← hw_val]; linarith
        have ha_eq : q * (((2 * a).val - 1) / q) + 1 = (2 * a).val := by
          have h1 := Nat.div_add_mod (2 * a).val q
          have hsub : (2 * a).val - 1 = q * ((2 * a).val / q) := by omega
          have hdiv : ((2 * a).val - 1) / q = (2 * a).val / q := by
            rw [hsub, Nat.mul_div_right _ (by omega : 0 < q)]
          rw [hdiv]; omega
        have hrel : q * w.val + 1 = (2 * a).val + (w.val / q ^ (m - 1)) * q ^ m := by
          calc
            q * w.val + 1
              = q * (((2 * a).val - 1) / q + (w.val / q ^ (m - 1)) * q ^ (m - 1)) + 1 := by
                conv_lhs => rw [hw_eq]
            _ = (q * (((2 * a).val - 1) / q) + 1) +
                (w.val / q ^ (m - 1)) * (q * q ^ (m - 1)) := by ring
            _ = (2 * a).val + (w.val / q ^ (m - 1)) * q ^ m := by rw [ha_eq, hqpow]
        rw [hrel]
        push_cast
        rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero]
      · dsimp only
        rw [hz_val, Nat.add_sub_cancel, Nat.mul_div_right _ (by omega : 0 < q),
          ZMod.natCast_zmod_val]
    · intro _ _; rfl
  · rw [ite_eq_right hmod]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [ite_eq_right (by rw [hmod_eq y hy]; exact hmod)]

/-- **Uniqueness of the level-`r` Syracuse Markov fixed point** for EVERY odd `q ≥ 3`
(prime or composite) and every `r ≥ 1`. -/
theorem syracuseFixedPoint_unique {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    [NeZero (q ^ r)] {μ ν : ZMod (q ^ r) → ℝ}
    (hμ : IsSyracuseFixedPoint q r μ) (hν : IsSyracuseFixedPoint q r ν)
    (hsumμ : ∑ y : ZMod (q ^ r), μ y = 1) (hsumν : ∑ y : ZMod (q ^ r), ν y = 1) :
    μ = ν := by
  have : NeZero q := neZero_of_one_le (by omega)
  suffices hzero : ∀ (k : ℕ) (hk : 1 ≤ k) (Δ : ZMod (q ^ k) → ℝ),
      IsSyracuseFixedPoint q k Δ → ∑ y : ZMod (q ^ k), Δ y = 0 → ∀ y, Δ y = 0 by
    funext y
    have hΔ := hzero r hr (fun z => μ z - ν z) (isSyracuseFixedPoint_sub hμ hν) (by
      rw [Finset.sum_sub_distrib, hsumμ, hsumν, sub_self]) y
    linarith
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro _ Δ hΔ hsum
    cases m with
    | zero =>
      refine eq_zero_of_mul_two_contraction hq hq3 1 Δ fun y => ?_
      have hy := hΔ y
      have hmarg0 : ∀ a : ZMod (q ^ 0), zmodMarginal q 1 Δ a = 0 := by
        intro a
        have := subsingleton_zmod_pow_zero q
        unfold zmodMarginal
        have hfilt : Finset.univ.filter (fun z : ZMod (q ^ 1) =>
            ZMod.castHom (pow_dvd_pow q (Nat.sub_le 1 1)) (ZMod (q ^ 0)) z = a) = Finset.univ := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Subsingleton.elim _ _
        rw [hfilt]
        exact hsum
      rw [hy]
      split_ifs
      · rw [hmarg0, mul_zero, add_zero]
      · rw [add_zero]
    | succ m' =>
      have hM_fp : IsSyracuseFixedPoint q (m' + 1) (zmodMarginal q (m' + 2) Δ) :=
        zmodMarginal_isSyracuseFixedPoint hq hq3 (by omega : 1 ≤ m' + 1) Δ hΔ
      have hM_sum : ∑ a : ZMod (q ^ (m' + 1)), zmodMarginal q (m' + 2) Δ a = 0 := by
        rw [zmodMarginal_sum (q := q) (m' + 1) Δ, hsum]
      have hM_zero : ∀ a : ZMod (q ^ (m' + 1)), zmodMarginal q (m' + 2) Δ a = 0 :=
        ih (by omega) (zmodMarginal q (m' + 2) Δ) hM_fp hM_sum
      refine eq_zero_of_mul_two_contraction hq hq3 (m' + 2) Δ fun y => ?_
      have hy := hΔ y
      rw [hy]
      split_ifs
      · rw [hM_zero, mul_zero, add_zero]
      · rw [add_zero]

/-- **Bridge to `H013` (`piH010`)**: for `q = 3` and every `r ≥ 1`, `piFin 3 r` agrees
identically with `CollatzAnalytic.piH010 r hr`. -/
theorem piFin_three_eq_piH010 (r : ℕ) (hr : 1 ≤ r) (y : Fin (3 ^ r)) :
    piFin 3 r (y.val : ZMod (3 ^ r)) = piH010 r hr y := by
  have : NeZero (3 ^ r) := neZero_pow_of_one_le (by omega) r
  let ν : ZMod (3 ^ r) → ℝ := fun a => piH010 r hr ⟨a.val, ZMod.val_lt a⟩
  have hsumν : ∑ a : ZMod (3 ^ r), ν a = 1 := by
    let e : Fin (3 ^ r) ≃ ZMod (3 ^ r) :=
      { toFun := fun x => (x.val : ZMod (3 ^ r))
        invFun := fun a => ⟨a.val, ZMod.val_lt a⟩
        left_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt)
        right_inv := fun a => ZMod.natCast_zmod_val a }
    have heq : ∑ x : Fin (3 ^ r), piH010 r hr x = ∑ a : ZMod (3 ^ r), ν a := by
      refine Fintype.sum_equiv e (piH010 r hr) ν fun x => ?_
      dsimp only [ν, e]
      congr 1
      exact Fin.ext (ZMod.val_natCast_of_lt x.isLt).symm
    rw [← heq]
    exact piH010_sum_one r hr
  have hfpν : IsSyracuseFixedPoint 3 r ν := by
    by_cases hr1 : r = 1
    · subst hr1
      intro a
      have ha_lt : a.val < 3 := by simpa using ZMod.val_lt a
      have hmarg_all : ∀ c : ZMod (3 ^ 0), zmodMarginal 3 1 ν c = 1 := by
        intro c
        have := subsingleton_zmod_pow_zero 3
        unfold zmodMarginal
        have hfilt : Finset.univ.filter (fun z : ZMod (3 ^ 1) =>
            ZMod.castHom (pow_dvd_pow 3 (Nat.sub_le 1 1)) (ZMod (3 ^ 0)) z = c) = Finset.univ := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Subsingleton.elim _ _
        rw [hfilt]
        exact hsumν
      have hν0 : ν (0 : ZMod (3 ^ 1)) = 0 := by
        dsimp only [ν]
        have hfin : (⟨(0 : ZMod (3 ^ 1)).val, ZMod.val_lt _⟩ : Fin (3 ^ 1)) = ⟨0, by decide⟩ :=
          Fin.ext (by simp)
        rw [hfin]
        unfold piH010
        norm_num
      have hν1 : ν (1 : ZMod (3 ^ 1)) = 1 / 3 := by
        dsimp only [ν]
        have hv : (1 : ZMod (3 ^ 1)).val = 1 := by
          rw [ZMod.val_one_eq_one_mod]; decide
        have hfin : (⟨(1 : ZMod (3 ^ 1)).val, ZMod.val_lt _⟩ : Fin (3 ^ 1)) = ⟨1, by decide⟩ :=
          Fin.ext hv
        rw [hfin]
        unfold piH010 rhoH010
        norm_num
        rfl
      have hν2 : ν (2 : ZMod (3 ^ 1)) = 2 / 3 := by
        dsimp only [ν]
        have hv : (2 : ZMod (3 ^ 1)).val = 2 := by
          have : (2 : ZMod (3 ^ 1)) = ((2 : ℕ) : ZMod (3 ^ 1)) := rfl
          rw [this, ZMod.val_natCast_of_lt (by decide)]
        have hfin : (⟨(2 : ZMod (3 ^ 1)).val, ZMod.val_lt _⟩ : Fin (3 ^ 1)) = ⟨2, by decide⟩ :=
          Fin.ext hv
        rw [hfin]
        unfold piH010 rhoH010
        norm_num
        rfl
      have hcases : a = 0 ∨ a = 1 ∨ a = 2 := by
        have hval_cases : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
        rcases hval_cases with h0 | h1 | h2
        · left; rw [← ZMod.natCast_zmod_val a, h0]; rfl
        · right; left; rw [← ZMod.natCast_zmod_val a, h1]; rfl
        · right; right; rw [← ZMod.natCast_zmod_val a, h2]; rfl
      rcases hcases with rfl | rfl | rfl
      · have h0 : ((2 : ZMod (3 ^ 1)) * 0).val % 3 = 0 := by simp
        rw [h0, mul_zero, hν0]
        norm_num
      · have h2 : (2 : ZMod (3 ^ 1)) * 1 = 2 := mul_one 2
        have h2v : ((2 : ZMod (3 ^ 1)) * 1).val % 3 = 2 := by
          rw [h2]
          have : (2 : ZMod (3 ^ 1)) = ((2 : ℕ) : ZMod (3 ^ 1)) := rfl
          rw [this, ZMod.val_natCast_of_lt (by decide)]
        rw [h2v, h2, hν1, hν2]
        norm_num
      · have h4 : (2 : ZMod (3 ^ 1)) * 2 = 1 := by decide
        have h4v : ((2 : ZMod (3 ^ 1)) * 2).val % 3 = 1 := by
          rw [h4, ZMod.val_one_eq_one_mod]; decide
        rw [h4v, h4, hν2, hν1, hmarg_all]
        norm_num
    · have hr2 : 2 ≤ r := by omega
      have hfull := rhoH010_eq_H010_full_stationary r hr2
      have hdvd3 : 3 ∣ 3 ^ r := by
        have := pow_dvd_pow 3 hr
        rwa [pow_one] at this
      intro a
      have ha_lt : a.val < 3 ^ r := ZMod.val_lt a
      have h2a_val : (2 * a).val = (2 * a.val) % 3 ^ r := by
        have h2a : (2 : ZMod (3 ^ r)) * a = ((2 * a.val : ℕ) : ZMod (3 ^ r)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val a]
          push_cast; rfl
        rw [h2a, ZMod.val_natCast]
      have h2a_mod3 : (2 * a).val % 3 = (2 * a.val) % 3 := by
        rw [h2a_val, Nat.mod_mod_of_dvd _ hdvd3]
      have h2a_fin : (⟨(2 * a).val, ZMod.val_lt (2 * a)⟩ : Fin (3 ^ r)) =
          ⟨(2 * a.val) % 3 ^ r, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := Fin.ext h2a_val
      have hmod_cases : a.val % 3 = 0 ∨ a.val % 3 = 1 ∨ a.val % 3 = 2 := by omega
      rcases hmod_cases with hm0 | hm1 | hm2
      · have h2m : (2 * a).val % 3 = 0 := by omega
        rw [ite_eq_right (by omega : (2 * a).val % 3 ≠ 1), add_zero]
        have hνa : ν a = 0 := hfull.2.1 ⟨a.val, ha_lt⟩ hm0
        have hν2a : ν (2 * a) = 0 := hfull.2.1 ⟨(2 * a).val, ZMod.val_lt (2 * a)⟩ h2m
        rw [hνa, hν2a, mul_zero]
      · have h2m : (2 * a).val % 3 = 2 := by omega
        rw [ite_eq_right (by omega : (2 * a).val % 3 ≠ 1), add_zero]
        have hmul2 := hfull.2.2.1 ⟨a.val, ha_lt⟩ hm1
        dsimp only [ν]
        rw [h2a_fin, hmul2]
        ring
      · have h2m : (2 * a).val % 3 = 1 := by omega
        rw [ite_eq_left h2m]
        have hstep := piH010_spine_step_mod2 r hr2 ⟨a.val, ha_lt⟩ hm2
        have hmarg_eq : ∀ m : Fin (3 ^ (r - 1)),
            marginalH010 r hr (piH010 r hr) m = zmodMarginal 3 r ν (m.val : ZMod (3 ^ (r - 1))) := by
          intro m
          unfold marginalH010 zmodMarginal
          have hpow3 : 3 * 3 ^ (r - 1) = 3 ^ r := three_pow_sub_one_mul_three hr
          have : NeZero (3 ^ (r - 1)) := neZero_pow_of_one_le (by omega) (r - 1)
          refine Finset.sum_nbij
            (fun j : Fin 3 => ((m.val + j.val * 3 ^ (r - 1) : ℕ) : ZMod (3 ^ r))) ?_ ?_ ?_ ?_
          · intro j _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [map_natCast]
            push_cast
            have h30 : (3 : ZMod (3 ^ (r - 1))) ^ (r - 1) = 0 := by
              change ((3 : ℕ) : ZMod (3 ^ (r - 1))) ^ (r - 1) = 0
              rw [← Nat.cast_pow, ZMod.natCast_self]
            rw [h30, mul_zero, add_zero]
          · intro j₁ _ j₂ _ heq
            have hlt₁ : m.val + j₁.val * 3 ^ (r - 1) < 3 ^ r := by
              have := m.isLt; have := j₁.isLt
              have hle : j₁.val * 3 ^ (r - 1) ≤ 2 * 3 ^ (r - 1) := Nat.mul_le_mul_right _ (by omega)
              omega
            have hlt₂ : m.val + j₂.val * 3 ^ (r - 1) < 3 ^ r := by
              have := m.isLt; have := j₂.isLt
              have hle : j₂.val * 3 ^ (r - 1) ≤ 2 * 3 ^ (r - 1) := Nat.mul_le_mul_right _ (by omega)
              omega
            have hv := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
            have hmul_eq : j₁.val * 3 ^ (r - 1) = j₂.val * 3 ^ (r - 1) := by omega
            have hpos : 0 < 3 ^ (r - 1) := Nat.pow_pos (by decide)
            exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos hmul_eq)
          · intro z hz
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            have hcast_z : ZMod.castHom (pow_dvd_pow 3 (Nat.sub_le r 1)) (ZMod (3 ^ (r - 1))) z =
                (z.val : ZMod (3 ^ (r - 1))) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val z]
              rw [map_natCast]
            rw [hcast_z] at hz
            have hv := congrArg ZMod.val hz
            rw [ZMod.val_natCast, ZMod.val_natCast_of_lt m.isLt] at hv
            have hj_lt : z.val / 3 ^ (r - 1) < 3 := by
              have hzlt := ZMod.val_lt z
              exact Nat.div_lt_of_lt_mul (by linarith)
            refine ⟨⟨z.val / 3 ^ (r - 1), hj_lt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            dsimp only
            have hdm := Nat.div_add_mod z.val (3 ^ (r - 1))
            have hzeq : m.val + (z.val / 3 ^ (r - 1)) * 3 ^ (r - 1) = z.val := by
              rw [← hv]; linarith
            rw [hzeq, ZMod.natCast_zmod_val]
          · intro j _
            dsimp only [ν]
            have hlt : m.val + j.val * 3 ^ (r - 1) < 3 ^ r := by
              have := m.isLt; have := j.isLt
              have hle : j.val * 3 ^ (r - 1) ≤ 2 * 3 ^ (r - 1) := Nat.mul_le_mul_right _ (by omega)
              omega
            congr 1
            exact Fin.ext (ZMod.val_natCast_of_lt hlt).symm
        have hc0_eq : c0H010 a.val % 3 ^ (r - 1) = ((2 * a).val - 1) / 3 := by
          unfold c0H010
          simp only [hm2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          have hpow3 : 3 * 3 ^ (r - 1) = 3 ^ r := three_pow_sub_one_mul_three hr
          rw [h2a_val]
          have hdiv := Nat.div_add_mod (2 * a.val) (3 ^ r)
          set t := (2 * a.val) / 3 ^ r
          set rem := (2 * a.val) % 3 ^ r
          have hrem_mod : rem % 3 = 1 := by
            have : rem = (2 * a).val := h2a_val.symm
            omega
          have hrem_lt : (rem - 1) / 3 < 3 ^ (r - 1) := by
            have hrlt : rem < 3 ^ r := Nat.mod_lt _ (Nat.pow_pos (by decide))
            have hsub_lt : rem - 1 < 3 * 3 ^ (r - 1) := by omega
            exact Nat.div_lt_of_lt_mul hsub_lt
          have hrel : (2 * a.val - 1) / 3 = (rem - 1) / 3 + t * 3 ^ (r - 1) := by
            have h1 : 3 * ((2 * a.val - 1) / 3) + 1 = 2 * a.val := by omega
            have h2 : 3 * ((rem - 1) / 3) + 1 = rem := by omega
            have hmul_assoc : 3 ^ r * t = 3 * (t * 3 ^ (r - 1)) := by
              rw [← hpow3]; ring
            have h3 : 3 * ((2 * a.val - 1) / 3) = 3 * ((rem - 1) / 3 + t * 3 ^ (r - 1)) := by
              omega
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3
          rw [hrel, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
        rw [hmarg_eq] at hstep
        dsimp only at hstep
        rw [hc0_eq] at hstep
        dsimp only [ν]
        rw [h2a_fin]
        linarith
  have heq_fn : piFin 3 r = ν :=
    syracuseFixedPoint_unique (by decide : Odd 3) (by omega) hr
      (piFin_isSyracuseFixedPoint (by decide) (by omega) hr) hfpν
      (piFin_sum_one (q := 3) r) hsumν
  have hy_eval := congrFun heq_fn (y.val : ZMod (3 ^ r))
  rw [hy_eval]
  dsimp only [ν]
  congr 1
  exact Fin.ext (ZMod.val_natCast_of_lt y.isLt)

/-! ## 4. Typical prefixes, Chebyshev bound, mutual singularity, and Hausdorff dimension (`q ≥ 5`) -/

/-- Finset of `r`-step gap prefixes `k : Fin r → ℕ` with total gap `∑ i, (k i + 1) ≤ M`. -/
def typicalPrefixes (r M : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r => Finset.range M)).filter
    (fun k => ∑ i : Fin r, (k i + 1) ≤ M)

lemma mem_typicalPrefixes {r M : ℕ} {k : Fin r → ℕ} :
    k ∈ typicalPrefixes r M ↔ ∑ i : Fin r, (k i + 1) ≤ M := by
  unfold typicalPrefixes
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hsum i
  have hle : k i + 1 ≤ ∑ j : Fin r, (k j + 1) :=
    Finset.single_le_sum (f := fun j : Fin r => k j + 1) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Strict monotone functions `Fin r → ℕ` with the same image are equal. -/
lemma strictMono_eq_of_image_eq {r : ℕ} {f g : Fin r → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  funext j
  induction hj : j.val using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    have hlt_eq : ∀ i : Fin r, i.val < n → f i = g i := fun i hi => ih i.val hi i rfl
    have hf_mem : f j ∈ Finset.univ.image g := by
      rw [← himg]
      exact Finset.mem_image_of_mem f (Finset.mem_univ j)
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hf_mem
    have hg_mem : g j ∈ Finset.univ.image f := by
      rw [himg]
      exact Finset.mem_image_of_mem g (Finset.mem_univ j)
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp hg_mem
    have hj₂_ge : n ≤ j₂.val := by
      by_contra hlt
      have hlt' : j₂.val < n := by omega
      have heq := hlt_eq j₂ hlt'
      have hfj : f j₂ = f j := heq.trans hj₂
      have : j₂ = j := hf.injective hfj
      omega
    have hj₁_ge : n ≤ j₁.val := by
      by_contra hlt
      have hlt' : j₁.val < n := by omega
      have heq := hlt_eq j₁ hlt'
      have hgj : g j₁ = g j := heq.symm.trans hj₁
      have : j₁ = j := hg.injective hgj
      omega
    have hle1 : g j ≤ f j := by
      rw [← hj₂]
      exact hg.monotone (by show j.val ≤ j₂.val; omega)
    have hle2 : f j ≤ g j := by
      rw [← hj₁]
      exact hf.monotone (by show j.val ≤ j₁.val; omega)
    exact le_antisymm hle2 hle1

/-- Subset-injection counting bound: `(typicalPrefixes r M).card ≤ 2 ^ M` for all `r, M : ℕ`. -/
theorem card_typicalPrefixes_le (r M : ℕ) : (typicalPrefixes r M).card ≤ 2 ^ M := by
  let psum (k : Fin r → ℕ) (j : Fin r) : ℕ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val ≤ j.val), (k i + 1)
  have hpsum_pos : ∀ k (j : Fin r), 1 ≤ psum k j := by
    intro k j
    have hj : j ∈ Finset.univ.filter (fun i : Fin r => i.val ≤ j.val) := by simp
    have hle : k j + 1 ≤ psum k j :=
      Finset.single_le_sum (f := fun i : Fin r => k i + 1) (fun i _ => Nat.zero_le _) hj
    omega
  have hpsum_le : ∀ k ∈ typicalPrefixes r M, ∀ j : Fin r, psum k j ≤ M := by
    intro k hk j
    have hsum := mem_typicalPrefixes.mp hk
    have hsub : Finset.univ.filter (fun i : Fin r => i.val ≤ j.val) ⊆ Finset.univ :=
      Finset.filter_subset _ _
    exact (Finset.sum_le_sum_of_subset hsub).trans hsum
  have hpsum_strict : ∀ k, StrictMono (fun j : Fin r => psum k j - 1) := by
    intro k a b hab
    have hsub : Finset.univ.filter (fun i : Fin r => i.val ≤ a.val) ⊂
        Finset.univ.filter (fun i : Fin r => i.val ≤ b.val) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b, by simp, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact hab
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact le_trans hi (le_of_lt hab)
    have hb_in : b ∈ Finset.univ.filter (fun i : Fin r => i.val ≤ b.val) \
        Finset.univ.filter (fun i : Fin r => i.val ≤ a.val) := by
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, le_refl, not_le]
      exact hab
    have hsplit := Finset.sum_sdiff hsub.subset (f := fun i : Fin r => k i + 1)
    have hdiff_pos : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val ≤ b.val) \
        Finset.univ.filter (fun i : Fin r => i.val ≤ a.val), (k i + 1) := by
      have := Finset.single_le_sum (f := fun i : Fin r => k i + 1) (fun i _ => Nat.zero_le _) hb_in
      omega
    have hpos_a := hpsum_pos k a
    dsimp only [psum] at hpos_a ⊢
    omega
  let toSet (k : Fin r → ℕ) : Finset (Fin M) :=
    if hk : k ∈ typicalPrefixes r M then
      Finset.univ.image (fun j : Fin r => ⟨psum k j - 1, by
        have hpos := hpsum_pos k j
        have hle := hpsum_le k hk j
        omega⟩)
    else ∅
  have hinj : Set.InjOn toSet (typicalPrefixes r M : Set (Fin r → ℕ)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' : k₁ ∈ typicalPrefixes r M := hk₁
    have hk₂' : k₂ ∈ typicalPrefixes r M := hk₂
    simp only [toSet, dite_eq_left hk₁', dite_eq_left hk₂'] at heq
    have himg : Finset.univ.image (fun j : Fin r => psum k₁ j - 1) =
        Finset.univ.image (fun j : Fin r => psum k₂ j - 1) := by
      have := congrArg (Finset.image Fin.val) heq
      simpa [Finset.image_image, Function.comp_def] using this
    have hsub_eq := strictMono_eq_of_image_eq (hpsum_strict k₁) (hpsum_strict k₂) himg
    have hpsum_eq : ∀ j : Fin r, psum k₁ j = psum k₂ j := by
      intro j
      have h1 := hpsum_pos k₁ j
      have h2 := hpsum_pos k₂ j
      have hj := congrFun hsub_eq j
      omega
    funext j
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hfilt : Finset.univ.filter (fun i : Fin r => i.val ≤ j.val) = {j} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      have h := hpsum_eq j
      simp only [psum, hfilt, Finset.sum_singleton] at h
      omega
    · let jprev : Fin r := ⟨j.val - 1, by omega⟩
      have hfilt : Finset.univ.filter (fun i : Fin r => i.val ≤ j.val) =
          insert j (Finset.univ.filter (fun i : Fin r => i.val ≤ jprev.val)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          jprev]
        omega
      have hnot : j ∉ Finset.univ.filter (fun i : Fin r => i.val ≤ jprev.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, jprev]
        omega
      have h1 := hpsum_eq j
      have h2 := hpsum_eq jprev
      simp only [psum, hfilt, Finset.sum_insert hnot] at h1
      dsimp only [psum] at h2
      omega
  calc
    (typicalPrefixes r M).card = ((typicalPrefixes r M).image toSet).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Finset (Fin M))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ M := by simp

/-- Level-`r` prefix evaluation of `Phi q`. -/
def PhiPrefix (q r : ℕ) (p : Fin r → ℕ) : ZMod (q ^ r) :=
  ∑ n : Fin r, (q : ZMod (q ^ r)) ^ n.val *
    ((inv2 q).1 r) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val ≤ n.val), (p i + 1))

lemma Phi_val_eq_PhiPrefix (q r : ℕ) (ω : ℕ → ℕ) :
    (Phi q ω).1 r = PhiPrefix q r (fun i : Fin r => ω i.val) := by
  rw [Phi_val]
  unfold PhiPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 2
  unfold gapSum
  have hr_pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) n.isLt
  let toFin : ℕ → Fin r := fun i => if h : i < r then ⟨i, h⟩ else ⟨0, hr_pos⟩
  refine Finset.sum_nbij toFin ?_ ?_ ?_ ?_
  · intro i hi
    have hir : i < r := by
      have := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, toFin,
      dite_eq_left hir]
    have := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    have h₁ : i₁ < r := by
      have := Finset.mem_range.mp (Finset.mem_coe.mp hi₁)
      omega
    have h₂ : i₂ < r := by
      have := Finset.mem_range.mp (Finset.mem_coe.mp hi₂)
      omega
    simp only [toFin, dite_eq_left h₁, dite_eq_left h₂] at heq
    exact congrArg Fin.val heq
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨i.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
    simp only [toFin, dite_eq_left i.isLt]
  · intro i hi
    have hir : i < r := by
      have := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      omega
    simp only [toFin, dite_eq_left hir]

/-- Typical level-`r` residues reachable by prefixes with total gap `≤ M`. -/
def typicalResidues (q r M : ℕ) : Finset (ZMod (q ^ r)) :=
  (typicalPrefixes r M).image (PhiPrefix q r)

/-- Typical cylinder union `E_r(M) = ⋃_{a ∈ typicalResidues q r M} cylinder q r a`. -/
def typicalSet (q r M : ℕ) : Set (ZAdic q) :=
  ⋃ a ∈ typicalResidues q r M, cylinder q r a

lemma card_typicalResidues_le (q r M : ℕ) :
    (typicalResidues q r M).card ≤ 2 ^ M :=
  Finset.card_image_le.trans (card_typicalPrefixes_le r M)

lemma measurableSet_typicalSet (q r M : ℕ) : MeasurableSet (typicalSet q r M) :=
  Finset.measurableSet_biUnion _ fun a _ => measurableSet_cylinder q r a

lemma haarZAdic_typicalSet_le {q : ℕ} (hq : 1 ≤ q) (r M : ℕ) :
    haarZAdic q (typicalSet q r M) ≤ (2 : ℝ≥0∞) ^ M * ((q : ℝ≥0∞)⁻¹) ^ r := by
  unfold typicalSet
  calc
    haarZAdic q (⋃ a ∈ typicalResidues q r M, cylinder q r a)
      ≤ ∑ a ∈ typicalResidues q r M, haarZAdic q (cylinder q r a) :=
        measure_biUnion_finset_le _ _
    _ = ((typicalResidues q r M).card : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹) ^ r := by
        simp [haarZAdic_cylinder hq]
    _ ≤ (2 : ℝ≥0∞) ^ M * ((q : ℝ≥0∞)⁻¹) ^ r := by
        gcongr
        exact_mod_cast card_typicalResidues_le q r M

lemma Phi_mem_typicalSet_of_sum_le (q r M : ℕ) (ω : ℕ → ℕ)
    (hsum : ∑ i : Fin r, (ω i.val + 1) ≤ M) :
    Phi q ω ∈ typicalSet q r M := by
  unfold typicalSet
  refine Set.mem_iUnion₂.mpr ⟨(Phi q ω).1 r, ?_, rfl⟩
  rw [Phi_val_eq_PhiPrefix]
  exact Finset.mem_image_of_mem _ (mem_typicalPrefixes.mpr hsum)

lemma geomProd_map_pair {i j : ℕ} (hij : i ≠ j) :
    Measure.map (fun ω : ℕ → ℕ => (ω i, ω j)) geomProd = geomPMF.prod geomPMF := by
  have hm : Measurable (fun ω : ℕ → ℕ => (ω i, ω j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (fun ω : ℕ → ℕ => (ω i, ω j)) ⁻¹' (s ×ˢ t) =
      (({i, j} : Finset ℕ) : Set ℕ).pi (fun k => if k = i then s else t) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hj⟩ k (rfl | rfl)
      · simp [hi]
      · simp [Ne.symm hij, hj]
    · intro h
      exact ⟨by simpa using h i (Or.inl rfl), by simpa [Ne.symm hij] using h j (Or.inr rfl)⟩
  rw [hpre, geomProd, Measure.infinitePi_pi (fun _ => geomPMF)
    (fun k _ => by split_ifs <;> assumption)]
  rw [Finset.prod_pair hij]
  simp [Ne.symm hij]

lemma geomProd_integral_centered_sq (i : ℕ) :
    ∫ ω : ℕ → ℕ, ((((ω i : ℝ) + 1) - 2) ^ 2) ∂geomProd = 2 := by
  have hm : Measurable (fun ω : ℕ → ℕ => ω i) := measurable_pi_apply i
  have hmap : Measure.map (fun ω : ℕ → ℕ => ω i) geomProd = geomPMF :=
    Measure.infinitePi_map_eval (fun _ => geomPMF) i
  have h := integral_map (μ := geomProd) hm.aemeasurable
    (f := fun k : ℕ => (((k : ℝ) + 1) - 2) ^ 2)
    (measurable_of_countable _).aestronglyMeasurable
  rw [hmap, geomPMF_var] at h
  exact h.symm

lemma geomProd_integrable_centered_sq (i : ℕ) :
    Integrable (fun ω : ℕ → ℕ => ((((ω i : ℝ) + 1) - 2) ^ 2)) geomProd := by
  have hm : Measurable (fun ω : ℕ → ℕ => ω i) := measurable_pi_apply i
  have hmap : Measure.map (fun ω : ℕ → ℕ => ω i) geomProd = geomPMF :=
    Measure.infinitePi_map_eval (fun _ => geomPMF) i
  have hint : Integrable (fun k : ℕ => (((k : ℝ) + 1) - 2) ^ 2) geomPMF :=
    integrable_geomPMF_of_summable summable_geomPMF_var_norm
  rw [← hmap] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable hm.aemeasurable).mp hint

lemma geomProd_integrable_centered_mul {i j : ℕ} (hij : i ≠ j) :
    Integrable (fun ω : ℕ → ℕ => ((((ω i : ℝ) + 1) - 2) * (((ω j : ℝ) + 1) - 2))) geomProd := by
  have hm : Measurable (fun ω : ℕ → ℕ => (ω i, ω j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hint1 : Integrable (fun k : ℕ => (((k : ℝ) + 1) - 2)) geomPMF :=
    integrable_geomPMF_of_summable summable_geomPMF_centered_norm
  have hint_prod : Integrable (fun p : ℕ × ℕ => (((p.1 : ℝ) + 1) - 2) * (((p.2 : ℝ) + 1) - 2))
      (geomPMF.prod geomPMF) := hint1.mul_prod hint1
  rw [← geomProd_map_pair hij] at hint_prod
  exact (integrable_map_measure hint_prod.aestronglyMeasurable hm.aemeasurable).mp hint_prod

lemma geomProd_integral_centered_mul {i j : ℕ} (hij : i ≠ j) :
    ∫ ω : ℕ → ℕ, ((((ω i : ℝ) + 1) - 2) * (((ω j : ℝ) + 1) - 2)) ∂geomProd = 0 := by
  have hm : Measurable (fun ω : ℕ → ℕ => (ω i, ω j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have h := integral_map (μ := geomProd) hm.aemeasurable
    (f := fun p : ℕ × ℕ => (((p.1 : ℝ) + 1) - 2) * (((p.2 : ℝ) + 1) - 2))
    (measurable_of_countable _).aestronglyMeasurable
  rw [geomProd_map_pair hij,
    integral_prod_mul (f := fun x : ℕ => ((x : ℝ) + 1) - 2) (g := fun y : ℕ => ((y : ℝ) + 1) - 2),
    geomPMF_centered_mean, mul_zero] at h
  exact h.symm

/-- Chebyshev tail bound on `geomProd` for the `r`-step gap sum. -/
theorem geomProd_chebyshev {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    geomProd {ω : ℕ → ℕ | (2 + δ) * (r : ℝ) < ∑ i : Fin r, ((ω i.val : ℝ) + 1)} ≤
      ENNReal.ofReal (2 / (δ ^ 2 * (r : ℝ))) := by
  let X : Fin r → (ℕ → ℕ) → ℝ := fun i ω => ((ω i.val : ℝ) + 1) - 2
  let S : (ℕ → ℕ) → ℝ := fun ω => ∑ i : Fin r, X i ω
  have hsq_expand : ∀ ω, (S ω) ^ 2 = ∑ i : Fin r, ∑ j : Fin r, X i ω * X j ω := by
    intro ω
    dsimp only [S]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hint_term : ∀ i j : Fin r, Integrable (fun ω => X i ω * X j ω) geomProd := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa only [X, ← sq] using geomProd_integrable_centered_sq i.val
    · exact geomProd_integrable_centered_mul (fun h => hij (Fin.ext h))
  have hint_sq : Integrable (fun ω => (S ω) ^ 2) geomProd := by
    simp_rw [hsq_expand]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_term i j
  have hvar : ∫ ω, (S ω) ^ 2 ∂geomProd = 2 * (r : ℝ) := by
    simp_rw [hsq_expand]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_term i j]
    have hinner : ∀ i : Fin r,
        ∫ ω, (∑ j : Fin r, X i ω * X j ω) ∂geomProd = 2 := by
      intro i
      rw [integral_finsetSum _ fun j _ => hint_term i j]
      have hsingle : ∀ j : Fin r, ∫ ω, X i ω * X j ω ∂geomProd = if j = i then 2 else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji
          rw [ite_eq_left rfl]
          simpa only [X, ← sq] using geomProd_integral_centered_sq j.val
        · rw [ite_eq_right hji]
          exact geomProd_integral_centered_mul (fun h => hji (Fin.ext h.symm))
      simp_rw [hsingle]
      simp
    simp_rw [hinner]
    simp [mul_comm]
  have hsub : {ω : ℕ → ℕ | (2 + δ) * (r : ℝ) < ∑ i : Fin r, ((ω i.val : ℝ) + 1)} ⊆
      {ω : ℕ → ℕ | (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2} := by
    intro ω hω
    change (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2
    have hS : δ * (r : ℝ) < S ω := by
      have hsum_eq : S ω = (∑ i : Fin r, ((ω i.val : ℝ) + 1)) - 2 * (r : ℝ) := by
        simp only [S, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_comm]
      linarith [show (2 + δ) * (r : ℝ) < ∑ i : Fin r, ((ω i.val : ℝ) + 1) from hω]
    have hpos : 0 ≤ δ * (r : ℝ) := by positivity
    nlinarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := geomProd)
    (f := fun ω => (S ω) ^ 2) (Filter.Eventually.of_forall fun ω => sq_nonneg (S ω))
    hint_sq ((δ * (r : ℝ)) ^ 2)
  rw [hvar] at hmarkov
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hreal_le : geomProd.real {ω : ℕ → ℕ | (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2} ≤
      2 / (δ ^ 2 * (r : ℝ)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < δ ^ 2 * (r : ℝ))]
    have h1 : (δ * (r : ℝ)) ^ 2 * geomProd.real {ω | (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2} ≤
        2 * (r : ℝ) := hmarkov
    have h2 : (r : ℝ) * (geomProd.real {ω | (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2} * (δ ^ 2 * (r : ℝ))) ≤
        (r : ℝ) * 2 := by linarith
    exact le_of_mul_le_mul_left h2 hr_pos
  calc
    geomProd {ω : ℕ → ℕ | (2 + δ) * (r : ℝ) < ∑ i : Fin r, ((ω i.val : ℝ) + 1)}
      ≤ geomProd {ω : ℕ → ℕ | (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal (geomProd.real {ω : ℕ → ℕ | (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top geomProd _)]
    _ ≤ ENNReal.ofReal (2 / (δ ^ 2 * (r : ℝ))) := ENNReal.ofReal_le_ofReal hreal_le

/-! ### Full-measure, Haar-null, low-dimension typical limit set `F(δ)` for odd `q ≥ 5` -/

lemma two_lt_log_div_log_two {q : ℕ} (hq5 : 5 ≤ q) :
    (2 : ℝ) < Real.log (q : ℝ) / Real.log 2 := by
  rw [lt_div_iff₀ log_two_pos]
  have h4 : 2 * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
    rw [Real.log_pow]
    ring
  rw [h4]
  apply Real.log_lt_log (by norm_num)
  have : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  linarith

/-- Quadratic subsequence of levels `r_n = (n + 1)^2` for Borel–Cantelli summability. -/
def bcLevel (n : ℕ) : ℕ := (n + 1) ^ 2

/-- Typical set at step `n` with threshold `M_n = ⌊(2 + δ) r_n⌋₊`. -/
def typicalEvent (q : ℕ) (δ : ℝ) (n : ℕ) : Set (ZAdic q) :=
  typicalSet q (bcLevel n) ⌊(2 + δ) * (bcLevel n : ℝ)⌋₊

/-- Eventually-typical limit set `F(δ) = ⋃ N, ⋂ n ≥ N, typicalEvent q δ n`. -/
def typicalLimit (q : ℕ) (δ : ℝ) : Set (ZAdic q) :=
  ⋃ N : ℕ, ⋂ n ≥ N, typicalEvent q δ n

lemma measurableSet_typicalEvent (q : ℕ) (δ : ℝ) (n : ℕ) :
    MeasurableSet (typicalEvent q δ n) :=
  measurableSet_typicalSet q (bcLevel n) ⌊(2 + δ) * (bcLevel n : ℝ)⌋₊

lemma measurableSet_typicalLimit (q : ℕ) (δ : ℝ) :
    MeasurableSet (typicalLimit q δ) :=
  MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_typicalEvent q δ _

lemma piInf_typicalLimit_eq_one (q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    piInf q (typicalLimit q δ) = 1 := by
  rw [← prob_compl_eq_zero_iff (measurableSet_typicalLimit q δ)]
  have hcompl : (typicalLimit q δ)ᶜ = limsup (fun n => (typicalEvent q δ n)ᶜ) atTop := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    unfold typicalLimit
    simp only [Set.compl_iUnion, Set.compl_iInter, Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
  rw [hcompl]
  refine MeasureTheory.measure_limsup_atTop_eq_zero ?_
  have hbound : ∀ n : ℕ,
      piInf q (typicalEvent q δ n)ᶜ ≤ ENNReal.ofReal (2 / (δ ^ 2 * (bcLevel n : ℝ))) := by
    intro n
    unfold piInf typicalEvent
    rw [Measure.map_apply (measurable_Phi q) (measurableSet_typicalSet _ _ _).compl]
    have hsub : Phi q ⁻¹' (typicalSet q (bcLevel n) ⌊(2 + δ) * (bcLevel n : ℝ)⌋₊)ᶜ ⊆
        {ω : ℕ → ℕ | (2 + δ) * (bcLevel n : ℝ) < ∑ i : Fin (bcLevel n), ((ω i.val : ℝ) + 1)} := by
      intro ω hω
      change (2 + δ) * (bcLevel n : ℝ) < ∑ i : Fin (bcLevel n), ((ω i.val : ℝ) + 1)
      by_contra hle
      push Not at hle
      have hnat_le : ∑ i : Fin (bcLevel n), (ω i.val + 1) ≤ ⌊(2 + δ) * (bcLevel n : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        push_cast
        exact hle
      exact hω (Phi_mem_typicalSet_of_sum_le q (bcLevel n) _ ω hnat_le)
    exact (measure_mono hsub).trans
      (geomProd_chebyshev (by unfold bcLevel; exact Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)) hδ)
  have hs_p : Summable (fun n : ℕ => 2 / (δ ^ 2 * (bcLevel n : ℝ))) := by
    have hp : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have hp1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hp
    convert hp1.mul_left (2 / δ ^ 2) using 1
    funext n
    unfold bcLevel
    push_cast
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  have htsum_ne : (∑' n : ℕ, ENNReal.ofReal (2 / (δ ^ 2 * (bcLevel n : ℝ)))) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold bcLevel; positivity) hs_p]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top htsum_ne (tsum_le_tsum hbound)

lemma two_rpow_lt_q {q : ℕ} (hq5 : 5 ≤ q) {δ : ℝ}
    (hδ_hi : δ < Real.log (q : ℝ) / Real.log 2 - 2) :
    (2 : ℝ) ^ (2 + δ) < (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlt : 2 + δ < Real.log (q : ℝ) / Real.log 2 := by linarith
  have hlog : (2 + δ) * Real.log 2 < Real.log (q : ℝ) := (lt_div_iff₀ log_two_pos).mp hlt
  have hrpow : Real.log ((2 : ℝ) ^ (2 + δ)) = (2 + δ) * Real.log 2 := by
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  rw [← hrpow] at hlog
  exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num) _) hq_pos).mp hlog

lemma haarZAdic_typicalLimit_eq_zero {q : ℕ} (hq5 : 5 ≤ q) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_hi : δ < Real.log (q : ℝ) / Real.log 2 - 2) :
    haarZAdic q (typicalLimit q δ) = 0 := by
  unfold typicalLimit
  refine measure_iUnion_null fun N => ?_
  set c : ℝ := (2 : ℝ) ^ (2 + δ) / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_lt_one : c < 1 := (div_lt_one hq_pos).mpr (two_rpow_lt_q hq5 hδ_hi)
  have hle_c : ∀ m : ℕ, N ≤ m →
      haarZAdic q (⋂ n ≥ N, typicalEvent q δ n) ≤ ENNReal.ofReal (c ^ m) := by
    intro m hm
    have hsub : (⋂ n ≥ N, typicalEvent q δ n) ⊆ typicalEvent q δ m :=
      Set.iInter₂_subset m hm
    refine (measure_mono hsub).trans ?_
    unfold typicalEvent
    refine (haarZAdic_typicalSet_le (by omega) _ _).trans ?_
    have hconv : (2 : ℝ≥0∞) ^ ⌊(2 + δ) * (bcLevel m : ℝ)⌋₊ *
        ((q : ℝ≥0∞)⁻¹) ^ (bcLevel m) =
        ENNReal.ofReal ((2 : ℝ) ^ ⌊(2 + δ) * (bcLevel m : ℝ)⌋₊ *
          ((q : ℝ)⁻¹) ^ (bcLevel m)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hq_pos]
      simp
    rw [hconv]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfloor : (⌊(2 + δ) * (bcLevel m : ℝ)⌋₊ : ℝ) ≤ (2 + δ) * (bcLevel m : ℝ) :=
      Nat.floor_le (by unfold bcLevel; positivity)
    have h2pow : (2 : ℝ) ^ ⌊(2 + δ) * (bcLevel m : ℝ)⌋₊ ≤
        (2 : ℝ) ^ ((2 + δ) * (bcLevel m : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor
    have hprod : (2 : ℝ) ^ ((2 + δ) * (bcLevel m : ℝ)) * ((q : ℝ)⁻¹) ^ (bcLevel m) =
        c ^ (bcLevel m) := by
      dsimp only [c]
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, ← mul_pow, div_eq_mul_inv]
    have hmlt : m ≤ bcLevel m := by
      unfold bcLevel
      nlinarith
    calc
      (2 : ℝ) ^ ⌊(2 + δ) * (bcLevel m : ℝ)⌋₊ * ((q : ℝ)⁻¹) ^ (bcLevel m)
        ≤ (2 : ℝ) ^ ((2 + δ) * (bcLevel m : ℝ)) * ((q : ℝ)⁻¹) ^ (bcLevel m) :=
          mul_le_mul_of_nonneg_right h2pow (by positivity)
      _ = c ^ (bcLevel m) := hprod
      _ ≤ c ^ m := pow_le_pow_of_le_one hc_nonneg (le_of_lt hc_lt_one) hmlt
  have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (c ^ m)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt_one)
  refine le_antisymm ?_ bot_le
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, hle_c⟩)

/-- **Theorem A1 (Part 1 — Mutual Singularity)**: For every odd `q ≥ 5` (prime or composite),
the projective stationary Syracuse measure `piInf q` is mutually singular with Haar measure
`haarZAdic q`. -/
theorem piInf_mutuallySingular_haar {q : ℕ} (_hq : Odd q) (hq5 : 5 ≤ q) :
    Measure.MutuallySingular (piInf q) (haarZAdic q) := by
  have hgt2 := two_lt_log_div_log_two hq5
  set δ := (Real.log (q : ℝ) / Real.log 2 - 2) / 2 with hδ_def
  have hδ_pos : 0 < δ := by rw [hδ_def]; linarith
  have hδ_hi : δ < Real.log (q : ℝ) / Real.log 2 - 2 := by rw [hδ_def]; linarith
  refine ⟨(typicalLimit q δ)ᶜ, (measurableSet_typicalLimit q δ).compl, ?_, ?_⟩
  · exact (prob_compl_eq_zero_iff (measurableSet_typicalLimit q δ)).mpr
      (piInf_typicalLimit_eq_one q hδ_pos)
  · rw [compl_compl]
    exact haarZAdic_typicalLimit_eq_zero hq5 hδ_pos hδ_hi

lemma dimH_typicalLimit_le {q : ℕ} (hq5 : 5 ≤ q) {δ : ℝ} (hδ_pos : 0 < δ) :
    dimH (typicalLimit q δ) ≤
      ENNReal.ofReal ((2 + δ) / (Real.log (q : ℝ) / Real.log 2)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have halpha_pos : 0 < Real.log (q : ℝ) / Real.log 2 := by
    linarith [two_lt_log_div_log_two hq5]
  have hd_nonneg : 0 ≤ (2 + δ) / (Real.log (q : ℝ) / Real.log 2) := by positivity
  let d : ℝ≥0 := ⟨(2 + δ) / (Real.log (q : ℝ) / Real.log 2), hd_nonneg⟩
  have hd_coe : (d : ℝ≥0∞) = ENNReal.ofReal ((2 + δ) / (Real.log (q : ℝ) / Real.log 2)) :=
    (ENNReal.ofReal_eq_coe_nnreal hd_nonneg).symm
  rw [← hd_coe]
  unfold typicalLimit
  rw [dimH_iUnion]
  refine iSup_le fun N => ?_
  refine dimH_le_of_hausdorffMeasure_ne_top ?_
  have hq_rpow_d : (q : ℝ) ^ (d : ℝ) = (2 : ℝ) ^ (2 + δ) := by
    have hlog : Real.log ((q : ℝ) ^ (d : ℝ)) = Real.log ((2 : ℝ) ^ (2 + δ)) := by
      rw [Real.log_rpow hq_pos, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      change (2 + δ) / (Real.log (q : ℝ) / Real.log 2) * Real.log (q : ℝ) = (2 + δ) * Real.log 2
      have hlogq : Real.log (q : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < q)))
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt log_two_pos
      field_simp [hlogq, hlog2]
    exact Real.log_injOn_pos (Real.rpow_pos_of_pos hq_pos _)
      (Real.rpow_pos_of_pos (by norm_num) _) hlog
  let ι : ℕ → Type := fun n =>
    ↥(typicalResidues q (bcLevel n) ⌊(2 + δ) * (bcLevel n : ℝ)⌋₊)
  let : ∀ n, Fintype (ι n) := fun n => Finset.fintypeCoeSort _
  let t : ∀ n : ℕ, ι n → Set (ZAdic q) := fun n i => cylinder q (bcLevel n) i.1
  let rad : ℕ → ℝ≥0∞ := fun n => ((q : ℝ≥0∞)⁻¹) ^ (bcLevel n)
  have hrad_tend : Tendsto rad atTop (𝓝 0) := by
    have hqinv_lt : (q : ℝ≥0∞)⁻¹ < 1 := by
      rw [ENNReal.inv_lt_one]
      exact_mod_cast (by omega : 1 < q)
    have hpow_tend : Tendsto (fun k : ℕ => ((q : ℝ≥0∞)⁻¹) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hqinv_lt
    have hbc_tend : Tendsto bcLevel atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b, fun n hn => ?_⟩
      unfold bcLevel
      nlinarith
    exact hpow_tend.comp hbc_tend
  have hμ_le : μH[(d : ℝ)] (⋂ n ≥ N, typicalEvent q δ n) ≤
      liminf (fun n => ∑ i : ι n, Metric.ediam (t n i) ^ (d : ℝ)) atTop := by
    refine Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) _ rad hrad_tend t ?_ ?_
    · exact Filter.Eventually.of_forall fun n i => ediam_cylinder_le (by omega) (bcLevel n) i.1
    · refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      refine (Set.iInter₂_subset n hn).trans ?_
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨a, ha, hxa⟩
      exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hxa⟩
  have hsum_le_one : ∀ n : ℕ, (∑ i : ι n, Metric.ediam (t n i) ^ (d : ℝ)) ≤ 1 := by
    intro n
    have hterm : ∀ i : ι n, Metric.ediam (t n i) ^ (d : ℝ) ≤ (rad n) ^ (d : ℝ) := fun i =>
      ENNReal.rpow_le_rpow (ediam_cylinder_le (by omega) (bcLevel n) i.1) (NNReal.coe_nonneg d)
    calc
      ∑ i : ι n, Metric.ediam (t n i) ^ (d : ℝ)
        ≤ ∑ _i : ι n, (rad n) ^ (d : ℝ) := Finset.sum_le_sum fun i _ => hterm i
      _ = (Fintype.card (ι n) : ℝ≥0∞) * (rad n) ^ (d : ℝ) := by simp
      _ ≤ (2 : ℝ≥0∞) ^ ⌊(2 + δ) * (bcLevel n : ℝ)⌋₊ * (rad n) ^ (d : ℝ) := by
          gcongr
          have hcard : Fintype.card (ι n) =
              (typicalResidues q (bcLevel n) ⌊(2 + δ) * (bcLevel n : ℝ)⌋₊).card :=
            Fintype.card_coe _
          rw [hcard]
          exact_mod_cast card_typicalResidues_le q (bcLevel n) _
      _ ≤ 1 := by
          have hrad_ofReal : (rad n) ^ (d : ℝ) =
              ENNReal.ofReal ((((q : ℝ)⁻¹) ^ (bcLevel n)) ^ (d : ℝ)) := by
            unfold rad
            rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
            congr 1
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hq_pos]
            simp
          have h2_ofReal : (2 : ℝ≥0∞) ^ ⌊(2 + δ) * (bcLevel n : ℝ)⌋₊ =
              ENNReal.ofReal ((2 : ℝ) ^ ⌊(2 + δ) * (bcLevel n : ℝ)⌋₊) := by
            rw [ENNReal.ofReal_pow (by positivity)]; simp
          rw [hrad_ofReal, h2_ofReal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have hfloor : (⌊(2 + δ) * (bcLevel n : ℝ)⌋₊ : ℝ) ≤ (2 + δ) * (bcLevel n : ℝ) :=
            Nat.floor_le (by unfold bcLevel; positivity)
          have h2le : (2 : ℝ) ^ ⌊(2 + δ) * (bcLevel n : ℝ)⌋₊ ≤
              (2 : ℝ) ^ ((2 + δ) * (bcLevel n : ℝ)) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor
          have hrad_eq : (((q : ℝ)⁻¹) ^ (bcLevel n)) ^ (d : ℝ) =
              ((2 : ℝ) ^ ((2 + δ) * (bcLevel n : ℝ)))⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
              Real.rpow_mul (by positivity), Real.inv_rpow (le_of_lt hq_pos), hq_rpow_d,
              Real.inv_rpow (by positivity), ← Real.rpow_mul (by norm_num)]
          rw [hrad_eq]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ ((2 + δ) * (bcLevel n : ℝ)) :=
            Real.rpow_pos_of_pos (by norm_num) _
          calc
            (2 : ℝ) ^ ⌊(2 + δ) * (bcLevel n : ℝ)⌋₊ * ((2 : ℝ) ^ ((2 + δ) * (bcLevel n : ℝ)))⁻¹
              ≤ (2 : ℝ) ^ ((2 + δ) * (bcLevel n : ℝ)) *
                  ((2 : ℝ) ^ ((2 + δ) * (bcLevel n : ℝ)))⁻¹ :=
                mul_le_mul_of_nonneg_right h2le (by positivity)
            _ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
  have hlim_le : liminf (fun n => ∑ i : ι n, Metric.ediam (t n i) ^ (d : ℝ)) atTop ≤ 1 :=
    Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hsum_le_one)
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (hμ_le.trans hlim_le)

/-- **Theorem A1 (Part 2 — Hausdorff Dimension Ceiling)**: For every odd `q ≥ 5`
(prime or composite), there exists a Borel set `S ⊆ ZAdic q` of full `piInf q` measure
and zero Haar measure whose Hausdorff dimension satisfies `dimH S ≤ 2 / log_2 q < 1`. -/
theorem exists_full_measure_dimH_le {q : ℕ} (_hq : Odd q) (hq5 : 5 ≤ q) :
    ∃ S : Set (ZAdic q), MeasurableSet S ∧ piInf q S = 1 ∧ haarZAdic q S = 0 ∧
      dimH S ≤ ENNReal.ofReal (2 / (Real.log (q : ℝ) / Real.log 2)) ∧ dimH S < 1 := by
  have hgt2 := two_lt_log_div_log_two hq5
  set α : ℝ := Real.log (q : ℝ) / Real.log 2
  have hα_pos : 0 < α := by linarith
  let δ : ℕ → ℝ := fun m => (α - 2) / ((m : ℝ) + 2)
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m => div_pos (by linarith) (by positivity)
  have hδ_hi : ∀ m : ℕ, δ m < α - 2 := fun m => by
    dsimp only [δ]
    rw [div_lt_iff₀ (by positivity)]
    have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  let S : Set (ZAdic q) := ⋂ m : ℕ, typicalLimit q (δ m)
  have hS_meas : MeasurableSet S := MeasurableSet.iInter fun m => measurableSet_typicalLimit q (δ m)
  have hS_pi : piInf q S = 1 := by
    rw [← prob_compl_eq_zero_iff hS_meas]
    have hcompl : Sᶜ = ⋃ m : ℕ, (typicalLimit q (δ m))ᶜ := by
      simp [S, Set.compl_iInter]
    rw [hcompl]
    exact measure_iUnion_null fun m =>
      (prob_compl_eq_zero_iff (measurableSet_typicalLimit q (δ m))).mpr
        (piInf_typicalLimit_eq_one q (hδ_pos m))
  have hS_haar : haarZAdic q S = 0 :=
    measure_mono_null (Set.iInter_subset _ 0)
      (haarZAdic_typicalLimit_eq_zero hq5 (hδ_pos 0) (hδ_hi 0))
  have hdim_le : dimH S ≤ ENNReal.ofReal (2 / α) := by
    have hle_m : ∀ m : ℕ, dimH S ≤ ENNReal.ofReal ((2 + δ m) / α) := fun m =>
      (dimH_mono (Set.iInter_subset _ m)).trans (dimH_typicalLimit_le hq5 (hδ_pos m))
    have htend_δ : Tendsto δ atTop (𝓝 0) := by
      dsimp only [δ]
      have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [div_eq_mul_inv, mul_zero] using h1.const_mul (α - 2)
    have htend_real : Tendsto (fun m : ℕ => (2 + δ m) / α) atTop (𝓝 (2 / α)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add htend_δ).div_const α
    have htend_enn : Tendsto (fun m : ℕ => ENNReal.ofReal ((2 + δ m) / α)) atTop
        (𝓝 (ENNReal.ofReal (2 / α))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
    exact ge_of_tendsto htend_enn (Filter.Eventually.of_forall hle_m)
  have hdim_lt : dimH S < 1 := by
    have hlt1 : 2 / α < 1 := (div_lt_one hα_pos).mpr hgt2
    have henn : ENNReal.ofReal (2 / α) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt1
    exact lt_of_le_of_lt hdim_le henn
  exact ⟨S, hS_meas, hS_pi, hS_haar, hdim_le, hdim_lt⟩

/-! ## 5. Explicit numeric Hausdorff-dimension ceilings for `q = 5` and `q = 7` -/

/-- Explicit upper bound at `q = 5`: `2 / log_2 5 < 0.86136`. -/
theorem dimH_bound_five : 2 / (Real.log 5 / Real.log 2) < 0.86136 := by
  have hlog5 : 0 < Real.log 5 / Real.log 2 := by
    linarith [two_lt_log_div_log_two (q := 5) (by omega)]
  rw [div_lt_iff₀ hlog5]
  have hrat : (339 / 146 : ℝ) < Real.log 5 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 146) log_two_pos]
    have h1 : (339 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (339 : ℕ)) := by
      rw [Real.log_pow]; ring
    have h2 : Real.log 5 * (146 : ℝ) = Real.log ((5 : ℝ) ^ (146 : ℕ)) := by
      rw [Real.log_pow]; ring
    rw [h1, h2]
    refine Real.log_lt_log (by positivity) ?_
    have hpow : (2 : ℝ) ^ (339 : ℕ) = ((2 : ℝ) ^ (113 : ℕ)) ^ (3 : ℕ) := by
      rw [← pow_mul]
    rw [hpow]
    norm_num
  nlinarith

/-- Explicit upper bound at `q = 7`: `2 / log_2 7 < 0.71242`. -/
theorem dimH_bound_seven : 2 / (Real.log 7 / Real.log 2) < 0.71242 := by
  have hlog7 : 0 < Real.log 7 / Real.log 2 := by
    linarith [two_lt_log_div_log_two (q := 7) (by omega)]
  rw [div_lt_iff₀ hlog7]
  have hrat : (306 / 109 : ℝ) < Real.log 7 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 109) log_two_pos]
    have h1 : (306 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (306 : ℕ)) := by
      rw [Real.log_pow]; ring
    have h2 : Real.log 7 * (109 : ℝ) = Real.log ((7 : ℝ) ^ (109 : ℕ)) := by
      rw [Real.log_pow]; ring
    rw [h1, h2]
    refine Real.log_lt_log (by positivity) ?_
    have hpow : (2 : ℝ) ^ (306 : ℕ) = ((2 : ℝ) ^ (153 : ℕ)) ^ (2 : ℕ) := by
      rw [← pow_mul]
    rw [hpow]
    norm_num
  nlinarith

end CollatzAnalytic
