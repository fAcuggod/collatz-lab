module

public import CollatzAnalytic.H013H010Unification
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

open Filter Topology Set

namespace CollatzAnalytic

/-!
# H015 Module 1: Universal `q > 4` Transcritical Bifurcation, Supercritical Tilt, and `q_2 = 3 + 2√2`

This module formalizes the exact analytic theory of the generalized Krasikov–Lagarias balance
function `phiBalance q lam = q * (lam - 1) / lam ^ (Real.log q / Real.log 2)` for all real `q > 4`:
* **`logPhi_strictConcaveOn`**, **`existsUnique_gammaCrit`**, **`phiBalance_gt_one_of_mem_Ioo`**,
  **`phiBalance_lt_one_of_mem_Ioo`**: strict concavity of `γ ↦ log Φ_q(2^γ)` on `(0, ∞)`, existence
  and uniqueness of the critical crossing `gammaCrit q ∈ (0, 1)`, critical eigenvalue
  `lamCrit q = 2 ^ gammaCrit q ∈ (1, 2)`, and critical tilt `rhoCrit q = 1 - 2 ^ (-gammaCrit q)`.
* **`phiBalance_eq_one_iff_renyiUb_eq_one`**: exact algebraic duality between the balance-function
  crossing `Φ_q(2^k) = 1` and the sub-unit Rényi crossing `log(2^k - 1) / ((k - 1) log q) = 1`.
* **`rhoCrit_mul_log_lt_log_two`**: universal supercritical tilt theorem `rhoCrit q * log q < log 2`
  for every real `q > 4`.
* **`gammaCrit_q2Threshold`**, **`rhoCrit_q2Threshold`**, **`alpha2_rhoCrit_eq_one_iff`**,
  **`alpha2_rhoCrit_gt_one_of_lt`**, **`alpha2_rhoCrit_lt_one_of_gt`**: exact closed-form diagonal
  `L^2` threshold `q2Threshold = 3 + 2√2`, with `q = 5` above `1` and `q = 7, 11` below `1`.
  Note: this characterizes the diagonal multiplier `α_2(q, ρ_crit(q))` only and does NOT claim
  finite `L^2` energy from the triangle bound.
-/

/-! ## 1. Log-balance function `logPhi` and strict concavity -/

/-- Logarithmic balance function `log Φ_q(2^γ) = log q + log (2^γ - 1) - γ log q`. -/
def logPhi (q γ : ℝ) : ℝ :=
  Real.log q + Real.log (2 ^ γ - 1) - γ * Real.log q

lemma two_rpow_gt_one {γ : ℝ} (hγ : 0 < γ) : (1 : ℝ) < (2 : ℝ) ^ γ := by
  simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hγ

lemma two_rpow_sub_one_pos {γ : ℝ} (hγ : 0 < γ) : (0 : ℝ) < (2 : ℝ) ^ γ - 1 := by
  linarith [two_rpow_gt_one hγ]

lemma two_rpow_log_div_log_two {q : ℝ} (hq : 0 < q) (γ : ℝ) :
    ((2 : ℝ) ^ γ) ^ (Real.log q / Real.log 2) = q ^ γ := by
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hq]
  congr 1
  have h2ne : Real.log 2 ≠ 0 := ne_of_gt log_two_pos
  field_simp [h2ne]

lemma phiBalance_two_rpow {q : ℝ} (hq : 0 < q) (γ : ℝ) :
    phiBalance q ((2 : ℝ) ^ γ) = q ^ (1 - γ) * ((2 : ℝ) ^ γ - 1) := by
  unfold phiBalance
  rw [two_rpow_log_div_log_two hq γ]
  rw [Real.rpow_sub hq, Real.rpow_one]
  ring

lemma phiBalance_two_rpow_pos {q : ℝ} (hq : 0 < q) {γ : ℝ} (hγ : 0 < γ) :
    0 < phiBalance q ((2 : ℝ) ^ γ) := by
  rw [phiBalance_two_rpow hq γ]
  exact mul_pos (Real.rpow_pos_of_pos hq _) (two_rpow_sub_one_pos hγ)

lemma log_phiBalance_two_rpow {q : ℝ} (hq : 0 < q) {γ : ℝ} (hγ : 0 < γ) :
    Real.log (phiBalance q ((2 : ℝ) ^ γ)) = logPhi q γ := by
  rw [phiBalance_two_rpow hq γ]
  have hq1 : 0 < q ^ (1 - γ) := Real.rpow_pos_of_pos hq _
  have h2 : 0 < (2 : ℝ) ^ γ - 1 := two_rpow_sub_one_pos hγ
  rw [Real.log_mul (ne_of_gt hq1) (ne_of_gt h2), Real.log_rpow hq]
  unfold logPhi
  ring

lemma phiBalance_two_rpow_eq_one_iff_logPhi {q : ℝ} (hq : 0 < q) {γ : ℝ} (hγ : 0 < γ) :
    phiBalance q ((2 : ℝ) ^ γ) = 1 ↔ logPhi q γ = 0 := by
  rw [← log_phiBalance_two_rpow hq hγ]
  have hpos := phiBalance_two_rpow_pos hq hγ
  constructor
  · intro h
    rw [h, Real.log_one]
  · intro h
    have hexp := congrArg Real.exp h
    rwa [Real.exp_log hpos, Real.exp_zero] at hexp

lemma phiBalance_two_rpow_eq_one_iff_pow {q : ℝ} (hq : 0 < q) (γ : ℝ) :
    phiBalance q ((2 : ℝ) ^ γ) = 1 ↔ (2 : ℝ) ^ γ - 1 = q ^ (γ - 1) := by
  rw [phiBalance_two_rpow hq γ]
  have hpos : 0 < q ^ (1 - γ) := Real.rpow_pos_of_pos hq _
  have hinv : (q ^ (1 - γ))⁻¹ = q ^ (γ - 1) := by
    rw [← Real.rpow_neg (le_of_lt hq)]
    congr 1
    ring
  constructor
  · intro h
    have := eq_inv_of_mul_eq_one_right h
    rwa [hinv] at this
  · intro h
    rw [h, ← hinv, mul_inv_cancel₀ (ne_of_gt hpos)]

lemma logPhi_one (q : ℝ) : logPhi q 1 = 0 := by
  unfold logPhi
  norm_num

lemma hasDerivAt_logPhi (q : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (logPhi q) (Real.log 2 * ((2 : ℝ) ^ γ / ((2 : ℝ) ^ γ - 1)) - Real.log q) γ := by
  have hpow : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t) ((2 : ℝ) ^ γ * Real.log 2) γ := by
    have h := (hasDerivAt_id' γ).const_rpow (a := (2 : ℝ)) (by norm_num)
    convert h using 1
    ring
  have hsub : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t - 1) ((2 : ℝ) ^ γ * Real.log 2) γ := by
    simpa using hpow.sub_const 1
  have hlog : HasDerivAt (fun t : ℝ => Real.log ((2 : ℝ) ^ t - 1))
      (((2 : ℝ) ^ γ * Real.log 2) / ((2 : ℝ) ^ γ - 1)) γ :=
    hsub.log (ne_of_gt (two_rpow_sub_one_pos hγ))
  have hlin : HasDerivAt (fun t : ℝ => t * Real.log q) (Real.log q) γ := by
    simpa using (hasDerivAt_id' γ).mul_const (Real.log q)
  have htot := (hlog.const_add (Real.log q)).fun_sub hlin
  unfold logPhi
  convert htot using 1
  ring

/-- `γ ↦ Real.log q + Real.log (2 ^ γ - 1) - γ * Real.log q` is strictly concave on `Ioi 0`
for every `q > 1`. -/
theorem logPhi_strictConcaveOn {q : ℝ} (_hq : 1 < q) :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ))
      (fun γ => Real.log q + Real.log ((2 : ℝ) ^ γ - 1) - γ * Real.log q) := by
  change StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (logPhi q)
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) ?_ ?_
  · exact fun γ hγ => (hasDerivAt_logPhi q hγ).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    rw [(hasDerivAt_logPhi q hx').deriv, (hasDerivAt_logPhi q hy').deriv]
    have hpow_lt : (2 : ℝ) ^ x < (2 : ℝ) ^ y :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hxy
    have hsub_x : 0 < (2 : ℝ) ^ x - 1 := two_rpow_sub_one_pos hx'
    have hsub_y : 0 < (2 : ℝ) ^ y - 1 := two_rpow_sub_one_pos hy'
    have hfrac_lt : (2 : ℝ) ^ y / ((2 : ℝ) ^ y - 1) < (2 : ℝ) ^ x / ((2 : ℝ) ^ x - 1) := by
      have h1 : (2 : ℝ) ^ y / ((2 : ℝ) ^ y - 1) = 1 + ((2 : ℝ) ^ y - 1)⁻¹ := by
        field_simp [ne_of_gt hsub_y]
        ring
      have h2 : (2 : ℝ) ^ x / ((2 : ℝ) ^ x - 1) = 1 + ((2 : ℝ) ^ x - 1)⁻¹ := by
        field_simp [ne_of_gt hsub_x]
        ring
      rw [h1, h2]
      have hinv : ((2 : ℝ) ^ y - 1)⁻¹ < ((2 : ℝ) ^ x - 1)⁻¹ :=
        inv_strictAnti₀ hsub_x (by linarith)
      linarith
    have hmul : Real.log 2 * ((2 : ℝ) ^ y / ((2 : ℝ) ^ y - 1)) <
        Real.log 2 * ((2 : ℝ) ^ x / ((2 : ℝ) ^ x - 1)) :=
      mul_lt_mul_of_pos_left hfrac_lt log_two_pos
    linarith

/-! ## 2. Universal `q > 4` transcritical bifurcation: `gammaCrit`, `lamCrit`, `rhoCrit` -/

lemma exists_mem_Ioo_logPhi_pos {q : ℝ} (hq : 4 < q) :
    ∃ γ₁ ∈ Set.Ioo (0 : ℝ) 1, 0 < logPhi q γ₁ := by
  have hd : HasDerivAt (logPhi q) (2 * Real.log 2 - Real.log q) 1 := by
    have h := hasDerivAt_logPhi q (by norm_num : (0 : ℝ) < 1)
    convert h using 1
    norm_num
    ring
  have hd_neg : 2 * Real.log 2 - Real.log q < 0 := by
    have h4 : 2 * Real.log 2 = Real.log 4 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    rw [h4]
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 4) hq
    linarith
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hev : ∀ᶠ t in 𝓝[≠] (1 : ℝ), slope (logPhi q) 1 t < 0 :=
    hd.eventually (Iio_mem_nhds hd_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ_pos, hδ⟩
  let γ₁ := 1 - min (1 / 2 : ℝ) (δ / 2)
  have hmin_pos : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (by linarith)
  have hγ₁_mem : γ₁ ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · have : min (1 / 2 : ℝ) (δ / 2) ≤ 1 / 2 := min_le_left _ _
      dsimp only [γ₁]
      linarith
    · dsimp only [γ₁]
      linarith
  have hdist : dist γ₁ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by dsimp only [γ₁]; linarith)]
    have : min (1 / 2 : ℝ) (δ / 2) ≤ δ / 2 := min_le_right _ _
    dsimp only [γ₁]
    linarith
  have hne : γ₁ ≠ 1 := ne_of_lt hγ₁_mem.2
  have hslope : slope (logPhi q) 1 γ₁ < 0 := hδ hdist hne
  rw [slope_def_field, logPhi_one, sub_zero] at hslope
  have hneg : γ₁ - 1 < 0 := by linarith [hγ₁_mem.2]
  have hpos : 0 < logPhi q γ₁ := by
    by_contra hle
    push Not at hle
    have : 0 ≤ logPhi q γ₁ / (γ₁ - 1) := div_nonneg_of_nonpos hle (le_of_lt hneg)
    linarith
  exact ⟨γ₁, hγ₁_mem, hpos⟩

lemma exists_mem_Ioo_logPhi_neg {q : ℝ} (hq : 4 < q) {γ₁ : ℝ} (hγ₁ : 0 < γ₁) :
    ∃ γ₀ ∈ Set.Ioo (0 : ℝ) γ₁, logPhi q γ₀ < 0 := by
  have hq_pos : 0 < q := by linarith
  have h1 : 1 < 1 + (2 * q)⁻¹ := by
    have : 0 < (2 * q)⁻¹ := by positivity
    linarith
  let a := Real.log (1 + (2 * q)⁻¹) / Real.log 2
  have ha_pos : 0 < a := div_pos (Real.log_pos h1) log_two_pos
  let γ₀ := min (γ₁ / 2) a
  have hγ₀_pos : 0 < γ₀ := lt_min (by linarith) ha_pos
  have hγ₀_lt : γ₀ < γ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨γ₀, ⟨hγ₀_pos, hγ₀_lt⟩, ?_⟩
  have hle_a : γ₀ ≤ a := min_le_right _ _
  have hpow_le : (2 : ℝ) ^ γ₀ ≤ (2 : ℝ) ^ a :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_a
  have hpow_a : (2 : ℝ) ^ a = 1 + (2 * q)⁻¹ := by
    dsimp only [a]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [mul_div_cancel₀ _ (ne_of_gt log_two_pos)]
    exact Real.exp_log (by linarith)
  have hsub_le : (2 : ℝ) ^ γ₀ - 1 ≤ (2 * q)⁻¹ := by linarith
  have hprod_lt : q * ((2 : ℝ) ^ γ₀ - 1) < 1 := by
    have hmul : q * ((2 : ℝ) ^ γ₀ - 1) ≤ q * (2 * q)⁻¹ :=
      mul_le_mul_of_nonneg_left hsub_le (le_of_lt hq_pos)
    have hq_cancel : q * (2 * q)⁻¹ = 1 / 2 := by
      field_simp [ne_of_gt hq_pos]
    linarith
  have hlog_neg : Real.log q + Real.log ((2 : ℝ) ^ γ₀ - 1) < 0 := by
    rw [← Real.log_mul (ne_of_gt hq_pos) (ne_of_gt (two_rpow_sub_one_pos hγ₀_pos))]
    exact Real.log_neg (mul_pos hq_pos (two_rpow_sub_one_pos hγ₀_pos)) hprod_lt
  have hq_log_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hγ_log_pos : 0 < γ₀ * Real.log q := mul_pos hγ₀_pos hq_log_pos
  unfold logPhi
  linarith

/-- **Theorem B1 (`existsUnique_gammaCrit`)**: For every real `q > 4`, there exists a unique
`γ ∈ (0, 1)` solving `phiBalance q (2 ^ γ) = 1` (equivalently `2 ^ γ - 1 = q ^ (γ - 1)`). -/
theorem existsUnique_gammaCrit {q : ℝ} (hq : 4 < q) :
    ∃! γ : ℝ, γ ∈ Set.Ioo (0 : ℝ) 1 ∧ phiBalance q ((2 : ℝ) ^ γ) = 1 := by
  have hq_pos : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  rcases exists_mem_Ioo_logPhi_pos hq with ⟨γ₁, hγ₁_mem, hγ₁_pos⟩
  rcases exists_mem_Ioo_logPhi_neg hq hγ₁_mem.1 with ⟨γ₀, hγ₀_mem, hγ₀_neg⟩
  have hcont : ContinuousOn (logPhi q) (Set.Icc γ₀ γ₁) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hγ₀_mem.1 hx.1
    exact (hasDerivAt_logPhi q hx_pos).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (logPhi q γ₀) (logPhi q γ₁) := ⟨le_of_lt hγ₀_neg, le_of_lt hγ₁_pos⟩
  rcases intermediate_value_Icc (le_of_lt hγ₀_mem.2) hcont h0_mem with ⟨γ, hγ_Icc, hγ_zero⟩
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hγ₀_mem.1 hγ_Icc.1, lt_of_le_of_lt hγ_Icc.2 hγ₁_mem.2⟩
  refine ⟨γ, ⟨hγ_mem, (phiBalance_two_rpow_eq_one_iff_logPhi hq_pos hγ_mem.1).mpr hγ_zero⟩, ?_⟩
  intro γ' ⟨hγ'_mem, hγ'_eq⟩
  have hγ'_zero : logPhi q γ' = 0 :=
    (phiBalance_two_rpow_eq_one_iff_logPhi hq_pos hγ'_mem.1).mp hγ'_eq
  have hconc : StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (logPhi q) := logPhi_strictConcaveOn hq1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `γ' < γ < 1`: `γ` is a strict convex combination of `γ'` and `1`
    set a := (1 - γ) / (1 - γ')
    set b := (γ - γ') / (1 - γ')
    have ha_pos : 0 < a := div_pos (by linarith [hγ_mem.2]) (by linarith [hγ'_mem.2])
    have hb_pos : 0 < b := div_pos (by linarith) (by linarith [hγ'_mem.2])
    have hab : a + b = 1 := by
      dsimp only [a, b]
      have hden : 1 - γ' ≠ 0 := by linarith [hγ'_mem.2]
      field_simp [hden]
      ring
    have hcomb : a • γ' + b • (1 : ℝ) = γ := by
      dsimp only [a, b]
      simp only [smul_eq_mul]
      have hden : 1 - γ' ≠ 0 := by linarith [hγ'_mem.2]
      field_simp [hden]
      ring
    have hstrict := hconc.2 hγ'_mem.1 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
      (ne_of_lt hγ'_mem.2) ha_pos hb_pos hab
    rw [hcomb, hγ_zero, hγ'_zero, logPhi_one] at hstrict
    simp at hstrict
  · -- `γ < γ' < 1`: `γ'` is a strict convex combination of `γ` and `1`
    set a := (1 - γ') / (1 - γ)
    set b := (γ' - γ) / (1 - γ)
    have ha_pos : 0 < a := div_pos (by linarith [hγ'_mem.2]) (by linarith [hγ_mem.2])
    have hb_pos : 0 < b := div_pos (by linarith) (by linarith [hγ_mem.2])
    have hab : a + b = 1 := by
      dsimp only [a, b]
      have hden : 1 - γ ≠ 0 := by linarith [hγ_mem.2]
      field_simp [hden]
      ring
    have hcomb : a • γ + b • (1 : ℝ) = γ' := by
      dsimp only [a, b]
      simp only [smul_eq_mul]
      have hden : 1 - γ ≠ 0 := by linarith [hγ_mem.2]
      field_simp [hden]
      ring
    have hstrict := hconc.2 hγ_mem.1 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
      (ne_of_lt hγ_mem.2) ha_pos hb_pos hab
    rw [hcomb, hγ'_zero, hγ_zero, logPhi_one] at hstrict
    simp at hstrict

/-- Unique critical exponent `γ_crit(q) ∈ (0, 1)` solving `Φ_q(2^γ) = 1` for `q > 4`. -/
def gammaCrit (q : ℝ) : ℝ :=
  if hq : 4 < q then Classical.choose (existsUnique_gammaCrit hq).exists else 0

/-- Critical Krasikov–Lagarias eigenvalue `λ_crit(q) = 2 ^ γ_crit(q) ∈ (1, 2)`. -/
def lamCrit (q : ℝ) : ℝ :=
  (2 : ℝ) ^ gammaCrit q

/-- Critical geometric tilt parameter `ρ_crit(q) = 1 - 2 ^ (-γ_crit(q)) ∈ (0, 1/2)`. -/
def rhoCrit (q : ℝ) : ℝ :=
  1 - (2 : ℝ) ^ (-gammaCrit q)

theorem gammaCrit_mem_Ioo {q : ℝ} (hq : 4 < q) : gammaCrit q ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold gammaCrit
  simp only [hq, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_gammaCrit hq).exists).1

theorem phiBalance_lamCrit {q : ℝ} (hq : 4 < q) : phiBalance q (lamCrit q) = 1 := by
  unfold lamCrit gammaCrit
  simp only [hq, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_gammaCrit hq).exists).2

theorem logPhi_gammaCrit {q : ℝ} (hq : 4 < q) : logPhi q (gammaCrit q) = 0 :=
  (phiBalance_two_rpow_eq_one_iff_logPhi (by linarith) (gammaCrit_mem_Ioo hq).1).mp
    (phiBalance_lamCrit hq)

theorem gammaCrit_pow_eq {q : ℝ} (hq : 4 < q) :
    (2 : ℝ) ^ gammaCrit q - 1 = q ^ (gammaCrit q - 1) :=
  (phiBalance_two_rpow_eq_one_iff_pow (by linarith) (gammaCrit q)).mp (phiBalance_lamCrit hq)

theorem gammaCrit_eq_of_mem_Ioo {q γ : ℝ} (hq : 4 < q)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hphi : phiBalance q ((2 : ℝ) ^ γ) = 1) :
    gammaCrit q = γ := by
  have hspec : gammaCrit q ∈ Set.Ioo (0 : ℝ) 1 ∧ phiBalance q ((2 : ℝ) ^ gammaCrit q) = 1 :=
    ⟨gammaCrit_mem_Ioo hq, phiBalance_lamCrit hq⟩
  exact ((existsUnique_gammaCrit hq).unique hspec ⟨hγ, hphi⟩)

theorem lamCrit_mem_Ioo {q : ℝ} (hq : 4 < q) : lamCrit q ∈ Set.Ioo (1 : ℝ) 2 := by
  rcases gammaCrit_mem_Ioo hq with ⟨h0, h1⟩
  unfold lamCrit
  constructor
  · exact two_rpow_gt_one h0
  · simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1

theorem rhoCrit_eq_one_sub_inv_lamCrit (q : ℝ) :
    rhoCrit q = 1 - (lamCrit q)⁻¹ := by
  unfold rhoCrit lamCrit
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

theorem one_sub_rhoCrit_eq_inv_lamCrit (q : ℝ) :
    1 - rhoCrit q = (lamCrit q)⁻¹ := by
  rw [rhoCrit_eq_one_sub_inv_lamCrit]
  ring

theorem rhoCrit_mem_Ioo {q : ℝ} (hq : 4 < q) : rhoCrit q ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  rcases lamCrit_mem_Ioo hq with ⟨h1, h2⟩
  rw [rhoCrit_eq_one_sub_inv_lamCrit]
  have hinv_lt1 : (lamCrit q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hinv_gt : (1 / 2 : ℝ) < (lamCrit q)⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (by linarith) h2
  exact ⟨by linarith, by linarith⟩

/-- Supercritical wall sign: `Φ_q(λ) > 1` strictly for all `λ ∈ (λ_crit(q), 2)`. -/
theorem phiBalance_gt_one_of_mem_Ioo {q lam : ℝ} (hq : 4 < q)
    (h1 : lamCrit q < lam) (h2 : lam < 2) : 1 < phiBalance q lam := by
  have hlam_pos : 0 < lam := by linarith [(lamCrit_mem_Ioo hq).1]
  let γ := Real.log lam / Real.log 2
  have h2pow : (2 : ℝ) ^ γ = lam := by
    dsimp only [γ]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [mul_div_cancel₀ _ (ne_of_gt log_two_pos)]
    exact Real.exp_log hlam_pos
  have hγ_gt : gammaCrit q < γ := by
    by_contra hle
    push Not at hle
    have : lam ≤ lamCrit q := by
      rw [← h2pow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    linarith
  have hγ_lt1 : γ < 1 := by
    dsimp only [γ]
    rw [div_lt_one log_two_pos]
    exact Real.log_lt_log hlam_pos h2
  have hgc := gammaCrit_mem_Ioo hq
  have hconc : StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (logPhi q) :=
    logPhi_strictConcaveOn (by linarith : (1 : ℝ) < q)
  set a := (1 - γ) / (1 - gammaCrit q)
  set b := (γ - gammaCrit q) / (1 - gammaCrit q)
  have ha_pos : 0 < a := div_pos (by linarith) (by linarith [hgc.2])
  have hb_pos : 0 < b := div_pos (by linarith) (by linarith [hgc.2])
  have hab : a + b = 1 := by
    dsimp only [a, b]
    have hden : 1 - gammaCrit q ≠ 0 := by linarith [hgc.2]
    field_simp [hden]
    ring
  have hcomb : a • gammaCrit q + b • (1 : ℝ) = γ := by
    dsimp only [a, b]
    simp only [smul_eq_mul]
    have hden : 1 - gammaCrit q ≠ 0 := by linarith [hgc.2]
    field_simp [hden]
    ring
  have hstrict := hconc.2 hgc.1 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (ne_of_lt hgc.2) ha_pos hb_pos hab
  rw [hcomb, logPhi_gammaCrit hq, logPhi_one] at hstrict
  simp only [smul_eq_mul, mul_zero, add_zero] at hstrict
  have hγ_pos : 0 < γ := hgc.1.trans hγ_gt
  rw [← log_phiBalance_two_rpow (by linarith) hγ_pos, h2pow] at hstrict
  have hphi_pos : 0 < phiBalance q lam := by
    rw [← h2pow]
    exact phiBalance_two_rpow_pos (by linarith) hγ_pos
  have hexp := Real.exp_lt_exp.mpr hstrict
  rwa [Real.exp_zero, Real.exp_log hphi_pos] at hexp

/-- Subcritical sign: `Φ_q(λ) < 1` strictly for all `λ ∈ (1, λ_crit(q))`. -/
theorem phiBalance_lt_one_of_mem_Ioo {q lam : ℝ} (hq : 4 < q)
    (h1 : 1 < lam) (h2 : lam < lamCrit q) : phiBalance q lam < 1 := by
  have hlam_pos : 0 < lam := by linarith
  let γ := Real.log lam / Real.log 2
  have h2pow : (2 : ℝ) ^ γ = lam := by
    dsimp only [γ]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [mul_div_cancel₀ _ (ne_of_gt log_two_pos)]
    exact Real.exp_log hlam_pos
  have hγ_pos : 0 < γ := div_pos (Real.log_pos h1) log_two_pos
  have hγ_lt : γ < gammaCrit q := by
    by_contra hge
    push Not at hge
    have : lamCrit q ≤ lam := by
      rw [← h2pow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hge
    linarith
  have hgc := gammaCrit_mem_Ioo hq
  have hconc : StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (logPhi q) :=
    logPhi_strictConcaveOn (by linarith : (1 : ℝ) < q)
  set a := (1 - gammaCrit q) / (1 - γ)
  set b := (gammaCrit q - γ) / (1 - γ)
  have ha_pos : 0 < a := div_pos (by linarith [hgc.2]) (by linarith [hgc.2])
  have hb_pos : 0 < b := div_pos (by linarith) (by linarith [hgc.2])
  have hab : a + b = 1 := by
    dsimp only [a, b]
    have hden : 1 - γ ≠ 0 := by linarith [hgc.2]
    field_simp [hden]
    ring
  have hcomb : a • γ + b • (1 : ℝ) = gammaCrit q := by
    dsimp only [a, b]
    simp only [smul_eq_mul]
    have hden : 1 - γ ≠ 0 := by linarith [hgc.2]
    field_simp [hden]
    ring
  have hstrict := hconc.2 hγ_pos (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by linarith [hgc.2]) ha_pos hb_pos hab
  rw [hcomb, logPhi_gammaCrit hq, logPhi_one] at hstrict
  simp only [smul_eq_mul, mul_zero, add_zero] at hstrict
  have hlog_neg : logPhi q γ < 0 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ a * logPhi q γ := mul_nonneg (le_of_lt ha_pos) hge
    linarith
  rw [← log_phiBalance_two_rpow (by linarith) hγ_pos, h2pow] at hlog_neg
  have hphi_pos : 0 < phiBalance q lam := by
    rw [← h2pow]
    exact phiBalance_two_rpow_pos (by linarith) hγ_pos
  have hexp := Real.exp_lt_exp.mpr hlog_neg
  rwa [Real.exp_zero, Real.exp_log hphi_pos] at hexp

/-! ## 3. Theorem B2 — Exact Rényi sub-unit crossing duality -/

/-- **Theorem B2 (`phiBalance_eq_one_iff_renyiUb_eq_one`)**: For every `q > 1` and `k ∈ (0, 1)`,
the balance crossing `Φ_q(2^k) = 1` is algebraically equivalent to the sub-unit Rényi crossing
`log (2^k - 1) / ((k - 1) * log q) = 1`. -/
theorem phiBalance_eq_one_iff_renyiUb_eq_one {q k : ℝ} (hq : 1 < q)
    (hk0 : 0 < k) (hk1 : k < 1) :
    phiBalance q ((2 : ℝ) ^ k) = 1 ↔
      Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log q) = 1 := by
  rw [phiBalance_two_rpow_eq_one_iff_logPhi (by linarith) hk0]
  have hq_log_pos : 0 < Real.log q := Real.log_pos hq
  have hden_ne : (k - 1) * Real.log q ≠ 0 :=
    mul_ne_zero (by linarith) (ne_of_gt hq_log_pos)
  rw [div_eq_one_iff_eq hden_ne]
  unfold logPhi
  constructor <;> intro h <;> linarith

theorem gammaCrit_renyiUb_eq_one {q : ℝ} (hq : 4 < q) :
    Real.log ((2 : ℝ) ^ gammaCrit q - 1) / ((gammaCrit q - 1) * Real.log q) = 1 := by
  have hgc := gammaCrit_mem_Ioo hq
  exact (phiBalance_eq_one_iff_renyiUb_eq_one (by linarith) hgc.1 hgc.2).mp
    (phiBalance_lamCrit hq)

/-! ## 4. Theorem B3 — Universal supercritical tilt `rhoCrit q * log q < log 2` -/

lemma hasDerivAt_tiltAux {t : ℝ} (ht : 1 < t) :
    HasDerivAt
      (fun x : ℝ => Real.log 2 - Real.log x + (1 - x⁻¹) * Real.log (x - 1))
      (Real.log (t - 1) / t ^ 2) t := by
  have ht_pos : 0 < t := by linarith
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht1_pos : 0 < t - 1 := by linarith
  have ht1_ne : t - 1 ≠ 0 := ne_of_gt ht1_pos
  have h1 : HasDerivAt (fun x : ℝ => Real.log 2 - Real.log x) (-t⁻¹) t := by
    simpa using (Real.hasDerivAt_log ht_ne).const_sub (Real.log 2)
  have hinv : HasDerivAt (fun x : ℝ => 1 - x⁻¹) ((t ^ 2)⁻¹) t := by
    simpa using (hasDerivAt_inv ht_ne).const_sub (1 : ℝ)
  have hlog1 : HasDerivAt (fun x : ℝ => Real.log (x - 1)) ((t - 1)⁻¹) t := by
    simpa using ((hasDerivAt_id t).sub_const 1).log ht1_ne
  have hprod := hinv.fun_mul hlog1
  have htot := h1.fun_add hprod
  convert htot using 1
  field_simp [ht_ne, ht1_ne]
  ring

/-- **Theorem B3 (`rhoCrit_mul_log_lt_log_two`)**: For every real `q > 4`, the critical tilt
satisfies `rhoCrit q * Real.log q < Real.log 2` strictly. -/
theorem rhoCrit_mul_log_lt_log_two {q : ℝ} (hq : 4 < q) :
    rhoCrit q * Real.log q < Real.log 2 := by
  set γ := gammaCrit q
  set u := lamCrit q
  have hgc : γ ∈ Set.Ioo (0 : ℝ) 1 := gammaCrit_mem_Ioo hq
  have hu : u ∈ Set.Ioo (1 : ℝ) 2 := lamCrit_mem_Ioo hq
  have hu_pos : 0 < u := by linarith [hu.1]
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have h1mγ_pos : 0 < 1 - γ := by linarith [hgc.2]
  -- From `logPhi q γ = 0`, `(1 - γ) * log q = - log (u - 1)`.
  have hlogq : (1 - γ) * Real.log q = -Real.log (u - 1) := by
    have h := logPhi_gammaCrit hq
    unfold logPhi at h
    change Real.log q + Real.log (u - 1) - γ * Real.log q = 0 at h
    linarith
  -- Also `(1 - γ) * log 2 = log 2 - log u`.
  have hlogu : Real.log u = γ * Real.log 2 := by
    dsimp only [u, lamCrit]
    exact Real.log_rpow (by norm_num : (0 : ℝ) < 2) γ
  have h1mγ_log2 : (1 - γ) * Real.log 2 = Real.log 2 - Real.log u := by
    rw [hlogu]
    ring
  -- Apply MVT on `[u, 2]` to `f(x) = log 2 - log x + (1 - x⁻¹) * log (x - 1)`.
  let f : ℝ → ℝ := fun x => Real.log 2 - Real.log x + (1 - x⁻¹) * Real.log (x - 1)
  have hf_cont : ContinuousOn f (Set.Icc u 2) := by
    intro x hx
    have hx1 : 1 < x := lt_of_lt_of_le hu.1 hx.1
    exact (hasDerivAt_tiltAux hx1).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo u 2) := by
    intro x hx
    exact (hasDerivAt_tiltAux (hu.1.trans hx.1)).differentiableAt.differentiableWithinAt
  rcases exists_deriv_eq_slope f hu.2 hf_cont hf_diff with ⟨c, hc_mem, hc_eq⟩
  have hc1 : 1 < c := hu.1.trans hc_mem.1
  have hc2 : c < 2 := hc_mem.2
  have hderiv_c : deriv f c = Real.log (c - 1) / c ^ 2 :=
    (hasDerivAt_tiltAux hc1).deriv
  have hderiv_neg : deriv f c < 0 := by
    rw [hderiv_c]
    exact div_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith)) (by positivity)
  have hf2 : f 2 = 0 := by
    dsimp only [f]
    norm_num
  have hfu_pos : 0 < f u := by
    rw [hf2, zero_sub] at hc_eq
    have hden_pos : 0 < 2 - u := by linarith [hu.2]
    have hdiv_neg : -f u / (2 - u) < 0 := by linarith
    have hnum_neg : -f u < 0 := by
      by_contra hge
      push Not at hge
      have := div_nonneg hge (le_of_lt hden_pos)
      linarith
    linarith
  -- Multiply desired inequality by `1 - γ > 0` and match `f u > 0`.
  have hmul_lt : (1 - γ) * (rhoCrit q * Real.log q) < (1 - γ) * Real.log 2 := by
    rw [show (1 - γ) * (rhoCrit q * Real.log q) = rhoCrit q * ((1 - γ) * Real.log q) by ring,
      hlogq, h1mγ_log2, rhoCrit_eq_one_sub_inv_lamCrit]
    change (1 - u⁻¹) * -Real.log (u - 1) < Real.log 2 - Real.log u
    dsimp only [f] at hfu_pos
    linarith
  exact lt_of_mul_lt_mul_left hmul_lt (le_of_lt h1mγ_pos)

/-! ## 5. Theorem B4 — Exact closed-form diagonal `L^2` threshold `q_2 = 3 + 2√2` -/

/-- Diagonal `L^2` shell multiplier `α_2(q, ρ) = q * ρ / (2 - ρ)`. -/
def alpha2 (q ρ : ℝ) : ℝ :=
  q * ρ / (2 - ρ)

/-- Exact closed-form diagonal `L^2` threshold `q_2 = 3 + 2√2`. -/
def q2Threshold : ℝ :=
  3 + 2 * Real.sqrt 2

lemma sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
  simpa using h

lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 4)
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact h

lemma five_lt_q2Threshold : (5 : ℝ) < q2Threshold := by
  unfold q2Threshold
  linarith [sqrt_two_gt_one]

lemma four_lt_q2Threshold : (4 : ℝ) < q2Threshold := by
  linarith [five_lt_q2Threshold]

lemma q2Threshold_lt_seven : q2Threshold < 7 := by
  unfold q2Threshold
  linarith [sqrt_two_lt_two]

lemma sqrt_q2Threshold : Real.sqrt q2Threshold = Real.sqrt 2 + 1 := by
  have hsq : (Real.sqrt 2 + 1) ^ 2 = q2Threshold := by
    unfold q2Threshold
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [← hsq, Real.sqrt_sq (by linarith [sqrt_two_gt_one])]

/-- Exact critical exponent at `q_2 = 3 + 2√2`: `gammaCrit q2Threshold = 1 / 2`. -/
theorem gammaCrit_q2Threshold : gammaCrit q2Threshold = 1 / 2 := by
  refine gammaCrit_eq_of_mem_Ioo four_lt_q2Threshold (by norm_num) ?_
  rw [phiBalance_two_rpow (by linarith [four_lt_q2Threshold])]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow q2Threshold, ← Real.sqrt_eq_rpow 2, sqrt_q2Threshold]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Exact critical tilt at `q_2 = 3 + 2√2`: `rhoCrit q2Threshold = 1 - (√2)⁻¹`. -/
theorem rhoCrit_q2Threshold : rhoCrit q2Threshold = 1 - (Real.sqrt 2)⁻¹ := by
  rw [rhoCrit_eq_one_sub_inv_lamCrit]
  unfold lamCrit
  rw [gammaCrit_q2Threshold, ← Real.sqrt_eq_rpow 2]

/-- Auxiliary function `h(γ) = -γ log(2^γ - 1) - (1 - γ) log(2^γ + 1)` governing `log α_2`. -/
def alpha2LogAux (γ : ℝ) : ℝ :=
  -γ * Real.log ((2 : ℝ) ^ γ - 1) - (1 - γ) * Real.log ((2 : ℝ) ^ γ + 1)

lemma alpha2LogAux_half : alpha2LogAux (1 / 2) = 0 := by
  unfold alpha2LogAux
  rw [← Real.sqrt_eq_rpow 2]
  have h1 : 0 < Real.sqrt 2 - 1 := by linarith [sqrt_two_gt_one]
  have h2 : 0 < Real.sqrt 2 + 1 := by linarith [sqrt_two_gt_one]
  have hprod : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsum : Real.log (Real.sqrt 2 - 1) + Real.log (Real.sqrt 2 + 1) = 0 := by
    rw [← Real.log_mul (ne_of_gt h1) (ne_of_gt h2), hprod, Real.log_one]
  linarith

lemma alpha2LogAux_one : alpha2LogAux 1 = 0 := by
  unfold alpha2LogAux
  norm_num

lemma hasDerivAt_alpha2LogAux {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt alpha2LogAux
      (-Real.log ((2 : ℝ) ^ γ - 1) + Real.log ((2 : ℝ) ^ γ + 1) -
        Real.log 2 * (2 : ℝ) ^ γ *
          (γ / ((2 : ℝ) ^ γ - 1) + (1 - γ) / ((2 : ℝ) ^ γ + 1))) γ := by
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
  have hsub_ne : (2 : ℝ) ^ γ - 1 ≠ 0 := ne_of_gt (two_rpow_sub_one_pos hγ)
  have hadd_ne : (2 : ℝ) ^ γ + 1 ≠ 0 := by linarith
  have hpow : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t) ((2 : ℝ) ^ γ * Real.log 2) γ := by
    have h := (hasDerivAt_id' γ).const_rpow (a := (2 : ℝ)) (by norm_num)
    convert h using 1
    ring
  have hlog_sub : HasDerivAt (fun t : ℝ => Real.log ((2 : ℝ) ^ t - 1))
      (((2 : ℝ) ^ γ * Real.log 2) / ((2 : ℝ) ^ γ - 1)) γ :=
    (hpow.sub_const 1).log hsub_ne
  have hlog_add : HasDerivAt (fun t : ℝ => Real.log ((2 : ℝ) ^ t + 1))
      (((2 : ℝ) ^ γ * Real.log 2) / ((2 : ℝ) ^ γ + 1)) γ :=
    (hpow.add_const 1).log hadd_ne
  have hneg_id : HasDerivAt (fun t : ℝ => -t) (-1) γ :=
    (hasDerivAt_id' γ).fun_neg
  have hterm1 : HasDerivAt (fun t : ℝ => -t * Real.log ((2 : ℝ) ^ t - 1))
      ((-1) * Real.log ((2 : ℝ) ^ γ - 1) +
        (-γ) * (((2 : ℝ) ^ γ * Real.log 2) / ((2 : ℝ) ^ γ - 1))) γ :=
    hneg_id.fun_mul hlog_sub
  have h1mt : HasDerivAt (fun t : ℝ => 1 - t) (-1) γ := by
    simpa using (hasDerivAt_id' γ).const_sub (1 : ℝ)
  have hterm2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log ((2 : ℝ) ^ t + 1))
      ((-1) * Real.log ((2 : ℝ) ^ γ + 1) +
        (1 - γ) * (((2 : ℝ) ^ γ * Real.log 2) / ((2 : ℝ) ^ γ + 1))) γ :=
    h1mt.fun_mul hlog_add
  have htot := hterm1.fun_sub hterm2
  unfold alpha2LogAux
  convert htot using 1
  ring

lemma hasDerivAt_alpha2LogAux_deriv {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt
      (fun t : ℝ =>
        -Real.log ((2 : ℝ) ^ t - 1) + Real.log ((2 : ℝ) ^ t + 1) -
          Real.log 2 * (2 : ℝ) ^ t *
            (t / ((2 : ℝ) ^ t - 1) + (1 - t) / ((2 : ℝ) ^ t + 1)))
      (Real.log 2 * (2 : ℝ) ^ γ *
        (-2 / ((2 : ℝ) ^ γ - 1) + 2 / ((2 : ℝ) ^ γ + 1) +
          Real.log ((2 : ℝ) ^ γ) / ((2 : ℝ) ^ γ - 1) ^ 2 -
          (Real.log 2 - Real.log ((2 : ℝ) ^ γ)) / ((2 : ℝ) ^ γ + 1) ^ 2)) γ := by
  set u := (2 : ℝ) ^ γ
  set L := Real.log 2
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) γ
  have hsub_ne : u - 1 ≠ 0 := ne_of_gt (two_rpow_sub_one_pos hγ)
  have hadd_ne : u + 1 ≠ 0 := by linarith
  have hpow : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ t) (u * L) γ := by
    have h := (hasDerivAt_id' γ).const_rpow (a := (2 : ℝ)) (by norm_num)
    convert h using 1
    change u * L = L * 1 * u
    ring
  have hlog_sub : HasDerivAt (fun t : ℝ => Real.log ((2 : ℝ) ^ t - 1)) ((u * L) / (u - 1)) γ :=
    (hpow.sub_const 1).log hsub_ne
  have hlog_add : HasDerivAt (fun t : ℝ => Real.log ((2 : ℝ) ^ t + 1)) ((u * L) / (u + 1)) γ :=
    (hpow.add_const 1).log hadd_ne
  have hq1 : HasDerivAt (fun t : ℝ => t / ((2 : ℝ) ^ t - 1))
      ((1 * (u - 1) - γ * (u * L)) / (u - 1) ^ 2) γ :=
    (hasDerivAt_id γ).fun_div (hpow.sub_const 1) hsub_ne
  have h1mt : HasDerivAt (fun t : ℝ => 1 - t) (-1) γ := by
    simpa using (hasDerivAt_id γ).const_sub (1 : ℝ)
  have hq2 : HasDerivAt (fun t : ℝ => (1 - t) / ((2 : ℝ) ^ t + 1))
      (((-1) * (u + 1) - (1 - γ) * (u * L)) / (u + 1) ^ 2) γ :=
    h1mt.fun_div (hpow.add_const 1) hadd_ne
  have hpref : HasDerivAt (fun t : ℝ => L * (2 : ℝ) ^ t) (L * (u * L)) γ :=
    hpow.const_mul L
  have hprod := hpref.fun_mul (hq1.fun_add hq2)
  have htot := (hlog_sub.fun_neg.fun_add hlog_add).fun_sub hprod
  convert htot using 1
  have hlogu : Real.log u = γ * L := Real.log_rpow (by norm_num : (0 : ℝ) < 2) γ
  rw [hlogu]
  change L * u * (-2 / (u - 1) + 2 / (u + 1) + γ * L / (u - 1) ^ 2 - (L - γ * L) / (u + 1) ^ 2) =
    -(u * L / (u - 1)) + u * L / (u + 1) -
      (L * (u * L) * (γ / (u - 1) + (1 - γ) / (u + 1)) +
        L * u * ((1 * (u - 1) - γ * (u * L)) / (u - 1) ^ 2 +
          ((-1) * (u + 1) - (1 - γ) * (u * L)) / (u + 1) ^ 2))
  field_simp [hsub_ne, hadd_ne]
  ring

lemma alpha2LogAux_strictConcaveOn :
    StrictConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) alpha2LogAux := by
  let g' : ℝ → ℝ := fun t =>
    -Real.log ((2 : ℝ) ^ t - 1) + Real.log ((2 : ℝ) ^ t + 1) -
      Real.log 2 * (2 : ℝ) ^ t *
        (t / ((2 : ℝ) ^ t - 1) + (1 - t) / ((2 : ℝ) ^ t + 1))
  have hderiv_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv alpha2LogAux x = g' x :=
    fun x hx => (hasDerivAt_alpha2LogAux hx.1).deriv
  have hanti : StrictAntiOn g' (Set.Ioo (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
    · exact fun x hx => (hasDerivAt_alpha2LogAux_deriv hx.1).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(hasDerivAt_alpha2LogAux_deriv hx.1).deriv]
      set u := (2 : ℝ) ^ x
      have hu1 : 1 < u := two_rpow_gt_one hx.1
      have hu2 : u < 2 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hx.2
      have hsub_pos : 0 < u - 1 := by linarith
      have hadd_pos : 0 < u + 1 := by linarith
      have hlogu_lt : Real.log u < u - 1 :=
        Real.log_lt_sub_one_of_pos (by linarith) (ne_of_gt hu1)
      have hterm_log : Real.log u / (u - 1) ^ 2 < 1 / (u - 1) := by
        rw [div_lt_div_iff₀ (sq_pos_of_pos hsub_pos) hsub_pos]
        nlinarith
      have hterm_rem : 0 < (Real.log 2 - Real.log u) / (u + 1) ^ 2 := by
        have hlt : Real.log u < Real.log 2 := Real.log_lt_log (by linarith) hu2
        exact div_pos (by linarith) (sq_pos_of_pos hadd_pos)
      have hbr_neg : -2 / (u - 1) + 2 / (u + 1) + Real.log u / (u - 1) ^ 2 -
          (Real.log 2 - Real.log u) / (u + 1) ^ 2 < 0 := by
        have hcomb : -1 / (u - 1) + 2 / (u + 1) < 0 := by
          have h : -1 / (u - 1) + 2 / (u + 1) = (u - 3) / ((u - 1) * (u + 1)) := by
            field_simp [ne_of_gt hsub_pos, ne_of_gt hadd_pos]
            ring
          rw [h]
          exact div_neg_of_neg_of_pos (by linarith) (mul_pos hsub_pos hadd_pos)
        have hsplit : -2 / (u - 1) + 1 / (u - 1) = -1 / (u - 1) := by ring
        linarith
      exact mul_neg_of_pos_of_neg (mul_pos log_two_pos (by linarith)) hbr_neg
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioc 0 1) ?_ ?_
  · exact fun x hx => (hasDerivAt_alpha2LogAux hx.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    intro x hx y hy hxy
    rw [hderiv_eq x hx, hderiv_eq y hy]
    exact hanti hx hy hxy

lemma log_alpha2_rhoCrit_eq {q : ℝ} (hq : 4 < q) :
    (1 - gammaCrit q) * Real.log (alpha2 q (rhoCrit q)) = alpha2LogAux (gammaCrit q) := by
  set γ := gammaCrit q
  set u := lamCrit q
  have hgc := gammaCrit_mem_Ioo hq
  have hu := lamCrit_mem_Ioo hq
  have hu_pos : 0 < u := by linarith [hu.1]
  have hu1_pos : 0 < u - 1 := by linarith [hu.1]
  have hu_add_pos : 0 < u + 1 := by linarith [hu.1]
  have hq_pos : 0 < q := by linarith
  have hα_eq : alpha2 q (rhoCrit q) = q * (u - 1) / (u + 1) := by
    unfold alpha2
    rw [rhoCrit_eq_one_sub_inv_lamCrit]
    change q * (1 - u⁻¹) / (2 - (1 - u⁻¹)) = q * (u - 1) / (u + 1)
    have hne1 : u ≠ 0 := ne_of_gt hu_pos
    have hne2 : 2 - (1 - u⁻¹) ≠ 0 := by
      have : 0 < u⁻¹ := inv_pos.mpr hu_pos
      linarith
    have hne3 : u + 1 ≠ 0 := ne_of_gt hu_add_pos
    rw [div_eq_div_iff hne2 hne3]
    field_simp [hne1]
    ring
  rw [hα_eq, Real.log_div (ne_of_gt (mul_pos hq_pos hu1_pos)) (ne_of_gt hu_add_pos),
    Real.log_mul (ne_of_gt hq_pos) (ne_of_gt hu1_pos)]
  have hlogq : (1 - γ) * Real.log q = -Real.log (u - 1) := by
    have h := logPhi_gammaCrit hq
    unfold logPhi at h
    change Real.log q + Real.log (u - 1) - γ * Real.log q = 0 at h
    linarith
  unfold alpha2LogAux
  change (1 - γ) * (Real.log q + Real.log (u - 1) - Real.log (u + 1)) =
    -γ * Real.log (u - 1) - (1 - γ) * Real.log (u + 1)
  linarith

lemma gammaCrit_strictAnti {q₁ q₂ : ℝ} (hq₁ : 4 < q₁) (hlt : q₁ < q₂) :
    gammaCrit q₂ < gammaCrit q₁ := by
  have hq₂ : 4 < q₂ := by linarith
  have hgc1 := gammaCrit_mem_Ioo hq₁
  have hlog_lt : Real.log q₁ < Real.log q₂ := Real.log_lt_log (by linarith) hlt
  have hpos : 0 < logPhi q₂ (gammaCrit q₁) := by
    have h0 := logPhi_gammaCrit hq₁
    unfold logPhi at h0 ⊢
    have h1m : 0 < 1 - gammaCrit q₁ := by linarith [hgc1.2]
    nlinarith
  have hphi_gt : 1 < phiBalance q₂ (lamCrit q₁) := by
    have hlog := log_phiBalance_two_rpow (q := q₂) (by linarith) hgc1.1
    change Real.log (phiBalance q₂ (lamCrit q₁)) = logPhi q₂ (gammaCrit q₁) at hlog
    rw [← hlog] at hpos
    have hphipos : 0 < phiBalance q₂ (lamCrit q₁) :=
      phiBalance_two_rpow_pos (by linarith) hgc1.1
    have hexp := Real.exp_lt_exp.mpr hpos
    rwa [Real.exp_zero, Real.exp_log hphipos] at hexp
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt'
  · have : lamCrit q₁ = lamCrit q₂ := by unfold lamCrit; rw [heq]
    rw [this, phiBalance_lamCrit hq₂] at hphi_gt
    linarith
  · have hlam_lt : lamCrit q₁ < lamCrit q₂ :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt'
    have hlt1 := phiBalance_lt_one_of_mem_Ioo hq₂ (lamCrit_mem_Ioo hq₁).1 hlam_lt
    linarith

lemma alpha2_rhoCrit_pos {q : ℝ} (hq : 4 < q) : 0 < alpha2 q (rhoCrit q) := by
  unfold alpha2
  rcases rhoCrit_mem_Ioo hq with ⟨h0, hhalf⟩
  exact div_pos (mul_pos (by linarith) h0) (by linarith)

/-- On `(4, q_2)`, the diagonal `L^2` multiplier satisfies `α_2(q, ρ_crit(q)) > 1`. -/
theorem alpha2_rhoCrit_gt_one_of_lt {q : ℝ} (hq4 : 4 < q) (hq2 : q < q2Threshold) :
    1 < alpha2 q (rhoCrit q) := by
  have hγ_gt : (1 / 2 : ℝ) < gammaCrit q := by
    rw [← gammaCrit_q2Threshold]
    exact gammaCrit_strictAnti hq4 hq2
  have hgc := gammaCrit_mem_Ioo hq4
  set γ := gammaCrit q
  set a := 2 * (1 - γ)
  set b := 2 * γ - 1
  have ha_pos : 0 < a := by linarith [hgc.2]
  have hb_pos : 0 < b := by linarith
  have hab : a + b = 1 := by ring
  have hcomb : a • (1 / 2 : ℝ) + b • (1 : ℝ) = γ := by
    simp only [smul_eq_mul, a, b]
    ring
  have hstrict := alpha2LogAux_strictConcaveOn.2
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioc 0 1)
    (by norm_num : (1 : ℝ) ∈ Set.Ioc 0 1)
    (by norm_num) ha_pos hb_pos hab
  rw [hcomb, alpha2LogAux_half, alpha2LogAux_one] at hstrict
  simp only [smul_eq_mul, mul_zero, add_zero] at hstrict
  rw [← log_alpha2_rhoCrit_eq hq4] at hstrict
  have h1m_pos : 0 < 1 - γ := by linarith [hgc.2]
  have hlog_pos : 0 < Real.log (alpha2 q (rhoCrit q)) := by
    by_contra hle
    push Not at hle
    have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1m_pos) hle
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog_pos
  rwa [Real.exp_zero, Real.exp_log (alpha2_rhoCrit_pos hq4)] at hexp

/-- On `(q_2, ∞)`, the diagonal `L^2` multiplier satisfies `α_2(q, ρ_crit(q)) < 1`. -/
theorem alpha2_rhoCrit_lt_one_of_gt {q : ℝ} (hq2 : q2Threshold < q) :
    alpha2 q (rhoCrit q) < 1 := by
  have hq4 : 4 < q := four_lt_q2Threshold.trans hq2
  have hγ_lt : gammaCrit q < 1 / 2 := by
    rw [← gammaCrit_q2Threshold]
    exact gammaCrit_strictAnti four_lt_q2Threshold hq2
  have hgc := gammaCrit_mem_Ioo hq4
  set γ := gammaCrit q
  set a := (1 / 2 : ℝ) / (1 - γ)
  set b := (1 / 2 - γ) / (1 - γ)
  have h1m_pos : 0 < 1 - γ := by linarith [hgc.2]
  have ha_pos : 0 < a := div_pos (by norm_num) h1m_pos
  have hb_pos : 0 < b := div_pos (by linarith) h1m_pos
  have hab : a + b = 1 := by
    dsimp only [a, b]
    field_simp [ne_of_gt h1m_pos]
    ring
  have hcomb : a • γ + b • (1 : ℝ) = 1 / 2 := by
    dsimp only [a, b]
    simp only [smul_eq_mul]
    field_simp [ne_of_gt h1m_pos]
    ring
  have hstrict := alpha2LogAux_strictConcaveOn.2
    ⟨hgc.1, le_of_lt hgc.2⟩
    (by norm_num : (1 : ℝ) ∈ Set.Ioc 0 1)
    (ne_of_lt hgc.2) ha_pos hb_pos hab
  rw [hcomb, alpha2LogAux_half, alpha2LogAux_one] at hstrict
  simp only [smul_eq_mul, mul_zero, add_zero] at hstrict
  have haux_neg : alpha2LogAux γ < 0 := by
    by_contra hge
    push Not at hge
    have := mul_nonneg (le_of_lt ha_pos) hge
    linarith
  rw [← log_alpha2_rhoCrit_eq hq4] at haux_neg
  have hlog_neg : Real.log (alpha2 q (rhoCrit q)) < 0 := by
    by_contra hge
    push Not at hge
    have := mul_nonneg (le_of_lt h1m_pos) hge
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog_neg
  rwa [Real.exp_zero, Real.exp_log (alpha2_rhoCrit_pos hq4)] at hexp

theorem alpha2_rhoCrit_q2Threshold : alpha2 q2Threshold (rhoCrit q2Threshold) = 1 := by
  have h := log_alpha2_rhoCrit_eq four_lt_q2Threshold
  rw [gammaCrit_q2Threshold, alpha2LogAux_half] at h
  have hlog : Real.log (alpha2 q2Threshold (rhoCrit q2Threshold)) = 0 := by linarith
  have hexp := congrArg Real.exp hlog
  rwa [Real.exp_zero, Real.exp_log (alpha2_rhoCrit_pos four_lt_q2Threshold)] at hexp

/-- **Theorem B4 (`alpha2_rhoCrit_eq_one_iff`)**: For real `q > 4`,
`α_2(q, ρ_crit(q)) = 1 ↔ q = 3 + 2√2`. -/
theorem alpha2_rhoCrit_eq_one_iff {q : ℝ} (hq : 4 < q) :
    alpha2 q (rhoCrit q) = 1 ↔ q = q2Threshold := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [alpha2_rhoCrit_gt_one_of_lt hq hlt]
    · linarith [alpha2_rhoCrit_lt_one_of_gt hgt]
  · intro rfl
    exact alpha2_rhoCrit_q2Threshold

/-- Prime `q = 5` sits strictly below `q_2 = 3 + 2√2`, giving `α_2(5, ρ_crit(5)) > 1`. -/
theorem alpha2_rhoCrit_five_gt_one : 1 < alpha2 5 (rhoCrit 5) :=
  alpha2_rhoCrit_gt_one_of_lt (by norm_num) five_lt_q2Threshold

/-- Prime `q = 7` sits strictly above `q_2 = 3 + 2√2`, giving `α_2(7, ρ_crit(7)) < 1`. -/
theorem alpha2_rhoCrit_seven_lt_one : alpha2 7 (rhoCrit 7) < 1 :=
  alpha2_rhoCrit_lt_one_of_gt q2Threshold_lt_seven

/-- Prime `q = 11` sits strictly above `q_2 = 3 + 2√2`, giving `α_2(11, ρ_crit(11)) < 1`. -/
theorem alpha2_rhoCrit_eleven_lt_one : alpha2 11 (rhoCrit 11) < 1 :=
  alpha2_rhoCrit_lt_one_of_gt (by linarith [q2Threshold_lt_seven])

end CollatzAnalytic
