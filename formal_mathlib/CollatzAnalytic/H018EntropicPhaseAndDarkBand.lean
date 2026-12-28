module

public import CollatzAnalytic.H014ZAdicCore
public import CollatzAnalytic.H014ProjectiveSingularity
public import CollatzAnalytic.H015BifurcationAndTiltedDual
public import CollatzAnalytic.H015PrimeKLHierarchy
public import CollatzAnalytic.H016GoldenBridgeAndBarrier
public import CollatzAnalytic.H017SpineSpreadingAndCoreWitness
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# H018 (Module 1) — Universal Entropic Phase Diagram, Dark-Band Singularity & Concrete-Kernel Vise

This module establishes the first three formal pillars (`D1`, `D2`, `D3`) of Hypothesis `H018`
(100% Rumbo B continuation toward unconditional `lim_{k → ∞} λ_k(q) = λ_crit(q)` for odd
non-Wieferich primes `q ≥ 5`):

1. **Pillar D1 (Universal 4-Threshold Entropic Phase Diagram, `∀ q : ℝ, 4 < q`):**
   - `geomEntropy ρ := -log ρ - ((1 - ρ) / ρ) * log (1 - ρ)` is strictly antitone on `(0, 1)`
     with exact derivative `log (1 - ρ) / ρ^2 < 0` and satisfies `geomEntropy ρ < log 2 / ρ`
     for all `ρ ∈ (0, 1) \ {1 / 2}` (strict positivity of `geomKLHalf ρ = D_KL(Geom(ρ) || Geom(1/2))`).
   - Exact 3-line algebraic identity `rhoCrit_mul_geomEntropy_sub_log`:
     `rhoCrit q * (geomEntropy (rhoCrit q) - log q) = gammaCrit q * (log 2 - rhoCrit q * log q) > 0`.
   - Strict universal 4-threshold chain `four_threshold_chain`:
     `1 / q < rhoCrit q < rhoH q < log 2 / log q < 1 / 2` for every real `q > 4`,
     plus asymptotic entropy excess `geomEntropy (rhoCrit q) - log q → 1` as `q → ∞`.
2. **Pillar D2 (Tilted Projective Measure, Dark-Band Singularity & Unconditional No-Go):**
   - Generalizes `H014`'s `geomPMF`, `geomProd`, and `piInf` to arbitrary `ρ ∈ (0, 1)` on the same
     ultrametric ring `ZAdic q` and map `Phi q`.
   - Proves via a 3-line Markov prefix-cardinality bound (zero Stirling) that for every odd `q ≥ 5`
     and every `ρ ∈ (0, 1)` with `geomEntropy ρ < log q` (including the entire nonempty dark band
     `(rhoH q, log 2 / log q)` where `ρ * log q < log 2` holds), `piInfTilted q ρ ⊥ haarZAdic q`
     and `∃ S` of full measure with `dimH S ≤ geomEntropy ρ / log q < 1`.
   - Proves the exact marginal bridge `piFinTilted_eq_piTilted` / `piFinTilted_resQ_eq_rhoTilted`
     to `H015`'s `piTilted` and `H016`'s `tiltedDensity_q` for non-Wieferich primes `q ≥ 5`, and
     deduces unconditional dark-band refutations of both projective fine-scale `L¹` mixing
     (`HasProjectiveL1MixingQ`) and `CoreWitnessQ`.
3. **Pillar D3 (Exact `ConcreteKernel` `D_KL`-Vise Obstruction):**
   - Proves that El Jaouhari's tilted interval-counting kernel bound
     `concreteKernelBound q ρ B d m A = B * (2ρ)^d (2(1-ρ))^(A-d) + q^(d+m) ρ^d (1-ρ)^(A-d)`
     multiplied by ANY sub-exponential mixing envelope `E(m)` (`-log (E m) / m → 0`, including
     both polynomial `C / (m + 1)^p` and quasi-polynomial `C * exp(-c * (log (m + 2))^2)`)
     diverges to `+∞` for every `q ≥ 5`, every `ρ ∈ (0, 1/2)`, and every schedule `(d_N, m_N) → ∞`
     with balanced `A_N / d_N → 1 / ρ`.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory

namespace CollatzAnalytic

open ZAdic

/-! ## Pillar D1 — Universal 4-Threshold Entropic Phase Diagram (`q > 4`) -/

/-- Shannon entropy `H(Geom(ρ)) = -log ρ - ((1 - ρ) / ρ) log (1 - ρ)` of the geometric law
supported on `{1, 2, 3, ...}` with `P(a) = ρ (1 - ρ)^(a - 1)`. -/
def geomEntropy (ρ : ℝ) : ℝ :=
  -Real.log ρ - ((1 - ρ) / ρ) * Real.log (1 - ρ)

/-- Binary Shannon entropy `h₂(ρ) = -ρ log ρ - (1 - ρ) log (1 - ρ)`. -/
def binaryEntropy (ρ : ℝ) : ℝ :=
  -ρ * Real.log ρ - (1 - ρ) * Real.log (1 - ρ)

/-- Exact KL divergence `D_KL(Geom(ρ) || Geom(1/2)) = (log 2) / ρ - H(Geom(ρ))`. -/
def geomKLHalf (ρ : ℝ) : ℝ :=
  Real.log 2 / ρ - geomEntropy ρ

lemma rho_mul_geomEntropy {ρ : ℝ} (hρ : ρ ≠ 0) :
    ρ * geomEntropy ρ = binaryEntropy ρ := by
  unfold geomEntropy binaryEntropy
  field_simp [hρ]

lemma geomEntropy_half : geomEntropy (1 / 2 : ℝ) = 2 * Real.log 2 := by
  unfold geomEntropy
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : ((1 / 2 : ℝ) / (1 / 2 : ℝ)) = 1 := by norm_num
  rw [h1, h2, one_mul, one_div, Real.log_inv]
  ring

lemma binaryEntropy_half : binaryEntropy (1 / 2 : ℝ) = Real.log 2 := by
  rw [← rho_mul_geomEntropy (by norm_num : (1 / 2 : ℝ) ≠ 0), geomEntropy_half]
  ring

lemma hasDerivAt_binaryEntropy {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt binaryEntropy (Real.log ((1 - ρ) / ρ)) ρ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => -x * Real.log x) (-Real.log ρ - 1) ρ := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) ρ := (hasDerivAt_id ρ).neg
    have hlog : HasDerivAt Real.log ρ⁻¹ ρ := Real.hasDerivAt_log hρ0.ne'
    convert hneg.mul hlog using 1
    field_simp [hρ0.ne']
    ring
  have hd2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
      (-Real.log (1 - ρ) - 1) ρ := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) ρ := by
      simpa using (hasDerivAt_id ρ).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - ρ)⁻¹ * (-1)) ρ :=
      (Real.hasDerivAt_log h1ρ.ne').comp ρ hsub
    convert hsub.mul hlog using 1
    field_simp [h1ρ.ne']
    ring
  have hsub_all : HasDerivAt (fun x : ℝ => -x * Real.log x - (1 - x) * Real.log (1 - x))
      ((-Real.log ρ - 1) - (-Real.log (1 - ρ) - 1)) ρ := hd1.sub hd2
  have hval : (-Real.log ρ - 1) - (-Real.log (1 - ρ) - 1) = Real.log ((1 - ρ) / ρ) := by
    rw [Real.log_div h1ρ.ne' hρ0.ne']
    ring
  rw [hval] at hsub_all
  exact hsub_all

lemma binaryEntropy_strictMonoOn_left :
    StrictMonoOn binaryEntropy (Set.Ioc (0 : ℝ) (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / 2)) ?_ ?_
  · intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := by linarith [hx.2]
    exact (hasDerivAt_binaryEntropy hx0 hx1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := by linarith [hx.2]
    rw [(hasDerivAt_binaryEntropy hx0 hx1).deriv]
    refine Real.log_pos ?_
    rw [one_lt_div hx0]
    linarith [hx.2]

lemma binaryEntropy_strictAntiOn_right :
    StrictAntiOn binaryEntropy (Set.Ico (1 / 2 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico (1 / 2) 1) ?_ ?_
  · intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : x < 1 := hx.2
    exact (hasDerivAt_binaryEntropy hx0 hx1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : x < 1 := hx.2
    rw [(hasDerivAt_binaryEntropy hx0 hx1).deriv]
    refine Real.log_neg (div_pos (by linarith) hx0) ?_
    rw [div_lt_one hx0]
    linarith [hx.1]

/-- For every `ρ ∈ (0, 1) \ {1 / 2}`, binary entropy is strictly less than `log 2`. -/
theorem binaryEntropy_lt_log_two {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hne : ρ ≠ 1 / 2) :
    binaryEntropy ρ < Real.log 2 := by
  rw [← binaryEntropy_half]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact binaryEntropy_strictMonoOn_left ⟨hρ0, le_of_lt hlt⟩ ⟨by norm_num, le_rfl⟩ hlt
  · exact binaryEntropy_strictAntiOn_right ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hgt, hρ1⟩ hgt

/-- For every `ρ ∈ (0, 1) \ {1 / 2}`, `H(Geom(ρ)) < (log 2) / ρ`, i.e.,
`D_KL(Geom(ρ) || Geom(1 / 2)) > 0`. -/
theorem geomEntropy_lt_log_two_div {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hne : ρ ≠ 1 / 2) :
    geomEntropy ρ < Real.log 2 / ρ := by
  rw [lt_div_iff₀ hρ0, mul_comm, rho_mul_geomEntropy hρ0.ne']
  exact binaryEntropy_lt_log_two hρ0 hρ1 hne

theorem geomKLHalf_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hne : ρ ≠ 1 / 2) :
    0 < geomKLHalf ρ := by
  unfold geomKLHalf
  linarith [geomEntropy_lt_log_two_div hρ0 hρ1 hne]

/-- Exact derivative of geometric Shannon entropy: `d/dρ H(Geom(ρ)) = log (1 - ρ) / ρ^2 < 0`. -/
theorem hasDerivAt_geomEntropy {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt geomEntropy (Real.log (1 - ρ) / ρ ^ 2) ρ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hsub1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) ρ := by
    simpa using (hasDerivAt_id ρ).const_sub (1 : ℝ)
  have hd1 : HasDerivAt (fun x : ℝ => -Real.log x) (-ρ⁻¹) ρ :=
    (Real.hasDerivAt_log hρ0.ne').neg
  have hq : HasDerivAt (fun x : ℝ => (1 - x) / x) (-1 / ρ ^ 2) ρ := by
    have h := hsub1.div (hasDerivAt_id ρ) hρ0.ne'
    have hfn : (fun x : ℝ => 1 - x) / id = fun x : ℝ => (1 - x) / x := rfl
    have hval : ((-1) * id ρ - (1 - ρ) * 1) / id ρ ^ 2 = -1 / ρ ^ 2 := by simp; ring
    rw [hfn, hval] at h
    exact h
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - ρ)⁻¹) ρ := by
    have h := (Real.hasDerivAt_log h1ρ.ne').comp ρ hsub1
    have hval : (1 - ρ)⁻¹ * (-1) = -(1 - ρ)⁻¹ := by ring
    rwa [hval] at h
  have hd2 : HasDerivAt (fun x : ℝ => ((1 - x) / x) * Real.log (1 - x))
      ((-1 / ρ ^ 2) * Real.log (1 - ρ) + ((1 - ρ) / ρ) * (-(1 - ρ)⁻¹)) ρ :=
    hq.mul hlog
  have hall : HasDerivAt (fun x : ℝ => -Real.log x - ((1 - x) / x) * Real.log (1 - x))
      ((-ρ⁻¹) - ((-1 / ρ ^ 2) * Real.log (1 - ρ) + ((1 - ρ) / ρ) * (-(1 - ρ)⁻¹))) ρ :=
    hd1.sub hd2
  have hval : (-ρ⁻¹) - ((-1 / ρ ^ 2) * Real.log (1 - ρ) + ((1 - ρ) / ρ) * (-(1 - ρ)⁻¹)) =
      Real.log (1 - ρ) / ρ ^ 2 := by
    field_simp [hρ0.ne', h1ρ.ne']
    ring
  rw [hval] at hall
  exact hall

theorem geomEntropy_continuousOn : ContinuousOn geomEntropy (Set.Ioo (0 : ℝ) 1) := fun _ hρ =>
  (hasDerivAt_geomEntropy hρ.1 hρ.2).continuousAt.continuousWithinAt

theorem geomEntropy_strictAntiOn : StrictAntiOn geomEntropy (Set.Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) geomEntropy_continuousOn ?_
  intro x hx
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_geomEntropy hx.1 hx.2).deriv]
  exact div_neg_of_neg_of_pos (Real.log_neg (by linarith [hx.2]) (by linarith [hx.1]))
    (sq_pos_of_pos hx.1)

lemma geomEntropy_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < geomEntropy ρ := by
  unfold geomEntropy
  have h1 : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have h2 : Real.log (1 - ρ) < 0 := Real.log_neg (by linarith) (by linarith)
  have h3 : 0 < (1 - ρ) / ρ := div_pos (by linarith) hρ0
  nlinarith

/-- Entropy blow-up at the zero-tilt boundary: `H(Geom(ρ)) → +∞` as `ρ → 0⁺`. -/
theorem tendsto_geomEntropy_nhdsGT_zero :
    Tendsto geomEntropy (𝓝[>] (0 : ℝ)) atTop := by
  have hlog : Tendsto (fun ρ : ℝ => -Real.log ρ) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_ hlog
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
  unfold geomEntropy
  have h1 : Real.log (1 - ρ) ≤ 0 := Real.log_nonpos (by linarith [hρ.2]) (by linarith [hρ.1])
  have h2 : 0 ≤ (1 - ρ) / ρ := div_nonneg (by linarith [hρ.2]) hρ.1.le
  nlinarith

/-- **Exact 3-line algebraic identity (`rhoCrit_mul_geomEntropy_sub_log`):**
At the critical KL tilt `ρ_crit(q) = 1 - λ_crit(q)⁻¹` for any real `q > 4`,
`ρ_crit(q) * (H(Geom(ρ_crit(q))) - log q) = γ_crit(q) * (log 2 - ρ_crit(q) * log q)`. -/
theorem rhoCrit_mul_geomEntropy_sub_log {q : ℝ} (hq : 4 < q) :
    rhoCrit q * (geomEntropy (rhoCrit q) - Real.log q) =
      gammaCrit q * (Real.log 2 - rhoCrit q * Real.log q) := by
  have hρ := rhoCrit_mem_Ioo hq
  have hγ := gammaCrit_mem_Ioo hq
  have hq0 : 0 < q := by linarith
  have hpow := gammaCrit_pow_eq hq
  have h1sub : 1 - rhoCrit q = (2 : ℝ) ^ (-gammaCrit q) := by
    unfold rhoCrit; ring
  have hlog_1sub : Real.log (1 - rhoCrit q) = -gammaCrit q * Real.log 2 := by
    rw [h1sub, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hrho_eq : rhoCrit q = q ^ (gammaCrit q - 1) * (2 : ℝ) ^ (-gammaCrit q) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ gammaCrit q := Real.rpow_pos_of_pos (by norm_num) _
    have hneg : (2 : ℝ) ^ (-gammaCrit q) = ((2 : ℝ) ^ gammaCrit q)⁻¹ := Real.rpow_neg (by norm_num) _
    unfold rhoCrit
    rw [hneg, ← hpow]
    field_simp [h2pos.ne']
  have hlog_rho : Real.log (rhoCrit q) =
      (gammaCrit q - 1) * Real.log q - gammaCrit q * Real.log 2 := by
    rw [hrho_eq, Real.log_mul (Real.rpow_pos_of_pos hq0 _).ne'
      (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow hq0, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [mul_sub, rho_mul_geomEntropy hρ.1.ne']
  unfold binaryEntropy
  rw [hlog_rho, hlog_1sub]
  ring

/-- Universal entropy supercriticality at `ρ_crit(q)` for every real `q > 4`. -/
theorem log_lt_geomEntropy_rhoCrit {q : ℝ} (hq : 4 < q) :
    Real.log q < geomEntropy (rhoCrit q) := by
  have hρ := rhoCrit_mem_Ioo hq
  have hγ := gammaCrit_mem_Ioo hq
  have hdrift : rhoCrit q * Real.log q < Real.log 2 := rhoCrit_mul_log_lt_log_two hq
  have hprod : 0 < rhoCrit q * (geomEntropy (rhoCrit q) - Real.log q) := by
    rw [rhoCrit_mul_geomEntropy_sub_log hq]
    exact mul_pos hγ.1 (by linarith)
  have hsub : 0 < geomEntropy (rhoCrit q) - Real.log q :=
    pos_of_mul_pos_right hprod hρ.1.le
  linarith

/-- Existence and uniqueness of the Shannon-entropy threshold `ρ_H(q) ∈ (0, 1/2)` satisfying
`H(Geom(ρ_H(q))) = log q` for every real `q > 4`. -/
theorem existsUnique_rhoH {q : ℝ} (hq : 4 < q) :
    ∃! ρ ∈ Set.Ioo (0 : ℝ) (1 / 2), geomEntropy ρ = Real.log q := by
  have hρc := rhoCrit_mem_Ioo hq
  have hhi : Real.log q < geomEntropy (rhoCrit q) := log_lt_geomEntropy_rhoCrit hq
  have hlo : geomEntropy (1 / 2 : ℝ) < Real.log q := by
    rw [geomEntropy_half]
    have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; ring
    rw [h4]
    exact Real.log_lt_log (by norm_num) hq
  have hcont : ContinuousOn (fun ρ => -geomEntropy ρ) (Set.Icc (rhoCrit q) (1 / 2)) := by
    refine (geomEntropy_continuousOn.mono ?_).neg
    intro x hx
    exact ⟨lt_of_lt_of_le hρc.1 hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  have hmem : -Real.log q ∈ Set.Icc (-geomEntropy (rhoCrit q)) (-geomEntropy (1 / 2)) :=
    ⟨by linarith, by linarith⟩
  rcases intermediate_value_Icc hρc.2.le hcont hmem with ⟨ρ, hρ_Icc, hρ_eq⟩
  have heq : geomEntropy ρ = Real.log q := by linarith
  have hρ_gt : rhoCrit q < ρ := by
    by_contra hle
    have hEq : ρ = rhoCrit q := le_antisymm (not_lt.mp hle) hρ_Icc.1
    rw [hEq] at heq; linarith
  have hρ_lt : ρ < 1 / 2 := by
    by_contra hge
    have hEq : ρ = 1 / 2 := le_antisymm hρ_Icc.2 (not_lt.mp hge)
    rw [hEq] at heq; linarith
  refine ⟨ρ, ⟨⟨lt_trans hρc.1 hρ_gt, hρ_lt⟩, heq⟩, ?_⟩
  intro ρ' hρ'
  have h1 : ρ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρ'.1.1, lt_trans hρ'.1.2 (by norm_num)⟩
  have h2 : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hρc.1 hρ_gt, lt_trans hρ_lt (by norm_num)⟩
  exact geomEntropy_strictAntiOn.injOn h1 h2 (hρ'.2.trans heq.symm)

/-- The unique Shannon-entropy threshold `ρ_H(q) ∈ (0, 1/2)` with `H(Geom(ρ_H(q))) = log q`
for `q > 4` (defaulting to `1 / 2` for `q ≤ 4`). -/
def rhoH (q : ℝ) : ℝ :=
  if hq : 4 < q then Classical.choose (existsUnique_rhoH hq).exists else 1 / 2

theorem rhoH_mem_Ioo {q : ℝ} (hq : 4 < q) : rhoH q ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  unfold rhoH
  simp only [hq, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_rhoH hq).exists).1

theorem geomEntropy_rhoH {q : ℝ} (hq : 4 < q) : geomEntropy (rhoH q) = Real.log q := by
  unfold rhoH
  simp only [hq, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_rhoH hq).exists).2

theorem geomEntropy_lt_log_of_gt_rhoH {q ρ : ℝ} (hq : 4 < q) (hρ : rhoH q < ρ) (hρ1 : ρ < 1) :
    geomEntropy ρ < Real.log q := by
  have hrH := rhoH_mem_Ioo hq
  rw [← geomEntropy_rhoH hq]
  exact geomEntropy_strictAntiOn ⟨hrH.1, lt_trans hrH.2 (by norm_num)⟩
    ⟨lt_trans hrH.1 hρ, hρ1⟩ hρ

theorem log_lt_geomEntropy_of_lt_rhoH {q ρ : ℝ} (hq : 4 < q) (hρ0 : 0 < ρ) (hρ : ρ < rhoH q) :
    Real.log q < geomEntropy ρ := by
  have hrH := rhoH_mem_Ioo hq
  rw [← geomEntropy_rhoH hq]
  exact geomEntropy_strictAntiOn ⟨hρ0, lt_trans hρ (lt_trans hrH.2 (by norm_num))⟩
    ⟨hrH.1, lt_trans hrH.2 (by norm_num)⟩ hρ

/-- **Pillar D1 Main Theorem (`four_threshold_chain`):**
For every real `q > 4`, the four tilted Syracuse thresholds satisfy the strict universal chain
`1 / q < ρ_crit(q) < ρ_H(q) < (log 2) / (log q) < 1 / 2`.
In particular, the dark band `(ρ_H(q), (log 2) / (log q))` is nonempty for every `q > 4`, while
every KL tilt `λ ∈ (1, λ_crit(q)]` lies strictly in the entropy-supercritical regime `ρ < ρ_H(q)`. -/
theorem four_threshold_chain {q : ℝ} (hq : 4 < q) :
    1 / q < rhoCrit q ∧
    rhoCrit q < rhoH q ∧
    rhoH q < Real.log 2 / Real.log q ∧
    Real.log 2 / Real.log q < 1 / 2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hρc := rhoCrit_mem_Ioo hq
  have hrH := rhoH_mem_Ioo hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `1 / q < rhoCrit q` from `H017` `q_div_pred_lt_lamCrit`
    have hlam := q_div_pred_lt_lamCrit hq
    have hlam_pos : 0 < lamCrit q := lt_trans zero_lt_one (lamCrit_mem_Ioo hq).1
    have hqm1 : 0 < q - 1 := by linarith
    have hinv : (lamCrit q)⁻¹ < (q - 1) / q := by
      have h := inv_strictAnti₀ (div_pos hq0 hqm1) hlam
      simpa [inv_div] using h
    rw [rhoCrit_eq_one_sub_inv_lamCrit]
    have : 1 - (q - 1) / q = 1 / q := by field_simp [hq0.ne']; ring
    linarith
  · -- `rhoCrit q < rhoH q` from `log q < H(Geom(rhoCrit q))` and strict antitonicity
    by_contra hle
    have hge : rhoH q ≤ rhoCrit q := not_lt.mp hle
    rcases eq_or_lt_of_le hge with heq | hlt
    · have := geomEntropy_rhoH hq
      rw [heq] at this
      linarith [log_lt_geomEntropy_rhoCrit hq]
    · linarith [geomEntropy_lt_log_of_gt_rhoH hq hlt (lt_trans hρc.2 (by norm_num)),
        log_lt_geomEntropy_rhoCrit hq]
  · -- `rhoH q < log 2 / log q` from `H(Geom(rhoH q)) < log 2 / rhoH q`
    have hlt := geomEntropy_lt_log_two_div hrH.1 (lt_trans hrH.2 (by norm_num)) hrH.2.ne
    rw [geomEntropy_rhoH hq] at hlt
    have hmul : Real.log q * rhoH q < Real.log 2 := (lt_div_iff₀ hrH.1).mp hlt
    rw [lt_div_iff₀ hlogq, mul_comm]
    exact hmul
  · -- `log 2 / log q < 1 / 2` from `4 < q`
    rw [div_lt_div_iff₀ hlogq (by norm_num : (0 : ℝ) < 2)]
    have h4 : Real.log 2 * 2 = Real.log 4 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; ring
    rw [h4, one_mul]
    exact Real.log_lt_log (by norm_num) hq

/-- `gammaCrit q → 0` as `q → ∞`. -/
lemma tendsto_gammaCrit_atTop_zero :
    Tendsto gammaCrit atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h2δ : 0 < (2 : ℝ) ^ δ - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ0
    linarith
  set Q0 : ℝ := max 5 (((2 : ℝ) ^ δ - 1) ^ (-(1 - δ)⁻¹) + 1)
  refine ⟨Q0, fun q hq => ?_⟩
  have hq4 : 4 < q := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hq)
  have hγ := gammaCrit_mem_Ioo hq4
  have hq_big : ((2 : ℝ) ^ δ - 1) ^ (-(1 - δ)⁻¹) < q := by
    have : ((2 : ℝ) ^ δ - 1) ^ (-(1 - δ)⁻¹) + 1 ≤ q := le_trans (le_max_right _ _) hq
    linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hphi_gt : 1 < phiBalance q ((2 : ℝ) ^ δ) := by
    have hq_pos : 0 < q := by linarith
    have hpow_pos : 0 < ((2 : ℝ) ^ δ - 1) ^ (-(1 - δ)⁻¹) := Real.rpow_pos_of_pos h2δ _
    have h1 := Real.rpow_lt_rpow hpow_pos.le hq_big h1δ
    rw [← Real.rpow_mul h2δ.le, neg_mul, inv_mul_cancel₀ h1δ.ne', Real.rpow_neg_one] at h1
    rw [phiBalance_two_rpow hq_pos δ]
    have := (inv_lt_iff_one_lt_mul₀ h2δ).mp h1
    linarith
  have hγ_lt : gammaCrit q < δ := by
    by_contra hge
    have hδ_le : δ ≤ gammaCrit q := not_lt.mp hge
    rcases eq_or_lt_of_le hδ_le with heq | hlt
    · have hEq : phiBalance q ((2 : ℝ) ^ δ) = 1 := by
        rw [heq]; exact phiBalance_lamCrit hq4
      linarith
    · have hlt1 := phiBalance_lt_one_of_mem_Ioo hq4
        (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hδ0)
        (by unfold lamCrit; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt)
      linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hγ.1]
  exact lt_of_lt_of_le hγ_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)).le

/-- `y * log y → 0` as `y → 0⁺`, deduced in 3 lines from `log x / x → 0` as `x → ∞`. -/
lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun y : ℝ => y * Real.log y) (𝓝[>] 0) (𝓝 0) := by
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hinv_top : Tendsto (fun y : ℝ => y⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hcomp := (hlog_div.comp hinv_top).neg
  rw [neg_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  dsimp only [Function.comp_apply]
  rw [Real.log_inv, div_inv_eq_mul]
  ring

/-- **Asymptotic entropy excess (`tendsto_geomEntropy_rhoCrit_sub_log`):**
`H(Geom(ρ_crit(q))) - log q → 1` as `q → ∞`. -/
theorem tendsto_geomEntropy_rhoCrit_sub_log :
    Tendsto (fun q : ℝ => geomEntropy (rhoCrit q) - Real.log q) atTop (𝓝 1) := by
  have hγ_tend : Tendsto gammaCrit atTop (𝓝 0) := tendsto_gammaCrit_atTop_zero
  -- Rewrite `H(ρ_crit) - log q = (γ log 2) / (1 - 2^(-γ)) - γ log q` for `q > 4`.
  have heq : ∀ᶠ q : ℝ in atTop,
      geomEntropy (rhoCrit q) - Real.log q =
        (gammaCrit q * Real.log 2) / (1 - Real.exp (-(gammaCrit q * Real.log 2))) -
          (gammaCrit q / (1 - gammaCrit q)) * (-Real.log (Real.exp (gammaCrit q * Real.log 2) - 1)) := by
    filter_upwards [eventually_gt_atTop (4 : ℝ)] with q hq
    have hρ := rhoCrit_mem_Ioo hq
    have hγ := gammaCrit_mem_Ioo hq
    have hq0 : 0 < q := by linarith
    have h1 : geomEntropy (rhoCrit q) - Real.log q =
        gammaCrit q * Real.log 2 / rhoCrit q - gammaCrit q * Real.log q := by
      have hid := rhoCrit_mul_geomEntropy_sub_log hq
      have hne : rhoCrit q ≠ 0 := hρ.1.ne'
      field_simp [hne] at hid ⊢
      linarith
    have hrho_exp : rhoCrit q = 1 - Real.exp (-(gammaCrit q * Real.log 2)) := by
      unfold rhoCrit
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    have hlogq : Real.log q =
        -Real.log (Real.exp (gammaCrit q * Real.log 2) - 1) / (1 - gammaCrit q) := by
      have hpow := gammaCrit_pow_eq hq
      have h2exp : (2 : ℝ) ^ gammaCrit q = Real.exp (gammaCrit q * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [h2exp] at hpow
      have hlog := congrArg Real.log hpow
      rw [Real.log_rpow hq0] at hlog
      have hne : 1 - gammaCrit q ≠ 0 := by linarith [hγ.2]
      field_simp [hne]
      linarith
    rw [h1, hrho_exp, hlogq]
    ring
  have hx_tend : Tendsto (fun q : ℝ => gammaCrit q * Real.log 2) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using hγ_tend.mul_const (Real.log 2), ?_⟩
    filter_upwards [eventually_gt_atTop (4 : ℝ)] with q hq
    exact mul_pos (gammaCrit_mem_Ioo hq).1 (Real.log_pos (by norm_num))
  have hlim1_core : Tendsto (fun x : ℝ => x / (1 - Real.exp (-x))) (𝓝[>] 0) (𝓝 1) := by
    have hd_neg : HasDerivAt (fun x : ℝ => -x) (-1 : ℝ) (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).neg
    have hd_exp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1 : ℝ) (0 : ℝ) := by
      have h := (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) hd_neg
      have hfn : Real.exp ∘ (fun x : ℝ => -x) = fun x : ℝ => Real.exp (-x) := rfl
      rw [hfn] at h
      simpa using h
    have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (1 : ℝ) (0 : ℝ) := by
      simpa using hd_exp.const_sub (1 : ℝ)
    have hinv := hd.tendsto_slope_zero_right.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [smul_eq_mul, zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero]
    field_simp [hx.ne']
  have hlim1 : Tendsto (fun q : ℝ =>
      (gammaCrit q * Real.log 2) / (1 - Real.exp (-(gammaCrit q * Real.log 2)))) atTop (𝓝 1) :=
    hlim1_core.comp hx_tend
  have hlim2_prod : Tendsto (fun x : ℝ => x * (-Real.log (Real.exp x - 1))) (𝓝[>] 0) (𝓝 0) := by
    have hy_tend : Tendsto (fun x : ℝ => Real.exp x - 1) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : ContinuousAt (fun x : ℝ => Real.exp x - 1) 0 :=
          (Real.continuous_exp.sub continuous_const).continuousAt
        have ht : Tendsto (fun x : ℝ => Real.exp x - 1) (𝓝 0) (𝓝 0) := by
          simpa using h0.tendsto
        exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        change 0 < Real.exp x - 1
        have h1 : x + 1 < Real.exp x := Real.add_one_lt_exp hx.ne'
        linarith
    have hratio : Tendsto (fun x : ℝ => x / (Real.exp x - 1)) (𝓝[>] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun x : ℝ => Real.exp x - 1) (1 : ℝ) (0 : ℝ) := by
        simpa using (Real.hasDerivAt_exp (0 : ℝ)).sub_const (1 : ℝ)
      have hinv := hd.tendsto_slope_zero_right.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp only [smul_eq_mul, zero_add, Real.exp_zero, sub_self, sub_zero]
      field_simp [hx.ne']
    have hmul := hratio.mul (tendsto_mul_log_nhdsGT_zero.comp hy_tend).neg
    simp only [mul_zero, neg_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hne : Real.exp x - 1 ≠ 0 := ne_of_gt (by linarith [Real.add_one_lt_exp hx.ne'])
    dsimp only [Function.comp_apply]
    field_simp [hne]
  have hlim2 : Tendsto (fun q : ℝ =>
      (gammaCrit q / (1 - gammaCrit q)) *
        (-Real.log (Real.exp (gammaCrit q * Real.log 2) - 1))) atTop (𝓝 0) := by
    have hfac : Tendsto (fun q : ℝ => ((1 - gammaCrit q) * Real.log 2)⁻¹) atTop (𝓝 (Real.log 2)⁻¹) := by
      have h1 : Tendsto (fun q : ℝ => (1 - gammaCrit q) * Real.log 2) atTop (𝓝 (Real.log 2)) := by
        have hsub : Tendsto (fun q : ℝ => (1 : ℝ) - gammaCrit q) atTop (𝓝 ((1 : ℝ) - 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).sub hγ_tend
        simpa using hsub.mul_const (Real.log 2)
      exact h1.inv₀ (ne_of_gt (Real.log_pos (by norm_num)))
    have hprod := hfac.mul (hlim2_prod.comp hx_tend)
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (4 : ℝ)] with q hq
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have h1γ : 1 - gammaCrit q ≠ 0 := by linarith [(gammaCrit_mem_Ioo hq).2]
    dsimp only [Function.comp_apply]
    field_simp [hlog2, h1γ]
  have hsub := hlim1.sub hlim2
  rw [sub_zero] at hsub
  exact hsub.congr' (heq.mono fun _ h => h.symm)

/-! ## Pillar D2 — Tilted Projective Measure, Dark-Band Singularity & Unconditional No-Go -/

/-- Geometric probability measure on `ℕ` assigning mass `ρ (1 - ρ)^k` to `k` (gap `g = k + 1 ≥ 1`). -/
def geomPMFTilted (ρ : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (ρ * (1 - ρ) ^ k) • Measure.dirac k

@[simp]
lemma geomPMFTilted_singleton (ρ : ℝ) (k : ℕ) :
    geomPMFTilted ρ {k} = ENNReal.ofReal (ρ * (1 - ρ) ^ k) := by
  unfold geomPMFTilted
  rw [Measure.sum_apply _ (measurableSet_singleton k)]
  have hterm : ∀ j : ℕ,
      (ENNReal.ofReal (ρ * (1 - ρ) ^ j) • Measure.dirac j) {k} =
        if j = k then ENNReal.ofReal (ρ * (1 - ρ) ^ k) else 0 := by
    intro j
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton k)]
    by_cases hjk : j = k
    · subst hjk
      rw [Set.indicator_of_mem (Set.mem_singleton j), Pi.one_apply, mul_one, ite_eq_left rfl]
    · rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hjk), mul_zero, ite_eq_right hjk]
  rw [tsum_congr hterm, tsum_eq_single k (fun j hjk => ite_eq_right hjk), ite_eq_left rfl]

lemma lintegral_geomPMFTilted (ρ : ℝ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ k, f k ∂geomPMFTilted ρ = ∑' k : ℕ, ENNReal.ofReal (ρ * (1 - ρ) ^ k) * f k := by
  unfold geomPMFTilted
  rw [lintegral_sum_measure]
  congr 1 with k
  rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable f), smul_eq_mul]

lemma tsum_geom_tilted_real {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∑' k : ℕ, ρ * (1 - ρ) ^ k) = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by linarith) (by linarith), sub_sub_cancel]
  exact mul_inv_cancel₀ hρ0.ne'

lemma isProbabilityMeasure_geomPMFTilted {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsProbabilityMeasure (geomPMFTilted ρ) := by
  constructor
  rw [← lintegral_one, lintegral_geomPMFTilted]
  simp only [mul_one]
  have hs : Summable (fun k : ℕ => ρ * (1 - ρ) ^ k) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left ρ
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hρ0.le (pow_nonneg (by linarith) k)) hs,
    tsum_geom_tilted_real hρ0 hρ1, ENNReal.ofReal_one]

/-- I.i.d. product measure `Geom(ρ)^ℕ` on gap sequences `ℕ → ℕ`. -/
def geomProdTilted (ρ : ℝ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ => geomPMFTilted ρ)

lemma isProbabilityMeasure_geomProdTilted {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsProbabilityMeasure (geomProdTilted ρ) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (geomPMFTilted ρ) := fun _ =>
    isProbabilityMeasure_geomPMFTilted hρ0 hρ1
  unfold geomProdTilted
  infer_instance

/-- Tilted projective stationary Syracuse measure `π_∞^{(q, ρ)} = Φ_q♯ (Geom(ρ)^ℕ)` on `ZAdic q`. -/
def piInfTilted (q : ℕ) (ρ : ℝ) : Measure (ZAdic q) :=
  (geomProdTilted ρ).map (Phi q)

lemma isProbabilityMeasure_piInfTilted (q : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsProbabilityMeasure (piInfTilted q ρ) := by
  have := isProbabilityMeasure_geomProdTilted hρ0 hρ1
  unfold piInfTilted
  exact (Measure.isProbabilityMeasure_map_iff (measurable_Phi q).aemeasurable).mpr inferInstance

/-- Finite level-`r` marginal of `piInfTilted q ρ` on `ZMod (q ^ r)`. -/
def piFinTilted (q : ℕ) (ρ : ℝ) (r : ℕ) (a : ZMod (q ^ r)) : ℝ :=
  (piInfTilted q ρ (cylinder q r a)).toReal

lemma geomPMFTilted_mean {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ k : ℕ, ((k : ℝ) + 1) ∂geomPMFTilted ρ = 1 / ρ := by
  have hs0 : Summable (fun k : ℕ => (1 - ρ) ^ k) :=
    summable_geometric_of_lt_one (by linarith) (by linarith)
  have hs1 : Summable (fun k : ℕ => (k : ℝ) * (1 - ρ) ^ k) := by
    simpa only [pow_one] using
      summable_pow_mul_geometric_of_norm_lt_one 1
        (show ‖(1 - ρ)‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
  have hsum_k : (∑' k : ℕ, (k : ℝ) * (1 - ρ) ^ k) = (1 - ρ) / ρ ^ 2 := by
    have h := tsum_coe_mul_geometric_of_norm_lt_one
      (show ‖(1 - ρ)‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
    simpa [sub_sub_cancel] using h
  have hint : Integrable (fun k : ℕ => ((k : ℝ) + 1)) (geomPMFTilted ρ) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_geomPMFTilted]
    have hterm : ∀ k : ℕ,
        ENNReal.ofReal (ρ * (1 - ρ) ^ k) * ‖((k : ℝ) + 1)‖ₑ =
          ENNReal.ofReal (ρ * ((k : ℝ) * (1 - ρ) ^ k + (1 - ρ) ^ k)) := by
      intro k
      rw [Real.eNorm_eq_ofReal (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
        ← ENNReal.ofReal_mul (mul_nonneg hρ0.le (pow_nonneg (by linarith) k))]
      congr 1; ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by
        have : 0 ≤ (1 - ρ) ^ k := pow_nonneg (by linarith) k; positivity)
      ((hs1.add hs0).mul_left ρ)]
    exact ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun k => by positivity)
    hint.aestronglyMeasurable, lintegral_geomPMFTilted]
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (ρ * (1 - ρ) ^ k) * ENNReal.ofReal ((k : ℝ) + 1) =
        ENNReal.ofReal (ρ * ((k : ℝ) * (1 - ρ) ^ k + (1 - ρ) ^ k)) := by
    intro k
    rw [← ENNReal.ofReal_mul (mul_nonneg hρ0.le (pow_nonneg (by linarith) k))]
    congr 1; ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by
      have : 0 ≤ (1 - ρ) ^ k := pow_nonneg (by linarith) k; positivity)
    ((hs1.add hs0).mul_left ρ),
    ENNReal.toReal_ofReal (tsum_nonneg fun k => by
      have : 0 ≤ (1 - ρ) ^ k := pow_nonneg (by linarith) k; positivity),
    tsum_mul_left, hs1.tsum_add hs0, hsum_k,
    tsum_geometric_of_lt_one (by linarith) (by linarith)]
  field_simp [hρ0.ne']
  ring

lemma geomPMFTilted_second_moment {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ k : ℕ, (((k : ℝ) + 1) - 1 / ρ) ^ 2 ∂geomPMFTilted ρ = (1 - ρ) / ρ ^ 2 := by
  have hr : ‖(1 - ρ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hs0 : Summable (fun k : ℕ => (1 - ρ) ^ k) :=
    summable_geometric_of_lt_one (by linarith) (by linarith)
  have hs1 : Summable (fun k : ℕ => (k : ℝ) * (1 - ρ) ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hs2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (1 - ρ) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have hsum0 : (∑' k : ℕ, (1 - ρ) ^ k) = 1 / ρ := by
    rw [tsum_geometric_of_lt_one (by linarith) (by linarith)]; ring_nf
  have hsum1 : (∑' k : ℕ, (k : ℝ) * (1 - ρ) ^ k) = (1 - ρ) / ρ ^ 2 := by
    simpa [sub_sub_cancel] using tsum_coe_mul_geometric_of_norm_lt_one hr
  -- Exact identity for `∑ k^2 r^k = r (1 + r) / (1 - r)^3` via index shift `k ↦ k + 1`.
  have hsum2 : (∑' k : ℕ, (k : ℝ) ^ 2 * (1 - ρ) ^ k) = (1 - ρ) * (2 - ρ) / ρ ^ 3 := by
    have hshift : (∑' k : ℕ, (k : ℝ) ^ 2 * (1 - ρ) ^ k) =
        ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * (1 - ρ) ^ (k + 1) := by
      rw [hs2.tsum_eq_zero_add]
      simp [Nat.cast_add, Nat.cast_one]
    have hexp : (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * (1 - ρ) ^ (k + 1)) =
        fun k : ℕ => (1 - ρ) * ((k : ℝ) ^ 2 * (1 - ρ) ^ k +
          (2 * ((k : ℝ) * (1 - ρ) ^ k) + (1 - ρ) ^ k)) := by
      ext k; rw [pow_succ]; ring
    rw [hexp, tsum_mul_left, hs2.tsum_add ((hs1.mul_left 2).add hs0),
      (hs1.mul_left 2).tsum_add hs0, tsum_mul_left, hsum1, hsum0] at hshift
    field_simp [hρ0.ne'] at hshift ⊢
    linarith
  have hterm_eq : ∀ k : ℕ,
      ρ * (1 - ρ) ^ k * (((k : ℝ) + 1) - 1 / ρ) ^ 2 =
        ρ * ((k : ℝ) ^ 2 * (1 - ρ) ^ k) +
          (2 * ρ - 2) * ((k : ℝ) * (1 - ρ) ^ k) +
          ((1 - ρ) ^ 2 / ρ) * (1 - ρ) ^ k := by
    intro k; field_simp [hρ0.ne']; ring
  have hs_all : Summable (fun k : ℕ => ρ * (1 - ρ) ^ k * (((k : ℝ) + 1) - 1 / ρ) ^ 2) := by
    have h := ((hs2.mul_left ρ).add (hs1.mul_left (2 * ρ - 2))).add (hs0.mul_left ((1 - ρ) ^ 2 / ρ))
    exact h.congr fun k => (hterm_eq k).symm
  have hval : (∑' k : ℕ, ρ * (1 - ρ) ^ k * (((k : ℝ) + 1) - 1 / ρ) ^ 2) = (1 - ρ) / ρ ^ 2 := by
    simp_rw [hterm_eq]
    rw [((hs2.mul_left ρ).add (hs1.mul_left (2 * ρ - 2))).tsum_add (hs0.mul_left ((1 - ρ) ^ 2 / ρ)),
      (hs2.mul_left ρ).tsum_add (hs1.mul_left (2 * ρ - 2)),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, hsum2, hsum1, hsum0]
    field_simp [hρ0.ne']
    ring
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun k => sq_nonneg _)
    (measurable_of_countable _).aestronglyMeasurable, lintegral_geomPMFTilted]
  have hmul_en : ∀ k : ℕ,
      ENNReal.ofReal (ρ * (1 - ρ) ^ k) * ENNReal.ofReal ((((k : ℝ) + 1) - 1 / ρ) ^ 2) =
        ENNReal.ofReal (ρ * (1 - ρ) ^ k * (((k : ℝ) + 1) - 1 / ρ) ^ 2) := fun k =>
    (ENNReal.ofReal_mul (mul_nonneg hρ0.le (pow_nonneg (by linarith) k))).symm
  simp_rw [hmul_en]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k =>
      mul_nonneg (mul_nonneg hρ0.le (pow_nonneg (by linarith) k)) (sq_nonneg _)) hs_all,
    hval, ENNReal.toReal_ofReal (div_nonneg (by linarith) (sq_nonneg ρ))]

lemma integrable_geomPMFTilted_of_summable {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {f : ℕ → ℝ} (hs : Summable fun k : ℕ => ρ * (1 - ρ) ^ k * |f k|) :
    Integrable f (geomPMFTilted ρ) := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_geomPMFTilted]
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (ρ * (1 - ρ) ^ k) * ‖f k‖ₑ = ENNReal.ofReal (ρ * (1 - ρ) ^ k * |f k|) := by
    intro k
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (mul_nonneg hρ0.le (pow_nonneg (by linarith) k))]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k =>
      mul_nonneg (mul_nonneg hρ0.le (pow_nonneg (by linarith) k)) (abs_nonneg _)) hs]
  exact ENNReal.ofReal_lt_top

lemma geomPMFTilted_centered_integrable {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Integrable (fun k : ℕ => ((k : ℝ) + 1) - 1 / ρ) (geomPMFTilted ρ) := by
  have hr : ‖(1 - ρ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hs0 : Summable (fun k : ℕ => (1 - ρ) ^ k) :=
    summable_geometric_of_lt_one (by linarith) (by linarith)
  have hs1 : Summable (fun k : ℕ => (k : ℝ) * (1 - ρ) ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  refine integrable_geomPMFTilted_of_summable hρ0 hρ1 ?_
  have hmaj : Summable (fun k : ℕ => ρ * ((k : ℝ) * (1 - ρ) ^ k + (1 + 1 / ρ) * (1 - ρ) ^ k)) :=
    (hs1.add (hs0.mul_left (1 + 1 / ρ))).mul_left ρ
  refine hmaj.of_nonneg_of_le
    (fun k => mul_nonneg (mul_nonneg hρ0.le (pow_nonneg (by linarith) k)) (abs_nonneg _)) fun k => ?_
  have habs : |((k : ℝ) + 1) - 1 / ρ| ≤ (k : ℝ) + (1 + 1 / ρ) := by
    have h1 := abs_sub ((k : ℝ) + 1) (1 / ρ)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), abs_of_pos (by positivity : 0 < 1 / ρ)] at h1
    linarith
  have hmul := mul_le_mul_of_nonneg_left habs (mul_nonneg hρ0.le (pow_nonneg (by linarith : 0 ≤ 1 - ρ) k))
  have heq : ρ * (1 - ρ) ^ k * ((k : ℝ) + (1 + 1 / ρ)) =
      ρ * ((k : ℝ) * (1 - ρ) ^ k + (1 + 1 / ρ) * (1 - ρ) ^ k) := by ring
  exact hmul.trans_eq heq

lemma geomPMFTilted_centered_sq_integrable {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Integrable (fun k : ℕ => (((k : ℝ) + 1) - 1 / ρ) ^ 2) (geomPMFTilted ρ) := by
  have hr : ‖(1 - ρ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hs0 : Summable (fun k : ℕ => (1 - ρ) ^ k) :=
    summable_geometric_of_lt_one (by linarith) (by linarith)
  have hs1 : Summable (fun k : ℕ => (k : ℝ) * (1 - ρ) ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hs2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (1 - ρ) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr
  refine integrable_geomPMFTilted_of_summable hρ0 hρ1 ?_
  have hterm_eq : ∀ k : ℕ,
      ρ * (1 - ρ) ^ k * |(((k : ℝ) + 1) - 1 / ρ) ^ 2| =
        ρ * ((k : ℝ) ^ 2 * (1 - ρ) ^ k) +
          (2 * ρ - 2) * ((k : ℝ) * (1 - ρ) ^ k) +
          ((1 - ρ) ^ 2 / ρ) * (1 - ρ) ^ k := by
    intro k; rw [abs_of_nonneg (sq_nonneg _)]; field_simp [hρ0.ne']; ring
  exact (((hs2.mul_left ρ).add (hs1.mul_left (2 * ρ - 2))).add
    (hs0.mul_left ((1 - ρ) ^ 2 / ρ))).congr fun k => (hterm_eq k).symm

lemma geomPMFTilted_centered_mean {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ k : ℕ, (((k : ℝ) + 1) - 1 / ρ) ∂geomPMFTilted ρ = 0 := by
  have := isProbabilityMeasure_geomPMFTilted hρ0 hρ1
  have hint1 : Integrable (fun k : ℕ => ((k : ℝ) + 1)) (geomPMFTilted ρ) := by
    have h := (geomPMFTilted_centered_integrable hρ0 hρ1).add (integrable_const (1 / ρ))
    exact h.congr (Eventually.of_forall fun k => by dsimp only [Pi.add_apply]; ring)
  rw [integral_sub hint1 (integrable_const (1 / ρ)), geomPMFTilted_mean hρ0 hρ1,
    integral_const, probReal_univ, one_smul, sub_self]

lemma geomProdTilted_map_pair {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {i j : ℕ} (hij : i ≠ j) :
    Measure.map (fun ω : ℕ → ℕ => (ω i, ω j)) (geomProdTilted ρ) =
      (geomPMFTilted ρ).prod (geomPMFTilted ρ) := by
  have : IsProbabilityMeasure (geomPMFTilted ρ) := isProbabilityMeasure_geomPMFTilted hρ0 hρ1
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
  rw [hpre, geomProdTilted, Measure.infinitePi_pi (fun _ => geomPMFTilted ρ)
    (fun k _ => by split_ifs <;> assumption), Finset.prod_pair hij]
  simp [Ne.symm hij]

/-- Chebyshev upper-tail bound for sums of `r` i.i.d. `Geom(ρ)` gaps under `geomProdTilted ρ`. -/
theorem geomProdTilted_chebyshev {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {r : ℕ} (hr : 1 ≤ r)
    {δ : ℝ} (hδ : 0 < δ) :
    geomProdTilted ρ {ω : ℕ → ℕ | (1 / ρ + δ) * (r : ℝ) < ∑ i : Fin r, ((ω i.val : ℝ) + 1)} ≤
      ENNReal.ofReal (((1 - ρ) / ρ ^ 2) / (δ ^ 2 * (r : ℝ))) := by
  have : IsProbabilityMeasure (geomPMFTilted ρ) := isProbabilityMeasure_geomPMFTilted hρ0 hρ1
  have := isProbabilityMeasure_geomProdTilted hρ0 hρ1
  let X : Fin r → (ℕ → ℕ) → ℝ := fun i ω => ((ω i.val : ℝ) + 1) - 1 / ρ
  let S : (ℕ → ℕ) → ℝ := fun ω => ∑ i : Fin r, X i ω
  have hsq_expand : ∀ ω, (S ω) ^ 2 = ∑ i : Fin r, ∑ j : Fin r, X i ω * X j ω := by
    intro ω
    dsimp only [S]
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hint_sq_i : ∀ i : ℕ, Integrable (fun ω : ℕ → ℕ => (((ω i : ℝ) + 1) - 1 / ρ) ^ 2) (geomProdTilted ρ) := by
    intro i
    have hm : Measurable (fun ω : ℕ → ℕ => ω i) := measurable_pi_apply i
    have hmap : Measure.map (fun ω : ℕ → ℕ => ω i) (geomProdTilted ρ) = geomPMFTilted ρ :=
      Measure.infinitePi_map_eval (fun _ => geomPMFTilted ρ) i
    have hint := geomPMFTilted_centered_sq_integrable hρ0 hρ1
    rw [← hmap] at hint
    exact (integrable_map_measure hint.aestronglyMeasurable hm.aemeasurable).mp hint
  have hint_mul_ij : ∀ {i j : ℕ}, i ≠ j →
      Integrable (fun ω : ℕ → ℕ => (((ω i : ℝ) + 1) - 1 / ρ) * (((ω j : ℝ) + 1) - 1 / ρ)) (geomProdTilted ρ) := by
    intro i j hij
    have hm : Measurable (fun ω : ℕ → ℕ => (ω i, ω j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hint1 := geomPMFTilted_centered_integrable hρ0 hρ1
    have hint_prod := hint1.mul_prod hint1
    rw [← geomProdTilted_map_pair hρ0 hρ1 hij] at hint_prod
    exact (integrable_map_measure hint_prod.aestronglyMeasurable hm.aemeasurable).mp hint_prod
  have hint_term : ∀ i j : Fin r, Integrable (fun ω => X i ω * X j ω) (geomProdTilted ρ) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simpa only [X, ← sq] using hint_sq_i i.val
    · exact hint_mul_ij (fun h => hij (Fin.ext h))
  have hint_sq : Integrable (fun ω => (S ω) ^ 2) (geomProdTilted ρ) := by
    simp_rw [hsq_expand]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_term i j
  have hvar_i : ∀ i : ℕ,
      ∫ ω : ℕ → ℕ, (((ω i : ℝ) + 1) - 1 / ρ) ^ 2 ∂geomProdTilted ρ = (1 - ρ) / ρ ^ 2 := by
    intro i
    have hm : Measurable (fun ω : ℕ → ℕ => ω i) := measurable_pi_apply i
    have hmap : Measure.map (fun ω : ℕ → ℕ => ω i) (geomProdTilted ρ) = geomPMFTilted ρ :=
      Measure.infinitePi_map_eval (fun _ => geomPMFTilted ρ) i
    have h := integral_map (μ := geomProdTilted ρ) hm.aemeasurable
      (f := fun k : ℕ => (((k : ℝ) + 1) - 1 / ρ) ^ 2)
      (measurable_of_countable _).aestronglyMeasurable
    rw [hmap, geomPMFTilted_second_moment hρ0 hρ1] at h
    exact h.symm
  have hcross_ij : ∀ {i j : ℕ}, i ≠ j →
      ∫ ω : ℕ → ℕ, (((ω i : ℝ) + 1) - 1 / ρ) * (((ω j : ℝ) + 1) - 1 / ρ) ∂geomProdTilted ρ = 0 := by
    intro i j hij
    have hm : Measurable (fun ω : ℕ → ℕ => (ω i, ω j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have h := integral_map (μ := geomProdTilted ρ) hm.aemeasurable
      (f := fun p : ℕ × ℕ => (((p.1 : ℝ) + 1) - 1 / ρ) * (((p.2 : ℝ) + 1) - 1 / ρ))
      (measurable_of_countable _).aestronglyMeasurable
    rw [geomProdTilted_map_pair hρ0 hρ1 hij,
      integral_prod_mul (f := fun x : ℕ => ((x : ℝ) + 1) - 1 / ρ) (g := fun y : ℕ => ((y : ℝ) + 1) - 1 / ρ),
      geomPMFTilted_centered_mean hρ0 hρ1, mul_zero] at h
    exact h.symm
  have hvar : ∫ ω, (S ω) ^ 2 ∂geomProdTilted ρ = (r : ℝ) * ((1 - ρ) / ρ ^ 2) := by
    simp_rw [hsq_expand]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_term i j]
    have hinner : ∀ i : Fin r,
        ∫ ω, (∑ j : Fin r, X i ω * X j ω) ∂geomProdTilted ρ = (1 - ρ) / ρ ^ 2 := by
      intro i
      rw [integral_finsetSum _ fun j _ => hint_term i j]
      have hsingle : ∀ j : Fin r, ∫ ω, X i ω * X j ω ∂geomProdTilted ρ = if j = i then (1 - ρ) / ρ ^ 2 else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left rfl]; simpa only [X, ← sq] using hvar_i j.val
        · rw [ite_eq_right hji]; exact hcross_ij (fun h => hji (Fin.ext h.symm))
      simp_rw [hsingle]; simp
    simp_rw [hinner]; simp
  have hsub : {ω : ℕ → ℕ | (1 / ρ + δ) * (r : ℝ) < ∑ i : Fin r, ((ω i.val : ℝ) + 1)} ⊆
      {ω : ℕ → ℕ | (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2} := by
    intro ω hω
    change (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2
    have hS : δ * (r : ℝ) < S ω := by
      have hsum_eq : S ω = (∑ i : Fin r, ((ω i.val : ℝ) + 1)) - (r : ℝ) * (1 / ρ) := by
        simp only [S, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      linarith [show (1 / ρ + δ) * (r : ℝ) < ∑ i : Fin r, ((ω i.val : ℝ) + 1) from hω]
    have hpos : 0 ≤ δ * (r : ℝ) := by positivity
    nlinarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := geomProdTilted ρ)
    (f := fun ω => (S ω) ^ 2) (Eventually.of_forall fun ω => sq_nonneg (S ω))
    hint_sq ((δ * (r : ℝ)) ^ 2)
  rw [hvar] at hmarkov
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hreal_le : (geomProdTilted ρ).real {ω : ℕ → ℕ | (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2} ≤
      ((1 - ρ) / ρ ^ 2) / (δ ^ 2 * (r : ℝ)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < δ ^ 2 * (r : ℝ))]
    have h1 : (δ * (r : ℝ)) ^ 2 * (geomProdTilted ρ).real {ω | (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2} ≤
        (r : ℝ) * ((1 - ρ) / ρ ^ 2) := hmarkov
    have h2 : (r : ℝ) * ((geomProdTilted ρ).real {ω | (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2} * (δ ^ 2 * (r : ℝ))) ≤
        (r : ℝ) * ((1 - ρ) / ρ ^ 2) := by linarith
    exact le_of_mul_le_mul_left h2 hr_pos
  calc
    geomProdTilted ρ {ω : ℕ → ℕ | (1 / ρ + δ) * (r : ℝ) < ∑ i : Fin r, ((ω i.val : ℝ) + 1)}
      ≤ geomProdTilted ρ {ω : ℕ → ℕ | (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal ((geomProdTilted ρ).real {ω : ℕ → ℕ | (δ * (r : ℝ)) ^ 2 ≤ (S ω) ^ 2}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (geomProdTilted ρ) _)]
    _ ≤ ENNReal.ofReal (((1 - ρ) / ρ ^ 2) / (δ ^ 2 * (r : ℝ))) := ENNReal.ofReal_le_ofReal hreal_le

/-- **3-Line Markov Prefix Cardinality Bound (`card_typicalPrefixes_le_tilted`):**
For every `ρ ∈ (0, 1)` and `r ≤ M`, the `typicalPrefixes r M` count satisfies
`(typicalPrefixes r M).card ≤ ρ⁻¹ ^ r * (1 - ρ)⁻¹ ^ (M - r)` (zero Stirling approximation). -/
theorem card_typicalPrefixes_le_tilted {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {r M : ℕ}
    (hrM : r ≤ M) :
    ((typicalPrefixes r M).card : ℝ) ≤ ρ⁻¹ ^ r * (1 - ρ)⁻¹ ^ (M - r) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hlow : ∀ k ∈ typicalPrefixes r M,
      ρ ^ r * (1 - ρ) ^ (M - r) ≤ ∏ i : Fin r, (ρ * (1 - ρ) ^ k i) := by
    intro k hk
    have hsum := mem_typicalPrefixes.mp hk
    have hksum : ∑ i : Fin r, k i ≤ M - r := by
      have : ∑ i : Fin r, (k i + 1) = (∑ i : Fin r, k i) + r := by
        rw [Finset.sum_add_distrib]; simp
      omega
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h1ρ.le (by linarith) hksum) (pow_nonneg hρ0.le r)
  have hsum_le_one : ∑ k ∈ typicalPrefixes r M, ∏ i : Fin r, (ρ * (1 - ρ) ^ k i) ≤ 1 := by
    have hsub : typicalPrefixes r M ⊆ Fintype.piFinset (fun _ : Fin r => Finset.range M) :=
      Finset.filter_subset _ _
    have hle1 : ∑ k ∈ typicalPrefixes r M, ∏ i : Fin r, (ρ * (1 - ρ) ^ k i) ≤
        ∑ k ∈ Fintype.piFinset (fun _ : Fin r => Finset.range M),
          ∏ i : Fin r, (ρ * (1 - ρ) ^ k i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
        Finset.prod_nonneg fun i _ => mul_nonneg hρ0.le (pow_nonneg h1ρ.le (k i))
    have hprod_sum :
        ∑ k ∈ Fintype.piFinset (fun _ : Fin r => Finset.range M),
            ∏ i : Fin r, (ρ * (1 - ρ) ^ k i) =
          ∏ _i : Fin r, ∑ j ∈ Finset.range M, (ρ * (1 - ρ) ^ j) :=
      (Finset.prod_univ_sum (t := fun _ : Fin r => Finset.range M)
        (f := fun (_ : Fin r) (j : ℕ) => ρ * (1 - ρ) ^ j)).symm
    have heach : ∑ j ∈ Finset.range M, (ρ * (1 - ρ) ^ j) ≤ 1 := by
      have hs : Summable (fun j : ℕ => ρ * (1 - ρ) ^ j) :=
        (summable_geometric_of_lt_one h1ρ.le (by linarith)).mul_left ρ
      exact (hs.sum_le_tsum (Finset.range M) fun j _ =>
        mul_nonneg hρ0.le (pow_nonneg h1ρ.le j)).trans_eq (tsum_geom_tilted_real hρ0 hρ1)
    have hle2 : ∏ _i : Fin r, ∑ j ∈ Finset.range M, (ρ * (1 - ρ) ^ j) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (Finset.sum_nonneg fun j _ => mul_nonneg hρ0.le (pow_nonneg h1ρ.le j)) heach
    exact hle1.trans (hprod_sum.le.trans hle2)
  have hmul : ((typicalPrefixes r M).card : ℝ) * (ρ ^ r * (1 - ρ) ^ (M - r)) ≤ 1 := by
    calc
      ((typicalPrefixes r M).card : ℝ) * (ρ ^ r * (1 - ρ) ^ (M - r))
        = ∑ _k ∈ typicalPrefixes r M, (ρ ^ r * (1 - ρ) ^ (M - r)) := by simp
      _ ≤ ∑ k ∈ typicalPrefixes r M, ∏ i : Fin r, (ρ * (1 - ρ) ^ k i) :=
          Finset.sum_le_sum hlow
      _ ≤ 1 := hsum_le_one
  have hpos : 0 < ρ ^ r * (1 - ρ) ^ (M - r) := mul_pos (pow_pos hρ0 r) (pow_pos h1ρ (M - r))
  rw [inv_pow, inv_pow, ← mul_inv, ← one_div]
  exact (le_div_iff₀ hpos).mpr hmul

/-- Exponential form of the tilted prefix-count bound at threshold `M = ⌊(1/ρ + δ) r⌋₊`. -/
lemma card_typicalResidues_le_exp {q r : ℕ} {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ : 0 < δ) :
    ((typicalResidues q r ⌊(1 / ρ + δ) * (r : ℝ)⌋₊).card : ℝ) ≤
      Real.exp ((r : ℝ) * (geomEntropy ρ + δ * (-Real.log (1 - ρ)))) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hcard_res : (typicalResidues q r ⌊(1 / ρ + δ) * (r : ℝ)⌋₊).card ≤
      (typicalPrefixes r ⌊(1 / ρ + δ) * (r : ℝ)⌋₊).card := Finset.card_image_le
  have hrM : r ≤ ⌊(1 / ρ + δ) * (r : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : 1 ≤ 1 / ρ := (one_le_div hρ0).mpr hρ1.le
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  refine (Nat.cast_le.mpr hcard_res).trans ?_
  refine (card_typicalPrefixes_le_tilted hρ0 hρ1 hrM).trans ?_
  have hpos : 0 < ρ⁻¹ ^ r * (1 - ρ)⁻¹ ^ (⌊(1 / ρ + δ) * (r : ℝ)⌋₊ - r) :=
    mul_pos (pow_pos (inv_pos.mpr hρ0) r) (pow_pos (inv_pos.mpr h1ρ) _)
  rw [← Real.exp_log hpos]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_mul (pow_pos (inv_pos.mpr hρ0) r).ne' (pow_pos (inv_pos.mpr h1ρ) _).ne',
    Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv]
  have hfloor : ((⌊(1 / ρ + δ) * (r : ℝ)⌋₊ - r : ℕ) : ℝ) ≤
      ((1 - ρ) / ρ + δ) * (r : ℝ) := by
    rw [Nat.cast_sub hrM]
    have hf : (⌊(1 / ρ + δ) * (r : ℝ)⌋₊ : ℝ) ≤ (1 / ρ + δ) * (r : ℝ) :=
      Nat.floor_le (by positivity)
    have hid : (1 / ρ + δ) * (r : ℝ) - (r : ℝ) = ((1 - ρ) / ρ + δ) * (r : ℝ) := by
      field_simp [hρ0.ne']; ring
    linarith
  have hlog1 : 0 ≤ -Real.log (1 - ρ) := by
    linarith [Real.log_neg h1ρ (by linarith)]
  have hmul : ((⌊(1 / ρ + δ) * (r : ℝ)⌋₊ - r : ℕ) : ℝ) * (-Real.log (1 - ρ)) ≤
      (((1 - ρ) / ρ + δ) * (r : ℝ)) * (-Real.log (1 - ρ)) :=
    mul_le_mul_of_nonneg_right hfloor hlog1
  unfold geomEntropy
  linarith

/-- Tilted typical event at quadratic level `bcLevel n = (n + 1)^2`. -/
def typicalEventTilted (q : ℕ) (ρ δ : ℝ) (n : ℕ) : Set (ZAdic q) :=
  typicalSet q (bcLevel n) ⌊(1 / ρ + δ) * (bcLevel n : ℝ)⌋₊

/-- Eventually-typical limit set `F_ρ(δ) = ⋃ N, ⋂ n ≥ N, typicalEventTilted q ρ δ n`. -/
def typicalLimitTilted (q : ℕ) (ρ δ : ℝ) : Set (ZAdic q) :=
  ⋃ N : ℕ, ⋂ n ≥ N, typicalEventTilted q ρ δ n

lemma measurableSet_typicalEventTilted (q : ℕ) (ρ δ : ℝ) (n : ℕ) :
    MeasurableSet (typicalEventTilted q ρ δ n) :=
  measurableSet_typicalSet q (bcLevel n) ⌊(1 / ρ + δ) * (bcLevel n : ℝ)⌋₊

lemma measurableSet_typicalLimitTilted (q : ℕ) (ρ δ : ℝ) :
    MeasurableSet (typicalLimitTilted q ρ δ) :=
  MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_typicalEventTilted q ρ δ _

lemma piInfTilted_typicalEvent_compl_le (q : ℕ) {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ : 0 < δ) (n : ℕ) :
    piInfTilted q ρ (typicalEventTilted q ρ δ n)ᶜ ≤
      ENNReal.ofReal (((1 - ρ) / ρ ^ 2) / (δ ^ 2 * (bcLevel n : ℝ))) := by
  unfold piInfTilted typicalEventTilted
  rw [Measure.map_apply (measurable_Phi q) (measurableSet_typicalSet _ _ _).compl]
  have hsub : Phi q ⁻¹' (typicalSet q (bcLevel n) ⌊(1 / ρ + δ) * (bcLevel n : ℝ)⌋₊)ᶜ ⊆
      {ω : ℕ → ℕ | (1 / ρ + δ) * (bcLevel n : ℝ) < ∑ i : Fin (bcLevel n), ((ω i.val : ℝ) + 1)} := by
    intro ω hω
    change (1 / ρ + δ) * (bcLevel n : ℝ) < ∑ i : Fin (bcLevel n), ((ω i.val : ℝ) + 1)
    by_contra hle
    push Not at hle
    have hnat_le : ∑ i : Fin (bcLevel n), (ω i.val + 1) ≤
        ⌊(1 / ρ + δ) * (bcLevel n : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      push_cast; exact hle
    exact hω (Phi_mem_typicalSet_of_sum_le q (bcLevel n) _ ω hnat_le)
  exact (measure_mono hsub).trans
    (geomProdTilted_chebyshev hρ0 hρ1
      (by unfold bcLevel; exact Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)) hδ)

lemma piInfTilted_typicalLimit_eq_one (q : ℕ) {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ : 0 < δ) :
    piInfTilted q ρ (typicalLimitTilted q ρ δ) = 1 := by
  have := isProbabilityMeasure_piInfTilted q hρ0 hρ1
  rw [← prob_compl_eq_zero_iff (measurableSet_typicalLimitTilted q ρ δ)]
  have hcompl : (typicalLimitTilted q ρ δ)ᶜ =
      limsup (fun n => (typicalEventTilted q ρ δ n)ᶜ) atTop := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    unfold typicalLimitTilted
    simp only [Set.compl_iUnion, Set.compl_iInter, Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
  rw [hcompl]
  refine MeasureTheory.measure_limsup_atTop_eq_zero ?_
  have hs_p : Summable (fun n : ℕ => ((1 - ρ) / ρ ^ 2) / (δ ^ 2 * (bcLevel n : ℝ))) := by
    have hp : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have hp1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hp
    convert hp1.mul_left (((1 - ρ) / ρ ^ 2) / δ ^ 2) using 1
    funext n
    unfold bcLevel
    push_cast
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  have htsum_ne :
      (∑' n : ℕ, ENNReal.ofReal (((1 - ρ) / ρ ^ 2) / (δ ^ 2 * (bcLevel n : ℝ)))) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => by unfold bcLevel; exact div_nonneg (div_nonneg (by linarith) (sq_nonneg ρ)) (by positivity))
      hs_p]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top htsum_ne
    (tsum_le_tsum fun n => piInfTilted_typicalEvent_compl_le q hρ0 hρ1 hδ n)

lemma haarZAdic_typicalEventTilted_le {q : ℕ} (hq : 1 ≤ q) {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδ : 0 < δ) (n : ℕ) :
    haarZAdic q (typicalEventTilted q ρ δ n) ≤
      ENNReal.ofReal
        (Real.exp ((bcLevel n : ℝ) * (geomEntropy ρ + δ * (-Real.log (1 - ρ)) - Real.log q))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold typicalEventTilted typicalSet
  have h1 : haarZAdic q (⋃ a ∈ typicalResidues q (bcLevel n) ⌊(1 / ρ + δ) * (bcLevel n : ℝ)⌋₊,
      cylinder q (bcLevel n) a) ≤
      ∑ a ∈ typicalResidues q (bcLevel n) ⌊(1 / ρ + δ) * (bcLevel n : ℝ)⌋₊,
        haarZAdic q (cylinder q (bcLevel n) a) :=
    measure_biUnion_finset_le _ _
  refine h1.trans ?_
  have hcyl : ∀ a : ZMod (q ^ bcLevel n),
      haarZAdic q (cylinder q (bcLevel n) a) = ((q : ℝ≥0∞)⁻¹) ^ (bcLevel n) :=
    fun a => haarZAdic_cylinder hq (bcLevel n) a
  simp_rw [hcyl]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hconv : ((typicalResidues q (bcLevel n) ⌊(1 / ρ + δ) * (bcLevel n : ℝ)⌋₊).card : ℝ≥0∞) *
      ((q : ℝ≥0∞)⁻¹) ^ (bcLevel n) =
      ENNReal.ofReal (((typicalResidues q (bcLevel n) ⌊(1 / ρ + δ) * (bcLevel n : ℝ)⌋₊).card : ℝ) *
        ((q : ℝ)⁻¹) ^ (bcLevel n)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hq_pos]
    simp
  rw [hconv]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard := card_typicalResidues_le_exp (q := q) (r := bcLevel n) hρ0 hρ1 hδ
  have hqpow : ((q : ℝ)⁻¹) ^ (bcLevel n) = Real.exp (-(bcLevel n : ℝ) * Real.log q) := by
    rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hq_pos, inv_pow]
  rw [hqpow]
  calc
    ((typicalResidues q (bcLevel n) ⌊(1 / ρ + δ) * (bcLevel n : ℝ)⌋₊).card : ℝ) *
        Real.exp (-(bcLevel n : ℝ) * Real.log q)
      ≤ Real.exp ((bcLevel n : ℝ) * (geomEntropy ρ + δ * (-Real.log (1 - ρ)))) *
          Real.exp (-(bcLevel n : ℝ) * Real.log q) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp ((bcLevel n : ℝ) * (geomEntropy ρ + δ * (-Real.log (1 - ρ)) - Real.log q)) := by
        rw [← Real.exp_add]; congr 1; ring

lemma haarZAdic_typicalLimitTilted_eq_zero {q : ℕ} (hq5 : 5 ≤ q) {ρ δ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (hsub : geomEntropy ρ + δ * (-Real.log (1 - ρ)) < Real.log q) :
    haarZAdic q (typicalLimitTilted q ρ δ) = 0 := by
  unfold typicalLimitTilted
  refine measure_iUnion_null fun N => ?_
  set c : ℝ := Real.exp (geomEntropy ρ + δ * (-Real.log (1 - ρ)) - Real.log q)
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_lt : c < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hle_c : ∀ m : ℕ, N ≤ m →
      haarZAdic q (⋂ n ≥ N, typicalEventTilted q ρ δ n) ≤ ENNReal.ofReal (c ^ m) := by
    intro m hm
    refine (measure_mono (Set.iInter₂_subset m hm)).trans ?_
    refine (haarZAdic_typicalEventTilted_le (by omega) hρ0 hρ1 hδ m).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : Real.exp ((bcLevel m : ℝ) * (geomEntropy ρ + δ * (-Real.log (1 - ρ)) - Real.log q)) =
        c ^ (bcLevel m) := by
      dsimp only [c]; rw [Real.exp_natCast_mul]
    rw [hpow]
    exact pow_le_pow_of_le_one hc_pos.le hc_lt.le (by unfold bcLevel; nlinarith)
  have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (c ^ m)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc_pos.le hc_lt)
  exact le_antisymm (ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, hle_c⟩)) bot_le

/-- **Pillar D2 Theorem 1 (`piInfTilted_mutuallySingular_haar`):**
For every odd integer `q ≥ 5` and every tilt `ρ ∈ (0, 1)` with `H(Geom(ρ)) < log q`
(in particular every `ρ ∈ (ρ_H(q), 1)`, including the entire dark band `(ρ_H(q), log 2 / log q)`),
`piInfTilted q ρ` is mutually singular with Haar measure `haarZAdic q`. -/
theorem piInfTilted_mutuallySingular_haar {q : ℕ} (_hq : Odd q) (hq5 : 5 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hH : geomEntropy ρ < Real.log (q : ℝ)) :
    Measure.MutuallySingular (piInfTilted q ρ) (haarZAdic q) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hlog1_pos : 0 < -Real.log (1 - ρ) := by linarith [Real.log_neg h1ρ (by linarith : 1 - ρ < 1)]
  set δ : ℝ := (Real.log (q : ℝ) - geomEntropy ρ) / (2 * (-Real.log (1 - ρ)))
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  have hsub : geomEntropy ρ + δ * (-Real.log (1 - ρ)) < Real.log (q : ℝ) := by
    dsimp only [δ]
    have hne : Real.log (1 - ρ) ≠ 0 := by linarith
    have hmul : (Real.log (q : ℝ) - geomEntropy ρ) / (2 * (-Real.log (1 - ρ))) * (-Real.log (1 - ρ)) =
        (Real.log (q : ℝ) - geomEntropy ρ) / 2 := by
      field_simp [hne]
    rw [hmul]
    linarith
  have := isProbabilityMeasure_piInfTilted q hρ0 hρ1
  refine ⟨(typicalLimitTilted q ρ δ)ᶜ, (measurableSet_typicalLimitTilted q ρ δ).compl, ?_, ?_⟩
  · exact (prob_compl_eq_zero_iff (measurableSet_typicalLimitTilted q ρ δ)).mpr
      (piInfTilted_typicalLimit_eq_one q hρ0 hρ1 hδ_pos)
  · rw [compl_compl]
    exact haarZAdic_typicalLimitTilted_eq_zero hq5 hρ0 hρ1 hδ_pos hsub

lemma dimH_typicalLimitTilted_le {q : ℕ} (hq5 : 5 ≤ q) {ρ δ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    dimH (typicalLimitTilted q ρ δ) ≤
      ENNReal.ofReal ((geomEntropy ρ + δ * (-Real.log (1 - ρ))) / Real.log (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have h1ρ : 0 < 1 - ρ := by linarith
  have hlog1_pos : 0 < -Real.log (1 - ρ) := by linarith [Real.log_neg h1ρ (by linarith : 1 - ρ < 1)]
  have hnum_pos : 0 < geomEntropy ρ + δ * (-Real.log (1 - ρ)) :=
    add_pos (geomEntropy_pos hρ0 hρ1) (mul_pos hδ hlog1_pos)
  let d : ℝ≥0 := ⟨(geomEntropy ρ + δ * (-Real.log (1 - ρ))) / Real.log (q : ℝ), by positivity⟩
  have hd_coe : (d : ℝ≥0∞) =
      ENNReal.ofReal ((geomEntropy ρ + δ * (-Real.log (1 - ρ))) / Real.log (q : ℝ)) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  rw [← hd_coe]
  unfold typicalLimitTilted
  rw [dimH_iUnion]
  refine iSup_le fun N => dimH_le_of_hausdorffMeasure_ne_top ?_
  have hq_rpow_d : (q : ℝ) ^ (d : ℝ) = Real.exp (geomEntropy ρ + δ * (-Real.log (1 - ρ))) := by
    rw [Real.rpow_def_of_pos hq_pos]
    congr 1
    change Real.log (q : ℝ) * ((geomEntropy ρ + δ * (-Real.log (1 - ρ))) / Real.log (q : ℝ)) = _
    field_simp [hlogq_pos.ne']
  let ι : ℕ → Type := fun n =>
    ↥(typicalResidues q (bcLevel n) ⌊(1 / ρ + δ) * (bcLevel n : ℝ)⌋₊)
  let : ∀ n, Fintype (ι n) := fun n => Finset.fintypeCoeSort _
  let t : ∀ n : ℕ, ι n → Set (ZAdic q) := fun n i => cylinder q (bcLevel n) i.1
  let rad : ℕ → ℝ≥0∞ := fun n => ((q : ℝ≥0∞)⁻¹) ^ (bcLevel n)
  have hrad_tend : Tendsto rad atTop (𝓝 0) := by
    have hqinv_lt : (q : ℝ≥0∞)⁻¹ < 1 := by rw [ENNReal.inv_lt_one]; exact_mod_cast (by omega : 1 < q)
    exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hqinv_lt).comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by unfold bcLevel; nlinarith⟩)
  have hμ_le : μH[(d : ℝ)] (⋂ n ≥ N, typicalEventTilted q ρ δ n) ≤
      liminf (fun n => ∑ i : ι n, Metric.ediam (t n i) ^ (d : ℝ)) atTop := by
    refine Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) _ rad hrad_tend t ?_ ?_
    · exact Filter.Eventually.of_forall fun n i => ediam_cylinder_le (by omega) (bcLevel n) i.1
    · refine Filter.eventually_atTop.mpr ⟨N, fun n hn => (Set.iInter₂_subset n hn).trans ?_⟩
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
      _ ≤ 1 := by
          have hcard : Fintype.card (ι n) =
              (typicalResidues q (bcLevel n) ⌊(1 / ρ + δ) * (bcLevel n : ℝ)⌋₊).card :=
            Fintype.card_coe _
          rw [hcard]
          have hrad_ofReal : (rad n) ^ (d : ℝ) =
              ENNReal.ofReal ((((q : ℝ)⁻¹) ^ (bcLevel n)) ^ (d : ℝ)) := by
            unfold rad
            rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
            congr 1
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hq_pos]; simp
          rw [hrad_ofReal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have hrad_eq : (((q : ℝ)⁻¹) ^ (bcLevel n)) ^ (d : ℝ) =
              (Real.exp ((bcLevel n : ℝ) * (geomEntropy ρ + δ * (-Real.log (1 - ρ)))))⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
              Real.rpow_mul (by positivity), Real.inv_rpow hq_pos.le, hq_rpow_d,
              Real.inv_rpow (Real.exp_pos _).le, Real.rpow_natCast, ← Real.exp_natCast_mul]
          rw [hrad_eq]
          have hcard_le := card_typicalResidues_le_exp (q := q) (r := bcLevel n) hρ0 hρ1 hδ
          exact (mul_le_mul_of_nonneg_right hcard_le (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq
            (mul_inv_cancel₀ (Real.exp_pos _).ne')
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    (hμ_le.trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hsum_le_one)))

/-- **Pillar D2 Theorem 2 (`exists_full_measure_tilted_dimH_le`):**
For every odd integer `q ≥ 5` and every `ρ ∈ (0, 1)` with `H(Geom(ρ)) < log q`, there exists
a Borel set `S ⊆ ZAdic q` of full `piInfTilted q ρ` measure and zero Haar measure satisfying
`dimH S ≤ H(Geom(ρ)) / log q < 1`. -/
theorem exists_full_measure_tilted_dimH_le {q : ℕ} (_hq : Odd q) (hq5 : 5 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hH : geomEntropy ρ < Real.log (q : ℝ)) :
    ∃ S : Set (ZAdic q), MeasurableSet S ∧ piInfTilted q ρ S = 1 ∧ haarZAdic q S = 0 ∧
      dimH S ≤ ENNReal.ofReal (geomEntropy ρ / Real.log (q : ℝ)) ∧ dimH S < 1 := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have h1ρ : 0 < 1 - ρ := by linarith
  have hlog1 : 0 < -Real.log (1 - ρ) := by linarith [Real.log_neg h1ρ (by linarith : 1 - ρ < 1)]
  let δ : ℕ → ℝ := fun m => (Real.log (q : ℝ) - geomEntropy ρ) / (((m : ℝ) + 2) * (-Real.log (1 - ρ)))
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m => div_pos (by linarith) (by positivity)
  have hδ_sub : ∀ m : ℕ, geomEntropy ρ + δ m * (-Real.log (1 - ρ)) < Real.log (q : ℝ) := fun m => by
    dsimp only [δ]
    have hne : Real.log (1 - ρ) ≠ 0 := by linarith
    have hmul : (Real.log (q : ℝ) - geomEntropy ρ) / (((m : ℝ) + 2) * (-Real.log (1 - ρ))) *
        (-Real.log (1 - ρ)) = (Real.log (q : ℝ) - geomEntropy ρ) / ((m : ℝ) + 2) := by
      field_simp [hne]
    rw [hmul]
    have hm : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have := div_lt_self (by linarith : 0 < Real.log (q : ℝ) - geomEntropy ρ) hm
    linarith
  let S : Set (ZAdic q) := ⋂ m : ℕ, typicalLimitTilted q ρ (δ m)
  have := isProbabilityMeasure_piInfTilted q hρ0 hρ1
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iInter fun m => measurableSet_typicalLimitTilted q ρ (δ m)
  have hS_pi : piInfTilted q ρ S = 1 := by
    rw [← prob_compl_eq_zero_iff hS_meas]
    have hcompl : Sᶜ = ⋃ m : ℕ, (typicalLimitTilted q ρ (δ m))ᶜ := by simp [S, Set.compl_iInter]
    rw [hcompl]
    exact measure_iUnion_null fun m =>
      (prob_compl_eq_zero_iff (measurableSet_typicalLimitTilted q ρ (δ m))).mpr
        (piInfTilted_typicalLimit_eq_one q hρ0 hρ1 (hδ_pos m))
  have hS_haar : haarZAdic q S = 0 :=
    measure_mono_null (Set.iInter_subset _ 0)
      (haarZAdic_typicalLimitTilted_eq_zero hq5 hρ0 hρ1 (hδ_pos 0) (hδ_sub 0))
  have hS_dim : dimH S ≤ ENNReal.ofReal (geomEntropy ρ / Real.log (q : ℝ)) := by
    have hle_m : ∀ m : ℕ,
        dimH S ≤ ENNReal.ofReal ((geomEntropy ρ + δ m * (-Real.log (1 - ρ))) / Real.log (q : ℝ)) :=
      fun m => (dimH_mono (Set.iInter_subset _ m)).trans
        (dimH_typicalLimitTilted_le hq5 hρ0 hρ1 (hδ_pos m))
    have htend : Tendsto (fun m : ℕ =>
        ENNReal.ofReal ((geomEntropy ρ + δ m * (-Real.log (1 - ρ))) / Real.log (q : ℝ)))
        atTop (𝓝 (ENNReal.ofReal (geomEntropy ρ / Real.log (q : ℝ)))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hδ_zero : Tendsto (fun m : ℕ => δ m * (-Real.log (1 - ρ))) atTop (𝓝 0) := by
        have hne : Real.log (1 - ρ) ≠ 0 := by linarith
        have hrew : (fun m : ℕ => δ m * (-Real.log (1 - ρ))) =
            fun m : ℕ => (Real.log (q : ℝ) - geomEntropy ρ) / ((m : ℝ) + 2) := by
          ext m; dsimp only [δ]; field_simp [hne]
        rw [hrew]
        have hm2_top : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
        exact tendsto_const_nhds.div_atTop hm2_top
      have hadd : Tendsto (fun m : ℕ => (geomEntropy ρ + δ m * (-Real.log (1 - ρ))) / Real.log (q : ℝ))
          atTop (𝓝 ((geomEntropy ρ + 0) / Real.log (q : ℝ))) :=
        ((tendsto_const_nhds (x := geomEntropy ρ)).add hδ_zero).div_const (Real.log (q : ℝ))
      rwa [add_zero] at hadd
    exact ge_of_tendsto htend (Eventually.of_forall hle_m)
  have hdim_lt : dimH S < 1 := by
    refine lt_of_le_of_lt hS_dim ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ((div_lt_one hlogq).mpr hH)
  exact ⟨S, hS_meas, hS_pi, hS_haar, hS_dim, hdim_lt⟩

/-! ### Exact marginal bridge `piInfTilted ↔ piTilted ↔ tiltedDensity_q` -/

lemma geomProdTilted_map_streamCons {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Measure.map streamCons ((geomPMFTilted ρ).prod (geomProdTilted ρ)) = geomProdTilted ρ := by
  have : IsProbabilityMeasure (geomPMFTilted ρ) := isProbabilityMeasure_geomPMFTilted hρ0 hρ1
  have := isProbabilityMeasure_geomProdTilted hρ0 hρ1
  unfold geomProdTilted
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
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi (fun _ => geomPMFTilted ρ)
    (fun n hn => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      have ⟨hm0, hms⟩ := Finset.mem_erase.mp hm
      have hpos : m - 1 + 1 = m := by omega
      rw [hpos]
      exact ht m hms)]
  have hprod_s' :
      ∏ n ∈ s', geomPMFTilted ρ (t (n + 1)) = ∏ m ∈ s.erase 0, geomPMFTilted ρ (t m) := by
    refine Finset.prod_nbij (fun n => n + 1) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      have ⟨hm0, hms⟩ := Finset.mem_erase.mp hm
      have hpos : m - 1 + 1 = m := by omega
      rw [hpos]
      exact Finset.mem_erase.mpr ⟨hm0, hms⟩
    · intro a _ b _ hab
      dsimp only at hab; omega
    · intro m hm
      have ⟨hm0, hms⟩ := Finset.mem_erase.mp hm
      exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨hm0, hms⟩, rfl⟩),
        by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hprod_s']
  by_cases h0 : 0 ∈ s
  · rw [ite_eq_left h0, Finset.mul_prod_erase s (fun i => geomPMFTilted ρ (t i)) h0]
  · rw [ite_eq_right h0, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

theorem piInfTilted_stationary (q : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Measure.map (fun p : ℕ × ZAdic q => step q p.1 p.2)
      ((geomPMFTilted ρ).prod (piInfTilted q ρ)) = piInfTilted q ρ := by
  have := isProbabilityMeasure_geomPMFTilted hρ0 hρ1
  have := isProbabilityMeasure_geomProdTilted hρ0 hρ1
  have hprod : (geomPMFTilted ρ).prod (piInfTilted q ρ) =
      Measure.map (Prod.map id (Phi q)) ((geomPMFTilted ρ).prod (geomProdTilted ρ)) := by
    unfold piInfTilted
    conv_lhs => rw [← Measure.map_id (μ := geomPMFTilted ρ)]
    exact Measure.map_prod_map (geomPMFTilted ρ) (geomProdTilted ρ) measurable_id (measurable_Phi q)
  rw [hprod, Measure.map_map (measurable_step q) (measurable_id.prodMap (measurable_Phi q))]
  have hcomp :
      (fun p : ℕ × ZAdic q => step q p.1 p.2) ∘ Prod.map id (Phi q) = Phi q ∘ streamCons := by
    funext ⟨k, ω⟩
    exact (Phi_cons q k ω).symm
  rw [hcomp, ← Measure.map_map (measurable_Phi q) measurable_streamCons,
    geomProdTilted_map_streamCons hρ0 hρ1]
  rfl

lemma piInfTilted_cylinder_disint (q r : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (a : ZMod (q ^ r)) :
    piInfTilted q ρ (cylinder q r a) =
      ∑' k : ℕ, ENNReal.ofReal (ρ * (1 - ρ) ^ k) *
        piInfTilted q ρ {x : ZAdic q | step q k x ∈ cylinder q r a} := by
  have := isProbabilityMeasure_geomPMFTilted hρ0 hρ1
  have := isProbabilityMeasure_piInfTilted q hρ0 hρ1
  have hmeas_pre :
      MeasurableSet ((fun p : ℕ × ZAdic q => step q p.1 p.2) ⁻¹' cylinder q r a) :=
    (measurable_step q) (measurableSet_cylinder q r a)
  have h := congrArg (fun μ : Measure (ZAdic q) => μ (cylinder q r a))
    (piInfTilted_stationary q hρ0 hρ1).symm
  rw [h, Measure.map_apply (measurable_step q) (measurableSet_cylinder q r a),
    Measure.prod_apply hmeas_pre, lintegral_geomPMFTilted]
  exact tsum_congr fun _ => rfl

lemma piInfTilted_cylinder_recurrence_succ {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (m : ℕ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (y : ZMod (q ^ (m + 1))) :
    piInfTilted q ρ (cylinder q (m + 1) y) =
      ENNReal.ofReal (1 - ρ) * piInfTilted q ρ (cylinder q (m + 1) (2 * y)) +
        if (2 * y).val % q = 1 then
          ENNReal.ofReal ρ *
            piInfTilted q ρ (cylinder q m ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ m)))
        else 0 := by
  rw [piInfTilted_cylinder_disint q (m + 1) hρ0 hρ1 y, tsum_eq_zero_add' CompleteLattice.summable]
  have htail :
      (∑' k : ℕ, ENNReal.ofReal (ρ * (1 - ρ) ^ (k + 1)) *
          piInfTilted q ρ {x : ZAdic q | step q (k + 1) x ∈ cylinder q (m + 1) y}) =
        ENNReal.ofReal (1 - ρ) * piInfTilted q ρ (cylinder q (m + 1) (2 * y)) := by
    rw [piInfTilted_cylinder_disint q (m + 1) hρ0 hρ1 (2 * y), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [step_succ_preimage_cylinder hq (m + 1) k y, pow_succ,
      show ρ * ((1 - ρ) ^ k * (1 - ρ)) = (1 - ρ) * (ρ * (1 - ρ) ^ k) by ring,
      ENNReal.ofReal_mul (by linarith), mul_assoc]
  rw [htail, add_comm]
  congr 1
  simp only [pow_zero, mul_one]
  rw [step_zero_preimage_cylinder hq (m + 1) y]
  by_cases hmod : (2 * y).val % q = 1
  · rw [ite_eq_left hmod]
    have hpre := psi_preimage_cylinder_of_mod_eq_one (q := q) (by omega) (2 * y) hmod
    rw [hpre]
    have hdiv : (((2 * y).val - 1) / q : ℕ) = ((2 * y).val / q : ℕ) := by
      have hd := Nat.div_add_mod (2 * y).val q
      rw [hmod] at hd
      have hsub : (2 * y).val - 1 = q * ((2 * y).val / q) := by omega
      rw [hsub, Nat.mul_div_right _ (by omega : 0 < q)]
    rw [hdiv]
  · rw [ite_eq_right hmod, psi_preimage_cylinder_of_mod_ne_one (by omega) (2 * y) hmod,
      measure_empty, mul_zero]

theorem piFinTilted_recurrence {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (y : ZMod (q ^ r)) :
    piFinTilted q ρ r y =
      (1 - ρ) * piFinTilted q ρ r (2 * y) +
        if (2 * y).val % q = 1 then
          ρ * piFinTilted q ρ (r - 1) ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ (r - 1)))
        else 0 := by
  have := isProbabilityMeasure_piInfTilted q hρ0 hρ1
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  unfold piFinTilted
  rw [piInfTilted_cylinder_recurrence_succ hq hq3 m hρ0 hρ1 y]
  have h1 : ENNReal.ofReal (1 - ρ) * piInfTilted q ρ (cylinder q (m + 1) (2 * y)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h2 : (if (2 * y).val % q = 1 then
      ENNReal.ofReal ρ * piInfTilted q ρ (cylinder q m ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ m)))
      else 0) ≠ ∞ := by
    split_ifs
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · simp
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  congr 1
  split_ifs
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ0.le]; simp
  · simp

lemma eq_zero_of_mul_two_contraction_tilted {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (r : ℕ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (f : ZMod (q ^ r) → ℝ) (hf : ∀ y : ZMod (q ^ r), f y = (1 - ρ) * f (2 * y)) :
    ∀ y : ZMod (q ^ r), f y = 0 := by
  have : NeZero (q ^ r) := neZero_pow_of_one_le (by omega) r
  have hbij : Function.Bijective (fun y : ZMod (q ^ r) => (2 : ZMod (q ^ r)) * y) := by
    refine ⟨fun a b hab => ?_, fun b => ⟨inv2Mod q r * b, by dsimp only; rw [← mul_assoc, two_mul_inv2Mod hq r, one_mul]⟩⟩
    have h := congrArg (inv2Mod q r * ·) hab
    rw [← mul_assoc, ← mul_assoc, inv2Mod_mul_two hq r, one_mul, one_mul] at h
    exact h
  have hsum_abs : ∑ y : ZMod (q ^ r), |f y| = (1 - ρ) * ∑ y : ZMod (q ^ r), |f y| := by
    calc
      ∑ y : ZMod (q ^ r), |f y|
        = ∑ y : ZMod (q ^ r), |(1 - ρ) * f (2 * y)| := Finset.sum_congr rfl fun y _ => by rw [hf y]
      _ = ∑ y : ZMod (q ^ r), (1 - ρ) * |f (2 * y)| :=
          Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_pos (by linarith)]
      _ = (1 - ρ) * ∑ y : ZMod (q ^ r), |f (2 * y)| := by rw [← Finset.mul_sum]
      _ = (1 - ρ) * ∑ y : ZMod (q ^ r), |f y| := by
          rw [Fintype.sum_bijective _ hbij _ (fun y => |f y|) (fun _ => rfl)]
  have hsum_zero : ∑ y : ZMod (q ^ r), |f y| = 0 := by nlinarith
  intro y
  have hle : |f y| ≤ ∑ z : ZMod (q ^ r), |f z| :=
    Finset.single_le_sum (fun z _ => abs_nonneg (f z)) (Finset.mem_univ y)
  exact abs_eq_zero.mp (le_antisymm (hle.trans_eq hsum_zero) (abs_nonneg _))

lemma piFinTilted_zero (q : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (y : ZMod (q ^ 0)) :
    piFinTilted q ρ 0 y = 1 := by
  have := isProbabilityMeasure_piInfTilted q hρ0 hρ1
  have : Subsingleton (ZMod (q ^ 0)) := by rw [pow_zero]; infer_instance
  unfold piFinTilted
  have huniv : cylinder q 0 y = Set.univ := by
    ext x
    simp only [ZAdic.mem_cylinder, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [huniv, measure_univ, ENNReal.toReal_one]

/-- **Exact Marginal Identification (`piFinTilted_eq_piTilted`):**
For every non-Wieferich prime `q ≥ 5`, `k ≥ 1`, and `ρ ∈ (0, 1)`, the level-`k` marginal of
`piInfTilted q ρ` on `ZMod (q^k)` coincides identically with `H015`'s `piTilted q ρ k`. -/
theorem piFinTilted_eq_piTilted {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ (k : ℕ) (hk : 1 ≤ k) (y : ZMod (q ^ k)),
      piFinTilted q ρ k y =
        piTilted q (by omega) ρ k hk ⟨y.val, by have : NeZero (q ^ k) := ⟨(Nat.pow_pos hq.pos).ne'⟩; exact y.val_lt⟩ := by
  have hodd : Odd q := prime_odd_of_three_le hq (by omega)
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro hk
    have : NeZero (q ^ (m + 1)) := ⟨(Nat.pow_pos hq.pos).ne'⟩
    have hdiff_rec : ∀ y : ZMod (q ^ (m + 1)),
        (piFinTilted q ρ (m + 1) y - piTilted q (by omega) ρ (m + 1) hk ⟨y.val, y.val_lt⟩) =
          (1 - ρ) * (piFinTilted q ρ (m + 1) (2 * y) -
            piTilted q (by omega) ρ (m + 1) hk ⟨(2 * y).val, (2 * y).val_lt⟩) := by
      intro y
      have hrec1 := piFinTilted_recurrence hodd (by omega) (by omega : 1 ≤ m + 1) hρ0 hρ1 y
      have h2val : (2 * y).val = (2 * y.val) % q ^ (m + 1) := by
        have hcast : (2 * y : ZMod (q ^ (m + 1))) = ((2 * y.val : ℕ) : ZMod (q ^ (m + 1))) := by
          simp
        rw [hcast, ZMod.val_natCast]
      have h2mod : (2 * y).val % q = (2 * y.val) % q := by
        have hdvd_m : q ∣ q ^ (m + 1) := by
          have := Nat.pow_dvd_pow q (by omega : 1 ≤ m + 1)
          simpa only [pow_one] using this
        rw [h2val, Nat.mod_mod_of_dvd _ hdvd_m]
      cases m with
      | zero =>
        -- Base case `k = 1`: `piTilted` at `k = 1` satisfies `f y = (1 - ρ) f (2y) + ρ * 1[(2y)%q = 1]`.
        have hpi1_rec :
            piTilted q (by omega) ρ 1 (by omega) ⟨y.val, y.val_lt⟩ =
              (1 - ρ) * piTilted q (by omega) ρ 1 (by omega) ⟨(2 * y).val, (2 * y).val_lt⟩ +
                if (2 * y).val % q = 1 then ρ else 0 := by
          have hdvd1 : q ∣ q ^ 1 := by simp
          cases hcos : cosetExpQ q y.val with
          | none =>
            have hnot1 : (2 * y.val) % q ≠ 1 := by
              have hnone := (cosetExpQ_eq_none_iff q y.val).mp hcos
              exact hnone ⟨0, dq_pos hq (by omega)⟩
            have hcos2 : cosetExpQ q (2 * y).val = none := by
              rw [h2val, cosetExpQ_eq_none_iff]
              intro e he
              rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ hdvd1, ← Nat.mul_mod] at he
              have hnone := (cosetExpQ_eq_none_iff q y.val).mp hcos
              by_cases hlt : e.val + 1 < dq q
              · apply hnone ⟨e.val + 1, hlt⟩
                have : 2 ^ (e.val + 1 + 1) * y.val = 2 ^ (e.val + 1) * (2 * y.val) := by rw [pow_succ]; ring
                rwa [this]
              · have heq : e.val + 1 = dq q := by omega
                apply hnone ⟨0, dq_pos hq (by omega)⟩
                have h1 : (2 ^ dq q * (2 * y.val)) % q = (2 * y.val) % q := by
                  rw [Nat.mul_mod, two_pow_dq_mod hq (by omega), one_mul, Nat.mod_mod]
                rw [heq] at he; rw [h1] at he; exact he
            unfold piTilted
            dsimp only
            rw [hcos, hcos2, h2mod]
            simp [hnot1]
          | some e =>
            have hrho1 : ∀ j : Fin (q ^ (1 - 1)), rhoTilted q (by omega) ρ 1 (by omega) j =
                ρ / (1 - (1 - ρ) ^ dq q) := fun _ => rfl
            by_cases he0 : e.val = 0
            · have h2y1 : (2 * y.val) % q = 1 := by
                have h := (cosetExpQ_eq_some_iff hq (by omega) y.val e).mp hcos
                simpa [he0] using h
              let eLast : Fin (dq q) := ⟨dq q - 1, by have := dq_pos hq (by omega); omega⟩
              have hcos2 : cosetExpQ q (2 * y).val = some eLast := by
                rw [h2val, cosetExpQ_eq_some_iff hq (by omega), Nat.mul_mod,
                  Nat.mod_mod_of_dvd _ hdvd1, ← Nat.mul_mod]
                have hexp : eLast.val + 1 = dq q := by have := dq_pos hq (by omega); dsimp only [eLast]; omega
                rw [hexp, Nat.mul_mod, two_pow_dq_mod hq (by omega), one_mul, Nat.mod_mod]
                exact h2y1
              unfold piTilted
              simp only [hcos, hcos2, he0, pow_zero, one_mul, hrho1, h2mod, ite_eq_left h2y1]
              have hdq_pos := dq_pos hq (by omega)
              have hpow : (1 - ρ) * (1 - ρ) ^ (dq q - 1) = (1 - ρ) ^ dq q := by
                conv_rhs => rw [show dq q = (dq q - 1) + 1 by omega, pow_succ]
                ring
              rcases one_sub_rho_pow_dq_mem_Ioo hq (by omega) hρ0 hρ1 with ⟨_, hr1⟩
              have hne : 1 - (1 - ρ) ^ dq q ≠ 0 := by linarith
              field_simp [hne]
              nlinarith [hpow]
            · have hnot1 : (2 * y.val) % q ≠ 1 := by
                intro h1
                have h0 : cosetExpQ q y.val = some ⟨0, dq_pos hq (by omega)⟩ :=
                  (cosetExpQ_eq_some_iff hq (by omega) y.val ⟨0, dq_pos hq (by omega)⟩).mpr (by simpa using h1)
                rw [h0] at hcos
                have := Option.some.inj hcos
                exact he0 (congrArg Fin.val this.symm)
              let ePrev : Fin (dq q) := ⟨e.val - 1, by omega⟩
              have hcos2 : cosetExpQ q (2 * y).val = some ePrev := by
                rw [h2val, cosetExpQ_eq_some_iff hq (by omega), Nat.mul_mod,
                  Nat.mod_mod_of_dvd _ hdvd1, ← Nat.mul_mod]
                have h1 : ePrev.val + 1 = e.val := by dsimp only [ePrev]; omega
                have hexp : 2 ^ (ePrev.val + 1) * (2 * y.val) = 2 ^ (e.val + 1) * y.val := by
                  rw [h1, Nat.pow_succ 2 e.val]; ring
                rw [hexp]
                exact (cosetExpQ_eq_some_iff hq (by omega) y.val e).mp hcos
              unfold piTilted
              simp only [hcos, hcos2, hrho1, h2mod, ite_eq_right hnot1, add_zero]
              have hpow : (1 - ρ) * (1 - ρ) ^ ePrev.val = (1 - ρ) ^ e.val := by
                have h1 : ePrev.val + 1 = e.val := by dsimp only [ePrev]; omega
                rw [← h1, pow_succ]; ring
              linarith [mul_assoc (1 - ρ) ((1 - ρ) ^ ePrev.val) (ρ / (1 - (1 - ρ) ^ dq q)),
                congrArg (· * (ρ / (1 - (1 - ρ) ^ dq q))) hpow]
        simp only [piFinTilted_zero q hρ0 hρ1, mul_one] at hrec1
        linarith
      | succ n =>
        -- Inductive step `k = n + 2 ≥ 2`: direct match with `piTilted_transfer_eq`!
        have hrec2 := piTilted_transfer_eq hq hq5 hW (k := n + 2) (by omega) hρ0 hρ1 ⟨y.val, y.val_lt⟩
        have h2fin : (⟨(2 * y.val) % q ^ (n + 2), Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ : Fin (q ^ (n + 2))) =
            ⟨(2 * y).val, (2 * y).val_lt⟩ := Fin.ext h2val.symm
        rw [h2fin, ← h2mod] at hrec2
        have hlt_anc : ((2 * y).val - 1) / q < q ^ (n + 1) :=
          div_q_lt_pow_pred hq.pos (by omega : 1 ≤ n + 2)
            (lt_of_le_of_lt (Nat.sub_le _ _) (2 * y).val_lt)
        have hprev :
            piFinTilted q ρ (n + 1) ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ (n + 1))) =
              piTilted q (by omega) ρ (n + 1) (by omega) ⟨(((2 * y).val - 1) / q), hlt_anc⟩ := by
          have : NeZero (q ^ (n + 1)) := ⟨(Nat.pow_pos hq.pos).ne'⟩
          rw [ih (by omega)]
          congr 1
          apply Fin.ext
          dsimp only
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_anc]
        have hrec2_eq :
            piTilted q (by omega) ρ (n + 2) (by omega) ⟨y.val, y.val_lt⟩ =
              (1 - ρ) * piTilted q (by omega) ρ (n + 2) (by omega) ⟨(2 * y).val, (2 * y).val_lt⟩ +
                if (2 * y).val % q = 1 then
                  ρ * piFinTilted q ρ (n + 1) ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ (n + 1)))
                else 0 := by
          rw [hrec2]
          congr 1
          split_ifs
          · congr 1
            rw [hprev]
            congr 1
            exact Fin.ext (by simp [h2val])
          · rfl
        have hrec1' :
            piFinTilted q ρ (n + 2) y =
              (1 - ρ) * piFinTilted q ρ (n + 2) (2 * y) +
                if (2 * y).val % q = 1 then
                  ρ * piFinTilted q ρ (n + 1) ((((2 * y).val - 1) / q : ℕ) : ZMod (q ^ (n + 1)))
                else 0 := hrec1
        linarith
    intro y
    exact sub_eq_zero.mp (eq_zero_of_mul_two_contraction_tilted hodd (by omega) (m + 1) hρ0 hρ1 _ hdiff_rec y)

/-- Base-coset slice identification: `piInfTilted` evaluated on `resQ q k i` equals `rhoTilted`. -/
theorem piFinTilted_resQ_eq_rhoTilted {q k : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 1 ≤ k) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (i : Fin (q ^ (k - 1))) :
    piFinTilted q ρ k ((resQ q k i : ℕ) : ZMod (q ^ k)) =
      rhoTilted q (by omega) ρ k hk i := by
  have : NeZero (q ^ k) := ⟨(Nat.pow_pos hq.pos).ne'⟩
  rw [piFinTilted_eq_piTilted hq hq5 hW hρ0 hρ1 k hk]
  have hlt : resQ q k i < q ^ k := resQ_lt (by omega) hk i
  have hval : (((resQ q k i : ℕ) : ZMod (q ^ k)).val) = resQ q k i := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hfin : (⟨((resQ q k i : ℕ) : ZMod (q ^ k)).val, ZMod.val_lt _⟩ : Fin (q ^ k)) =
      ⟨resQ q k i, hlt⟩ := Fin.ext hval
  rw [hfin, piTilted_resQ hq (by omega) hk ρ i]

/-- Projective fine-scale `L¹` mixing on the base coset `Fin (q^(n-1))` (the `q ≥ 5` analogue
of Tao Proposition 1.14 / `H017` `TV_1^(1)`). -/
def HasProjectiveL1MixingQ (q : ℕ) (hq : 3 ≤ q) (lam : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M0 : ℕ, ∃ hM0 : 1 ≤ M0, ∀ (m n : ℕ) (hm : M0 ≤ m) (hmn : m ≤ n),
    ((q : ℝ) ^ (n - 1))⁻¹ *
      ∑ i : Fin (q ^ (n - 1)),
        |tiltedDensity_q q n n hq (by omega) lam i -
          tiltedDensity_q q m m hq (by omega) lam (projToQ q n m hq i)| < ε

/-- Helper: base-coset trace of `typicalEventTilted` has vanishing cardinality fraction and
captures full base-coset mass `C1_q` in the entropy-subcritical regime `H(Geom(ρ)) < log q`. -/
lemma baseCoset_typical_trace {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (hH : geomEntropy (1 - lam⁻¹) < Real.log (q : ℝ)) :
    ∃ A : ∀ n, Finset (Fin (q ^ (bcLevel n - 1))),
      Tendsto (fun n => ((A n).card : ℝ) / (q : ℝ) ^ (bcLevel n - 1)) atTop (𝓝 0) ∧
      Tendsto (fun n => ∑ i ∈ A n, rhoTilted q (by omega) (1 - lam⁻¹) (bcLevel n)
        (Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)) i)
        atTop (𝓝 (C1_q q lam)) := by
  set ρ : ℝ := 1 - lam⁻¹
  have hρ0 : 0 < ρ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  have hρ1 : ρ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam))
  have h1ρ : 0 < 1 - ρ := by linarith
  have hlog1 : 0 < -Real.log (1 - ρ) := by linarith [Real.log_neg h1ρ (by linarith : 1 - ρ < 1)]
  set δ : ℝ := (Real.log (q : ℝ) - geomEntropy ρ) / (2 * (-Real.log (1 - ρ)))
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  have hsub : geomEntropy ρ + δ * (-Real.log (1 - ρ)) < Real.log (q : ℝ) := by
    dsimp only [δ]
    have hne : Real.log (1 - ρ) ≠ 0 := by linarith
    have hmul : (Real.log (q : ℝ) - geomEntropy ρ) / (2 * (-Real.log (1 - ρ))) * (-Real.log (1 - ρ)) =
        (Real.log (q : ℝ) - geomEntropy ρ) / 2 := by
      field_simp [hne]
    rw [hmul]; linarith
  let r : ℕ → ℕ := bcLevel
  have hr_pos : ∀ n, 1 ≤ r n := fun n => Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
  let T : ∀ n, Finset (ZMod (q ^ r n)) := fun n =>
    typicalResidues q (r n) ⌊(1 / ρ + δ) * (r n : ℝ)⌋₊
  let A : ∀ n, Finset (Fin (q ^ (r n - 1))) := fun n =>
    Finset.univ.filter fun i => ((resQ q (r n) i : ℕ) : ZMod (q ^ r n)) ∈ T n
  have hinj : ∀ n, Function.Injective
      (fun i : Fin (q ^ (r n - 1)) => ((resQ q (r n) i : ℕ) : ZMod (q ^ r n))) := by
    intro n a b hab
    have : NeZero (q ^ r n) := ⟨(Nat.pow_pos hq.pos).ne'⟩
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (resQ_lt (by omega) (hr_pos n) a),
      Nat.mod_eq_of_lt (resQ_lt (by omega) (hr_pos n) b)] at hval
    unfold resQ at hval
    have hmul : q * a.val = q * b.val := Nat.add_right_cancel hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq.pos hmul)
  refine ⟨A, ?_, ?_⟩
  · -- Cardinality fraction `|A n| / q^(r n - 1) → 0`.
    have hcard_le : ∀ n, ((A n).card : ℝ) / (q : ℝ) ^ (r n - 1) ≤
        (q : ℝ) * Real.exp ((r n : ℝ) * (geomEntropy ρ + δ * (-Real.log (1 - ρ)) - Real.log (q : ℝ))) := by
      intro n
      have himg_sub : (A n).image (fun i => ((resQ q (r n) i : ℕ) : ZMod (q ^ r n))) ⊆ T n := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
      have hcard : (A n).card ≤ (T n).card := by
        rw [← Finset.card_image_of_injective (A n) (hinj n)]
        exact Finset.card_le_card himg_sub
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hmul_q : (q : ℝ) ^ (r n - 1) * (q : ℝ) = (q : ℝ) ^ (r n) := by
        rw [← pow_succ, Nat.sub_add_cancel (hr_pos n)]
      have hqexp : ((q : ℝ) ^ (r n))⁻¹ = Real.exp (-(r n : ℝ) * Real.log (q : ℝ)) := by
        rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hq_pos]
      have hle_T := card_typicalResidues_le_exp (q := q) (r := r n) hρ0 hρ1 hδ_pos
      calc
        ((A n).card : ℝ) / (q : ℝ) ^ (r n - 1)
          ≤ ((T n).card : ℝ) / (q : ℝ) ^ (r n - 1) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        _ = (q : ℝ) * (((T n).card : ℝ) * ((q : ℝ) ^ (r n))⁻¹) := by
            rw [← hmul_q]; field_simp [hq_pos.ne']
        _ ≤ (q : ℝ) * (Real.exp ((r n : ℝ) * (geomEntropy ρ + δ * (-Real.log (1 - ρ)))) *
              Real.exp (-(r n : ℝ) * Real.log (q : ℝ))) := by
            rw [← hqexp]; gcongr
        _ = (q : ℝ) * Real.exp ((r n : ℝ) * (geomEntropy ρ + δ * (-Real.log (1 - ρ)) - Real.log (q : ℝ))) := by
            rw [← Real.exp_add]; congr 2; ring
    have hc_lt : Real.exp (geomEntropy ρ + δ * (-Real.log (1 - ρ)) - Real.log (q : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have htend0 : Tendsto (fun n =>
        (q : ℝ) * Real.exp ((r n : ℝ) * (geomEntropy ρ + δ * (-Real.log (1 - ρ)) - Real.log (q : ℝ))))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun n =>
          Real.exp (geomEntropy ρ + δ * (-Real.log (1 - ρ)) - Real.log (q : ℝ)) ^ r n)
          atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hc_lt).comp
          (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by unfold r bcLevel; nlinarith⟩)
      have hmul := hpow.const_mul (q : ℝ)
      rw [mul_zero] at hmul
      refine hmul.congr fun n => ?_
      rw [← Real.exp_natCast_mul]
    exact squeeze_zero (fun n => by positivity) hcard_le htend0
  · -- Base-coset mass captured by `A n` converges to `C1_q q lam`.
    have hsum_all : ∀ n, ∑ i : Fin (q ^ (r n - 1)), rhoTilted q (by omega) ρ (r n) (hr_pos n) i = C1_q q lam := by
      intro n
      rw [rhoTilted_sum hq hq5 hW (hr_pos n) hρ0 hρ1]
      unfold C1_q
      have h1 : 1 - ρ = lam⁻¹ := by dsimp only [ρ]; ring
      rw [h1, inv_pow]
    have hcompl_le : ∀ n,
        C1_q q lam - ∑ i ∈ A n, rhoTilted q (by omega) ρ (r n) (hr_pos n) i ≤
          ((1 - ρ) / ρ ^ 2) / (δ ^ 2 * (r n : ℝ)) := by
      intro n
      have := isProbabilityMeasure_piInfTilted q hρ0 hρ1
      have hdiff : C1_q q lam - ∑ i ∈ A n, rhoTilted q (by omega) ρ (r n) (hr_pos n) i =
          ∑ i ∈ (A n)ᶜ, rhoTilted q (by omega) ρ (r n) (hr_pos n) i := by
        rw [← hsum_all n, ← Finset.sum_add_sum_compl (A n)]
        ring
      rw [hdiff]
      have hsum_pi :
          ∑ i ∈ (A n)ᶜ, rhoTilted q (by omega) ρ (r n) (hr_pos n) i =
            (piInfTilted q ρ (⋃ i ∈ (A n)ᶜ,
              cylinder q (r n) ((resQ q (r n) i : ℕ) : ZMod (q ^ r n)))).toReal := by
        rw [measure_biUnion_finset]
        · rw [ENNReal.toReal_sum fun i _ => measure_ne_top _ _]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (piFinTilted_resQ_eq_rhoTilted hq hq5 hW (hr_pos n) hρ0 hρ1 i).symm
        · intro a _ b _ hab
          change Disjoint (cylinder q (r n) _) (cylinder q (r n) _)
          rw [Set.disjoint_left]
          intro x ha hb
          exact hab (hinj n (ha.symm.trans hb))
        · intro i _; exact measurableSet_cylinder q (r n) _
      rw [hsum_pi]
      have hsub_compl :
          (⋃ i ∈ (A n)ᶜ, cylinder q (r n) ((resQ q (r n) i : ℕ) : ZMod (q ^ r n))) ⊆
            (typicalEventTilted q ρ δ n)ᶜ := by
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
        intro hxev
        rcases Set.mem_iUnion₂.mp hxev with ⟨a, ha, hxa⟩
        have heq : ((resQ q (r n) i : ℕ) : ZMod (q ^ r n)) = a := hxi.symm.trans hxa
        have hiA : i ∈ A n := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq ▸ ha⟩
        exact (Finset.mem_compl.mp hi) hiA
      have hmeas_le :
          piInfTilted q ρ (⋃ i ∈ (A n)ᶜ, cylinder q (r n) ((resQ q (r n) i : ℕ) : ZMod (q ^ r n))) ≤
            ENNReal.ofReal (((1 - ρ) / ρ ^ 2) / (δ ^ 2 * (r n : ℝ))) :=
        (measure_mono hsub_compl).trans (piInfTilted_typicalEvent_compl_le q hρ0 hρ1 hδ_pos n)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (div_nonneg (by linarith) (sq_nonneg ρ)) (by positivity)))
    have hlow : ∀ n, C1_q q lam - ((1 - ρ) / ρ ^ 2) / (δ ^ 2 * (r n : ℝ)) ≤
        ∑ i ∈ A n, rhoTilted q (by omega) ρ (r n) (hr_pos n) i := fun n => by
      linarith [hcompl_le n]
    have hhigh : ∀ n, ∑ i ∈ A n, rhoTilted q (by omega) ρ (r n) (hr_pos n) i ≤ C1_q q lam := by
      intro n
      rw [← hsum_all n]
      exact Finset.sum_le_univ_sum_of_nonneg fun i =>
        (rhoTilted_pos hq hq5 hW (hr_pos n) hρ0 hρ1 i).le
    have herr_zero : Tendsto (fun n => ((1 - ρ) / ρ ^ 2) / (δ ^ 2 * (r n : ℝ))) atTop (𝓝 0) := by
      have hr_top : Tendsto (fun n => δ ^ 2 * (r n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (sq_pos_of_pos hδ_pos)
          (tendsto_natCast_atTop_atTop.comp
            (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by unfold r bcLevel; nlinarith⟩))
      exact tendsto_const_nhds.div_atTop hr_top
    have hlow_tend : Tendsto (fun n => C1_q q lam - ((1 - ρ) / ρ ^ 2) / (δ ^ 2 * (r n : ℝ)))
        atTop (𝓝 (C1_q q lam)) := by
      simpa using tendsto_const_nhds.sub herr_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend tendsto_const_nhds hlow hhigh

/-- **Pillar D2 Theorem 3 (`not_l1Mixing_of_entropy_lt_log`):**
For every non-Wieferich prime `q ≥ 5` and every `λ > 1` with `H(Geom(1 - λ⁻¹)) < log q`
(including the entire dark band `ρ ∈ (ρ_H(q), log 2 / log q)` where `Wave 252` Fourier decay holds),
projective fine-scale `L¹` mixing `HasProjectiveL1MixingQ` is unconditionally **FALSE**. -/
theorem not_l1Mixing_of_entropy_lt_log {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (hH : geomEntropy (1 - lam⁻¹) < Real.log (q : ℝ)) :
    ¬ HasProjectiveL1MixingQ q (by omega) lam := by
  intro hmix
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  rcases hmix (C1_q q lam / 2) (half_pos hC1) with ⟨M0, hM0, hosc⟩
  rcases baseCoset_typical_trace hq hq5 hW hlam hH with ⟨A, hfrac0, hmass⟩
  let r : ℕ → ℕ := bcLevel
  have hr_pos : ∀ n, 1 ≤ r n := fun n => Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
  have hr_top : Tendsto r atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by unfold r bcLevel; nlinarith⟩
  -- Fix `m = M0` and let `Mmax = max_{Fin (q^(M0-1))} f_{M0}` (finite maximum).
  have : Nonempty (Fin (q ^ (M0 - 1))) := ⟨⟨0, Nat.pow_pos hq.pos⟩⟩
  set Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin (q ^ (M0 - 1)) => tiltedDensity_q q M0 M0 (by omega) hM0 lam j)
  have hMmax_le : ∀ j : Fin (q ^ (M0 - 1)),
      tiltedDensity_q q M0 M0 (by omega) hM0 lam j ≤ Mmax := fun j =>
    Finset.le_sup' (fun j => tiltedDensity_q q M0 M0 (by omega) hM0 lam j) (Finset.mem_univ j)
  -- For all sufficiently large `n`, `M0 ≤ r n`, so `mass(A n) ≤ osc(M0, r n) + Mmax * frac(A n)`.
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      ∑ i ∈ A n, rhoTilted q (by omega) (1 - lam⁻¹) (r n) (hr_pos n) i ≤
        C1_q q lam / 2 + Mmax * (((A n).card : ℝ) / (q : ℝ) ^ (r n - 1)) := by
    filter_upwards [hr_top.eventually (eventually_ge_atTop M0)] with n hn
    have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ (r n - 1) := by positivity
    have hterm : ∀ i : Fin (q ^ (r n - 1)),
        rhoTilted q (by omega) (1 - lam⁻¹) (r n) (hr_pos n) i ≤
          ((q : ℝ) ^ (r n - 1))⁻¹ *
            |tiltedDensity_q q (r n) (r n) (by omega) (hr_pos n) lam i -
              tiltedDensity_q q M0 M0 (by omega) hM0 lam (projToQ q (r n) M0 (by omega) i)| +
          ((q : ℝ) ^ (r n - 1))⁻¹ * Mmax := by
      intro i
      have hdens : tiltedDensity_q q (r n) (r n) (by omega) (hr_pos n) lam i =
          (q : ℝ) ^ (r n - 1) * rhoTilted q (by omega) (1 - lam⁻¹) (r n) (hr_pos n) i := by
        unfold tiltedDensity_q; simp [projToQ_self]
      have habs := le_abs_self
        (tiltedDensity_q q (r n) (r n) (by omega) (hr_pos n) lam i -
          tiltedDensity_q q M0 M0 (by omega) hM0 lam (projToQ q (r n) M0 (by omega) i))
      have hfm := hMmax_le (projToQ q (r n) M0 (by omega) i)
      have h1 : (q : ℝ) ^ (r n - 1) * rhoTilted q (by omega) (1 - lam⁻¹) (r n) (hr_pos n) i ≤
          |tiltedDensity_q q (r n) (r n) (by omega) (hr_pos n) lam i -
            tiltedDensity_q q M0 M0 (by omega) hM0 lam (projToQ q (r n) M0 (by omega) i)| + Mmax := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hqpow_pos.le)
      rw [inv_mul_cancel_left₀ hqpow_pos.ne', mul_add] at hmul
      exact hmul
    have hsum1 :
        ∑ i ∈ A n, rhoTilted q (by omega) (1 - lam⁻¹) (r n) (hr_pos n) i ≤
          ((q : ℝ) ^ (r n - 1))⁻¹ *
            (∑ i : Fin (q ^ (r n - 1)),
              |tiltedDensity_q q (r n) (r n) (by omega) (hr_pos n) lam i -
                tiltedDensity_q q M0 M0 (by omega) hM0 lam (projToQ q (r n) M0 (by omega) i)|) +
          Mmax * (((A n).card : ℝ) / (q : ℝ) ^ (r n - 1)) := by
      calc
        ∑ i ∈ A n, rhoTilted q (by omega) (1 - lam⁻¹) (r n) (hr_pos n) i
          ≤ ∑ i ∈ A n, (((q : ℝ) ^ (r n - 1))⁻¹ *
              |tiltedDensity_q q (r n) (r n) (by omega) (hr_pos n) lam i -
                tiltedDensity_q q M0 M0 (by omega) hM0 lam (projToQ q (r n) M0 (by omega) i)| +
              ((q : ℝ) ^ (r n - 1))⁻¹ * Mmax) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = ((q : ℝ) ^ (r n - 1))⁻¹ *
              (∑ i ∈ A n,
                |tiltedDensity_q q (r n) (r n) (by omega) (hr_pos n) lam i -
                  tiltedDensity_q q M0 M0 (by omega) hM0 lam (projToQ q (r n) M0 (by omega) i)|) +
            Mmax * (((A n).card : ℝ) / (q : ℝ) ^ (r n - 1)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ _ := by
            have hle_u : ∑ i ∈ A n,
                |tiltedDensity_q q (r n) (r n) (by omega) (hr_pos n) lam i -
                  tiltedDensity_q q M0 M0 (by omega) hM0 lam (projToQ q (r n) M0 (by omega) i)| ≤
                ∑ i : Fin (q ^ (r n - 1)),
                  |tiltedDensity_q q (r n) (r n) (by omega) (hr_pos n) lam i -
                    tiltedDensity_q q M0 M0 (by omega) hM0 lam (projToQ q (r n) M0 (by omega) i)| :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
            gcongr
    have hosc_n := hosc M0 (r n) le_rfl hn
    linarith
  have hrhs_tend : Tendsto (fun n => C1_q q lam / 2 + Mmax * (((A n).card : ℝ) / (q : ℝ) ^ (r n - 1)))
      atTop (𝓝 (C1_q q lam / 2)) := by
    simpa using tendsto_const_nhds.add (hfrac0.const_mul Mmax)
  have hlim_le : C1_q q lam ≤ C1_q q lam / 2 := le_of_tendsto_of_tendsto hmass hrhs_tend hle_ev
  linarith

/-- **Pillar D2 Theorem 4 (`not_coreWitnessQ_of_entropy_lt_log`):**
For every non-Wieferich prime `q ≥ 5` and every `λ > 1` with `H(Geom(1 - λ⁻¹)) < log q`
(including the entire dark band `ρ ∈ (ρ_H(q), log 2 / log q)`), no `CoreWitnessQ` exists. -/
theorem not_coreWitnessQ_of_entropy_lt_log {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (hH : geomEntropy (1 - lam⁻¹) < Real.log (q : ℝ)) :
    IsEmpty (CoreWitnessQ q (by omega) lam) := by
  refine ⟨fun W => ?_⟩
  rcases persistent_cylinder_of_coreWitnessQ hq hq5 hW hlam W with ⟨N0, u0, hpers⟩
  have hfloor := spine_spreading_persistent hq hq5 hW hlam (W.depth_pos N0) u0 hpers
  set c : ℝ := betaSpread q lam (W.depth N0) (W.mark / 2)
  have hc : 0 < c := betaSpread_pos hq hq5 hlam (half_pos W.mark_pos)
  rcases baseCoset_typical_trace hq hq5 hW hlam hH with ⟨A, hfrac0, hmass⟩
  let r : ℕ → ℕ := bcLevel
  have hr_pos : ∀ n, 1 ≤ r n := fun n => Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
  -- Outside `A n`, every residue `i ∈ (A n)ᶜ` has `rhoTilted ≥ c / q^(r n - 1)`.
  have hcompl_ge : ∀ n,
      c * (1 - ((A n).card : ℝ) / (q : ℝ) ^ (r n - 1)) ≤
        C1_q q lam - ∑ i ∈ A n, rhoTilted q (by omega) (1 - lam⁻¹) (r n) (hr_pos n) i := by
    intro n
    have hsum_all : ∑ i : Fin (q ^ (r n - 1)), rhoTilted q (by omega) (1 - lam⁻¹) (r n) (hr_pos n) i =
        C1_q q lam := by
      have hρ0 : 0 < 1 - lam⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
      have hρ1 : 1 - lam⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam))
      rw [rhoTilted_sum hq hq5 hW (hr_pos n) hρ0 hρ1]
      unfold C1_q; rw [show 1 - (1 - lam⁻¹) = lam⁻¹ by ring, inv_pow]
    have hdiff : C1_q q lam - ∑ i ∈ A n, rhoTilted q (by omega) (1 - lam⁻¹) (r n) (hr_pos n) i =
        ∑ i ∈ (A n)ᶜ, rhoTilted q (by omega) (1 - lam⁻¹) (r n) (hr_pos n) i := by
      rw [← hsum_all, ← Finset.sum_add_sum_compl (A n)]; ring
    rw [hdiff]
    have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ (r n - 1) := by positivity
    have hlow_each : ∀ i ∈ (A n)ᶜ,
        c / (q : ℝ) ^ (r n - 1) ≤ rhoTilted q (by omega) (1 - lam⁻¹) (r n) (hr_pos n) i := by
      intro i _
      have hf := hfloor (r n) (hr_pos n) i
      unfold tiltedDensity_q at hf
      simp only [projToQ_self] at hf
      exact (div_le_iff₀ hqpow_pos).mpr (by linarith)
    have hsum_ge : (((A n)ᶜ).card : ℝ) * (c / (q : ℝ) ^ (r n - 1)) ≤
        ∑ i ∈ (A n)ᶜ, rhoTilted q (by omega) (1 - lam⁻¹) (r n) (hr_pos n) i := by
      calc
        (((A n)ᶜ).card : ℝ) * (c / (q : ℝ) ^ (r n - 1))
          = ∑ _i ∈ (A n)ᶜ, (c / (q : ℝ) ^ (r n - 1)) := by simp
        _ ≤ _ := Finset.sum_le_sum hlow_each
    have hcard_compl : (((A n)ᶜ).card : ℝ) = (q : ℝ) ^ (r n - 1) - ((A n).card : ℝ) := by
      have h := Finset.card_compl (A n)
      rw [Fintype.card_fin] at h
      have hle : (A n).card ≤ q ^ (r n - 1) := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (A n)
      rw [h, Nat.cast_sub hle, Nat.cast_pow]
    rw [hcard_compl] at hsum_ge
    have heq : ((q : ℝ) ^ (r n - 1) - ((A n).card : ℝ)) * (c / (q : ℝ) ^ (r n - 1)) =
        c * (1 - ((A n).card : ℝ) / (q : ℝ) ^ (r n - 1)) := by
      field_simp [hqpow_pos.ne']
    linarith
  have hlhs_tend : Tendsto (fun n => c * (1 - ((A n).card : ℝ) / (q : ℝ) ^ (r n - 1)))
      atTop (𝓝 c) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hfrac0).const_mul c
    simpa [r] using h1
  have hrhs_tend : Tendsto (fun n =>
      C1_q q lam - ∑ i ∈ A n, rhoTilted q (by omega) (1 - lam⁻¹) (r n) (hr_pos n) i)
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := C1_q q lam)).sub hmass
    simpa [r] using h1
  have hc_le : c ≤ 0 := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hcompl_ge)
  linarith

/-- **Dark-Band Specialization (`dark_band_no_go`):**
Across the nonempty dark band `ρ ∈ (ρ_H(q), log 2 / log q)` (where `ρ * log q < log 2` holds),
both `HasProjectiveL1MixingQ` and `CoreWitnessQ` fail unconditionally at `λ = (1 - ρ)⁻¹`. -/
theorem dark_band_no_go {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ : ℝ} (hρ_lo : rhoH (q : ℝ) < ρ) (hρ_hi : ρ < Real.log 2 / Real.log (q : ℝ)) :
    ρ * Real.log (q : ℝ) < Real.log 2 ∧
    ¬ HasProjectiveL1MixingQ q (by omega) (1 - ρ)⁻¹ ∧
    IsEmpty (CoreWitnessQ q (by omega) (1 - ρ)⁻¹) := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hchain := four_threshold_chain hq4
  have hρ0 : 0 < ρ := lt_trans (lt_trans (by positivity) hchain.1) (lt_trans hchain.2.1 hρ_lo)
  have hρ1 : ρ < 1 := lt_trans hρ_hi (lt_trans hchain.2.2.2 (by norm_num))
  have hlam : 1 < (1 - ρ)⁻¹ := one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩
  have hlam_eq : 1 - ((1 - ρ)⁻¹)⁻¹ = ρ := by rw [inv_inv]; ring
  have hH : geomEntropy ρ < Real.log (q : ℝ) := geomEntropy_lt_log_of_gt_rhoH hq4 hρ_lo hρ1
  refine ⟨(lt_div_iff₀ hlogq).mp hρ_hi, ?_, ?_⟩
  · rw [← hlam_eq] at hH
    exact not_l1Mixing_of_entropy_lt_log hq hq5 hW hlam hH
  · rw [← hlam_eq] at hH
    exact not_coreWitnessQ_of_entropy_lt_log hq hq5 hW hlam hH

/-! ## Pillar D3 — Exact `ConcreteKernel` `D_KL`-Vise Obstruction (`q ≥ 5`, `ρ < 1/2`) -/

/-- Exact tilted interval-counting kernel bound generalizing El Jaouhari's
`ConcreteKernel.fixed_total_residue_weight` (`(B * 2^A / q^(d+m) + 1) * q^(d+m) * ρ^d (1-ρ)^(A-d)`). -/
def concreteKernelBound (q : ℕ) (ρ B : ℝ) (d m A : ℕ) : ℝ :=
  B * (2 * ρ) ^ d * (2 * (1 - ρ)) ^ (A - d) +
    (q : ℝ) ^ (d + m) * ρ ^ d * (1 - ρ) ^ (A - d)

/-- Exact exponential identity for Term 1 of `concreteKernelBound`. -/
lemma concreteKernel_term1_log {ρ B : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hB : 0 < B)
    {d A : ℕ} (hdA : d ≤ A) :
    Real.log (B * (2 * ρ) ^ d * (2 * (1 - ρ)) ^ (A - d)) =
      Real.log B + (d : ℝ) * geomKLHalf ρ +
        ((A : ℝ) - (d : ℝ) / ρ) * Real.log (2 * (1 - ρ)) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  rw [Real.log_mul (mul_pos hB (pow_pos (by positivity) d)).ne' (pow_pos (by positivity) _).ne',
    Real.log_mul hB.ne' (pow_pos (by positivity) d).ne',
    Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) hρ0.ne',
    Real.log_mul (by norm_num) h1ρ.ne', Nat.cast_sub hdA]
  unfold geomKLHalf geomEntropy
  field_simp [hρ0.ne']
  ring

/-- Exact exponential identity for Term 2 of `concreteKernelBound`. -/
lemma concreteKernel_term2_log {q : ℕ} (hq : 1 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {d m A : ℕ} (hdA : d ≤ A) :
    Real.log ((q : ℝ) ^ (d + m) * ρ ^ d * (1 - ρ) ^ (A - d)) =
      (m : ℝ) * Real.log (q : ℝ) - (d : ℝ) * (geomEntropy ρ - Real.log (q : ℝ)) +
        ((A : ℝ) - (d : ℝ) / ρ) * Real.log (1 - ρ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have h1ρ : 0 < 1 - ρ := by linarith
  rw [Real.log_mul (mul_pos (pow_pos hq0 _) (pow_pos hρ0 d)).ne' (pow_pos h1ρ _).ne',
    Real.log_mul (pow_pos hq0 _).ne' (pow_pos hρ0 d).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_sub hdA]
  unfold geomEntropy
  field_simp [hρ0.ne']
  ring

/-- **Pillar D3 Main Theorem (`concreteKernel_dkl_vise_divergence`):**
For every `q ≥ 5`, every `ρ ∈ (0, 1/2)`, every `B > 0`, any schedules `d, m, A : ℕ → ℕ` with
`d → ∞`, `m → ∞`, `d N ≤ A N`, and balanced sum `A N / d N → 1 / ρ`, and ANY sub-exponential
mixing envelope `E : ℕ → ℝ` (`E k > 0` and `-log (E k) / k → 0`), the product
`concreteKernelBound q ρ B (d N) (m N) (A N) * E (m N)` diverges to `+∞`. -/
theorem concreteKernel_dkl_vise_divergence {q : ℕ} (hq5 : 5 ≤ q) {ρ B : ℝ}
    (hρ0 : 0 < ρ) (hρ_half : ρ < 1 / 2) (hB : 0 < B)
    (d m A : ℕ → ℕ)
    (hd_top : Tendsto d atTop atTop)
    (hm_top : Tendsto m atTop atTop)
    (hdA : ∀ N, d N ≤ A N)
    (hbal : Tendsto (fun N => (A N : ℝ) / (d N : ℝ)) atTop (𝓝 (1 / ρ)))
    (E : ℕ → ℝ) (hE_pos : ∀ k, 0 < E k)
    (hE_subexp : Tendsto (fun k : ℕ => -Real.log (E k) / (k : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => concreteKernelBound q ρ B (d N) (m N) (A N) * E (m N)) atTop atTop := by
  have hρ1 : ρ < 1 := lt_trans hρ_half (by norm_num)
  have h1ρ : 0 < 1 - ρ := by linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  set KL : ℝ := geomKLHalf ρ
  have hKL : 0 < KL := geomKLHalf_pos hρ0 hρ1 hρ_half.ne
  -- Define positive threshold slope `s_cut` splitting Case 1 (Term 1 explodes) vs Case 2 (Term 2 explodes).
  set excess : ℝ := max 1 (geomEntropy ρ - Real.log (q : ℝ))
  have hexcess : 0 < excess := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set s_cut : ℝ := Real.log (q : ℝ) / (2 * excess)
  have hs_cut : 0 < s_cut := div_pos hlogq (by positivity)
  set c_star : ℝ := min (s_cut * KL / 2) (Real.log (q : ℝ) / 4)
  have hc_star : 0 < c_star := lt_min (by positivity) (by positivity)
  -- Show `log (concreteKernelBound ... * E (m N)) ≥ (c_star / 2) * m N` eventually.
  have hlog_ge : ∀ᶠ N : ℕ in atTop,
      (c_star / 2) * (m N : ℝ) ≤
        Real.log (concreteKernelBound q ρ B (d N) (m N) (A N) * E (m N)) := by
    have hE_ev : ∀ᶠ N : ℕ in atTop, -Real.log (E (m N)) / (m N : ℝ) < c_star / 2 :=
      (hm_top.eventually ((tendsto_order.mp hE_subexp).2 (c_star / 2) (half_pos hc_star)))
    have hm_pos_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ m N := hm_top.eventually (eventually_ge_atTop 1)
    have hd_pos_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ d N := hd_top.eventually (eventually_ge_atTop 1)
    -- Balance error `|A N / d N - 1 / ρ|` becomes small enough to control both `log (2(1-ρ))` and `log (1-ρ)`.
    set L_max : ℝ := |Real.log (2 * (1 - ρ))| + |Real.log (1 - ρ)| + 1
    have hL_pos : 0 < L_max := by positivity
    set eps_bal : ℝ := min (KL / (4 * L_max)) (Real.log (q : ℝ) / (4 * s_cut * L_max + 1))
    have heps_pos : 0 < eps_bal := lt_min (by positivity) (by positivity)
    have hbal_ev : ∀ᶠ N : ℕ in atTop, |(A N : ℝ) / (d N : ℝ) - 1 / ρ| < eps_bal := by
      have h := (Metric.tendsto_atTop.mp hbal) eps_bal heps_pos
      exact Filter.eventually_atTop.mpr (by rcases h with ⟨N0, hN0⟩; exact ⟨N0, fun N hN => by
        simpa [Real.dist_eq] using hN0 N hN⟩)
    -- Also `|log B| / d N < KL / 4` eventually.
    have hB_ev : ∀ᶠ N : ℕ in atTop, |Real.log B| ≤ (KL / 4) * (d N : ℝ) := by
      have ht : Tendsto (fun N => (KL / 4) * (d N : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.comp hd_top)
      exact ht.eventually (eventually_ge_atTop |Real.log B|)
    filter_upwards [hE_ev, hm_pos_ev, hd_pos_ev, hbal_ev, hB_ev] with N hE_N hm1 hd1 hbal_N hB_N
    have hm_pos : (0 : ℝ) < (m N : ℝ) := by exact_mod_cast hm1
    have hd_pos : (0 : ℝ) < (d N : ℝ) := by exact_mod_cast hd1
    have hE_bound : -(c_star / 2) * (m N : ℝ) < Real.log (E (m N)) := by
      have h := (div_lt_iff₀ hm_pos).mp hE_N
      linarith
    have hT1_pos : 0 < B * (2 * ρ) ^ d N * (2 * (1 - ρ)) ^ (A N - d N) := by positivity
    have hT2_pos : 0 < (q : ℝ) ^ (d N + m N) * ρ ^ d N * (1 - ρ) ^ (A N - d N) := by positivity
    have hK_pos : 0 < concreteKernelBound q ρ B (d N) (m N) (A N) := add_pos hT1_pos hT2_pos
    rw [Real.log_mul hK_pos.ne' (hE_pos (m N)).ne']
    have hAd_err : |(A N : ℝ) - (d N : ℝ) / ρ| ≤ eps_bal * (d N : ℝ) := by
      have hrew : (A N : ℝ) - (d N : ℝ) / ρ = ((A N : ℝ) / (d N : ℝ) - 1 / ρ) * (d N : ℝ) := by
        field_simp [hd_pos.ne']
      rw [hrew, abs_mul, abs_of_pos hd_pos]
      exact mul_le_mul_of_nonneg_right hbal_N.le hd_pos.le
    by_cases hcase : s_cut * (m N : ℝ) ≤ (d N : ℝ)
    · -- Case 1: `d N ≥ s_cut * m N` → Term 1 dominates via `D_KL(Geom(ρ) || Geom(1/2)) > 0`.
      have hK_ge_T1 : Real.log (B * (2 * ρ) ^ d N * (2 * (1 - ρ)) ^ (A N - d N)) ≤
          Real.log (concreteKernelBound q ρ B (d N) (m N) (A N)) :=
        Real.log_le_log hT1_pos (by unfold concreteKernelBound; linarith)
      rw [concreteKernel_term1_log hρ0 hρ1 hB (hdA N)] at hK_ge_T1
      have h1 : -|Real.log B| ≤ Real.log B := neg_abs_le _
      have h2 : -(|(A N : ℝ) - (d N : ℝ) / ρ| * |Real.log (2 * (1 - ρ))|) ≤
          ((A N : ℝ) - (d N : ℝ) / ρ) * Real.log (2 * (1 - ρ)) := by
        rw [← abs_mul]; exact neg_abs_le _
      have h3 : |(A N : ℝ) - (d N : ℝ) / ρ| * |Real.log (2 * (1 - ρ))| ≤ (KL / 4) * (d N : ℝ) := by
        calc
          |(A N : ℝ) - (d N : ℝ) / ρ| * |Real.log (2 * (1 - ρ))|
            ≤ (eps_bal * (d N : ℝ)) * L_max := by
              refine mul_le_mul hAd_err ?_ (abs_nonneg _) (by positivity)
              dsimp only [L_max]; linarith [abs_nonneg (Real.log (1 - ρ))]
          _ = (eps_bal * L_max) * (d N : ℝ) := by ring
          _ ≤ (KL / 4) * (d N : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
              have he : eps_bal ≤ KL / (4 * L_max) := min_le_left _ _
              calc
                eps_bal * L_max ≤ (KL / (4 * L_max)) * L_max :=
                  mul_le_mul_of_nonneg_right he hL_pos.le
                _ = KL / 4 := by field_simp [hL_pos.ne']
      have hT1_lb : (KL / 2) * (d N : ℝ) ≤
          Real.log (concreteKernelBound q ρ B (d N) (m N) (A N)) := by
        linarith [show KL = geomKLHalf ρ from rfl]
      have hc_le : c_star * (m N : ℝ) ≤ (KL / 2) * (d N : ℝ) := by
        have h1' : c_star ≤ s_cut * KL / 2 := min_le_left _ _
        calc
          c_star * (m N : ℝ) ≤ (s_cut * KL / 2) * (m N : ℝ) :=
            mul_le_mul_of_nonneg_right h1' hm_pos.le
          _ = (KL / 2) * (s_cut * (m N : ℝ)) := by ring
          _ ≤ (KL / 2) * (d N : ℝ) := mul_le_mul_of_nonneg_left hcase (by positivity)
      linarith
    · -- Case 2: `d N < s_cut * m N` → Term 2 dominates via `q^(d+m) * exp(-d H)`.
      have hd_lt : (d N : ℝ) < s_cut * (m N : ℝ) := not_le.mp hcase
      have hK_ge_T2 : Real.log ((q : ℝ) ^ (d N + m N) * ρ ^ d N * (1 - ρ) ^ (A N - d N)) ≤
          Real.log (concreteKernelBound q ρ B (d N) (m N) (A N)) :=
        Real.log_le_log hT2_pos (by unfold concreteKernelBound; linarith)
      rw [concreteKernel_term2_log (by omega : 1 ≤ q) hρ0 hρ1 (hdA N)] at hK_ge_T2
      have hd_ent : (d N : ℝ) * (geomEntropy ρ - Real.log (q : ℝ)) ≤ (Real.log (q : ℝ) / 2) * (m N : ℝ) := by
        calc
          (d N : ℝ) * (geomEntropy ρ - Real.log (q : ℝ))
            ≤ (d N : ℝ) * excess := mul_le_mul_of_nonneg_left (le_max_right _ _) hd_pos.le
          _ ≤ (s_cut * (m N : ℝ)) * excess := mul_le_mul_of_nonneg_right hd_lt.le hexcess.le
          _ = (Real.log (q : ℝ) / 2) * (m N : ℝ) := by dsimp only [s_cut]; field_simp [hexcess.ne']
      have h2 : -(|(A N : ℝ) - (d N : ℝ) / ρ| * |Real.log (1 - ρ)|) ≤
          ((A N : ℝ) - (d N : ℝ) / ρ) * Real.log (1 - ρ) := by
        rw [← abs_mul]; exact neg_abs_le _
      have h3 : |(A N : ℝ) - (d N : ℝ) / ρ| * |Real.log (1 - ρ)| ≤
          (Real.log (q : ℝ) / 4) * (m N : ℝ) := by
        calc
          |(A N : ℝ) - (d N : ℝ) / ρ| * |Real.log (1 - ρ)|
            ≤ (eps_bal * (d N : ℝ)) * L_max := by
              refine mul_le_mul hAd_err ?_ (abs_nonneg _) (by positivity)
              dsimp only [L_max]; linarith [abs_nonneg (Real.log (2 * (1 - ρ)))]
          _ ≤ (eps_bal * (s_cut * (m N : ℝ))) * L_max := by
              gcongr
          _ = (eps_bal * (s_cut * L_max)) * (m N : ℝ) := by ring
          _ ≤ (Real.log (q : ℝ) / 4) * (m N : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ hm_pos.le
              have he : eps_bal ≤ Real.log (q : ℝ) / (4 * s_cut * L_max + 1) := min_le_right _ _
              have hden : 0 < 4 * s_cut * L_max + 1 := by positivity
              have hlt : 4 * (s_cut * L_max) ≤ 4 * s_cut * L_max + 1 := by linarith
              calc
                eps_bal * (s_cut * L_max)
                  ≤ (Real.log (q : ℝ) / (4 * s_cut * L_max + 1)) * (s_cut * L_max) :=
                    mul_le_mul_of_nonneg_right he (by positivity)
                _ ≤ Real.log (q : ℝ) / 4 := by
                    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
                    nlinarith
      have hT2_lb : (Real.log (q : ℝ) / 4) * (m N : ℝ) ≤
          Real.log (concreteKernelBound q ρ B (d N) (m N) (A N)) := by linarith
      have hc_le : c_star * (m N : ℝ) ≤ (Real.log (q : ℝ) / 4) * (m N : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hm_pos.le
      linarith
  have hlin_top : Tendsto (fun N => Real.exp ((c_star / 2) * (m N : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (half_pos hc_star) (tendsto_natCast_atTop_atTop.comp hm_top))
  refine tendsto_atTop_mono' atTop ?_ hlin_top
  filter_upwards [hlog_ge] with N hN
  have hK_pos : 0 < concreteKernelBound q ρ B (d N) (m N) (A N) * E (m N) := by
    have hT1 : 0 < B * (2 * ρ) ^ d N * (2 * (1 - ρ)) ^ (A N - d N) := by positivity
    have hT2 : 0 < (q : ℝ) ^ (d N + m N) * ρ ^ d N * (1 - ρ) ^ (A N - d N) := by positivity
    exact mul_pos (add_pos hT1 hT2) (hE_pos (m N))
  calc
    Real.exp ((c_star / 2) * (m N : ℝ))
      ≤ Real.exp (Real.log (concreteKernelBound q ρ B (d N) (m N) (A N) * E (m N))) :=
        Real.exp_le_exp.mpr hN
    _ = concreteKernelBound q ρ B (d N) (m N) (A N) * E (m N) := Real.exp_log hK_pos

/-- Polynomial mixing envelopes `E(k) = C / (k + 1)^p` are sub-exponential. -/
lemma subexp_poly_envelope {C : ℝ} (hC : 0 < C) (p : ℕ) :
    Tendsto (fun k : ℕ => -Real.log (C / ((k : ℝ) + 1) ^ p) / (k : ℝ)) atTop (𝓝 0) := by
  have heq : ∀ᶠ k : ℕ in atTop,
      -Real.log (C / ((k : ℝ) + 1) ^ p) / (k : ℝ) =
        (-Real.log C) / (k : ℝ) + (p : ℝ) * (Real.log ((k : ℝ) + 1) / (k : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    rw [Real.log_div hC.ne' (pow_pos hk1_pos p).ne', Real.log_pow]
    field_simp [hk_pos.ne']
    ring
  have h1 : Tendsto (fun k : ℕ => (-Real.log C) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 0) := by
    have hk1_top : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    have hcomp := hlog_div.comp hk1_top
    have hratio : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 1) := by
      have hrew : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        field_simp [hk_pos.ne']
      have ht : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
        simpa using h
      exact ht.congr' (hrew.mono fun _ h => h.symm)
    have hmul := hcomp.mul hratio
    simp only [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    field_simp [hk1]
  have hsum := h1.add (h2.const_mul (p : ℝ))
  simp only [mul_zero, add_zero] at hsum
  exact hsum.congr' (heq.mono fun _ h => h.symm)

/-- Quasi-polynomial mixing envelopes `E(k) = C * exp(-c * (log (k + 2))^2)` (matching `Wave 252`)
are also sub-exponential and therefore defeated by the `D_KL`-vise for every `q ≥ 5`. -/
lemma subexp_quasipoly_envelope {C c : ℝ} (hC : 0 < C) :
    Tendsto (fun k : ℕ =>
      -Real.log (C * Real.exp (-c * (Real.log ((k : ℝ) + 2)) ^ 2)) / (k : ℝ)) atTop (𝓝 0) := by
  have heq : ∀ᶠ k : ℕ in atTop,
      -Real.log (C * Real.exp (-c * (Real.log ((k : ℝ) + 2)) ^ 2)) / (k : ℝ) =
        (-Real.log C) / (k : ℝ) + c * ((Real.log ((k : ℝ) + 2)) ^ 2 / (k : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp [hk_pos.ne']
    ring
  have h1 : Tendsto (fun k : ℕ => (-Real.log C) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog2_div : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h2 : Tendsto (fun k : ℕ => (Real.log ((k : ℝ) + 2)) ^ 2 / (k : ℝ)) atTop (𝓝 0) := by
    have hk2_top : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
    have hcomp := hlog2_div.comp hk2_top
    have hratio : Tendsto (fun k : ℕ => ((k : ℝ) + 2) / (k : ℝ)) atTop (𝓝 1) := by
      have hrew : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 2) / (k : ℝ) = 1 + 2 / (k : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        field_simp [hk_pos.ne']
      have ht : Tendsto (fun k : ℕ => (1 : ℝ) + 2 / (k : ℝ)) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
        simpa using h
      exact ht.congr' (hrew.mono fun _ h => h.symm)
    have hmul := hcomp.mul hratio
    simp only [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    field_simp [hk2]
  have hsum := h1.add (h2.const_mul c)
  simp only [mul_zero, add_zero] at hsum
  exact hsum.congr' (heq.mono fun _ h => h.symm)

end CollatzAnalytic
