module

public import CollatzAnalytic.H017SpineSpreadingAndCoreWitness
public import CollatzAnalytic.H018EntropicPhaseAndDarkBand

@[expose] public section

/-!
# H018 — Dark-Band Exponential-Collapse No-Go for `H016 G3A` and `H017 B_G3A`

This module establishes the unconditional exponential-collapse obstruction inside the entropic
dark band `ρ ∈ (ρ_H(q), log 2 / log q)` (where `Wave 252` Fourier decay `ρ * log q < log 2`
holds, yet `H(Geom(ρ)) < log q`):

1. **Strict Geometric KL Divergence (`geomKL`, `geomKL_pos`):**
   Defines `geomKL ρ₁ ρ := log (ρ₁ / ρ) + (ρ₁⁻¹ - 1) * log ((1 - ρ₁) / (1 - ρ))` and proves
   `0 < geomKL ρ₁ ρ` for all `0 < ρ₁ < ρ < 1` via `ρ₁ * geomKL ρ₁ ρ = D_KL(Bern(ρ₁) || Bern(ρ))`.
2. **Exact Exponential Chernoff Upper Tail (`geomProdTilted_chernoff_upper_tail`):**
   Using the exact MGF `E_ρ[exp(t (ω_i + 1))] = ρ e^t / (1 - (1 - ρ) e^t)` evaluated at
   `e^t = (1 - ρ₁) / (1 - ρ) ∈ (1, (1 - ρ)⁻¹)` and `H018`'s shift-invariance lemma
   `geomProdTilted_map_streamCons`, proves for all `0 < ρ₁ < ρ < 1` and all `k : ℕ`:
   `(geomProdTilted ρ {ω | ⌊k / ρ₁⌋₊ < prefixSum ω k}).toReal ≤ exp (-k * geomKL ρ₁ ρ)`.
3. **Theorem 1 (`exp_collapse_minTiltedDensity_of_gt_rhoH`):**
   For every non-Wieferich prime `q ≥ 5` and `ρ_H(q) < ρ₁ < ρ < 1`, setting `lam := (1 - ρ)⁻¹`,
   there exists `K₀ : ℕ` such that for all `k ≥ K₀` (`1 ≤ k`),
   `minTiltedDensity_q q k _ hk lam ≤ 2 * exp (-k * geomKL ρ₁ ρ)`.
4. **Theorem 2 (`exp_collapse_dynamic_cylinder_sharp_of_gt_rhoH`, `exp_collapse_dynamic_cylinder_of_gt_rhoH`):**
   For every sub-linear cylinder depth schedule `m : ℕ → ℕ` (`1 ≤ m k`, eventually `m k ≤ k`, and
   `m k / k → 0`), every cylinder `u : Fin (q ^ (m k - 1))` eventually contains a residue `y`
   with `tiltedDensity_q q k k _ hk lam y ≤ 2 * q^(m k - 1) * exp (-k * geomKL ρ₁ ρ)`, hence
   `≤ 2 * exp (-c * k)` for every rate `c < geomKL ρ₁ ρ` (e.g. `c = geomKL ρ₁ ρ / 2`).
5. **Theorem 3 (`dark_band_g3a_and_dynamic_cylinder_no_go`):**
   For every non-Wieferich prime `q ≥ 5` and every `ρ ∈ (ρ_H(q), log 2 / log q)`, simultaneously:
   - `ρ * log q < log 2` (Fourier-decay regime),
   - `minTiltedDensity_q` collapses exponentially (refuting `H016 G3A`'s atom-floor hypothesis
     at `lam = (1 - ρ)⁻¹`), and
   - on every sub-linear schedule `m` (including `q^(m (k - 1)) / k → 0` of `H017 B_G3A`), no
     sub-exponential cylinder floor `κ_k ≥ exp (-δ k)` can hold on any cylinder `u`.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory

namespace CollatzAnalytic

open ZAdic

/-! ## Section 1 — Geometric KL Divergence & Strict Positivity -/

/-- Exact KL divergence `D_KL(Geom(ρ₁) || Geom(ρ)) = log (ρ₁ / ρ) + (ρ₁⁻¹ - 1) log ((1 - ρ₁) / (1 - ρ))`
between two 1-indexed geometric laws `P_ρ(g) = ρ (1 - ρ)^(g - 1)` (`g ≥ 1`). -/
def geomKL (ρ₁ ρ : ℝ) : ℝ :=
  Real.log (ρ₁ / ρ) + (ρ₁⁻¹ - 1) * Real.log ((1 - ρ₁) / (1 - ρ))

/-- Strict positivity of `geomKL ρ₁ ρ` for `0 < ρ₁ < ρ < 1` via
`ρ₁ * geomKL ρ₁ ρ = D_KL(Bernoulli(ρ₁) || Bernoulli(ρ)) > 0`. -/
theorem geomKL_pos {ρ₁ ρ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁lt : ρ₁ < ρ) (hρ1 : ρ < 1) :
    0 < geomKL ρ₁ ρ := by
  have hρ0 : 0 < ρ := lt_trans hρ₁0 hρ₁lt
  have h1ρ : 0 < 1 - ρ := by linarith
  have h1ρ₁ : 0 < 1 - ρ₁ := by linarith
  have hne1 : ρ / ρ₁ ≠ 1 := by
    intro h
    have : ρ = ρ₁ := (div_eq_one_iff_eq hρ₁0.ne').mp h
    linarith
  have hne2 : (1 - ρ) / (1 - ρ₁) ≠ 1 := by
    intro h
    have : 1 - ρ = 1 - ρ₁ := (div_eq_one_iff_eq h1ρ₁.ne').mp h
    linarith
  have hlog1 : Real.log (ρ / ρ₁) < ρ / ρ₁ - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hρ0 hρ₁0) hne1
  have hlog2 : Real.log ((1 - ρ) / (1 - ρ₁)) < (1 - ρ) / (1 - ρ₁) - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos h1ρ h1ρ₁) hne2
  have hmul1 : ρ₁ * Real.log (ρ / ρ₁) < ρ - ρ₁ := by
    have h := mul_lt_mul_of_pos_left hlog1 hρ₁0
    have hid : ρ₁ * (ρ / ρ₁ - 1) = ρ - ρ₁ := by field_simp [hρ₁0.ne']
    linarith
  have hmul2 : (1 - ρ₁) * Real.log ((1 - ρ) / (1 - ρ₁)) < (1 - ρ) - (1 - ρ₁) := by
    have h := mul_lt_mul_of_pos_left hlog2 h1ρ₁
    have hid : (1 - ρ₁) * ((1 - ρ) / (1 - ρ₁) - 1) = (1 - ρ) - (1 - ρ₁) := by
      field_simp [h1ρ₁.ne']
    linarith
  have hneg : ρ₁ * Real.log (ρ / ρ₁) + (1 - ρ₁) * Real.log ((1 - ρ) / (1 - ρ₁)) < 0 := by
    linarith
  have hlog_inv1 : Real.log (ρ₁ / ρ) = -Real.log (ρ / ρ₁) := by
    rw [Real.log_div hρ₁0.ne' hρ0.ne', Real.log_div hρ0.ne' hρ₁0.ne']; ring
  have hlog_inv2 : Real.log ((1 - ρ₁) / (1 - ρ)) = -Real.log ((1 - ρ) / (1 - ρ₁)) := by
    rw [Real.log_div h1ρ₁.ne' h1ρ.ne', Real.log_div h1ρ.ne' h1ρ₁.ne']; ring
  have hbern : ρ₁ * geomKL ρ₁ ρ =
      -(ρ₁ * Real.log (ρ / ρ₁) + (1 - ρ₁) * Real.log ((1 - ρ) / (1 - ρ₁))) := by
    unfold geomKL
    rw [hlog_inv1, hlog_inv2]
    field_simp [hρ₁0.ne']
    ring
  have hpos_mul : 0 < ρ₁ * geomKL ρ₁ ρ := by linarith
  exact pos_of_mul_pos_right hpos_mul hρ₁0.le

/-! ## Section 2 — Prefix Gap Sum, Exact Geometric MGF & Exponential Chernoff Tail -/

/-- Total 1-indexed gap length `S_k(ω) = ∑_{i < k} (ω i + 1)` matching `typicalPrefixes` and
`Phi_mem_typicalSet_of_sum_le`. -/
def prefixSum (ω : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin k, (ω i.val + 1)

/-- Exact single-step exponential MGF of the 1-indexed gap `n + 1` under `geomPMFTilted ρ`. -/
lemma lintegral_geomPMFTilted_exp {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht : (1 - ρ) * Real.exp t < 1) :
    ∫⁻ n : ℕ, ENNReal.ofReal (Real.exp (t * ((n : ℝ) + 1))) ∂geomPMFTilted ρ =
      ENNReal.ofReal (ρ * Real.exp t / (1 - (1 - ρ) * Real.exp t)) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hq0 : 0 ≤ (1 - ρ) * Real.exp t := mul_nonneg h1ρ.le (Real.exp_pos t).le
  rw [lintegral_geomPMFTilted]
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (ρ * (1 - ρ) ^ n) * ENNReal.ofReal (Real.exp (t * ((n : ℝ) + 1))) =
        ENNReal.ofReal (ρ * Real.exp t * ((1 - ρ) * Real.exp t) ^ n) := by
    intro n
    rw [← ENNReal.ofReal_mul (mul_nonneg hρ0.le (pow_nonneg h1ρ.le n))]
    congr 1
    rw [mul_pow, ← Real.exp_natCast_mul]
    have hexp : Real.exp (t * ((n : ℝ) + 1)) = Real.exp t * Real.exp ((n : ℝ) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    ring
  simp_rw [hterm]
  have hs : Summable (fun n : ℕ => ρ * Real.exp t * ((1 - ρ) * Real.exp t) ^ n) :=
    (summable_geometric_of_lt_one hq0 ht).mul_left (ρ * Real.exp t)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (mul_nonneg hρ0.le (Real.exp_pos t).le) (pow_nonneg hq0 n)) hs]
  congr 1
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 ht, div_eq_mul_inv]

/-- Product-of-coordinates Lebesgue integral factorization under the i.i.d. measure
`geomProdTilted ρ`, proved inductively from `geomProdTilted_map_streamCons`. -/
lemma lintegral_geomProdTilted_prod {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (f : ℕ → ℝ≥0∞) :
    ∀ k : ℕ,
      ∫⁻ ω : ℕ → ℕ, (∏ i : Fin k, f (ω i.val)) ∂geomProdTilted ρ =
        (∫⁻ n : ℕ, f n ∂geomPMFTilted ρ) ^ k := by
  have : IsProbabilityMeasure (geomPMFTilted ρ) := isProbabilityMeasure_geomPMFTilted hρ0 hρ1
  have : IsProbabilityMeasure (geomProdTilted ρ) := isProbabilityMeasure_geomProdTilted hρ0 hρ1
  have hf_meas : Measurable f := measurable_of_countable f
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hprod_meas : Measurable (fun ω : ℕ → ℕ => ∏ i : Fin (k + 1), f (ω i.val)) :=
      Finset.measurable_prod Finset.univ fun i _ => hf_meas.comp (measurable_pi_apply i.val)
    have hprod_meas_k : Measurable (fun ω : ℕ → ℕ => ∏ i : Fin k, f (ω i.val)) :=
      Finset.measurable_prod Finset.univ fun i _ => hf_meas.comp (measurable_pi_apply i.val)
    conv_lhs => rw [← geomProdTilted_map_streamCons hρ0 hρ1]
    rw [lintegral_map hprod_meas measurable_streamCons]
    have hsplit : ∀ p : ℕ × (ℕ → ℕ),
        (∏ i : Fin (k + 1), f (streamCons p i.val)) =
          f p.1 * ∏ i : Fin k, f (p.2 i.val) := by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hsplit]
    rw [lintegral_prod_mul hf_meas.aemeasurable hprod_meas_k.aemeasurable, ih, pow_succ']

/-- `ENNReal` exact exponential Chernoff upper tail for `S_k = prefixSum ω k` under
`geomProdTilted ρ` at `0 < ρ₁ < ρ < 1`. -/
lemma geomProdTilted_chernoff_upper_tail_ennreal {ρ₁ ρ : ℝ}
    (hρ₁0 : 0 < ρ₁) (hρ₁lt : ρ₁ < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    geomProdTilted ρ {ω : ℕ → ℕ | ⌊(k : ℝ) / ρ₁⌋₊ < prefixSum ω k} ≤
      ENNReal.ofReal (Real.exp (-(k : ℝ) * geomKL ρ₁ ρ)) := by
  have hρ0 : 0 < ρ := lt_trans hρ₁0 hρ₁lt
  have h1ρ : 0 < 1 - ρ := by linarith
  have h1ρ₁ : 0 < 1 - ρ₁ := by linarith
  have hratio_gt : 1 < (1 - ρ₁) / (1 - ρ) := (one_lt_div h1ρ).mpr (by linarith)
  set t : ℝ := Real.log ((1 - ρ₁) / (1 - ρ))
  have ht_pos : 0 < t := Real.log_pos hratio_gt
  have hexp_t : Real.exp t = (1 - ρ₁) / (1 - ρ) :=
    Real.exp_log (div_pos h1ρ₁ h1ρ)
  have h1ρ_expt : (1 - ρ) * Real.exp t = 1 - ρ₁ := by
    rw [hexp_t]; field_simp [h1ρ.ne']
  have h1ρ_expt_lt : (1 - ρ) * Real.exp t < 1 := by linarith
  set f : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (t * ((n : ℝ) + 1)))
  set g : (ℕ → ℕ) → ℝ≥0∞ := fun ω => ∏ i : Fin k, f (ω i.val)
  have hg_eq : ∀ ω : ℕ → ℕ, g ω = ENNReal.ofReal (Real.exp (t * (prefixSum ω k : ℝ))) := by
    intro ω
    dsimp only [g, f, prefixSum]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
    congr 1
    rw [← Real.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  have hg_meas : Measurable g :=
    Finset.measurable_prod Finset.univ fun i _ =>
      (measurable_of_countable f).comp (measurable_pi_apply i.val)
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (t * ((k : ℝ) / ρ₁)))
  have hsub : {ω : ℕ → ℕ | ⌊(k : ℝ) / ρ₁⌋₊ < prefixSum ω k} ⊆ {ω : ℕ → ℕ | c ≤ g ω} := by
    intro ω hω
    change c ≤ g ω
    rw [hg_eq ω]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hlt_floor : (k : ℝ) / ρ₁ < (⌊(k : ℝ) / ρ₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hnat : ⌊(k : ℝ) / ρ₁⌋₊ + 1 ≤ prefixSum ω k := hω
    have hcast : (⌊(k : ℝ) / ρ₁⌋₊ : ℝ) + 1 ≤ (prefixSum ω k : ℝ) := by exact_mod_cast hnat
    exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_lt_of_le hlt_floor hcast)) ht_pos.le
  have hmarkov : c * geomProdTilted ρ {ω : ℕ → ℕ | ⌊(k : ℝ) / ρ₁⌋₊ < prefixSum ω k} ≤
      ∫⁻ ω : ℕ → ℕ, g ω ∂geomProdTilted ρ := by
    calc
      c * geomProdTilted ρ {ω : ℕ → ℕ | ⌊(k : ℝ) / ρ₁⌋₊ < prefixSum ω k}
        ≤ c * geomProdTilted ρ {ω : ℕ → ℕ | c ≤ g ω} := by
          gcongr
      _ ≤ ∫⁻ ω : ℕ → ℕ, g ω ∂geomProdTilted ρ :=
          mul_meas_ge_le_lintegral₀ hg_meas.aemeasurable c
  have hmgf_val : ρ * Real.exp t / (1 - (1 - ρ) * Real.exp t) =
      (ρ / ρ₁) * ((1 - ρ₁) / (1 - ρ)) := by
    rw [h1ρ_expt, hexp_t]
    have : 1 - (1 - ρ₁) = ρ₁ := by ring
    rw [this]
    field_simp [hρ₁0.ne', h1ρ.ne']
  have hlint : ∫⁻ ω : ℕ → ℕ, g ω ∂geomProdTilted ρ =
      ENNReal.ofReal (((ρ / ρ₁) * ((1 - ρ₁) / (1 - ρ))) ^ k) := by
    rw [lintegral_geomProdTilted_prod hρ0 hρ1 f k,
      lintegral_geomPMFTilted_exp hρ0 hρ1 h1ρ_expt_lt, hmgf_val,
      ← ENNReal.ofReal_pow (by positivity)]
  rw [hlint] at hmarkov
  set cinv : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(t * ((k : ℝ) / ρ₁))))
  have hmul_inv : cinv * c = 1 := by
    dsimp only [cinv, c]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hbound : geomProdTilted ρ {ω : ℕ → ℕ | ⌊(k : ℝ) / ρ₁⌋₊ < prefixSum ω k} ≤
      cinv * ENNReal.ofReal (((ρ / ρ₁) * ((1 - ρ₁) / (1 - ρ))) ^ k) := by
    have h : cinv * (c * geomProdTilted ρ {ω : ℕ → ℕ | ⌊(k : ℝ) / ρ₁⌋₊ < prefixSum ω k}) ≤
        cinv * ENNReal.ofReal (((ρ / ρ₁) * ((1 - ρ₁) / (1 - ρ))) ^ k) := by
      gcongr
    rwa [← mul_assoc, hmul_inv, one_mul] at h
  refine hbound.trans_eq ?_
  dsimp only [cinv]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have hbase_pos : 0 < (ρ / ρ₁) * ((1 - ρ₁) / (1 - ρ)) := by positivity
  rw [← Real.exp_log (pow_pos hbase_pos k), ← Real.exp_add]
  congr 1
  rw [Real.log_pow, Real.log_mul (div_pos hρ0 hρ₁0).ne' (div_pos h1ρ₁ h1ρ).ne']
  have hlog_flip : Real.log (ρ / ρ₁) = -Real.log (ρ₁ / ρ) := by
    rw [Real.log_div hρ0.ne' hρ₁0.ne', Real.log_div hρ₁0.ne' hρ0.ne']; ring
  rw [hlog_flip]
  unfold geomKL
  dsimp only [t]
  field_simp [hρ₁0.ne']
  ring

/-- **Exact Exponential Chernoff Upper Tail (`geomProdTilted_chernoff_upper_tail`):**
For all `0 < ρ₁ < ρ < 1` and all `k : ℕ`,
`(geomProdTilted ρ {ω | ⌊k / ρ₁⌋₊ < prefixSum ω k}).toReal ≤ exp (-k * geomKL ρ₁ ρ)`. -/
theorem geomProdTilted_chernoff_upper_tail {ρ₁ ρ : ℝ}
    (hρ₁0 : 0 < ρ₁) (hρ₁lt : ρ₁ < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    (geomProdTilted ρ {ω : ℕ → ℕ | ⌊(k : ℝ) / ρ₁⌋₊ < prefixSum ω k}).toReal ≤
      Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) := by
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (geomProdTilted_chernoff_upper_tail_ennreal hρ₁0 hρ₁lt hρ1 k)).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

/-! ## Section 3 — Sharp Typical-Residue Count, Outside Mass & Cylinder Fibers -/

/-- Zero-`δ` exponential cardinality bound `|typicalResidues q k ⌊k / ρ₁⌋₊| ≤ exp (k * H(Geom(ρ₁)))`,
derived directly from `H018`'s `card_typicalPrefixes_le_tilted`. -/
lemma card_typicalResidues_floor_le_exp {q k : ℕ} {ρ₁ : ℝ}
    (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) :
    ((typicalResidues q k ⌊(k : ℝ) / ρ₁⌋₊).card : ℝ) ≤
      Real.exp ((k : ℝ) * geomEntropy ρ₁) := by
  have h1ρ₁ : 0 < 1 - ρ₁ := by linarith
  have hcard_res : (typicalResidues q k ⌊(k : ℝ) / ρ₁⌋₊).card ≤
      (typicalPrefixes k ⌊(k : ℝ) / ρ₁⌋₊).card := Finset.card_image_le
  have hkM : k ≤ ⌊(k : ℝ) / ρ₁⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : 1 ≤ 1 / ρ₁ := (one_le_div hρ₁0).mpr hρ₁1.le
    calc
      (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k : ℝ) * (1 / ρ₁) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
      _ = (k : ℝ) / ρ₁ := by ring
  refine (Nat.cast_le.mpr hcard_res).trans ?_
  refine (card_typicalPrefixes_le_tilted hρ₁0 hρ₁1 hkM).trans ?_
  have hpos : 0 < ρ₁⁻¹ ^ k * (1 - ρ₁)⁻¹ ^ (⌊(k : ℝ) / ρ₁⌋₊ - k) :=
    mul_pos (pow_pos (inv_pos.mpr hρ₁0) k) (pow_pos (inv_pos.mpr h1ρ₁) _)
  rw [← Real.exp_log hpos]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_mul (pow_pos (inv_pos.mpr hρ₁0) k).ne' (pow_pos (inv_pos.mpr h1ρ₁) _).ne',
    Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv]
  have hfloor : ((⌊(k : ℝ) / ρ₁⌋₊ - k : ℕ) : ℝ) ≤ ((1 - ρ₁) / ρ₁) * (k : ℝ) := by
    rw [Nat.cast_sub hkM]
    have hf : (⌊(k : ℝ) / ρ₁⌋₊ : ℝ) ≤ (k : ℝ) / ρ₁ := Nat.floor_le (by positivity)
    have hid : (k : ℝ) / ρ₁ - (k : ℝ) = ((1 - ρ₁) / ρ₁) * (k : ℝ) := by
      field_simp [hρ₁0.ne']
    linarith
  have hlog1 : 0 ≤ -Real.log (1 - ρ₁) := by
    linarith [Real.log_neg h1ρ₁ (by linarith : 1 - ρ₁ < 1)]
  have hmul : ((⌊(k : ℝ) / ρ₁⌋₊ - k : ℕ) : ℝ) * (-Real.log (1 - ρ₁)) ≤
      (((1 - ρ₁) / ρ₁) * (k : ℝ)) * (-Real.log (1 - ρ₁)) :=
    mul_le_mul_of_nonneg_right hfloor hlog1
  unfold geomEntropy
  linarith

/-- Injectivity of the base-coset residue embedding `i ↦ (resQ q k i : ZMod (q ^ k))`. -/
lemma resQ_cast_ZMod_injective {q k : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hk : 1 ≤ k) :
    Function.Injective (fun i : Fin (q ^ (k - 1)) => ((resQ q k i : ℕ) : ZMod (q ^ k))) := by
  intro a b hab
  have : NeZero (q ^ k) := ⟨(Nat.pow_pos hq.pos).ne'⟩
  have hval := congrArg ZMod.val hab
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (resQ_lt (by omega) hk a),
    Nat.mod_eq_of_lt (resQ_lt (by omega) hk b)] at hval
  unfold resQ at hval
  have hmul : q * a.val = q * b.val := Nat.add_right_cancel hval
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq.pos hmul)

/-- Base-coset residues reachable by prefixes with gap sum `≤ ⌊k / ρ₁⌋₊`. -/
def typicalBaseCoset (q k : ℕ) (ρ₁ : ℝ) : Finset (Fin (q ^ (k - 1))) :=
  Finset.univ.filter fun i =>
    ((resQ q k i : ℕ) : ZMod (q ^ k)) ∈ typicalResidues q k ⌊(k : ℝ) / ρ₁⌋₊

lemma card_typicalBaseCoset_le_exp {q k : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hk : 1 ≤ k)
    {ρ₁ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1) :
    ((typicalBaseCoset q k ρ₁).card : ℝ) ≤ Real.exp ((k : ℝ) * geomEntropy ρ₁) := by
  have himg_sub : (typicalBaseCoset q k ρ₁).image
      (fun i : Fin (q ^ (k - 1)) => ((resQ q k i : ℕ) : ZMod (q ^ k))) ⊆
        typicalResidues q k ⌊(k : ℝ) / ρ₁⌋₊ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  have hcard : (typicalBaseCoset q k ρ₁).card ≤ (typicalResidues q k ⌊(k : ℝ) / ρ₁⌋₊).card := by
    rw [← Finset.card_image_of_injective _ (resQ_cast_ZMod_injective hq hq5 hk)]
    exact Finset.card_le_card himg_sub
  exact (Nat.cast_le.mpr hcard).trans (card_typicalResidues_floor_le_exp hρ₁0 hρ₁1)

/-- Total `rhoTilted` mass outside `typicalBaseCoset q k ρ₁` is bounded above by the exact
Chernoff upper tail `exp (-k * geomKL ρ₁ ρ)`. -/
lemma sum_rhoTilted_compl_typicalBaseCoset_le {q k : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 1 ≤ k)
    {ρ₁ ρ : ℝ} (hρ₁0 : 0 < ρ₁) (hρ₁lt : ρ₁ < ρ) (hρ1 : ρ < 1) :
    ∑ i ∈ (typicalBaseCoset q k ρ₁)ᶜ, rhoTilted q (by omega) ρ k hk i ≤
      Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) := by
  have hρ0 : 0 < ρ := lt_trans hρ₁0 hρ₁lt
  have : IsProbabilityMeasure (piInfTilted q ρ) := isProbabilityMeasure_piInfTilted q hρ0 hρ1
  have hinj := resQ_cast_ZMod_injective hq hq5 hk
  have hsum_pi :
      ∑ i ∈ (typicalBaseCoset q k ρ₁)ᶜ, rhoTilted q (by omega) ρ k hk i =
        (piInfTilted q ρ (⋃ i ∈ (typicalBaseCoset q k ρ₁)ᶜ,
          cylinder q k ((resQ q k i : ℕ) : ZMod (q ^ k)))).toReal := by
    rw [measure_biUnion_finset]
    · rw [ENNReal.toReal_sum fun i _ => measure_ne_top _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (piFinTilted_resQ_eq_rhoTilted hq hq5 hW hk hρ0 hρ1 i).symm
    · intro a _ b _ hab
      change Disjoint (cylinder q k _) (cylinder q k _)
      rw [Set.disjoint_left]
      intro x ha hb
      exact hab (hinj (ha.symm.trans hb))
    · intro i _; exact measurableSet_cylinder q k _
  rw [hsum_pi]
  set M : ℕ := ⌊(k : ℝ) / ρ₁⌋₊
  have hsub_compl :
      (⋃ i ∈ (typicalBaseCoset q k ρ₁)ᶜ,
        cylinder q k ((resQ q k i : ℕ) : ZMod (q ^ k))) ⊆
        (typicalSet q k M)ᶜ := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    intro hxtyp
    rcases Set.mem_iUnion₂.mp hxtyp with ⟨a, ha, hxa⟩
    have heq : ((resQ q k i : ℕ) : ZMod (q ^ k)) = a := hxi.symm.trans hxa
    have hiT : i ∈ typicalBaseCoset q k ρ₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq ▸ ha⟩
    exact (Finset.mem_compl.mp hi) hiT
  have hpre_sub : Phi q ⁻¹' (typicalSet q k M)ᶜ ⊆ {ω : ℕ → ℕ | M < prefixSum ω k} := by
    intro ω hω
    change M < prefixSum ω k
    by_contra hle
    exact hω (Phi_mem_typicalSet_of_sum_le q k M ω (Nat.le_of_not_lt hle))
  have hmeas_le :
      piInfTilted q ρ (⋃ i ∈ (typicalBaseCoset q k ρ₁)ᶜ,
          cylinder q k ((resQ q k i : ℕ) : ZMod (q ^ k))) ≤
        ENNReal.ofReal (Real.exp (-(k : ℝ) * geomKL ρ₁ ρ)) := by
    calc
      piInfTilted q ρ (⋃ i ∈ (typicalBaseCoset q k ρ₁)ᶜ,
            cylinder q k ((resQ q k i : ℕ) : ZMod (q ^ k)))
        ≤ piInfTilted q ρ (typicalSet q k M)ᶜ := measure_mono hsub_compl
      _ = geomProdTilted ρ (Phi q ⁻¹' (typicalSet q k M)ᶜ) := by
          unfold piInfTilted
          rw [Measure.map_apply (measurable_Phi q) (measurableSet_typicalSet q k M).compl]
      _ ≤ geomProdTilted ρ {ω : ℕ → ℕ | M < prefixSum ω k} := measure_mono hpre_sub
      _ ≤ ENNReal.ofReal (Real.exp (-(k : ℝ) * geomKL ρ₁ ρ)) :=
          geomProdTilted_chernoff_upper_tail_ennreal hρ₁0 hρ₁lt hρ1 k
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

/-- Exact fiber cardinality of `projToQ q k m`: every cylinder `u : Fin (q ^ (m - 1))`
contains exactly `q ^ (k - m)` residues at level `k` (`1 ≤ m ≤ k`). -/
lemma card_projToQ_fiber {q k m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m) (hmk : m ≤ k)
    (u : Fin (q ^ (m - 1))) :
    (Finset.univ.filter fun y : Fin (q ^ (k - 1)) => projToQ q k m hq y = u).card =
      q ^ (k - m) := by
  have hpow : q ^ (m - 1) * q ^ (k - m) = q ^ (k - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hq_pos : 0 < q ^ (m - 1) := Nat.pow_pos (by omega)
  let f : Fin (q ^ (k - m)) → Fin (q ^ (k - 1)) := fun t =>
    ⟨u.val + t.val * q ^ (m - 1), by
      have h1 : t.val + 1 ≤ q ^ (k - m) := t.isLt
      have h2 : u.val < q ^ (m - 1) := u.isLt
      calc
        u.val + t.val * q ^ (m - 1)
          < q ^ (m - 1) + t.val * q ^ (m - 1) := Nat.add_lt_add_right h2 _
        _ = (t.val + 1) * q ^ (m - 1) := by ring
        _ ≤ q ^ (k - m) * q ^ (m - 1) := Nat.mul_le_mul_right _ h1
        _ = q ^ (k - 1) := by rw [mul_comm, hpow]⟩
  have hfinj : Function.Injective f := by
    intro t₁ t₂ h
    have hv : u.val + t₁.val * q ^ (m - 1) = u.val + t₂.val * q ^ (m - 1) :=
      congrArg Fin.val h
    have hmul : t₁.val * q ^ (m - 1) = t₂.val * q ^ (m - 1) := Nat.add_left_cancel hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq_pos hmul)
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun y : Fin (q ^ (k - 1)) => projToQ q k m hq y = u) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨t, rfl⟩
      apply Fin.ext
      simp only [projToQ, f]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
    · intro hy
      have hmod : y.val % q ^ (m - 1) = u.val := congrArg Fin.val hy
      have hdiv_lt : y.val / q ^ (m - 1) < q ^ (k - m) := by
        rw [Nat.div_lt_iff_lt_mul hq_pos, mul_comm, hpow]
        exact y.isLt
      refine ⟨⟨y.val / q ^ (m - 1), hdiv_lt⟩, ?_⟩
      apply Fin.ext
      dsimp only [f]
      have hdiv := Nat.div_add_mod y.val (q ^ (m - 1))
      rw [hmod] at hdiv
      linarith [mul_comm (q ^ (m - 1)) (y.val / q ^ (m - 1))]
  rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

/-! ## Section 4 — Main Exponential-Collapse & Dark-Band No-Go Theorems -/

/-- **Theorem 1 (`exp_collapse_minTiltedDensity_of_gt_rhoH`):**
For every non-Wieferich prime `q ≥ 5` and every `ρ_H(q) < ρ₁ < ρ < 1`, setting
`lam := (1 - ρ)⁻¹`, the minimum rescaled base-coset density `minTiltedDensity_q` collapses
exponentially: eventually `minTiltedDensity_q q k _ hk lam ≤ 2 * exp (-k * geomKL ρ₁ ρ)`. -/
theorem exp_collapse_minTiltedDensity_of_gt_rhoH {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ₁ ρ : ℝ} (hρ₁_lo : rhoH (q : ℝ) < ρ₁) (hρ₁lt : ρ₁ < ρ) (hρ1 : ρ < 1) :
    let lam : ℝ := (1 - ρ)⁻¹
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → (hk : 1 ≤ k) →
      minTiltedDensity_q q k (by omega) hk lam ≤ 2 * Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) := by
  intro lam
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hrH := rhoH_mem_Ioo hq4
  have hρ₁0 : 0 < ρ₁ := lt_trans hrH.1 hρ₁_lo
  have hρ₁1 : ρ₁ < 1 := lt_trans hρ₁lt hρ1
  have hρ0 : 0 < ρ := lt_trans hρ₁0 hρ₁lt
  have hlam1 : 1 < lam := one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩
  have hlam_rho : 1 - lam⁻¹ = ρ := by
    dsimp only [lam]; rw [inv_inv]; ring
  have hH_lt : geomEntropy ρ₁ < Real.log (q : ℝ) :=
    geomEntropy_lt_log_of_gt_rhoH hq4 hρ₁_lo hρ₁1
  have hc_lt : Real.exp (geomEntropy ρ₁ - Real.log (q : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have htend0 : Tendsto (fun k : ℕ =>
      (q : ℝ) * Real.exp ((k : ℝ) * (geomEntropy ρ₁ - Real.log (q : ℝ)))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ =>
        Real.exp (geomEntropy ρ₁ - Real.log (q : ℝ)) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hc_lt
    have hmul := hpow.const_mul (q : ℝ)
    rw [mul_zero] at hmul
    refine hmul.congr fun k => ?_
    rw [← Real.exp_natCast_mul]
  rcases (Metric.tendsto_atTop.mp htend0) (1 / 2) (by norm_num) with ⟨K₀, hK₀⟩
  refine ⟨K₀, fun k hkK hk => ?_⟩
  have hq_pow_pos : (0 : ℝ) < (q : ℝ) ^ (k - 1) := by positivity
  have hfrac_le : ((typicalBaseCoset q k ρ₁).card : ℝ) / (q : ℝ) ^ (k - 1) ≤ 1 / 2 := by
    have hmul_q : (q : ℝ) ^ (k - 1) * (q : ℝ) = (q : ℝ) ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hqexp : ((q : ℝ) ^ k)⁻¹ = Real.exp (-(k : ℝ) * Real.log (q : ℝ)) := by
      rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hq_pos]
    have hdk := hK₀ k hkK
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hq_pos (Real.exp_pos _))] at hdk
    calc
      ((typicalBaseCoset q k ρ₁).card : ℝ) / (q : ℝ) ^ (k - 1)
        ≤ Real.exp ((k : ℝ) * geomEntropy ρ₁) / (q : ℝ) ^ (k - 1) :=
          div_le_div_of_nonneg_right (card_typicalBaseCoset_le_exp hq hq5 hk hρ₁0 hρ₁1)
            hq_pow_pos.le
      _ = (q : ℝ) * (Real.exp ((k : ℝ) * geomEntropy ρ₁) * ((q : ℝ) ^ k)⁻¹) := by
          rw [← hmul_q]; field_simp [hq_pos.ne']
      _ = (q : ℝ) * Real.exp ((k : ℝ) * (geomEntropy ρ₁ - Real.log (q : ℝ))) := by
          rw [hqexp, ← Real.exp_add]; congr 2; ring
      _ ≤ 1 / 2 := hdk.le
  have hcard_T : ((typicalBaseCoset q k ρ₁).card : ℝ) ≤ (q : ℝ) ^ (k - 1) / 2 := by
    have h := (div_le_iff₀ hq_pow_pos).mp hfrac_le
    linarith
  set B : Finset (Fin (q ^ (k - 1))) := (typicalBaseCoset q k ρ₁)ᶜ
  have hcard_B_nat : B.card + (typicalBaseCoset q k ρ₁).card = q ^ (k - 1) := by
    dsimp only [B]
    have h := Finset.card_add_card_compl (typicalBaseCoset q k ρ₁)
    rw [Fintype.card_fin] at h
    omega
  have hcard_B : (q : ℝ) ^ (k - 1) / 2 ≤ (B.card : ℝ) := by
    have hcast : (B.card : ℝ) + ((typicalBaseCoset q k ρ₁).card : ℝ) = (q : ℝ) ^ (k - 1) := by
      exact_mod_cast hcard_B_nat
    linarith
  have hmin_nonneg : 0 ≤ minTiltedDensity_q q k (by omega) hk lam :=
    (minTiltedDensity_q_pos hq hq5 hW hk hlam1).le
  have hsum_ge : (B.card : ℝ) * minTiltedDensity_q q k (by omega) hk lam ≤
      (q : ℝ) ^ (k - 1) * ∑ i ∈ B, rhoTilted q (by omega) ρ k hk i := by
    calc
      (B.card : ℝ) * minTiltedDensity_q q k (by omega) hk lam
        = ∑ _i ∈ B, minTiltedDensity_q q k (by omega) hk lam := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ B, tiltedDensity_q q k k (by omega) hk lam i :=
          Finset.sum_le_sum fun i _ => minTiltedDensity_q_le (by omega) hk lam i
      _ = (q : ℝ) ^ (k - 1) * ∑ i ∈ B, rhoTilted q (by omega) ρ k hk i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold tiltedDensity_q
          rw [projToQ_self, hlam_rho]
  have hsum_le : ∑ i ∈ B, rhoTilted q (by omega) ρ k hk i ≤
      Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) :=
    sum_rhoTilted_compl_typicalBaseCoset_le hq hq5 hW hk hρ₁0 hρ₁lt hρ1
  have hchain : ((q : ℝ) ^ (k - 1) / 2) * minTiltedDensity_q q k (by omega) hk lam ≤
      (q : ℝ) ^ (k - 1) * Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) := by
    calc
      ((q : ℝ) ^ (k - 1) / 2) * minTiltedDensity_q q k (by omega) hk lam
        ≤ (B.card : ℝ) * minTiltedDensity_q q k (by omega) hk lam :=
          mul_le_mul_of_nonneg_right hcard_B hmin_nonneg
      _ ≤ (q : ℝ) ^ (k - 1) * ∑ i ∈ B, rhoTilted q (by omega) ρ k hk i := hsum_ge
      _ ≤ (q : ℝ) ^ (k - 1) * Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) :=
          mul_le_mul_of_nonneg_left hsum_le hq_pow_pos.le
  have hhalf_pos : 0 < (q : ℝ) ^ (k - 1) / 2 := half_pos hq_pow_pos
  have hdiv : minTiltedDensity_q q k (by omega) hk lam ≤
      ((q : ℝ) ^ (k - 1) * Real.exp (-(k : ℝ) * geomKL ρ₁ ρ)) / ((q : ℝ) ^ (k - 1) / 2) :=
    (le_div_iff₀' hhalf_pos).mpr hchain
  have hsimp : ((q : ℝ) ^ (k - 1) * Real.exp (-(k : ℝ) * geomKL ρ₁ ρ)) / ((q : ℝ) ^ (k - 1) / 2) =
      2 * Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) := by
    field_simp [hq_pow_pos.ne']
  linarith

/-- **Theorem 2a (Sharp Cylinder Factor, `exp_collapse_dynamic_cylinder_sharp_of_gt_rhoH`):**
For every non-Wieferich prime `q ≥ 5`, every `ρ_H(q) < ρ₁ < ρ < 1` (`lam := (1 - ρ)⁻¹`), and
every sub-linear cylinder depth schedule `m : ℕ → ℕ` (`1 ≤ m k`, eventually `m k ≤ k`, and
`m k / k → 0`), there exists `K₀ : ℕ` such that for every `k ≥ K₀` (`1 ≤ k`, `m k ≤ k`) and
every cylinder `u : Fin (q ^ (m k - 1))`, there exists `y` in cylinder `u` with
`tiltedDensity_q q k k _ hk lam y ≤ 2 * q^(m k - 1) * exp (-k * geomKL ρ₁ ρ)`. -/
theorem exp_collapse_dynamic_cylinder_sharp_of_gt_rhoH {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ₁ ρ : ℝ} (hρ₁_lo : rhoH (q : ℝ) < ρ₁) (hρ₁lt : ρ₁ < ρ) (hρ1 : ρ < 1)
    (m : ℕ → ℕ) (hm1 : ∀ k, 1 ≤ m k) (hmk_ev : ∀ᶠ k : ℕ in atTop, m k ≤ k)
    (hm_sub : Tendsto (fun k : ℕ => (m k : ℝ) / (k : ℝ)) atTop (𝓝 0)) :
    let lam : ℝ := (1 - ρ)⁻¹
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → (hk : 1 ≤ k) → (hmk : m k ≤ k) →
      ∀ u : Fin (q ^ (m k - 1)),
        ∃ y : Fin (q ^ (k - 1)),
          projToQ q k (m k) (by omega) y = u ∧
          tiltedDensity_q q k k (by omega) hk lam y ≤
            2 * (q : ℝ) ^ (m k - 1) * Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) := by
  intro lam
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hrH := rhoH_mem_Ioo hq4
  have hρ₁0 : 0 < ρ₁ := lt_trans hrH.1 hρ₁_lo
  have hρ₁1 : ρ₁ < 1 := lt_trans hρ₁lt hρ1
  have hρ0 : 0 < ρ := lt_trans hρ₁0 hρ₁lt
  have hlam_rho : 1 - lam⁻¹ = ρ := by
    dsimp only [lam]; rw [inv_inv]; ring
  have hH_lt : geomEntropy ρ₁ < Real.log (q : ℝ) :=
    geomEntropy_lt_log_of_gt_rhoH hq4 hρ₁_lo hρ₁1
  set γ : ℝ := (Real.log (q : ℝ) - geomEntropy ρ₁) / 2
  have hγ_pos : 0 < γ := half_pos (by linarith)
  have hm_small : ∀ᶠ k : ℕ in atTop, ((m k : ℝ) / (k : ℝ)) * Real.log (q : ℝ) ≤ γ := by
    rcases (Metric.tendsto_atTop.mp hm_sub) (γ / Real.log (q : ℝ)) (div_pos hγ_pos hlogq_pos) with
      ⟨N, hN⟩
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk => ?_⟩
    have hdk := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdk
    exact (le_div_iff₀ hlogq_pos).mp hdk.le
  have hexp_small : ∀ᶠ k : ℕ in atTop, Real.exp (-(k : ℝ) * γ) ≤ 1 / 2 := by
    have htend0 : Tendsto (fun k : ℕ => Real.exp (-(k : ℝ) * γ)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun k : ℕ => -(k : ℝ) * γ) atTop atBot := by
        have h := Tendsto.const_mul_atTop_of_neg (show -γ < 0 by linarith) tendsto_natCast_atTop_atTop
        refine h.congr fun k => ?_; ring
      exact Real.tendsto_exp_atBot.comp hneg
    rcases (Metric.tendsto_atTop.mp htend0) (1 / 2) (by norm_num) with ⟨N, hN⟩
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk => ?_⟩
    have hdk := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hdk
    exact hdk.le
  have hev : ∀ᶠ k : ℕ in atTop,
      m k ≤ k ∧ ((m k : ℝ) / (k : ℝ)) * Real.log (q : ℝ) ≤ γ ∧ Real.exp (-(k : ℝ) * γ) ≤ 1 / 2 :=
    hmk_ev.and (hm_small.and hexp_small)
  rcases Filter.eventually_atTop.mp hev with ⟨K₀, hK₀⟩
  refine ⟨max K₀ 1, fun k hkK hk hmk u => ?_⟩
  rcases hK₀ k (le_trans (le_max_left _ _) hkK) with ⟨_, hmγ, hexpγ⟩
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := by positivity
  have hfiber_pow_pos : (0 : ℝ) < (q : ℝ) ^ (k - m k) := by positivity
  have hcard_T_le : ((typicalBaseCoset q k ρ₁).card : ℝ) ≤ (q : ℝ) ^ (k - m k) / 2 := by
    have hqexp : (q : ℝ) ^ (k - m k) = Real.exp (((k - m k : ℕ) : ℝ) * Real.log (q : ℝ)) := by
      rw [Real.exp_natCast_mul, Real.exp_log hq_pos]
    have hcast_sub : ((k - m k : ℕ) : ℝ) = (k : ℝ) - (m k : ℝ) := Nat.cast_sub hmk
    have hm_bound : (m k : ℝ) * Real.log (q : ℝ) ≤ (k : ℝ) * γ := by
      have h := mul_le_mul_of_nonneg_left hmγ hk_pos_real.le
      have hid : (k : ℝ) * (((m k : ℝ) / (k : ℝ)) * Real.log (q : ℝ)) =
          (m k : ℝ) * Real.log (q : ℝ) := by
        field_simp [hk_pos_real.ne']
      linarith
    have hexp_diff : (k : ℝ) * geomEntropy ρ₁ - ((k - m k : ℕ) : ℝ) * Real.log (q : ℝ) ≤
        -(k : ℝ) * γ := by
      rw [hcast_sub]
      dsimp only [γ] at hm_bound ⊢
      linarith
    have hratio : Real.exp ((k : ℝ) * geomEntropy ρ₁) / (q : ℝ) ^ (k - m k) ≤ 1 / 2 := by
      rw [hqexp, ← Real.exp_sub]
      exact (Real.exp_le_exp.mpr hexp_diff).trans hexpγ
    have hle1 : ((typicalBaseCoset q k ρ₁).card : ℝ) / (q : ℝ) ^ (k - m k) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right (card_typicalBaseCoset_le_exp hq hq5 hk hρ₁0 hρ₁1)
        hfiber_pow_pos.le).trans hratio
    have hle2 := (div_le_iff₀ hfiber_pow_pos).mp hle1
    linarith
  set cyl : Finset (Fin (q ^ (k - 1))) :=
    Finset.univ.filter fun y : Fin (q ^ (k - 1)) => projToQ q k (m k) (by omega) y = u
  have hcyl_card : cyl.card = q ^ (k - m k) := card_projToQ_fiber (by omega) (hm1 k) hmk u
  set Bu : Finset (Fin (q ^ (k - 1))) := cyl \ typicalBaseCoset q k ρ₁
  have hBu_card_nat : cyl.card ≤ Bu.card + (typicalBaseCoset q k ρ₁).card := by
    dsimp only [Bu]
    have h := Finset.card_sdiff_add_card_inter cyl (typicalBaseCoset q k ρ₁)
    have hinter : (cyl ∩ typicalBaseCoset q k ρ₁).card ≤ (typicalBaseCoset q k ρ₁).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hBu_card : (q : ℝ) ^ (k - m k) / 2 ≤ (Bu.card : ℝ) := by
    have hcast : ((q ^ (k - m k) : ℕ) : ℝ) ≤
        (Bu.card : ℝ) + ((typicalBaseCoset q k ρ₁).card : ℝ) := by
      rw [← hcyl_card]
      exact_mod_cast hBu_card_nat
    push_cast at hcast
    linarith
  have hBu_pos : (0 : ℝ) < (Bu.card : ℝ) := lt_of_lt_of_le (half_pos hfiber_pow_pos) hBu_card
  have hBu_nonempty : Bu.Nonempty := Finset.card_pos.mp (by
    by_contra h0
    have hzero : Bu.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero, Nat.cast_zero] at hBu_pos
    exact lt_irrefl 0 hBu_pos)
  have hBu_sub : Bu ⊆ (typicalBaseCoset q k ρ₁)ᶜ := by
    intro y hy
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hy).2
  have hsum_Bu : ∑ y ∈ Bu, rhoTilted q (by omega) ρ k hk y ≤
      Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) := by
    calc
      ∑ y ∈ Bu, rhoTilted q (by omega) ρ k hk y
        ≤ ∑ y ∈ (typicalBaseCoset q k ρ₁)ᶜ, rhoTilted q (by omega) ρ k hk y :=
          Finset.sum_le_sum_of_subset_of_nonneg hBu_sub fun y _ _ =>
            (rhoTilted_pos hq hq5 hW hk hρ0 hρ1 y).le
      _ ≤ Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) :=
          sum_rhoTilted_compl_typicalBaseCoset_le hq hq5 hW hk hρ₁0 hρ₁lt hρ1
  -- Pigeonhole on `Bu`: pick `y ∈ Bu` minimizing `rhoTilted`.
  obtain ⟨y, hyBu, hy_min⟩ := Finset.exists_min_image Bu
    (fun z => rhoTilted q (by omega) ρ k hk z) hBu_nonempty
  have hy_cyl : projToQ q k (m k) (by omega) y = u :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyBu).1).2
  have hy_nonneg : 0 ≤ rhoTilted q (by omega) ρ k hk y :=
    (rhoTilted_pos hq hq5 hW hk hρ0 hρ1 y).le
  have hcard_mul : (Bu.card : ℝ) * rhoTilted q (by omega) ρ k hk y ≤
      Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) := by
    calc
      (Bu.card : ℝ) * rhoTilted q (by omega) ρ k hk y
        = ∑ _z ∈ Bu, rhoTilted q (by omega) ρ k hk y := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ Bu, rhoTilted q (by omega) ρ k hk z :=
          Finset.sum_le_sum fun z hz => hy_min z hz
      _ ≤ Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) := hsum_Bu
  have hhalf_mul : ((q : ℝ) ^ (k - m k) / 2) * rhoTilted q (by omega) ρ k hk y ≤
      Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) :=
    (mul_le_mul_of_nonneg_right hBu_card hy_nonneg).trans hcard_mul
  have hrho_le : rhoTilted q (by omega) ρ k hk y ≤
      2 * ((q : ℝ) ^ (k - m k))⁻¹ * Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) := by
    have hdiv := (le_div_iff₀' (half_pos hfiber_pow_pos)).mpr hhalf_mul
    have hrew : Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) / ((q : ℝ) ^ (k - m k) / 2) =
        2 * ((q : ℝ) ^ (k - m k))⁻¹ * Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) := by
      field_simp [hfiber_pow_pos.ne']
    linarith
  refine ⟨y, hy_cyl, ?_⟩
  have hdens : tiltedDensity_q q k k (by omega) hk lam y =
      (q : ℝ) ^ (k - 1) * rhoTilted q (by omega) ρ k hk y := by
    unfold tiltedDensity_q
    rw [projToQ_self, hlam_rho]
  have hpow_split : (q : ℝ) ^ (k - 1) = (q : ℝ) ^ (m k - 1) * (q : ℝ) ^ (k - m k) := by
    rw [← pow_add]
    congr 1
    have := hm1 k
    omega
  rw [hdens]
  calc
    (q : ℝ) ^ (k - 1) * rhoTilted q (by omega) ρ k hk y
      ≤ (q : ℝ) ^ (k - 1) * (2 * ((q : ℝ) ^ (k - m k))⁻¹ * Real.exp (-(k : ℝ) * geomKL ρ₁ ρ)) :=
        mul_le_mul_of_nonneg_left hrho_le (by positivity)
    _ = 2 * (q : ℝ) ^ (m k - 1) * Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) := by
        rw [hpow_split]
        field_simp [hfiber_pow_pos.ne']

/-- **Theorem 2 (`exp_collapse_dynamic_cylinder_of_gt_rhoH`):**
Absorbing the sub-exponential cylinder factor `q^(m k - 1) = exp ((m k - 1) log q)` into any
strictly smaller rate `c < geomKL ρ₁ ρ` (e.g., `c = geomKL ρ₁ ρ / 2`), every cylinder `u` at
depth `m k` eventually contains a residue `y` with `tiltedDensity_q q k k _ hk lam y ≤ 2 * exp (-c * k)`. -/
theorem exp_collapse_dynamic_cylinder_of_gt_rhoH {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ₁ ρ : ℝ} (hρ₁_lo : rhoH (q : ℝ) < ρ₁) (hρ₁lt : ρ₁ < ρ) (hρ1 : ρ < 1)
    (m : ℕ → ℕ) (hm1 : ∀ k, 1 ≤ m k) (hmk_ev : ∀ᶠ k : ℕ in atTop, m k ≤ k)
    (hm_sub : Tendsto (fun k : ℕ => (m k : ℝ) / (k : ℝ)) atTop (𝓝 0))
    {c : ℝ} (hc : c < geomKL ρ₁ ρ) :
    let lam : ℝ := (1 - ρ)⁻¹
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → (hk : 1 ≤ k) → (hmk : m k ≤ k) →
      ∀ u : Fin (q ^ (m k - 1)),
        ∃ y : Fin (q ^ (k - 1)),
          projToQ q k (m k) (by omega) y = u ∧
          tiltedDensity_q q k k (by omega) hk lam y ≤ 2 * Real.exp (-c * (k : ℝ)) := by
  intro lam
  rcases exp_collapse_dynamic_cylinder_sharp_of_gt_rhoH hq hq5 hW hρ₁_lo hρ₁lt hρ1
    m hm1 hmk_ev hm_sub with ⟨K₁, hK₁⟩
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hgap : 0 < geomKL ρ₁ ρ - c := by linarith
  rcases (Metric.tendsto_atTop.mp hm_sub) ((geomKL ρ₁ ρ - c) / Real.log (q : ℝ))
    (div_pos hgap hlogq_pos) with ⟨K₂, hK₂⟩
  refine ⟨max (max K₁ K₂) 1, fun k hkK hk hmk u => ?_⟩
  rcases hK₁ k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkK) hk hmk u with
    ⟨y, hyu, hyle⟩
  refine ⟨y, hyu, hyle.trans ?_⟩
  have hdk := hK₂ k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkK)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hm_log : (m k : ℝ) * Real.log (q : ℝ) ≤ (k : ℝ) * (geomKL ρ₁ ρ - c) := by
    have h1 : ((m k : ℝ) / (k : ℝ)) * Real.log (q : ℝ) ≤ geomKL ρ₁ ρ - c :=
      (le_div_iff₀ hlogq_pos).mp hdk.le
    have h2 := mul_le_mul_of_nonneg_left h1 hk_pos.le
    have hid : (k : ℝ) * (((m k : ℝ) / (k : ℝ)) * Real.log (q : ℝ)) =
        (m k : ℝ) * Real.log (q : ℝ) := by
      field_simp [hk_pos.ne']
    linarith
  have hpow_le : (q : ℝ) ^ (m k - 1) ≤ Real.exp ((m k : ℝ) * Real.log (q : ℝ)) := by
    have hle1 : (q : ℝ) ^ (m k - 1) ≤ (q : ℝ) ^ (m k) :=
      pow_le_pow_right₀ hq1.le (Nat.sub_le (m k) 1)
    have hexp : (q : ℝ) ^ (m k) = Real.exp ((m k : ℝ) * Real.log (q : ℝ)) := by
      rw [Real.exp_natCast_mul, Real.exp_log hq_pos]
    linarith
  calc
    2 * (q : ℝ) ^ (m k - 1) * Real.exp (-(k : ℝ) * geomKL ρ₁ ρ)
      ≤ 2 * Real.exp ((m k : ℝ) * Real.log (q : ℝ)) * Real.exp (-(k : ℝ) * geomKL ρ₁ ρ) := by
        gcongr
    _ = 2 * Real.exp ((m k : ℝ) * Real.log (q : ℝ) + -(k : ℝ) * geomKL ρ₁ ρ) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ 2 * Real.exp (-c * (k : ℝ)) := by
        gcongr
        linarith

/-- **Theorem 3 (`dark_band_g3a_and_dynamic_cylinder_no_go`):**
For every non-Wieferich prime `q ≥ 5` and every `ρ` in the dark band
`(ρ_H(q), log 2 / log q)`, setting `lam := (1 - ρ)⁻¹`:
1. `ρ * log q < log 2` (the `Wave 252` Fourier-decay condition holds),
2. `minTiltedDensity_q` decays exponentially (`∃ c > 0`, eventually `≤ 2 * exp (-c * k)`),
   directly refuting `H016 G3A`'s sub-exponential atom-floor hypothesis at `lam`, and
3. for EVERY sub-linear cylinder depth schedule `m` (`m k / k → 0`, which strictly subsumes
   `q^(m (k - 1)) / k → 0` in `H017 B_G3A`), there exists `c > 0` witnessing exponential
   collapse inside every cylinder `u` at depth `m k`, so NO sub-exponential cylinder floor
   `κ_k ≥ exp (-δ k)` can hold on any cylinder `u`. -/
theorem dark_band_g3a_and_dynamic_cylinder_no_go {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ : ℝ} (hρ_lo : rhoH (q : ℝ) < ρ) (hρ_hi : ρ < Real.log 2 / Real.log (q : ℝ)) :
    let lam : ℝ := (1 - ρ)⁻¹
    ρ * Real.log (q : ℝ) < Real.log 2 ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (hk : 1 ≤ k), minTiltedDensity_q q k (by omega) hk lam ≤ 2 * Real.exp (-c * (k : ℝ))) ∧
    (∀ (m : ℕ → ℕ) (_hm1 : ∀ k, 1 ≤ m k),
      (∀ᶠ k : ℕ in atTop, m k ≤ k) →
      Tendsto (fun k : ℕ => (m k : ℝ) / (k : ℝ)) atTop (𝓝 0) →
      ∃ c : ℝ, 0 < c ∧
        (∀ᶠ k : ℕ in atTop, ∀ (hk : 1 ≤ k) (_hmk : m k ≤ k) (u : Fin (q ^ (m k - 1))),
          ∃ y : Fin (q ^ (k - 1)),
            projToQ q k (m k) (by omega) y = u ∧
            tiltedDensity_q q k k (by omega) hk lam y ≤ 2 * Real.exp (-c * (k : ℝ))) ∧
        (∀ κ : ℕ → ℝ,
          (∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, Real.exp (-δ * (k : ℝ)) ≤ κ k) →
          ¬ ∃ K : ℕ, ∀ (k : ℕ), K ≤ k → (hk : 1 ≤ k) → (hmk : m k ≤ k) →
            ∃ u : Fin (q ^ (m k - 1)),
              ∀ y : Fin (q ^ (k - 1)),
                projToQ q k (m k) (by omega) y = u →
                κ k ≤ tiltedDensity_q q k k (by omega) hk lam y)) := by
  intro lam
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hchain := four_threshold_chain hq4
  have hrH := rhoH_mem_Ioo hq4
  have hρ1 : ρ < 1 := by linarith [hchain.2.2.2]
  set ρ₁ : ℝ := (rhoH (q : ℝ) + ρ) / 2
  have hρ₁_lo : rhoH (q : ℝ) < ρ₁ := by dsimp only [ρ₁]; linarith
  have hρ₁lt : ρ₁ < ρ := by dsimp only [ρ₁]; linarith
  have hρ₁0 : 0 < ρ₁ := lt_trans hrH.1 hρ₁_lo
  have hKL_pos : 0 < geomKL ρ₁ ρ := geomKL_pos hρ₁0 hρ₁lt hρ1
  refine ⟨(lt_div_iff₀ hlogq_pos).mp hρ_hi, ?_, ?_⟩
  · -- Part 2: exponential collapse of `minTiltedDensity_q` at rate `c = geomKL ρ₁ ρ`.
    rcases exp_collapse_minTiltedDensity_of_gt_rhoH hq hq5 hW hρ₁_lo hρ₁lt hρ1 with ⟨K₀, hK₀⟩
    refine ⟨geomKL ρ₁ ρ, hKL_pos, Filter.eventually_atTop.mpr ⟨K₀, fun k hkK hk => ?_⟩⟩
    have h := hK₀ k hkK hk
    rwa [show -(k : ℝ) * geomKL ρ₁ ρ = -geomKL ρ₁ ρ * (k : ℝ) by ring] at h
  · -- Part 3: exponential collapse & refutation of every sub-exponential cylinder floor.
    intro m hm1 hmk_ev hm_sub
    set c : ℝ := geomKL ρ₁ ρ / 2
    have hc_pos : 0 < c := half_pos hKL_pos
    have hc_lt : c < geomKL ρ₁ ρ := half_lt_self hKL_pos
    rcases exp_collapse_dynamic_cylinder_of_gt_rhoH hq hq5 hW hρ₁_lo hρ₁lt hρ1
      m hm1 hmk_ev hm_sub hc_lt with ⟨K₀, hK₀⟩
    refine ⟨c, hc_pos, Filter.eventually_atTop.mpr ⟨K₀, fun k hkK hk hmk u =>
      hK₀ k hkK hk hmk u⟩, ?_⟩
    intro κ hκ_sub ⟨K, hK⟩
    have hκ_ev := hκ_sub (c / 2) (half_pos hc_pos)
    have h2_lt : ∀ᶠ k : ℕ in atTop, (2 : ℝ) < Real.exp ((c / 2) * (k : ℝ)) := by
      have htop : Tendsto (fun k : ℕ => Real.exp ((c / 2) * (k : ℝ))) atTop atTop :=
        Real.tendsto_exp_atTop.comp
          (Tendsto.const_mul_atTop (half_pos hc_pos) tendsto_natCast_atTop_atTop)
      exact htop.eventually (Filter.eventually_gt_atTop 2)
    have hall : ∀ᶠ k : ℕ in atTop,
        max (max K₀ K) 1 ≤ k ∧ m k ≤ k ∧
          Real.exp (-(c / 2) * (k : ℝ)) ≤ κ k ∧ (2 : ℝ) < Real.exp ((c / 2) * (k : ℝ)) :=
      (Filter.eventually_ge_atTop _).and (hmk_ev.and (hκ_ev.and h2_lt))
    rcases hall.exists with ⟨k, hk_ge, hmk, hκk, h2k⟩
    have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk_ge
    have hkK₀ : K₀ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk_ge
    have hkK : K ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk_ge
    rcases hK k hkK hk1 hmk with ⟨u, hu⟩
    rcases hK₀ k hkK₀ hk1 hmk u with ⟨y, hyu, hyle⟩
    have hlo : Real.exp (-(c / 2) * (k : ℝ)) ≤ 2 * Real.exp (-c * (k : ℝ)) :=
      hκk.trans ((hu y hyu).trans hyle)
    have hmul : Real.exp ((c / 2) * (k : ℝ)) ≤ 2 := by
      have hpos : 0 < Real.exp (c * (k : ℝ)) := Real.exp_pos _
      have h := mul_le_mul_of_nonneg_right hlo hpos.le
      rw [← Real.exp_add, mul_assoc, ← Real.exp_add] at h
      have h1 : -(c / 2) * (k : ℝ) + c * (k : ℝ) = (c / 2) * (k : ℝ) := by ring
      have h2 : -c * (k : ℝ) + c * (k : ℝ) = 0 := by ring
      rw [h1, h2, Real.exp_zero, mul_one] at h
      exact h
    linarith

/-- Direct refutation of `H016` Corollary `G3A`'s sub-exponential atom-floor hypothesis at every
dark-band tilt `lam = (1 - ρ)⁻¹` (`ρ_H(q) < ρ < log 2 / log q`). -/
theorem not_G3A_atom_floor_in_dark_band {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ : ℝ} (hρ_lo : rhoH (q : ℝ) < ρ) (hρ_hi : ρ < Real.log 2 / Real.log (q : ℝ)) :
    ¬ (∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (hk : 2 ≤ k) →
      ∀ i : Fin (q ^ (k - 1)),
        Real.exp (-δ * (k : ℝ)) ≤ tiltedDensity_q q k k (by omega) (by omega) ((1 - ρ)⁻¹) i) := by
  intro hfloor
  rcases (dark_band_g3a_and_dynamic_cylinder_no_go hq hq5 hW hρ_lo hρ_hi).2.1 with
    ⟨c, hc, hev_min⟩
  rcases hfloor (c / 2) (half_pos hc) with ⟨K, hK⟩
  have h2_lt : ∀ᶠ k : ℕ in atTop, (2 : ℝ) < Real.exp ((c / 2) * (k : ℝ)) :=
    (Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (half_pos hc) tendsto_natCast_atTop_atTop)).eventually
      (Filter.eventually_gt_atTop 2)
  have hall := (Filter.eventually_ge_atTop (max K 2)).and (hev_min.and h2_lt)
  rcases hall.exists with ⟨k, hk_ge, hmin, h2k⟩
  have hkK : K ≤ k := le_trans (le_max_left _ _) hk_ge
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk_ge
  have hle_min : Real.exp (-(c / 2) * (k : ℝ)) ≤
      minTiltedDensity_q q k (by omega) (by omega) ((1 - ρ)⁻¹) :=
    le_minTiltedDensity_q (by omega) (by omega) fun i => hK k hkK hk2 i
  have hlo : Real.exp (-(c / 2) * (k : ℝ)) ≤ 2 * Real.exp (-c * (k : ℝ)) :=
    hle_min.trans (hmin (by omega))
  have hmul : Real.exp ((c / 2) * (k : ℝ)) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hlo (Real.exp_pos (c * (k : ℝ))).le
    rw [← Real.exp_add, mul_assoc, ← Real.exp_add] at h
    have h1 : -(c / 2) * (k : ℝ) + c * (k : ℝ) = (c / 2) * (k : ℝ) := by ring
    have h2 : -c * (k : ℝ) + c * (k : ℝ) = 0 := by ring
    rw [h1, h2, Real.exp_zero, mul_one] at h
    exact h
  linarith

/-- Direct refutation of `H017` Theorem `B_G3A`'s dynamic-cylinder hypothesis (matching the exact
`k - 1` indexing and `q ^ (m (k - 1)) / k → 0` rate of `tendsto_lambdaK_q_of_dynamic_cylinder`)
at every dark-band tilt `lam = (1 - ρ)⁻¹` (`ρ_H(q) < ρ < log 2 / log q`). -/
theorem not_B_G3A_dynamic_cylinder_in_dark_band {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ : ℝ} (hρ_lo : rhoH (q : ℝ) < ρ) (hρ_hi : ρ < Real.log 2 / Real.log (q : ℝ)) :
    ¬ (∃ (m : ℕ → ℕ) (_ : ∀ k, 1 ≤ m k) (κ : ℕ → ℝ),
      (∀ᶠ k : ℕ in atTop, m (k - 1) + 1 ≤ k) ∧
      Tendsto (fun k : ℕ => ((q ^ (m (k - 1)) : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 0) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, Real.exp (-δ * (k : ℝ)) ≤ κ (k - 1)) ∧
      (∃ K : ℕ, ∀ (k : ℕ), K ≤ k → (_hk2 : 2 ≤ k) →
        ∃ u : Fin (q ^ (m (k - 1) - 1)),
          ∀ y : Fin (q ^ (k - 2)),
            projToQ q (k - 1) (m (k - 1)) (by omega) y = u →
              κ (k - 1) ≤ tiltedDensity_q q (k - 1) (k - 1) (by omega) (by omega) ((1 - ρ)⁻¹) y)) := by
  rintro ⟨m, hm1, κ, hmk_shift, hq_zero, hκ_shift, ⟨K, hK⟩⟩
  have hmk_ev : ∀ᶠ n : ℕ in atTop, m n ≤ n := by
    rcases Filter.eventually_atTop.mp hmk_shift with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have h := hN (n + 1) (by omega)
    simpa only [Nat.add_sub_cancel] using Nat.le_of_succ_le_succ h
  have hm_sub : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ => ((q ^ (m n) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hcomp := hq_zero.comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun n => ?_
      simp
    have h2 : Tendsto (fun n : ℕ => 2 * (((q ^ (m n) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using hshift.const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h2
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hmn_le_pow : m n ≤ q ^ (m n) :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega : 2 ≤ q) (m n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    have h1 : (m n : ℝ) / (n : ℝ) ≤ ((q ^ (m n) : ℕ) : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmn_le_pow) hn_pos.le
    have h2' : ((q ^ (m n) : ℕ) : ℝ) / (n : ℝ) ≤
        2 * (((q ^ (m n) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hn_pos hn1_pos]
      nlinarith [show (0 : ℝ) ≤ ((q ^ (m n) : ℕ) : ℝ) by positivity]
    exact h1.trans h2'
  have hκ_sub : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Real.exp (-δ * (n : ℝ)) ≤ κ n := by
    intro δ hδ
    rcases Filter.eventually_atTop.mp (hκ_shift (δ / 2) (half_pos hδ)) with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn => ?_⟩
    have h1 := hN (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    refine le_trans ?_ h1
    refine Real.exp_le_exp.mpr ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    push_cast
    nlinarith
  have hno := (dark_band_g3a_and_dynamic_cylinder_no_go hq hq5 hW hρ_lo hρ_hi).2.2 m hm1 hmk_ev hm_sub
  rcases hno with ⟨_, _, _, hnot_cyl⟩
  refine hnot_cyl κ hκ_sub ⟨K, fun n hnK hn1 _hmn => ?_⟩
  rcases hK (n + 1) (by omega) (by omega) with ⟨u, hu⟩
  exact ⟨u, fun y hy => hu y hy⟩

end CollatzAnalytic
