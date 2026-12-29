module

public import CollatzAnalytic.H014ZAdicCore
public import CollatzAnalytic.H021ExactFrontierAndColdPoints
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal Classical

namespace CollatzAnalytic

open ZAdic

private lemma neZero_pow_of_five_le {q : ℕ} (hq5 : 5 ≤ q) (k : ℕ) : NeZero (q ^ k) :=
  neZero_pow_of_one_le (by omega) k

/-!
# H021 Part 3: Exact `q`-Adic Log-Fiber KL Deficit (`M1`) & `p = 1^+` Pinsker Bridge

This module formalizes the exact information-theoretic structure of the tilted Syracuse stationary
marginals `π_n := piFinTilted q ρ n` on `ZMod (q ^ n)` for every odd non-Wieferich prime `q ≥ 5`
and every `ρ ∈ (0, 1)`:

1. **Section 1 — Shannon Entropy, Relative Entropy (`ringKL`), and Projective Monotonicity:**
   - `ringKL q n ρ = ∑ y, π_n(y) log(q^n π_n(y)) = n log q - H(π_n)`.
   - Exact projective consistency `sum_projZMod_piFinTilted` and exact KL telescoping
     `ringKL_sub_ringKL_eq_relEntropy`, yielding monotonicity `ringKL q m ρ ≤ ringKL q n ρ`.
2. **Section 2 — Self-Contained Pinsker Inequality & `p = 1^+` Bridge to `L1MixingQ`:**
   - Elementary finite `log_sum_ineq_finset`, calculus-free/MVT `binary_pinsker`, and general finite
     Pinsker inequality `pinsker_fin`: `(∑ x, |P x - Q x|)^2 ≤ 2 D_KL(P ‖ Q)`.
   - Combined with `H018.ringMeanQ_abs_diff_eq`, this proves `baseMeanQ_abs_diff_le_sqrt_two_ringKL_diff`
     and `l1MixingQ_of_ringKL_tail_decay`, plugging straight into
     `H018.tendsto_lambdaK_q_of_sparseWordKernelQ_and_l1MixingQ`.
3. **Section 3 — Exact `q`-Adic Log-Fiber Bijection & `M1` KL Increment Identity:**
   - Non-Wieferich discrete-log bijection `expToLift : Fin (q^n) ≃ ZMod (q^n)` and injective fiber
     coordinates `fiberCoord : Fin (dq q) × Fin (q^n) → ZMod (q^(n+1))`.
   - Exact product factorization `piFinTilted_fiberCoord_eq_mul`:
     `π_{n+1}(fiberCoord (e, z)) = cosetWeight q ρ e * logConvProb q n ρ z`.
   - Exact `M1` KL-increment identity `ringKL_succ_sub_ringKL_eq_condEntropy_sub_excess`:
     `ringKL q (n + 1) ρ - ringKL q n ρ = condEntropyTGivenZ q n ρ - (geomEntropy ρ - log q) ≥ 0`,
     together with `l1MixingQ_of_condEntropy_deficit_tail`.
-/

/-! ## Section 1 — Shannon Entropy, `ringKL`, and Projective Monotonicity -/

/-- Finite Shannon entropy `H(p) = -∑ x, p x * log (p x)` (with `0 * log 0 = 0`). -/
def shannonEntropyFin {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -∑ x : α, p x * Real.log (p x)

/-- Level-`n` KL divergence `D_KL(π_n ‖ U_n) = ∑ y : ZMod (q^n), π_n(y) * log(q^n * π_n(y))`. -/
def ringKL (q n : ℕ) [NeZero q] (ρ : ℝ) : ℝ :=
  ∑ y : ZMod (q ^ n), piFinTilted q ρ n y * Real.log (ringDensityQ q ρ n y)

lemma piFinTilted_nonneg (q : ℕ) (ρ : ℝ) (n : ℕ) (y : ZMod (q ^ n)) :
    0 ≤ piFinTilted q ρ n y :=
  ENNReal.toReal_nonneg

lemma sum_piFinTilted {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∑ y : ZMod (q ^ n), piFinTilted q ρ n y = 1 := by
  have hm := ringMeanQ_ringDensityQ hq hq3 hρ0 hρ1 n
  unfold ringMeanQ ringDensityQ at hm
  have hqn : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hqn.ne'] at hm
  exact hm

lemma ringKL_zero (q : ℕ) [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ringKL q 0 ρ = 0 := by
  unfold ringKL ringDensityQ
  have h1 : ∀ y : ZMod (q ^ 0), piFinTilted q ρ 0 y = 1 := piFinTilted_zero q hρ0 hρ1
  simp_rw [pow_zero, one_mul, h1, Real.log_one, mul_zero, Finset.sum_const_zero]

lemma ringKL_eq_sub_shannonEntropy {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ringKL q n ρ = (n : ℝ) * Real.log (q : ℝ) - shannonEntropyFin (piFinTilted q ρ n) := by
  unfold ringKL ringDensityQ shannonEntropyFin
  have hqn : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hterm : ∀ y : ZMod (q ^ n),
      piFinTilted q ρ n y * Real.log ((q : ℝ) ^ n * piFinTilted q ρ n y) =
        piFinTilted q ρ n y * ((n : ℝ) * Real.log (q : ℝ)) +
          piFinTilted q ρ n y * Real.log (piFinTilted q ρ n y) := by
    intro y
    by_cases h0 : piFinTilted q ρ n y = 0
    · simp [h0]
    · rw [Real.log_mul hqn.ne' h0, Real.log_pow]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_piFinTilted hq hq3 hρ0 hρ1 n, one_mul]
  ring

private lemma projZMod_zadic_eq {q : ℕ} (x : ZAdic q) {m n : ℕ} (hmn : m ≤ n) :
    projZMod q n m hmn (x.1 n) = x.1 m := by
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm0
    simp only [projZMod, ZMod.castHom_self, RingHom.id_apply]
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · unfold projZMod; simp
    · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
      unfold projZMod
      have hcomp : ZMod.castHom (pow_dvd_pow q hmn) (ZMod (q ^ m)) (x.1 (k + 1)) =
          ZMod.castHom (pow_dvd_pow q hmk) (ZMod (q ^ m))
            (ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q ^ k)) (x.1 (k + 1))) := by
        rw [← RingHom.comp_apply]
        congr 1
        exact (ZMod.castHom_comp (pow_dvd_pow q hmk) (pow_dvd_pow q (Nat.le_succ k))).symm
      rw [hcomp, x.2 k]
      exact ih hmk

/-- Exact projective consistency of `piFinTilted` under `projZMod`:
`∑_{projZMod y = z} piFinTilted q ρ n y = piFinTilted q ρ m z`. -/
lemma sum_projZMod_piFinTilted {q m n : ℕ} [NeZero q] (hmn : m ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (z : ZMod (q ^ m)) :
    ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z),
        piFinTilted q ρ n y = piFinTilted q ρ m z := by
  have : IsProbabilityMeasure (piInfTilted q ρ) :=
    isProbabilityMeasure_piInfTilted q hρ0 hρ1
  let S : Finset (ZMod (q ^ n)) :=
    Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z)
  have hunion : ZAdic.cylinder q m z = ⋃ y ∈ S, ZAdic.cylinder q n y := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · intro hx
      exact ⟨x.1 n, (projZMod_zadic_eq x hmn).trans hx, rfl⟩
    · rintro ⟨y, hyz, hxy⟩
      have hx_y : x.1 n = y := hxy
      exact (projZMod_zadic_eq x hmn).symm.trans (hx_y.symm ▸ hyz)
  have hdisj : (S : Set (ZMod (q ^ n))).PairwiseDisjoint (fun y => ZAdic.cylinder q n y) := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  have hmeas : piInfTilted q ρ (ZAdic.cylinder q m z) = ∑ y ∈ S, piInfTilted q ρ (ZAdic.cylinder q n y) := by
    rw [hunion, measure_biUnion_finset hdisj (fun y _ => measurableSet_cylinder q n y)]
  unfold piFinTilted
  rw [hmeas, ENNReal.toReal_sum (fun y _ => measure_ne_top _ _)]

lemma piFinTilted_eq_zero_of_projZMod_eq_zero {q m n : ℕ} [NeZero q] (hmn : m ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {y : ZMod (q ^ n)}
    (h0 : piFinTilted q ρ m (projZMod q n m hmn y) = 0) :
    piFinTilted q ρ n y = 0 := by
  have hsum := sum_projZMod_piFinTilted hmn hρ0 hρ1 (projZMod q n m hmn y)
  rw [h0] at hsum
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => piFinTilted_nonneg q ρ n z)).mp hsum
  exact hall y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

/-- Exact projective KL telescoping identity:
`ringKL q n ρ - ringKL q m ρ = ∑ y, π_n(y) * log (π_n(y) / (q^{-(n-m)} * π_m(proj y)))`. -/
theorem ringKL_sub_ringKL_eq_relEntropy {q m n : ℕ} [NeZero q] (hmn : m ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ringKL q n ρ - ringKL q m ρ =
      ∑ y : ZMod (q ^ n),
        piFinTilted q ρ n y *
          Real.log (piFinTilted q ρ n y /
            (((q : ℝ) ^ (n - m))⁻¹ * piFinTilted q ρ m (projZMod q n m hmn y))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hsum_m : ringKL q m ρ =
      ∑ y : ZMod (q ^ n), piFinTilted q ρ n y * Real.log (ringDensityQ q ρ m (projZMod q n m hmn y)) := by
    have hfib : ∑ y : ZMod (q ^ n), piFinTilted q ρ n y * Real.log (ringDensityQ q ρ m (projZMod q n m hmn y)) =
        ∑ z : ZMod (q ^ m), ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z),
          piFinTilted q ρ n y * Real.log (ringDensityQ q ρ m (projZMod q n m hmn y)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := projZMod q n m hmn)
        (fun _ _ => Finset.mem_univ _)]
    rw [hfib]
    unfold ringKL
    refine Finset.sum_congr rfl fun z _ => ?_
    have hrew : ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z),
        piFinTilted q ρ n y * Real.log (ringDensityQ q ρ m (projZMod q n m hmn y)) =
        (∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z),
          piFinTilted q ρ n y) * Real.log (ringDensityQ q ρ m z) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
    rw [hrew, sum_projZMod_piFinTilted hmn hρ0 hρ1 z]
  rw [hsum_m]
  unfold ringKL
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hny : piFinTilted q ρ n y = 0
  · simp [hny]
  · have hmy : piFinTilted q ρ m (projZMod q n m hmn y) ≠ 0 := fun h0 =>
      hny (piFinTilted_eq_zero_of_projZMod_eq_zero hmn hρ0 hρ1 h0)
    have hny_pos : 0 < piFinTilted q ρ n y := lt_of_le_of_ne (piFinTilted_nonneg q ρ n y) (Ne.symm hny)
    have hmy_pos : 0 < piFinTilted q ρ m (projZMod q n m hmn y) :=
      lt_of_le_of_ne (piFinTilted_nonneg q ρ m _) (Ne.symm hmy)
    unfold ringDensityQ
    have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hq_pos n
    have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq_pos m
    have hqnm_pos : (0 : ℝ) < (q : ℝ) ^ (n - m) := pow_pos hq_pos (n - m)
    have hratio : ((q : ℝ) ^ n * piFinTilted q ρ n y) / ((q : ℝ) ^ m * piFinTilted q ρ m (projZMod q n m hmn y)) =
        piFinTilted q ρ n y / (((q : ℝ) ^ (n - m))⁻¹ * piFinTilted q ρ m (projZMod q n m hmn y)) := by
      have hpow : (q : ℝ) ^ n = (q : ℝ) ^ m * (q : ℝ) ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmn]
      rw [hpow]
      field_simp [hqm_pos.ne', hqnm_pos.ne', hmy_pos.ne']
    rw [← mul_sub, ← Real.log_div (mul_pos hqn_pos hny_pos).ne' (mul_pos hqm_pos hmy_pos).ne', hratio]

/-- Elementary Gibbs / KL nonnegativity on any finite type: if `P, Q ≥ 0`, `∑ P = ∑ Q`, and
`Q x = 0 → P x = 0`, then `0 ≤ ∑ x, P x * log (P x / Q x)`. -/
lemma kl_nonneg_fin {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) (habs : ∀ x, Q x = 0 → P x = 0)
    (hsum : ∑ x : α, P x = ∑ x : α, Q x) :
    0 ≤ ∑ x : α, P x * Real.log (P x / Q x) := by
  have hpt : ∀ x : α, P x - Q x ≤ P x * Real.log (P x / Q x) := by
    intro x
    by_cases hPx : P x = 0
    · simp only [hPx, zero_mul, zero_sub, neg_nonpos]; exact hQ x
    · have hPx_pos : 0 < P x := lt_of_le_of_ne (hP x) (Ne.symm hPx)
      have hQx_ne : Q x ≠ 0 := fun h0 => hPx (habs x h0)
      have hQx_pos : 0 < Q x := lt_of_le_of_ne (hQ x) (Ne.symm hQx_ne)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hQx_pos hPx_pos)
      have hinv : Real.log (Q x / P x) = -Real.log (P x / Q x) := by rw [← Real.log_inv, inv_div]
      rw [hinv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hPx_pos.le
      have hrhs : P x * (Q x / P x - 1) = Q x - P x := by field_simp [hPx_pos.ne']
      linarith
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpt x)
  rw [Finset.sum_sub_distrib, hsum, sub_self] at hle
  exact hle

/-- Projective monotonicity of `ringKL`: `m ≤ n → ringKL q m ρ ≤ ringKL q n ρ`. -/
theorem ringKL_mono {q m n : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) (hmn : m ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ringKL q m ρ ≤ ringKL q n ρ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hdiff := ringKL_sub_ringKL_eq_relEntropy (q := q) hmn hρ0 hρ1
  let Q : ZMod (q ^ n) → ℝ := fun y => ((q : ℝ) ^ (n - m))⁻¹ * piFinTilted q ρ m (projZMod q n m hmn y)
  have hQ_nn : ∀ y, 0 ≤ Q y := fun y => mul_nonneg (by positivity) (piFinTilted_nonneg q ρ m _)
  have habs : ∀ y, Q y = 0 → piFinTilted q ρ n y = 0 := by
    intro y hy
    have hinv : ((q : ℝ) ^ (n - m))⁻¹ ≠ 0 := (inv_pos.mpr (pow_pos hq_pos (n - m))).ne'
    exact piFinTilted_eq_zero_of_projZMod_eq_zero hmn hρ0 hρ1 ((mul_eq_zero.mp hy).resolve_left hinv)
  have hsumQ : ∑ y : ZMod (q ^ n), Q y = 1 := by
    have hfib : ∑ y : ZMod (q ^ n), Q y =
        ∑ z : ZMod (q ^ m), ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z), Q y := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := projZMod q n m hmn)
        (fun _ _ => Finset.mem_univ _)]
    rw [hfib]
    have hcard_fib : ∀ z : ZMod (q ^ m),
        (Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z)).card = q ^ (n - m) := by
      intro z
      -- Direct counting via Euclidean division `y.val = z.val + q^m * t`.
      have : NeZero (q ^ n) := ⟨pow_ne_zero n (NeZero.ne q)⟩
      have : NeZero (q ^ m) := ⟨pow_ne_zero m (NeZero.ne q)⟩
      have hbij : (Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z)).card =
          (Finset.univ : Finset (Fin (q ^ (n - m)))).card := by
        refine Finset.card_bij (fun y _ => ⟨y.val / q ^ m, by
            have hy : y.val < q ^ m * q ^ (n - m) := by
              rw [← pow_add, Nat.add_sub_of_le hmn]; exact y.val_lt
            exact Nat.div_lt_of_lt_mul hy⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro y₁ hy₁ y₂ hy₂ hd
          have h1 : y₁.val % q ^ m = z.val := by
            have he := (Finset.mem_filter.mp hy₁).2
            unfold projZMod at he
            have hcast : ZMod.castHom (pow_dvd_pow q hmn) (ZMod (q ^ m)) y₁ = (y₁.val : ZMod (q ^ m)) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val y₁]
              rw [map_natCast]
            have hv := congrArg ZMod.val (hcast.symm.trans he)
            rwa [ZMod.val_natCast] at hv
          have h2 : y₂.val % q ^ m = z.val := by
            have he := (Finset.mem_filter.mp hy₂).2
            unfold projZMod at he
            have hcast : ZMod.castHom (pow_dvd_pow q hmn) (ZMod (q ^ m)) y₂ = (y₂.val : ZMod (q ^ m)) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val y₂]
              rw [map_natCast]
            have hv := congrArg ZMod.val (hcast.symm.trans he)
            rwa [ZMod.val_natCast] at hv
          have hdiv : y₁.val / q ^ m = y₂.val / q ^ m := congrArg Fin.val hd
          apply ZMod.val_injective
          have e1 := (Nat.div_add_mod y₁.val (q ^ m)).symm
          have e2 := (Nat.div_add_mod y₂.val (q ^ m)).symm
          rw [e1, e2, hdiv, h1, h2]
        · intro t _
          have hlt : z.val + q ^ m * t.val < q ^ n := by
            have h1 := Nat.add_lt_add_right z.val_lt (q ^ m * t.val)
            have h2 : q ^ m * (t.val + 1) ≤ q ^ m * q ^ (n - m) := Nat.mul_le_mul_left _ t.isLt
            have h3 : q ^ m * q ^ (n - m) = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
            linarith
          refine ⟨((z.val + q ^ m * t.val : ℕ) : ZMod (q ^ n)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · unfold projZMod
            rw [map_natCast]
            apply ZMod.val_injective
            rw [ZMod.val_natCast, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.val_lt]
          · apply Fin.ext; dsimp only
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
              Nat.add_mul_div_left _ _ (Nat.pow_pos (NeZero.pos q)), Nat.div_eq_of_lt z.val_lt, zero_add]
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hinner : ∀ z : ZMod (q ^ m),
        ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z), Q y =
          piFinTilted q ρ m z := by
      intro z
      have hconst : ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z), Q y =
          ∑ _y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z),
            (((q : ℝ) ^ (n - m))⁻¹ * piFinTilted q ρ m z) :=
        Finset.sum_congr rfl fun y hy => by dsimp only [Q]; rw [(Finset.mem_filter.mp hy).2]
      rw [hconst, Finset.sum_const, hcard_fib z, nsmul_eq_mul, Nat.cast_pow,
        ← mul_assoc, mul_inv_cancel₀ (pow_pos hq_pos (n - m)).ne', one_mul]
    rw [Finset.sum_congr rfl (fun z _ => hinner z), sum_piFinTilted hq hq3 hρ0 hρ1 m]
  have hge := kl_nonneg_fin (piFinTilted_nonneg q ρ n) hQ_nn habs
    ((sum_piFinTilted hq hq3 hρ0 hρ1 n).trans hsumQ.symm)
  linarith

lemma ringKL_nonneg {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    0 ≤ ringKL q n ρ := by
  have h := ringKL_mono hq hq3 (Nat.zero_le n) hρ0 hρ1
  rwa [ringKL_zero q hρ0 hρ1] at h

/-! ## Section 2 — Self-Contained Pinsker Inequality & `p = 1^+` Bridge to `L1MixingQ` -/

/-- Finite log-sum inequality on any `Finset s`:
`(∑ x ∈ s, P x) * log ((∑ x ∈ s, P x) / (∑ x ∈ s, Q x)) ≤ ∑ x ∈ s, P x * log (P x / Q x)`. -/
lemma log_sum_ineq_finset {α : Type*} (s : Finset α) {P Q : α → ℝ}
    (hP : ∀ x ∈ s, 0 ≤ P x) (hQ : ∀ x ∈ s, 0 ≤ Q x)
    (habs : ∀ x ∈ s, Q x = 0 → P x = 0) :
    (∑ x ∈ s, P x) * Real.log ((∑ x ∈ s, P x) / (∑ x ∈ s, Q x)) ≤
      ∑ x ∈ s, P x * Real.log (P x / Q x) := by
  set a : ℝ := ∑ x ∈ s, P x
  set b : ℝ := ∑ x ∈ s, Q x
  have ha_nn : 0 ≤ a := Finset.sum_nonneg hP
  have hb_nn : 0 ≤ b := Finset.sum_nonneg hQ
  by_cases ha0 : a = 0
  · have hP0 : ∀ x ∈ s, P x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hP).mp ha0
    have hrhs : ∑ x ∈ s, P x * Real.log (P x / Q x) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [hP0 x hx]
    rw [ha0, zero_mul, hrhs]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have hb_ne : b ≠ 0 := by
      intro hb0
      have hQ0 : ∀ x ∈ s, Q x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hQ).mp hb0
      have hP0 : ∀ x ∈ s, P x = 0 := fun x hx => habs x hx (hQ0 x hx)
      exact ha0 (Finset.sum_eq_zero hP0)
    have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb_ne)
    -- `∑ x ∈ s, P x * log(P x / Q x) - a * log(a / b) = ∑ x ∈ s, P x * log((P x / a) / (Q x / b)) ≥ 0`!
    have hdiff : ∑ x ∈ s, P x * Real.log (P x / Q x) - a * Real.log (a / b) =
        ∑ x ∈ s, P x * Real.log ((P x / a) / (Q x / b)) := by
      have ha_term : a * Real.log (a / b) = ∑ x ∈ s, P x * Real.log (a / b) := by
        rw [← Finset.sum_mul]
      rw [ha_term, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hPx : P x = 0
      · simp [hPx]
      · have hPx_pos : 0 < P x := lt_of_le_of_ne (hP x hx) (Ne.symm hPx)
        have hQx_pos : 0 < Q x := lt_of_le_of_ne (hQ x hx) (Ne.symm fun h0 => hPx (habs x hx h0))
        rw [← mul_sub, ← Real.log_div (div_pos hPx_pos hQx_pos).ne' (div_pos ha_pos hb_pos).ne']
        congr 2; field_simp [hQx_pos.ne', ha_pos.ne', hb_pos.ne']
    have hge0 : 0 ≤ ∑ x ∈ s, P x * Real.log ((P x / a) / (Q x / b)) := by
      have hpt : ∀ x ∈ s, P x - (a / b) * Q x ≤ P x * Real.log ((P x / a) / (Q x / b)) := by
        intro x hx
        by_cases hPx : P x = 0
        · simp only [hPx, zero_mul, zero_sub, neg_nonpos]
          exact mul_nonneg (div_nonneg ha_pos.le hb_pos.le) (hQ x hx)
        · have hPx_pos : 0 < P x := lt_of_le_of_ne (hP x hx) (Ne.symm hPx)
          have hQx_pos : 0 < Q x := lt_of_le_of_ne (hQ x hx) (Ne.symm fun h0 => hPx (habs x hx h0))
          have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hQx_pos hb_pos) (div_pos hPx_pos ha_pos))
          have hinv : Real.log ((Q x / b) / (P x / a)) = -Real.log ((P x / a) / (Q x / b)) := by
            rw [← Real.log_inv, inv_div]
          rw [hinv] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hPx_pos.le
          have hrhs : P x * ((Q x / b) / (P x / a) - 1) = (a / b) * Q x - P x := by
            field_simp [hPx_pos.ne', ha_pos.ne', hb_pos.ne']
          linarith
      have hsum_ge := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_ge
      have hcancel : a - (a / b) * b = 0 := by field_simp [hb_pos.ne']; ring
      linarith
    linarith

/-- Binary Pinsker inequality: for all `a ∈ [0, 1]` and `b ∈ (0, 1)`,
`2 * (a - b)^2 ≤ binKL a b` (where `0 * log 0 = 0`). -/
theorem binary_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ binKL a b := by
  -- Define `φ(t) = binKL t b - 2 * (t - b)^2` on `(0, 1)` with derivative
  -- `φ'(t) = log(t / b) - log((1 - t) / (1 - b)) - 4 * (t - b)` and `φ''(t) = (1 - 2t)^2 / (t(1-t)) ≥ 0`.
  let φ : ℝ → ℝ := fun t => binKL t b - 2 * (t - b) ^ 2
  let φ' : ℝ → ℝ := fun t => Real.log (t / b) - Real.log ((1 - t) / (1 - b)) - 4 * (t - b)
  have hderiv_φ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log (x / b)) (Real.log (t / b) + 1) t := by
      have hlog : HasDerivAt (fun x : ℝ => Real.log (x / b)) (t⁻¹) t := by
        have hdiv : HasDerivAt (fun x : ℝ => x / b) (1 / b) t := (hasDerivAt_id' t).div_const b
        have h := hdiv.log (div_pos ht0 hb0).ne'
        convert h using 1; field_simp [ht0.ne', hb0.ne']
      have hm := (hasDerivAt_id' t).mul hlog
      convert hm using 1; field_simp [ht0.ne']
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log ((1 - x) / (1 - b)))
        (-Real.log ((1 - t) / (1 - b)) - 1) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hdiv : HasDerivAt (fun x : ℝ => (1 - x) / (1 - b)) (-1 / (1 - b)) t := hsub.div_const (1 - b)
      have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - b))) (-(1 - t)⁻¹) t := by
        have h := hdiv.log (div_pos ht1 (sub_pos.mpr hb1)).ne'
        convert h using 1; field_simp [ht1.ne', (sub_pos.mpr hb1).ne']
      have hm := hsub.mul hlog
      convert hm using 1; field_simp [ht1.ne']; ring
    have h3 : HasDerivAt (fun x : ℝ => 2 * (x - b) ^ 2) (4 * (t - b)) t := by
      have hsq : HasDerivAt (fun x : ℝ => (x - b) ^ 2) (2 * (t - b)) t := by
        have h := ((hasDerivAt_id' t).sub_const b).pow 2
        convert h using 1; ring
      convert hsq.const_mul 2 using 1; ring
    have htot := (h1.add h2).sub h3
    convert htot using 1
    · funext x; rfl
    · dsimp only [φ']; ring
  have hderiv_φ' : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ' ((1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have h1 : HasDerivAt (fun x : ℝ => Real.log (x / b)) (t⁻¹) t := by
      have h := ((hasDerivAt_id' t).div_const b).log (div_pos ht0 hb0).ne'
      convert h using 1; field_simp [ht0.ne', hb0.ne']
    have h2 : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - b))) (-(1 - t)⁻¹) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id' t).const_sub (1 : ℝ)
      have h := (hsub.div_const (1 - b)).log (div_pos ht1 (sub_pos.mpr hb1)).ne'
      convert h using 1; field_simp [ht1.ne', (sub_pos.mpr hb1).ne']
    have h3 : HasDerivAt (fun x : ℝ => 4 * (x - b)) 4 t := by
      have h := ((hasDerivAt_id' t).sub_const b).const_mul 4
      convert h using 1; ring
    have htot := (h1.sub h2).sub h3
    convert htot using 1
    field_simp [ht0.ne', ht1.ne']; ring
  have hφ'_mono : MonotoneOn φ' (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · exact fun t ht => (hderiv_φ' t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv_φ' t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := interior_subset ht
      rw [(hderiv_φ' t ht').deriv]
      exact div_nonneg (sq_nonneg _) (mul_pos ht'.1 (sub_pos.mpr ht'.2)).le
  have hφ'_b : φ' b = 0 := by
    dsimp only [φ']
    rw [div_self hb0.ne', div_self (sub_pos.mpr hb1).ne', Real.log_one, sub_self]; ring
  have hφ_b : φ b = 0 := by
    dsimp only [φ, binKL]
    rw [div_self hb0.ne', div_self (sub_pos.mpr hb1).ne', Real.log_one]; ring
  -- `φ` is antitone on `(0, b]` and monotone on `[b, 1)`, hence `0 = φ b ≤ φ t` on `(0, 1)`.
  have hφ_nn_open' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ φ t := by
    intro t ht
    rcases lt_trichotomy t b with hlt | rfl | hgt
    · have hanti : AntitoneOn φ (Set.Icc t b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t b) ?_ ?_ ?_
        · exact fun x hx => (hderiv_φ x ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 hb1⟩).continuousAt.continuousWithinAt
        · exact fun x hx => (hderiv_φ x ⟨lt_of_lt_of_le ht.1 (interior_subset hx).1,
            lt_of_le_of_lt (interior_subset hx).2 hb1⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_lt_of_le ht.1 (interior_subset hx).1, lt_of_le_of_lt (interior_subset hx).2 hb1⟩
          rw [(hderiv_φ x hx_ioo).deriv, ← hφ'_b]
          exact hφ'_mono hx_ioo ⟨hb0, hb1⟩ (interior_subset hx).2
      rw [← hφ_b]
      exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    · rw [hφ_b]
    · have hmono : MonotoneOn φ (Set.Icc b t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc b t) ?_ ?_ ?_
        · exact fun x hx => (hderiv_φ x ⟨lt_of_lt_of_le hb0 hx.1, lt_of_le_of_lt hx.2 ht.2⟩).continuousAt.continuousWithinAt
        · exact fun x hx => (hderiv_φ x ⟨lt_of_lt_of_le hb0 (interior_subset hx).1,
            lt_of_le_of_lt (interior_subset hx).2 ht.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_lt_of_le hb0 (interior_subset hx).1, lt_of_le_of_lt (interior_subset hx).2 ht.2⟩
          rw [(hderiv_φ x hx_ioo).deriv, ← hφ'_b]
          exact hφ'_mono ⟨hb0, hb1⟩ hx_ioo (interior_subset hx).1
      rw [← hφ_b]
      exact hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
  -- Extend from `(0, 1)` to `[0, 1]` via continuity of `t ↦ t * log t` at `0` (`Real.continuous_mul_log`).
  have hcont_φ : Continuous φ := by
    have hrew : φ = fun t =>
        (t * Real.log t - t * Real.log b) +
        ((1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - b)) - 2 * (t - b) ^ 2 := by
      funext t; dsimp only [φ, binKL]
      have h1 : t * Real.log (t / b) = t * Real.log t - t * Real.log b := by
        by_cases ht : t = 0
        · simp [ht]
        · rw [Real.log_div ht hb0.ne']; ring
      have h2 : (1 - t) * Real.log ((1 - t) / (1 - b)) =
          (1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - b) := by
        by_cases ht : 1 - t = 0
        · simp [ht]
        · rw [Real.log_div ht (sub_pos.mpr hb1).ne']; ring
      rw [h1, h2]
    rw [hrew]
    have hc1 : Continuous fun t : ℝ => t * Real.log t := Real.continuous_mul_log
    have hc2 : Continuous fun t : ℝ => (1 - t) * Real.log (1 - t) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact ((hc1.sub (continuous_id.mul continuous_const)).add
      (hc2.sub ((continuous_const.sub continuous_id).mul continuous_const))).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have hφ_nn_closed : 0 ≤ φ a := by
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · have htend : Filter.Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
      refine ge_of_tendsto (hcont_φ.continuousAt.tendsto.comp htend) (Filter.Eventually.of_forall fun n => ?_)
      have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
      exact hφ_nn_open' _ ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
    · rcases eq_or_lt_of_le ha1 with rfl | ha_lt1
      · have htend : Filter.Tendsto (fun n : ℕ => 1 - ((n + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 1) := by
          have h0 : Filter.Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
          simpa using tendsto_const_nhds.sub h0
        refine ge_of_tendsto (hcont_φ.continuousAt.tendsto.comp htend) (Filter.Eventually.of_forall fun n => ?_)
        have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
        have hinv : ((n + 2 : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        exact hφ_nn_open' _ ⟨by linarith, by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))]⟩
      · exact hφ_nn_open' a ⟨ha_pos, ha_lt1⟩
  dsimp only [φ] at hφ_nn_closed
  linarith

/-- **Finite Pinsker Inequality (`pinsker_fin`):**
For any two probability distributions `P, Q : α → ℝ` on a finite type `α` with `Q x = 0 → P x = 0`:
`(∑ x, |P x - Q x|) ^ 2 ≤ 2 * ∑ x, P x * Real.log (P x / Q x)`. -/
theorem pinsker_fin {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) (habs : ∀ x, Q x = 0 → P x = 0)
    (hsumP : ∑ x : α, P x = 1) (hsumQ : ∑ x : α, Q x = 1) :
    (∑ x : α, |P x - Q x|) ^ 2 ≤ 2 * ∑ x : α, P x * Real.log (P x / Q x) := by
  let A : Finset α := Finset.univ.filter (fun x => Q x ≤ P x)
  let B : Finset α := Finset.univ.filter (fun x => ¬ Q x ≤ P x)
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  set a : ℝ := ∑ x ∈ A, P x
  set b : ℝ := ∑ x ∈ A, Q x
  have hP_B : ∑ x ∈ B, P x = 1 - a := by
    have h := Finset.sum_union hdisj (f := P)
    rw [hunion, hsumP] at h; linarith
  have hQ_B : ∑ x ∈ B, Q x = 1 - b := by
    have h := Finset.sum_union hdisj (f := Q)
    rw [hunion, hsumQ] at h; linarith
  have hL1 : ∑ x : α, |P x - Q x| = 2 * (a - b) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hA : ∑ x ∈ A, |P x - Q x| = a - b := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
    have hB : ∑ x ∈ B, |P x - Q x| = (1 - b) - (1 - a) := by
      rw [← hQ_B, ← hP_B, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => by
        have hlt : P x < Q x := not_le.mp (Finset.mem_filter.mp hx).2
        rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    rw [hA, hB]; ring
  have hkl_split : ∑ x : α, P x * Real.log (P x / Q x) =
      (∑ x ∈ A, P x * Real.log (P x / Q x)) + (∑ x ∈ B, P x * Real.log (P x / Q x)) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hlsA := log_sum_ineq_finset A (fun x _ => hP x) (fun x _ => hQ x) (fun x _ => habs x)
  have hlsB := log_sum_ineq_finset B (fun x _ => hP x) (fun x _ => hQ x) (fun x _ => habs x)
  rw [hP_B, hQ_B] at hlsB
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun x _ => hP x
  have ha1 : a ≤ 1 := by
    have : 0 ≤ 1 - a := by rw [← hP_B]; exact Finset.sum_nonneg fun x _ => hP x
    linarith
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hQ x
  have hb1 : b ≤ 1 := by
    have : 0 ≤ 1 - b := by rw [← hQ_B]; exact Finset.sum_nonneg fun x _ => hQ x
    linarith
  by_cases hb_zero : b = 0
  · -- If `b = 0`, then `Q = 0` on `A`, so `P = 0` on `A`, hence `a = 0` and LHS = `0 ≤ 2 * KL`.
    have hQ0 : ∀ x ∈ A, Q x = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hQ x)).mp hb_zero
    have ha_zero : a = 0 := Finset.sum_eq_zero fun x hx => habs x (hQ0 x hx)
    rw [hL1, ha_zero, hb_zero, sub_self, mul_zero, zero_pow two_ne_zero]
    exact mul_nonneg (by norm_num) (kl_nonneg_fin hP hQ habs (hsumP.trans hsumQ.symm))
  · by_cases hb_one : b = 1
    · -- If `b = 1`, then `Q = 0` on `B`, so `P = 0` on `B`, hence `a = 1` and LHS = `0 ≤ 2 * KL`.
      have hQ0 : ∀ x ∈ B, Q x = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hQ x)).mp (by linarith)
      have hP0 : ∑ x ∈ B, P x = 0 := Finset.sum_eq_zero fun x hx => habs x (hQ0 x hx)
      have ha_one : a = 1 := by linarith
      rw [hL1, ha_one, hb_one, sub_self, mul_zero, zero_pow two_ne_zero]
      exact mul_nonneg (by norm_num) (kl_nonneg_fin hP hQ habs (hsumP.trans hsumQ.symm))
    · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_zero)
      have hb_lt1 : b < 1 := lt_of_le_of_ne hb1 hb_one
      have hbp := binary_pinsker ha0 ha1 hb_pos hb_lt1
      have hkl_ge : binKL a b ≤ ∑ x : α, P x * Real.log (P x / Q x) := by
        unfold binKL; rw [hkl_split]; linarith
      rw [hL1]
      nlinarith

/-- **Projective `L¹`-vs-KL Pinsker Bound (`baseMeanQ_abs_diff_le_sqrt_two_ringKL_diff`):**
For every odd non-Wieferich prime `q ≥ 5`, `1 ≤ m ≤ n`, and `lam > 1`:
`baseMeanQ q n (|D_n - D_m ∘ projToQ|) ≤ C1_q q lam * √(2 * (ringKL q n (1 - lam⁻¹) - ringKL q m (1 - lam⁻¹)))`. -/
theorem baseMeanQ_abs_diff_le_sqrt_two_ringKL_diff {q m n : ℕ} [NeZero q]
    (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hm : 1 ≤ m) (hmn : m ≤ n)
    {lam : ℝ} (hlam : 1 < lam) :
    baseMeanQ q n (fun i =>
        |tiltedDensity_q q n n (by omega) (by omega) lam i -
          tiltedDensity_q q m m (by omega) hm lam (projToQ q n m (by omega) i)|) ≤
      C1_q q lam * Real.sqrt (2 * (ringKL q n (1 - lam⁻¹) - ringKL q m (1 - lam⁻¹))) := by
  have hodd := prime_odd_of_three_le hq (by omega)
  let ρ : ℝ := 1 - lam⁻¹
  have hρ0 : 0 < ρ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  have hρ1 : ρ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam))
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  -- Apply `pinsker_fin` to `P = piFinTilted q ρ n` and `Q = q^{-(n-m)} * piFinTilted q ρ m ∘ projZMod`.
  let P : ZMod (q ^ n) → ℝ := piFinTilted q ρ n
  let Q : ZMod (q ^ n) → ℝ := fun y => ((q : ℝ) ^ (n - m))⁻¹ * piFinTilted q ρ m (projZMod q n m hmn y)
  have hP_nn : ∀ y, 0 ≤ P y := piFinTilted_nonneg q ρ n
  have hQ_nn : ∀ y, 0 ≤ Q y := fun y => mul_nonneg (by positivity) (piFinTilted_nonneg q ρ m _)
  have habs : ∀ y, Q y = 0 → P y = 0 := fun y hy =>
    piFinTilted_eq_zero_of_projZMod_eq_zero hmn hρ0 hρ1
      ((mul_eq_zero.mp hy).resolve_left (inv_pos.mpr (pow_pos hq_pos (n - m))).ne')
  have hsumP : ∑ y : ZMod (q ^ n), P y = 1 := sum_piFinTilted hodd (by omega) hρ0 hρ1 n
  have hsumQ : ∑ y : ZMod (q ^ n), Q y = 1 := by
    have h1 := ringMeanQ_ringDensityQ hodd (by omega) hρ0 hρ1 m
    -- Reuse `sum_projZMod_piFinTilted` via `ringMeanQ`: `Q y = q^{-n} * ringDensityQ m (proj y)`.
    have hQ_rew : ∀ y : ZMod (q ^ n), Q y = ((q : ℝ) ^ n)⁻¹ * ringDensityQ q ρ m (projZMod q n m hmn y) := by
      intro y; dsimp only [Q]; unfold ringDensityQ
      have hpow : (q : ℝ) ^ n = (q : ℝ) ^ m * (q : ℝ) ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmn]
      rw [hpow]; field_simp [(pow_pos hq_pos m).ne', (pow_pos hq_pos (n - m)).ne']
    simp_rw [hQ_rew, ← Finset.mul_sum]
    have hfib : ∑ y : ZMod (q ^ n), ringDensityQ q ρ m (projZMod q n m hmn y) =
        ∑ z : ZMod (q ^ m), ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z),
          ringDensityQ q ρ m (projZMod q n m hmn y) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := projZMod q n m hmn)
        (fun _ _ => Finset.mem_univ _)]
    rw [hfib]
    have hcard : ∀ z : ZMod (q ^ m),
        (Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z)).card = q ^ (n - m) := by
      intro z
      have : NeZero (q ^ n) := neZero_pow_of_five_le hq5 n
      have : NeZero (q ^ m) := neZero_pow_of_five_le hq5 m
      have hbij : (Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z)).card =
          (Finset.univ : Finset (Fin (q ^ (n - m)))).card := by
        refine Finset.card_bij (fun y _ => ⟨y.val / q ^ m, by
            have hy : y.val < q ^ m * q ^ (n - m) := by
              rw [← pow_add, Nat.add_sub_of_le hmn]; exact y.val_lt
            exact Nat.div_lt_of_lt_mul hy⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro y₁ hy₁ y₂ hy₂ hd
          have h1 : y₁.val % q ^ m = z.val := by
            have he := (Finset.mem_filter.mp hy₁).2; unfold projZMod at he
            have hcast : ZMod.castHom (pow_dvd_pow q hmn) (ZMod (q ^ m)) y₁ = (y₁.val : ZMod (q ^ m)) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val y₁]; rw [map_natCast]
            have hv := congrArg ZMod.val (hcast.symm.trans he); rwa [ZMod.val_natCast] at hv
          have h2 : y₂.val % q ^ m = z.val := by
            have he := (Finset.mem_filter.mp hy₂).2; unfold projZMod at he
            have hcast : ZMod.castHom (pow_dvd_pow q hmn) (ZMod (q ^ m)) y₂ = (y₂.val : ZMod (q ^ m)) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val y₂]; rw [map_natCast]
            have hv := congrArg ZMod.val (hcast.symm.trans he); rwa [ZMod.val_natCast] at hv
          have hdiv : y₁.val / q ^ m = y₂.val / q ^ m := congrArg Fin.val hd
          apply ZMod.val_injective
          have e1 := (Nat.div_add_mod y₁.val (q ^ m)).symm
          have e2 := (Nat.div_add_mod y₂.val (q ^ m)).symm
          rw [e1, e2, hdiv, h1, h2]
        · intro t _
          have hlt : z.val + q ^ m * t.val < q ^ n := by
            have h1 := Nat.add_lt_add_right z.val_lt (q ^ m * t.val)
            have h2 : q ^ m * (t.val + 1) ≤ q ^ m * q ^ (n - m) := Nat.mul_le_mul_left _ t.isLt
            have h3 : q ^ m * q ^ (n - m) = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
            linarith
          refine ⟨((z.val + q ^ m * t.val : ℕ) : ZMod (q ^ n)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · unfold projZMod; rw [map_natCast]; apply ZMod.val_injective
            rw [ZMod.val_natCast, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.val_lt]
          · apply Fin.ext; dsimp only
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
              Nat.add_mul_div_left _ _ (Nat.pow_pos hq.pos), Nat.div_eq_of_lt z.val_lt, zero_add]
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hinner : ∀ z : ZMod (q ^ m),
        ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z),
          ringDensityQ q ρ m (projZMod q n m hmn y) = (q : ℝ) ^ (n - m) * ringDensityQ q ρ m z := by
      intro z
      rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
        Finset.sum_const, hcard z, nsmul_eq_mul, Nat.cast_pow]
    rw [Finset.sum_congr rfl (fun z _ => hinner z), ← Finset.mul_sum]
    unfold ringMeanQ at h1
    have hsum_dm : ∑ z : ZMod (q ^ m), ringDensityQ q ρ m z = (q : ℝ) ^ m := by
      have := (div_eq_iff (pow_pos hq_pos m).ne').mp h1; linarith
    rw [hsum_dm, ← pow_add, Nat.sub_add_cancel hmn, inv_mul_cancel₀ (pow_pos hq_pos n).ne']
  have hpinsk := pinsker_fin hP_nn hQ_nn habs hsumP hsumQ
  rw [← ringKL_sub_ringKL_eq_relEntropy hmn hρ0 hρ1] at hpinsk
  -- Relate `∑ |P - Q|` to `ringMeanQ q n (|ringDensityQ n - ringDensityQ m ∘ projZMod|)` = `C1⁻¹ * baseMeanQ`!
  have hL1_eq : ∑ y : ZMod (q ^ n), |P y - Q y| =
      ringMeanQ q n (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) := by
    unfold ringMeanQ ringDensityQ
    rw [div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hq_pos n
    have hpow : (q : ℝ) ^ n = (q : ℝ) ^ m * (q : ℝ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    rw [← abs_of_pos (inv_pos.mpr hqn_pos), ← abs_mul]
    congr 1
    dsimp only [P, Q]
    rw [mul_sub, hpow]
    field_simp [(pow_pos hq_pos m).ne', (pow_pos hq_pos (n - m)).ne']
  have hring_eq := ringMeanQ_abs_diff_eq hq hq5 hW hm hmn hlam
  rw [hL1_eq, hring_eq] at hpinsk
  have hnn : 0 ≤ (C1_q q lam)⁻¹ * baseMeanQ q n (fun i =>
      |tiltedDensity_q q n n (by omega) (by omega) lam i -
        tiltedDensity_q q m m (by omega) hm lam (projToQ q n m (by omega) i)|) :=
    mul_nonneg (inv_nonneg.mpr hC1.le) (by unfold baseMeanQ; exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have hsqrt : (C1_q q lam)⁻¹ * baseMeanQ q n (fun i =>
      |tiltedDensity_q q n n (by omega) (by omega) lam i -
        tiltedDensity_q q m m (by omega) hm lam (projToQ q n m (by omega) i)|) ≤
      Real.sqrt (2 * (ringKL q n ρ - ringKL q m ρ)) :=
    (Real.le_sqrt hnn (mul_nonneg (by norm_num) (sub_nonneg.mpr (ringKL_mono hodd (by omega) hmn hρ0 hρ1)))).mpr hpinsk
  have hmul := mul_le_mul_of_nonneg_left hsqrt hC1.le
  rwa [mul_inv_cancel_left₀ hC1.ne'] at hmul

/-- **`p = 1^+` Pinsker Bridge to `L1MixingQ` (`l1MixingQ_of_ringKL_tail_decay`):**
If `ringKL q n (1 - lam⁻¹)` has a finite upper bound `D_∞` with polynomial tail decay
`D_∞ - ringKL q m (1 - lam⁻¹) ≤ C / m^(2 * A)` for all `m ≥ 1`, then `L1MixingQ q _ lam A` holds! -/
theorem l1MixingQ_of_ringKL_tail_decay {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam A : ℝ} (hlam : 1 < lam)
    {D_inf C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ n : ℕ, ringKL q n (1 - lam⁻¹) ≤ D_inf)
    (htail : ∀ m : ℕ, 1 ≤ m → D_inf - ringKL q m (1 - lam⁻¹) ≤ C / (m : ℝ) ^ (2 * A)) :
    Nonempty (L1MixingQ q (by omega) lam A) := by
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  refine ⟨⟨C1_q q lam * Real.sqrt (2 * C), mul_nonneg hC1.le (Real.sqrt_nonneg _), ?_⟩⟩
  intro m n hm hmn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hpinsk := baseMeanQ_abs_diff_le_sqrt_two_ringKL_diff hq hq5 hW hm hmn hlam
  have hdiff_le : ringKL q n (1 - lam⁻¹) - ringKL q m (1 - lam⁻¹) ≤ C / (m : ℝ) ^ (2 * A) :=
    (sub_le_sub_right (hbd n) _).trans (htail m hm)
  have hsqrt_le : Real.sqrt (2 * (ringKL q n (1 - lam⁻¹) - ringKL q m (1 - lam⁻¹))) ≤
      Real.sqrt (2 * C) / (m : ℝ) ^ A := by
    calc
      Real.sqrt (2 * (ringKL q n (1 - lam⁻¹) - ringKL q m (1 - lam⁻¹)))
        ≤ Real.sqrt (2 * (C / (m : ℝ) ^ (2 * A))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiff_le (by norm_num))
      _ = Real.sqrt (2 * C / ((m : ℝ) ^ A) ^ 2) := by
            congr 1
            rw [mul_div_assoc, ← Real.rpow_two ((m : ℝ) ^ A), ← Real.rpow_mul hm_pos.le, mul_comm A 2]
      _ = Real.sqrt (2 * C) / (m : ℝ) ^ A := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq (Real.rpow_pos_of_pos hm_pos A).le]
  calc
    baseMeanQ q n (fun i =>
        |tiltedDensity_q q n n (by omega) (by omega) lam i -
          tiltedDensity_q q m m (by omega) hm lam (projToQ q n m (by omega) i)|)
      ≤ C1_q q lam * Real.sqrt (2 * (ringKL q n (1 - lam⁻¹) - ringKL q m (1 - lam⁻¹))) := hpinsk
    _ ≤ C1_q q lam * (Real.sqrt (2 * C) / (m : ℝ) ^ A) :=
          mul_le_mul_of_nonneg_left hsqrt_le hC1.le
    _ = (C1_q q lam * Real.sqrt (2 * C)) / (m : ℝ) ^ A := by ring

/-! ## Section 3 — Exact `q`-Adic Log-Fiber Bijection & `M1` KL Increment Identity -/

/-- The non-Wieferich `q`-adic generator `g = 2^(d_q) ∈ (ZMod (q^(n+1)))^×` of `1 + q Z/q^(n+1)Z`. -/
def dqBaseGen (q n : ℕ) : ZMod (q ^ (n + 1)) :=
  (2 : ZMod (q ^ (n + 1))) ^ dq q

lemma dqBaseGen_pow_mod_q {q n : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (t : ℕ) :
    ((dqBaseGen q n ^ t : ZMod (q ^ (n + 1))).val) % q = 1 := by
  have : NeZero (q ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hq.ne_zero⟩
  have hcast : (dqBaseGen q n ^ t : ZMod (q ^ (n + 1))) = (((2 ^ dq q) ^ t : ℕ) : ZMod (q ^ (n + 1))) := by
    unfold dqBaseGen; push_cast; rfl
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ ⟨q ^ n, by rw [pow_succ']⟩]
  have h2dq : (2 : ZMod q) ^ dq q = 1 := pow_orderOf_eq_one (2 : ZMod q)
  have hpow1 : (((2 ^ dq q) ^ t : ℕ) : ZMod q) = 1 := by
    push_cast; rw [h2dq, one_pow]
  have hv := congrArg ZMod.val hpow1
  have : NeZero q := ⟨hq.ne_zero⟩
  have h1val : (1 : ZMod q).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_natCast, h1val] at hv
  exact hv

/-- Discrete-exponential lift `Fin (q^n) → ZMod (q^n)`: `w ↦ ((g^w).val - 1) / q`. -/
def expToLift (q n : ℕ) (w : Fin (q ^ n)) : ZMod (q ^ n) :=
  ((((dqBaseGen q n ^ w.val : ZMod (q ^ (n + 1))).val - 1) / q : ℕ) : ZMod (q ^ n))

lemma one_add_q_mul_expToLift {q n : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (w : Fin (q ^ n)) :
    ((1 + q * (expToLift q n w).val : ℕ) : ZMod (q ^ (n + 1))) = dqBaseGen q n ^ w.val := by
  have : NeZero (q ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hq.ne_zero⟩
  have : NeZero (q ^ n) := ⟨pow_ne_zero n hq.ne_zero⟩
  set v : ℕ := (dqBaseGen q n ^ w.val : ZMod (q ^ (n + 1))).val
  have hv_lt : v < q ^ (n + 1) := ZMod.val_lt _
  have hv_mod : v % q = 1 := dqBaseGen_pow_mod_q hq hq3 w.val
  have hv_ge1 : 1 ≤ v := by
    by_contra h0; push Not at h0
    have : v = 0 := by omega
    rw [this, Nat.zero_mod] at hv_mod; omega
  have hdiv_lt : (v - 1) / q < q ^ n := by
    rw [Nat.div_lt_iff_lt_mul hq.pos, mul_comm, ← pow_succ']
    omega
  have hexp_val : (expToLift q n w).val = (v - 1) / q := by
    unfold expToLift
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
  have hrecon : 1 + q * ((v - 1) / q) = v := by
    have hdm := Nat.div_add_mod v q
    have hsub : v - 1 = q * (v / q) := by omega
    rw [hsub, Nat.mul_div_right _ hq.pos]
    omega
  rw [hexp_val, hrecon]
  exact ZMod.natCast_zmod_val _

lemma expToLift_bijective {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) :
    Function.Bijective (expToLift q n) := by
  have : NeZero (q ^ n) := neZero_pow_of_five_le hq5 n
  have : NeZero (q ^ (n + 1)) := neZero_pow_of_five_le hq5 (n + 1)
  have hcard : Fintype.card (Fin (q ^ n)) = Fintype.card (ZMod (q ^ n)) := by
    rw [Fintype.card_fin, ZMod.card]
  refine (Fintype.bijective_iff_injective_and_card (expToLift q n)).mpr ⟨?_, hcard⟩
  intro w₁ w₂ heq
  cases n with
  | zero =>
    apply Fin.ext
    have h1 : w₁.val < 1 := by simpa [pow_zero] using w₁.isLt
    have h2 : w₂.val < 1 := by simpa [pow_zero] using w₂.isLt
    omega
  | succ m =>
    have hpow_eq : dqBaseGen q (m + 1) ^ w₁.val = dqBaseGen q (m + 1) ^ w₂.val := by
      rw [← one_add_q_mul_expToLift hq (by omega) w₁, ← one_add_q_mul_expToLift hq (by omega) w₂, heq]
    have hord : ∀ (a b : Fin (q ^ (m + 1))), a.val ≤ b.val →
        dqBaseGen q (m + 1) ^ a.val = dqBaseGen q (m + 1) ^ b.val → a = b := by
      intro a b hab hpeq
      have hodd := prime_odd_of_three_le hq (by omega)
      have hu : IsUnit (dqBaseGen q (m + 1)) := (isUnit_two_zmod hodd (m + 2)).pow (dq q)
      have h1 : dqBaseGen q (m + 1) ^ a.val * 1 = dqBaseGen q (m + 1) ^ a.val * dqBaseGen q (m + 1) ^ (b.val - a.val) := by
        rw [mul_one, ← pow_add, Nat.add_sub_of_le hab]; exact hpeq
      have hpow1 := (hu.pow a.val).mul_left_cancel h1
      have hcast : (((2 ^ dq q) ^ (b.val - a.val) : ℕ) : ZMod (q ^ (m + 2))) = 1 := by
        have : dqBaseGen q (m + 1) ^ (b.val - a.val) = (((2 ^ dq q) ^ (b.val - a.val) : ℕ) : ZMod (q ^ (m + 2))) := by
          unfold dqBaseGen; push_cast; rfl
        rw [← this, hpow1.symm]
      have hmod1 : (2 ^ dq q) ^ (b.val - a.val) % q ^ (m + 2) = 1 := by
        have hv := congrArg ZMod.val hcast
        have hlt1 : 1 < q ^ (m + 2) := calc
          1 < q := hq.one_lt
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (m + 2) := Nat.pow_le_pow_right hq.pos (by omega)
        have h1val : (1 : ZMod (q ^ (m + 2))).val = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
        rw [ZMod.val_natCast, h1val] at hv
        exact hv
      have hdvd := (two_pow_dq_mod_eq_one_iff hq hq5 hW (k := m + 2) (by omega) (b.val - a.val)).mp hmod1
      simp only [show m + 2 - 1 = m + 1 by omega] at hdvd
      have hlt : b.val - a.val < q ^ (m + 1) := by have := b.isLt; omega
      have h0 : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact Fin.ext (by omega)
    rcases le_total w₁.val w₂.val with hle | hle
    · exact hord w₁ w₂ hle hpow_eq
    · exact (hord w₂ w₁ hle hpow_eq.symm).symm

/-- Exact level-`(n + 1)` log-fiber coordinate map `Fin (dq q) × Fin (q^n) → ZMod (q^(n+1))`:
`(e, z) ↦ 2^{-(e+1)} * (2^{d_q})^z mod q^(n+1)`. -/
def fiberCoord (q n : ℕ) (p : Fin (dq q) × Fin (q ^ n)) : ZMod (q ^ (n + 1)) :=
  (inv2Mod q (n + 1)) ^ (p.1.val + 1) * dqBaseGen q n ^ p.2.val

lemma fiberCoord_injective {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) :
    Function.Injective (fiberCoord q n) := by
  have hodd := prime_odd_of_three_le hq (by omega)
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (q ^ (n + 1)) := neZero_pow_of_five_le hq5 (n + 1)
  intro ⟨e₁, z₁⟩ ⟨e₂, z₂⟩ heq
  -- Step 1: reduce mod `q` to get `e₁ = e₂`.
  have he_eq : e₁ = e₂ := by
    have hmul : (2 : ZMod (q ^ (n + 1))) ^ (e₁.val + 1) * (2 : ZMod (q ^ (n + 1))) ^ (e₂.val + 1) *
        fiberCoord q n (e₁, z₁) =
        (2 : ZMod (q ^ (n + 1))) ^ (e₁.val + 1) * (2 : ZMod (q ^ (n + 1))) ^ (e₂.val + 1) *
        fiberCoord q n (e₂, z₂) := congrArg _ heq
    have hcancel1 : (2 : ZMod (q ^ (n + 1))) ^ (e₁.val + 1) * (inv2Mod q (n + 1)) ^ (e₁.val + 1) = 1 := by
      rw [← mul_pow, two_mul_inv2Mod hodd (n + 1), one_pow]
    have hcancel2 : (2 : ZMod (q ^ (n + 1))) ^ (e₂.val + 1) * (inv2Mod q (n + 1)) ^ (e₂.val + 1) = 1 := by
      rw [← mul_pow, two_mul_inv2Mod hodd (n + 1), one_pow]
    have hsimp : (2 : ZMod (q ^ (n + 1))) ^ (e₂.val + 1) * dqBaseGen q n ^ z₁.val =
        (2 : ZMod (q ^ (n + 1))) ^ (e₁.val + 1) * dqBaseGen q n ^ z₂.val := by
      unfold fiberCoord at hmul
      calc
        (2 : ZMod (q ^ (n + 1))) ^ (e₂.val + 1) * dqBaseGen q n ^ z₁.val
          = ((2 : ZMod (q ^ (n + 1))) ^ (e₁.val + 1) * (inv2Mod q (n + 1)) ^ (e₁.val + 1)) *
              ((2 : ZMod (q ^ (n + 1))) ^ (e₂.val + 1) * dqBaseGen q n ^ z₁.val) := by rw [hcancel1, one_mul]
        _ = (2 : ZMod (q ^ (n + 1))) ^ (e₁.val + 1) * (2 : ZMod (q ^ (n + 1))) ^ (e₂.val + 1) *
              ((inv2Mod q (n + 1)) ^ (e₁.val + 1) * dqBaseGen q n ^ z₁.val) := by ring
        _ = (2 : ZMod (q ^ (n + 1))) ^ (e₁.val + 1) * (2 : ZMod (q ^ (n + 1))) ^ (e₂.val + 1) *
              ((inv2Mod q (n + 1)) ^ (e₂.val + 1) * dqBaseGen q n ^ z₂.val) := hmul
        _ = ((2 : ZMod (q ^ (n + 1))) ^ (e₂.val + 1) * (inv2Mod q (n + 1)) ^ (e₂.val + 1)) *
              ((2 : ZMod (q ^ (n + 1))) ^ (e₁.val + 1) * dqBaseGen q n ^ z₂.val) := by ring
        _ = (2 : ZMod (q ^ (n + 1))) ^ (e₁.val + 1) * dqBaseGen q n ^ z₂.val := by rw [hcancel2, one_mul]
    have hq_cast := congrArg (ZMod.castHom (dvd_pow_self q (Nat.succ_ne_zero n)) (ZMod q)) hsimp
    have hgen1 : ZMod.castHom (dvd_pow_self q (Nat.succ_ne_zero n)) (ZMod q) (dqBaseGen q n) = 1 := by
      unfold dqBaseGen; rw [map_pow, map_ofNat]; exact pow_orderOf_eq_one (2 : ZMod q)
    simp only [map_mul, map_pow, map_ofNat, hgen1, one_pow, mul_one] at hq_cast
    have hord_eq : ∀ (a b : Fin (dq q)), a.val ≤ b.val →
        (2 : ZMod q) ^ (b.val + 1) = (2 : ZMod q) ^ (a.val + 1) → a = b := by
      intro a b hab h2eq
      have hu2 : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hodd)
      have h1 : (2 : ZMod q) ^ (a.val + 1) * (2 : ZMod q) ^ (b.val - a.val) = (2 : ZMod q) ^ (a.val + 1) * 1 := by
        rw [← pow_add, mul_one, show a.val + 1 + (b.val - a.val) = b.val + 1 by omega]; exact h2eq
      have hpow1 := (hu2.pow (a.val + 1)).mul_left_cancel h1
      have hdvd := orderOf_dvd_of_pow_eq_one hpow1
      have hlt : b.val - a.val < orderOf (2 : ZMod q) := by have := b.isLt; unfold dq at this; omega
      have h0 : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact Fin.ext (by omega)
    rcases le_total e₁.val e₂.val with hle | hle
    · exact hord_eq e₁ e₂ hle hq_cast
    · exact (hord_eq e₂ e₁ hle hq_cast.symm).symm
  subst he_eq
  -- Step 2: cancel `(inv2Mod)^(e₁+1)` and apply `expToLift_bijective`.
  have hz_eq : z₁ = z₂ := by
    have hcancel : (2 : ZMod (q ^ (n + 1))) ^ (e₁.val + 1) * (inv2Mod q (n + 1)) ^ (e₁.val + 1) = 1 := by
      rw [← mul_pow, two_mul_inv2Mod hodd (n + 1), one_pow]
    have hg_eq : dqBaseGen q n ^ z₁.val = dqBaseGen q n ^ z₂.val := by
      have h := congrArg ((2 : ZMod (q ^ (n + 1))) ^ (e₁.val + 1) * ·) heq
      unfold fiberCoord at h
      rwa [← mul_assoc, ← mul_assoc, hcancel, one_mul, one_mul] at h
    have hexp : expToLift q n z₁ = expToLift q n z₂ := by
      unfold expToLift; rw [hg_eq]
    exact (expToLift_bijective hq hq5 hW).1 hexp
  subst hz_eq; rfl

/-- Coset probability weight on `e : Fin (dq q)`: `ρ * (1 - ρ)^e / (1 - (1 - ρ)^{d_q})`. -/
def cosetWeight (q : ℕ) (ρ : ℝ) (e : Fin (dq q)) : ℝ :=
  ρ * (1 - ρ) ^ e.val / (1 - (1 - ρ) ^ dq q)

/-- Folded cyclic geometric step distribution on `t₀ : Fin (q^n)` with parameter `θ = (1 - ρ)^{d_q}`. -/
def foldedGeomProb (q n : ℕ) (ρ : ℝ) (t₀ : Fin (q ^ n)) : ℝ :=
  (1 - (1 - ρ) ^ dq q) * ((1 - ρ) ^ dq q) ^ t₀.val / (1 - ((1 - ρ) ^ dq q) ^ (q ^ n))

/-- Level-`n` distribution pulled back to log-coordinates `w : Fin (q^n)`. -/
def logBaseProb (q n : ℕ) (ρ : ℝ) (w : Fin (q ^ n)) : ℝ :=
  piFinTilted q ρ n (expToLift q n w)

/-- Exact cyclic log-convolution probability `pZ(z) = ∑_{t₀} pW(z + t₀ mod q^n) * foldedGeomProb(t₀)`. -/
def logConvProb (q n : ℕ) (ρ : ℝ) (z : Fin (q ^ n)) : ℝ :=
  ∑ t₀ : Fin (q ^ n),
    logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ (by
      have : 0 < q ^ n := by
        cases eq_or_ne (q ^ n) 0 with
        | inl h0 => exact absurd h0 (by intro h; have := z.isLt; omega)
        | inr hne => exact Nat.pos_of_ne_zero hne
      exact this)⟩ * foldedGeomProb q n ρ t₀

/-- Joint distribution `P(Z_n = z, T_{n+1} mod q^n = t₀)` on `Fin (q^n) × Fin (q^n)`. -/
def jointZT (q n : ℕ) (ρ : ℝ) (z t₀ : Fin (q ^ n)) : ℝ :=
  logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ (by
    cases eq_or_ne (q ^ n) 0 with
    | inl h0 => exact absurd h0 (by intro h; have := z.isLt; omega)
    | inr hne => exact Nat.pos_of_ne_zero hne)⟩ * foldedGeomProb q n ρ t₀

/-- Conditional entropy `H(T_{n+1} mod q^n | Z_n)`. -/
def condEntropyTModGivenZ (q n : ℕ) (ρ : ℝ) : ℝ :=
  -∑ z : Fin (q ^ n), ∑ t₀ : Fin (q ^ n),
    jointZT q n ρ z t₀ * Real.log (jointZT q n ρ z t₀ / logConvProb q n ρ z)

/-- Exact conditional entropy `H(T_{n+1} | Z_n)` of the unmodded geometric step `T_{n+1} ~ Geom_0(1 - θ)`:
since `T_{n+1} = (T_{n+1} mod q^n) + q^n * Q_{n+1}` with `Q_{n+1} ~ Geom_0(1 - θ^{q^n})` independent of
`(Z_n, T_{n+1} mod q^n)`, `H(T_{n+1} | Z_n) = H(T_{n+1} mod q^n | Z_n) + H(Geom_0(1 - θ^{q^n}))`. -/
def condEntropyTGivenZ (q n : ℕ) (ρ : ℝ) : ℝ :=
  condEntropyTModGivenZ q n ρ + geomEntropy (1 - ((1 - ρ) ^ dq q) ^ (q ^ n))

lemma dq_pos_of_prime {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) : 0 < dq q := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hodd := prime_odd_of_three_le hq (by omega)
  have hu : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hodd)
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Fintype.card (ZMod q)ˣ, Fintype.card_pos, by
      have := pow_card_eq_one (x := hu.unit)
      exact congrArg Units.val this⟩)

lemma sum_cosetWeight {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∑ e : Fin (dq q), cosetWeight q ρ e = 1 := by
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have h1ρ : 1 - ρ ≠ 1 := by linarith
  have hden : 0 < 1 - (1 - ρ) ^ dq q := by
    have : (1 - ρ) ^ dq q < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
    linarith
  unfold cosetWeight
  rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (1 - ρ) ^ k) (dq q),
    geom_sum_eq h1ρ]
  have hsub : 1 - ρ - 1 = -ρ := by ring
  rw [hsub]
  field_simp [hden.ne', hρ0.ne']; ring

lemma sum_foldedGeomProb {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∑ t₀ : Fin (q ^ n), foldedGeomProb q n ρ t₀ = 1 := by
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  set θ : ℝ := (1 - ρ) ^ dq q
  have hθ0 : 0 < θ := pow_pos (by linarith) _
  have hθ1 : θ < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
  have hN : 0 < q ^ n := Nat.pow_pos hq.pos
  have hden : 0 < 1 - θ ^ (q ^ n) := by
    have : θ ^ (q ^ n) < 1 := pow_lt_one₀ hθ0.le hθ1 hN.ne'
    linarith
  unfold foldedGeomProb
  change ∑ t₀ : Fin (q ^ n), (1 - θ) * θ ^ t₀.val / (1 - θ ^ (q ^ n)) = 1
  rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => θ ^ k) (q ^ n),
    geom_sum_eq hθ1.ne]
  have hsub : θ - 1 = -(1 - θ) := by ring
  rw [hsub]
  field_simp [hden.ne', (show 1 - θ ≠ 0 by linarith)]; ring

private lemma dqBaseGen_pow_q_pow {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) :
    dqBaseGen q n ^ (q ^ n) = 1 := by
  cases n with
  | zero =>
    have : NeZero (q ^ 1) := neZero_pow_of_five_le hq5 1
    have : NeZero q := ⟨hq.ne_zero⟩
    have h2dq : (2 : ZMod q) ^ dq q = 1 := pow_orderOf_eq_one (2 : ZMod q)
    have hmod1 : (2 ^ dq q) % q = 1 := by
      have hcast : ((2 ^ dq q : ℕ) : ZMod q) = 1 := by push_cast; exact h2dq
      have hv := congrArg ZMod.val hcast
      have h1val : (1 : ZMod q).val = 1 := by
        rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hq.one_lt]
      rwa [ZMod.val_natCast, h1val] at hv
    have hrew : dqBaseGen q 0 ^ (q ^ 0) = ((2 ^ dq q : ℕ) : ZMod (q ^ 1)) := by
      unfold dqBaseGen; simp only [pow_zero, pow_one]; push_cast; rfl
    rw [hrew]
    apply ZMod.val_injective
    have h1val : (1 : ZMod (q ^ 1)).val = 1 := by
      have hcast1 : ((1 : ℕ) : ZMod (q ^ 1)) = 1 := Nat.cast_one
      rw [← hcast1, ZMod.val_natCast, pow_one, Nat.mod_eq_of_lt hq.one_lt]
    rw [ZMod.val_natCast, h1val, pow_one, hmod1]
  | succ m =>
    have hmod1 := (two_pow_dq_mod_eq_one_iff hq hq5 hW (k := m + 2) (by omega) (q ^ (m + 1))).mpr dvd_rfl
    have : NeZero (q ^ (m + 2)) := neZero_pow_of_five_le hq5 (m + 2)
    have hlt1 : 1 < q ^ (m + 2) := calc
      1 < q := hq.one_lt
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (m + 2) := Nat.pow_le_pow_right hq.pos (by omega)
    have h1val : (1 : ZMod (q ^ (m + 2))).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
    have hcast : (((2 ^ dq q) ^ (q ^ (m + 1)) : ℕ) : ZMod (q ^ (m + 2))) = 1 := by
      apply ZMod.val_injective
      rw [ZMod.val_natCast, hmod1, h1val]
    have hrew : dqBaseGen q (m + 1) ^ (q ^ (m + 1)) =
        (((2 ^ dq q) ^ (q ^ (m + 1)) : ℕ) : ZMod (q ^ (m + 2))) := by
      unfold dqBaseGen; push_cast; rfl
    rw [hrew]
    exact hcast

private lemma stepZMod_fiberCoord_eq {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (e : Fin (dq q)) (z : Fin (q ^ n)) (a : ℕ) :
    stepZMod q n a (fiberCoord q n (e, z)) =
      if a % dq q = e.val then
        some (expToLift q n ⟨(z.val + a / dq q) % q ^ n, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩)
      else none := by
  have hodd := prime_odd_of_three_le hq (by omega)
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have hqN : 0 < q ^ n := Nat.pow_pos hq.pos
  have hg_period : dqBaseGen q n ^ (q ^ n) = 1 := dqBaseGen_pow_q_pow hq hq5 hW
  by_cases ha : a % dq q = e.val
  · rw [ite_eq_left_iff.mpr (fun h => absurd ha h)]
    rw [stepZMod_eq_some_iff hodd (by omega)]
    unfold invStepZMod fiberCoord
    rw [one_add_q_mul_expToLift hq (by omega)]
    set T : ℕ := a / dq q
    have ha_eq : a = e.val + dq q * T := by rw [← ha, add_comm]; exact (Nat.div_add_mod a (dq q)).symm
    have hdm : q ^ n * ((z.val + T) / q ^ n) + (z.val + T) % q ^ n = z.val + T :=
      Nat.div_add_mod (z.val + T) (q ^ n)
    have hgz : dqBaseGen q n ^ ((z.val + T) % q ^ n) = dqBaseGen q n ^ z.val * dqBaseGen q n ^ T := by
      conv_rhs =>
        rw [← pow_add (dqBaseGen q n), ← hdm, pow_add (dqBaseGen q n), pow_mul (dqBaseGen q n),
          hg_period, one_pow, one_mul]
    have hinv_g : (inv2Mod q (n + 1)) ^ (dq q * T) * dqBaseGen q n ^ T = 1 := by
      unfold dqBaseGen
      rw [pow_mul, ← mul_pow, ← mul_pow, inv2Mod_mul_two hodd (n + 1), one_pow, one_pow]
    rw [ha_eq, show e.val + dq q * T + 1 = (e.val + 1) + dq q * T by omega,
      pow_add (inv2Mod q (n + 1)) (e.val + 1), hgz]
    change (inv2Mod q (n + 1)) ^ (e.val + 1) * dqBaseGen q n ^ z.val =
      (inv2Mod q (n + 1)) ^ (e.val + 1) * (inv2Mod q (n + 1)) ^ (dq q * T) *
        (dqBaseGen q n ^ z.val * dqBaseGen q n ^ T)
    calc
      (inv2Mod q (n + 1)) ^ (e.val + 1) * dqBaseGen q n ^ z.val
        = (inv2Mod q (n + 1)) ^ (e.val + 1) * dqBaseGen q n ^ z.val *
            ((inv2Mod q (n + 1)) ^ (dq q * T) * dqBaseGen q n ^ T) := by rw [hinv_g, mul_one]
      _ = (inv2Mod q (n + 1)) ^ (e.val + 1) * (inv2Mod q (n + 1)) ^ (dq q * T) *
            (dqBaseGen q n ^ z.val * dqBaseGen q n ^ T) := by ring
  · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)]
    cases hs : stepZMod q n a (fiberCoord q n (e, z)) with
    | none => rfl
    | some x =>
      exfalso
      have hy_inv := (stepZMod_eq_some_iff hodd (by omega) a (fiberCoord q n (e, z)) x).mp hs
      rcases (expToLift_bijective hq hq5 hW).2 x with ⟨w, hw⟩
      let e' : Fin (dq q) := ⟨a % dq q, Nat.mod_lt a hd⟩
      let T : ℕ := a / dq q
      have ha_eq : a = e'.val + dq q * T := by dsimp only [e', T]; rw [add_comm]; exact (Nat.div_add_mod a (dq q)).symm
      let z' : Fin (q ^ n) := ⟨(w.val + (q ^ n - T % q ^ n)) % q ^ n, Nat.mod_lt _ hqN⟩
      have hz_add : (z'.val + T) % q ^ n = w.val := by
        have hTlt : T % q ^ n < q ^ n := Nat.mod_lt T hqN
        calc
          (z'.val + T) % q ^ n
            = ((w.val + (q ^ n - T % q ^ n)) % q ^ n + T % q ^ n) % q ^ n := by
                dsimp only [z']; rw [Nat.add_mod, Nat.mod_mod]
          _ = ((w.val + (q ^ n - T % q ^ n)) + T % q ^ n) % q ^ n := by rw [Nat.mod_add_mod]
          _ = (w.val + q ^ n) % q ^ n := by congr 1; omega
          _ = w.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
      have hdm : q ^ n * ((z'.val + T) / q ^ n) + (z'.val + T) % q ^ n = z'.val + T :=
        Nat.div_add_mod (z'.val + T) (q ^ n)
      have hgz : dqBaseGen q n ^ z'.val * dqBaseGen q n ^ T = dqBaseGen q n ^ w.val := by
        rw [← pow_add (dqBaseGen q n), ← hdm, pow_add (dqBaseGen q n), pow_mul (dqBaseGen q n),
          hg_period, one_pow, one_mul, hz_add]
      have hinv_g : (inv2Mod q (n + 1)) ^ (dq q * T) * dqBaseGen q n ^ T = 1 := by
        unfold dqBaseGen
        rw [pow_mul, ← mul_pow, ← mul_pow, inv2Mod_mul_two hodd (n + 1), one_pow, one_pow]
      have hfc : fiberCoord q n (e, z) = fiberCoord q n (e', z') := by
        rw [hy_inv]
        unfold invStepZMod fiberCoord
        rw [← hw, one_add_q_mul_expToLift hq (by omega) w, ha_eq,
          show e'.val + dq q * T + 1 = (e'.val + 1) + dq q * T by omega,
          pow_add (inv2Mod q (n + 1)), ← hgz]
        calc
          (inv2Mod q (n + 1)) ^ (e'.val + 1) * (inv2Mod q (n + 1)) ^ (dq q * T) *
              (dqBaseGen q n ^ z'.val * dqBaseGen q n ^ T)
            = (inv2Mod q (n + 1)) ^ (e'.val + 1) * dqBaseGen q n ^ z'.val *
                ((inv2Mod q (n + 1)) ^ (dq q * T) * dqBaseGen q n ^ T) := by ring
          _ = (inv2Mod q (n + 1)) ^ (e'.val + 1) * dqBaseGen q n ^ z'.val := by rw [hinv_g, mul_one]
      have hpair := fiberCoord_injective hq hq5 hW hfc
      have he_eq : e = e' := congrArg Prod.fst hpair
      exact ha (congrArg Fin.val he_eq.symm)

/-- Exact vanishing of `piFinTilted q ρ (n + 1)` outside `Set.range (fiberCoord q n)`. -/
lemma piFinTilted_eq_zero_of_not_mem_range_fiberCoord {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {y : ZMod (q ^ (n + 1))}
    (hy : y ∉ Set.range (fiberCoord q n)) :
    piFinTilted q ρ (n + 1) y = 0 := by
  have hodd := prime_odd_of_three_le hq (by omega)
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have hqN : 0 < q ^ n := Nat.pow_pos hq.pos
  have hsum := piFinTilted_one_step_tsum hodd (by omega) n hρ0 hρ1 y
  have hzero : ∀ a : ℕ, ρ * (1 - ρ) ^ a * Option.elim' 0 (piFinTilted q ρ n) (stepZMod q n a y) = 0 := by
    intro a
    cases hs : stepZMod q n a y with
    | none => simp
    | some x =>
      exfalso
      have hy_inv := (stepZMod_eq_some_iff hodd (by omega) a y x).mp hs
      rcases (expToLift_bijective hq hq5 hW).2 x with ⟨w, hw⟩
      -- Write `a = e + dq * T`, `y = inv2^(e+1) * g^{w - T mod q^n} = fiberCoord (e, z)`!
      let e : Fin (dq q) := ⟨a % dq q, Nat.mod_lt a hd⟩
      let T : ℕ := a / dq q
      have ha_eq : a = e.val + dq q * T := by
        dsimp only [e, T]; rw [add_comm]; exact (Nat.div_add_mod a (dq q)).symm
      -- Find `z : Fin (q^n)` with `(z.val + T) % q^n = w.val`.
      let z : Fin (q ^ n) := ⟨(w.val + (q ^ n - T % q ^ n)) % q ^ n, Nat.mod_lt _ hqN⟩
      have hz_add : (z.val + T) % q ^ n = w.val := by
        have hTlt : T % q ^ n < q ^ n := Nat.mod_lt T hqN
        calc
          (z.val + T) % q ^ n
            = ((w.val + (q ^ n - T % q ^ n)) % q ^ n + T % q ^ n) % q ^ n := by
                dsimp only [z]; rw [Nat.add_mod, Nat.mod_mod]
          _ = ((w.val + (q ^ n - T % q ^ n)) + T % q ^ n) % q ^ n := by rw [Nat.mod_add_mod]
          _ = (w.val + q ^ n) % q ^ n := by congr 1; omega
          _ = w.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
      have hg_period : dqBaseGen q n ^ (q ^ n) = 1 := dqBaseGen_pow_q_pow hq hq5 hW
      have hdm : q ^ n * ((z.val + T) / q ^ n) + (z.val + T) % q ^ n = z.val + T :=
        Nat.div_add_mod (z.val + T) (q ^ n)
      have hgz : dqBaseGen q n ^ z.val * dqBaseGen q n ^ T = dqBaseGen q n ^ w.val := by
        rw [← pow_add (dqBaseGen q n), ← hdm, pow_add (dqBaseGen q n), pow_mul (dqBaseGen q n),
          hg_period, one_pow, one_mul, hz_add]
      have hinv_g : (inv2Mod q (n + 1)) ^ (dq q * T) * dqBaseGen q n ^ T = 1 := by
        unfold dqBaseGen
        rw [pow_mul, ← mul_pow, ← mul_pow, inv2Mod_mul_two hodd (n + 1), one_pow, one_pow]
      have hy_fc : y = fiberCoord q n (e, z) := by
        rw [hy_inv]
        unfold invStepZMod fiberCoord
        rw [← hw, one_add_q_mul_expToLift hq (by omega) w, ha_eq, show e.val + dq q * T + 1 = (e.val + 1) + dq q * T by omega,
          pow_add (inv2Mod q (n + 1)), ← hgz]
        calc
          (inv2Mod q (n + 1)) ^ (e.val + 1) * (inv2Mod q (n + 1)) ^ (dq q * T) *
              (dqBaseGen q n ^ z.val * dqBaseGen q n ^ T)
            = (inv2Mod q (n + 1)) ^ (e.val + 1) * dqBaseGen q n ^ z.val *
                ((inv2Mod q (n + 1)) ^ (dq q * T) * dqBaseGen q n ^ T) := by ring
          _ = (inv2Mod q (n + 1)) ^ (e.val + 1) * dqBaseGen q n ^ z.val := by rw [hinv_g, mul_one]
      exact hy ⟨(e, z), hy_fc.symm⟩
  have htsum := hsum.tsum_eq
  simp_rw [hzero, tsum_zero] at htsum
  exact htsum.symm

private def equivNatLogFiber (d N : ℕ) (hd : 0 < d) (hN : 0 < N) : (Fin d × Fin N × ℕ) ≃ ℕ where
  toFun := fun ⟨e', t₀, m⟩ => e'.val + d * (t₀.val + N * m)
  invFun := fun a => (⟨a % d, Nat.mod_lt a hd⟩, ⟨(a / d) % N, Nat.mod_lt _ hN⟩, (a / d) / N)
  left_inv := fun ⟨e', t₀, m⟩ => by
    have h1 : (e'.val + d * (t₀.val + N * m)) % d = e'.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e'.isLt]
    have h2 : (e'.val + d * (t₀.val + N * m)) / d = t₀.val + N * m := by
      rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt e'.isLt, zero_add]
    have h3 : (t₀.val + N * m) % N = t₀.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t₀.isLt]
    have h4 : (t₀.val + N * m) / N = m := by
      rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt t₀.isLt, zero_add]
    exact Prod.ext (Fin.ext (by dsimp only; exact h1))
      (Prod.ext (Fin.ext (by dsimp only; rw [h2, h3])) (by dsimp only; rw [h2, h4]))
  right_inv := fun a => by
    dsimp only
    rw [Nat.add_comm ((a / d) % N), Nat.div_add_mod (a / d) N,
      Nat.add_comm (a % d), Nat.div_add_mod a d]

private lemma tsum_equivNatLogFiber {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {F : ℕ → ℝ} (hF : Summable F) :
    (∑' a : ℕ, F a) =
      ∑ e' : Fin d, ∑ t₀ : Fin N, ∑' m : ℕ, F (e'.val + d * (t₀.val + N * m)) := by
  let equivA := equivNatLogFiber d N hd hN
  rw [← Equiv.tsum_eq equivA F]
  have hsumm_p : Summable (fun p : Fin d × Fin N × ℕ => F (equivA p)) :=
    (equivA.summable_iff).mpr hF
  rw [hsumm_p.tsum_prod' (fun e' => hsumm_p.comp_injective (Prod.mk_right_injective e')),
    tsum_fintype]
  refine Finset.sum_congr rfl fun e' _ => ?_
  have hsumm_e : Summable (fun r : Fin N × ℕ => F (equivA (e', r))) :=
    hsumm_p.comp_injective (Prod.mk_right_injective e')
  rw [hsumm_e.tsum_prod' (fun t₀ => hsumm_e.comp_injective (Prod.mk_right_injective t₀)),
    tsum_fintype]
  rfl

/-- **Exact Product-Measure Factorization on Log-Fiber Coordinates (`piFinTilted_fiberCoord_eq_mul`):**
For every odd non-Wieferich prime `q ≥ 5`, `ρ ∈ (0, 1)`, `n : ℕ`, `e : Fin (dq q)`, and `z : Fin (q^n)`:
`piFinTilted q ρ (n + 1) (fiberCoord q n (e, z)) = cosetWeight q ρ e * logConvProb q n ρ z`. -/
theorem piFinTilted_fiberCoord_eq_mul {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (e : Fin (dq q)) (z : Fin (q ^ n)) :
    piFinTilted q ρ (n + 1) (fiberCoord q n (e, z)) =
      cosetWeight q ρ e * logConvProb q n ρ z := by
  have hodd := prime_odd_of_three_le hq (by omega)
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have hqN : 0 < q ^ n := Nat.pow_pos hq.pos
  set θ : ℝ := (1 - ρ) ^ dq q
  have hθ0 : 0 < θ := pow_pos (by linarith) _
  have hθ1 : θ < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
  have hstep_char := stepZMod_fiberCoord_eq hq hq5 hW e z
  have hsum := piFinTilted_one_step_tsum hodd (by omega) n hρ0 hρ1 (fiberCoord q n (e, z))
  rw [← hsum.tsum_eq, tsum_equivNatLogFiber hd hqN hsum.summable, Finset.sum_eq_single e]
  · unfold cosetWeight logConvProb foldedGeomProb logBaseProb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₀ _ => ?_
    have hterm_m : ∀ m : ℕ,
        ρ * (1 - ρ) ^ (e.val + dq q * (t₀.val + q ^ n * m)) *
          Option.elim' 0 (piFinTilted q ρ n)
            (stepZMod q n (e.val + dq q * (t₀.val + q ^ n * m)) (fiberCoord q n (e, z))) =
        (ρ * (1 - ρ) ^ e.val * θ ^ t₀.val *
          piFinTilted q ρ n (expToLift q n ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hqN⟩)) *
          (θ ^ (q ^ n)) ^ m := by
      intro m
      have hmod_e : (e.val + dq q * (t₀.val + q ^ n * m)) % dq q = e.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e.isLt]
      have hdiv_e : (e.val + dq q * (t₀.val + q ^ n * m)) / dq q = t₀.val + q ^ n * m := by
        rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt e.isLt, zero_add]
      rw [hstep_char, ite_eq_left_iff.mpr (fun h => absurd hmod_e h), Option.elim'_some]
      have hidx : (⟨(z.val + (e.val + dq q * (t₀.val + q ^ n * m)) / dq q) % q ^ n, Nat.mod_lt _ hqN⟩ : Fin (q ^ n)) =
          ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hqN⟩ := by
        apply Fin.ext; dsimp only
        rw [hdiv_e, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
      rw [hidx]
      have hpow : (1 - ρ) ^ (e.val + dq q * (t₀.val + q ^ n * m)) =
          (1 - ρ) ^ e.val * θ ^ t₀.val * (θ ^ (q ^ n)) ^ m := by
        rw [pow_add, mul_add, pow_add, pow_mul, pow_mul, pow_mul]
        dsimp only [θ]; ring
      rw [hpow]; ring
    rw [tsum_congr hterm_m, tsum_mul_left,
      tsum_geometric_of_lt_one (pow_nonneg hθ0.le _) (pow_lt_one₀ hθ0.le hθ1 hqN.ne')]
    have h1θ : 1 - θ ≠ 0 := by linarith
    have h1θN : 1 - θ ^ (q ^ n) ≠ 0 := by
      have : θ ^ (q ^ n) < 1 := pow_lt_one₀ hθ0.le hθ1 hqN.ne'; linarith
    have halg : ∀ x : ℝ, (ρ * (1 - ρ) ^ e.val * θ ^ t₀.val * x) * (1 - θ ^ q ^ n)⁻¹ =
        (ρ * (1 - ρ) ^ e.val / (1 - θ)) * (x * ((1 - θ) * θ ^ t₀.val / (1 - θ ^ q ^ n))) := by
      intro x; field_simp [h1θ, h1θN]
    exact halg _
  · intro e' _ hne
    refine Finset.sum_eq_zero fun t₀ _ => ?_
    have hzero_m : ∀ m : ℕ,
        ρ * (1 - ρ) ^ (e'.val + dq q * (t₀.val + q ^ n * m)) *
          Option.elim' 0 (piFinTilted q ρ n)
            (stepZMod q n (e'.val + dq q * (t₀.val + q ^ n * m)) (fiberCoord q n (e, z))) = 0 := by
      intro m
      have hmod_e' : (e'.val + dq q * (t₀.val + q ^ n * m)) % dq q = e'.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e'.isLt]
      have hne_val : (e'.val + dq q * (t₀.val + q ^ n * m)) % dq q ≠ e.val := by
        rw [hmod_e']; exact fun h => hne (Fin.ext h)
      rw [hstep_char, ite_eq_right_iff.mpr (fun h => absurd h hne_val), Option.elim'_none, mul_zero]
    rw [tsum_congr hzero_m, tsum_zero]
  · intro h; exact absurd (Finset.mem_univ e) h

/-- Elementary algebraic entropy identity for a truncated geometric distribution:
for `0 < r < 1` and `m ≥ 1`, letting `p_j = (1 - r) r^j / (1 - r^m)` for `j < m`,
`geomEntropy (1 - r) = shannonEntropyFin p + geomEntropy (1 - r^m)`. -/
lemma geomEntropy_decomp_mod {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {m : ℕ} (hm : 1 ≤ m) :
    geomEntropy (1 - r) =
      shannonEntropyFin (fun j : Fin m => (1 - r) * r ^ j.val / (1 - r ^ m)) +
      geomEntropy (1 - r ^ m) := by
  have h1r : 0 < 1 - r := by linarith
  have hrm_lt1 : r ^ m < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hrm_pos : 0 < r ^ m := pow_pos hr0 m
  have h1rm : 0 < 1 - r ^ m := by linarith
  -- Exact weighted sum identity: `(1 - r)^2 * ∑_{j < m} j * r^j = r * (1 - r^m) - m * r^m * (1 - r)`!
  have hsum_j : ∑ j : Fin m, (j.val : ℝ) * r ^ j.val =
      (r * (1 - r ^ m) - (m : ℝ) * r ^ m * (1 - r)) / (1 - r) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℝ) * r ^ k) m]
    have hmul : (1 - r) * ∑ k ∈ Finset.range m, (k : ℝ) * r ^ k =
        (∑ k ∈ Finset.range m, r ^ (k + 1)) - (m : ℝ) * r ^ m := by
      clear hm h1r hrm_lt1 hrm_pos h1rm
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
        push_cast; rw [pow_succ]; ring
    have hgeom : ∑ k ∈ Finset.range m, r ^ (k + 1) = r * (1 - r ^ m) / (1 - r) := by
      have h1 : ∑ k ∈ Finset.range m, r ^ (k + 1) = r * ∑ k ∈ Finset.range m, r ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
      rw [h1, geom_sum_eq hr1.ne]
      have hsub : r - 1 = -(1 - r) := by ring
      rw [hsub]; field_simp [h1r.ne']; ring
    rw [hgeom] at hmul
    have h2 := congrArg (· / (1 - r)) hmul
    rw [mul_div_cancel_left₀ _ h1r.ne'] at h2
    rw [h2]; field_simp [h1r.ne']
  have hsum_p : ∑ j : Fin m, (1 - r) * r ^ j.val / (1 - r ^ m) = 1 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => r ^ k) m,
      geom_sum_eq hr1.ne]
    have hsub : r - 1 = -(1 - r) := by ring
    rw [hsub]; field_simp [h1r.ne', h1rm.ne']; ring
  -- Expand `shannonEntropyFin` explicitly!
  have hH_p : shannonEntropyFin (fun j : Fin m => (1 - r) * r ^ j.val / (1 - r ^ m)) =
      -(Real.log (1 - r) - Real.log (1 - r ^ m)) -
        ((1 - r) / (1 - r ^ m)) * ((r * (1 - r ^ m) - (m : ℝ) * r ^ m * (1 - r)) / (1 - r) ^ 2) * Real.log r := by
    unfold shannonEntropyFin
    have hterm : ∀ j : Fin m,
        ((1 - r) * r ^ j.val / (1 - r ^ m)) * Real.log ((1 - r) * r ^ j.val / (1 - r ^ m)) =
        ((1 - r) * r ^ j.val / (1 - r ^ m)) * (Real.log (1 - r) - Real.log (1 - r ^ m)) +
          ((1 - r) / (1 - r ^ m) * Real.log r) * ((j.val : ℝ) * r ^ j.val) := by
      intro j
      rw [Real.log_div (mul_pos h1r (pow_pos hr0 j.val)).ne' h1rm.ne',
        Real.log_mul h1r.ne' (pow_pos hr0 j.val).ne', Real.log_pow]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_p, hsum_j]
    ring
  rw [hH_p]
  unfold geomEntropy
  rw [sub_sub_cancel, sub_sub_cancel, Real.log_pow]
  field_simp [h1r.ne', h1rm.ne']; ring

/-- Exact Shannon chain rule on cyclic convolution `(Z_n, T_{n+1} mod q^n)`:
`H(logConvProb) + H(T mod q^n | Z) = H(logBaseProb) + H(foldedGeomProb)`. -/
lemma shannon_chain_rule_logConv {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    shannonEntropyFin (logConvProb q n ρ) + condEntropyTModGivenZ q n ρ =
      shannonEntropyFin (logBaseProb q n ρ) + shannonEntropyFin (foldedGeomProb q n ρ) := by
  have hodd := prime_odd_of_three_le hq (by omega)
  have hqN : 0 < q ^ n := Nat.pow_pos hq.pos
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have : NeZero q := ⟨hq.ne_zero⟩
  have hsum_pW : ∑ w : Fin (q ^ n), logBaseProb q n ρ w = 1 := by
    unfold logBaseProb
    have hbij := expToLift_bijective (n := n) hq hq5 hW
    rw [Fintype.sum_bijective (expToLift q n) hbij _ (piFinTilted q ρ n) (fun _ => rfl)]
    exact sum_piFinTilted hodd (by omega) hρ0 hρ1 n
  have hsum_fold : ∑ t₀ : Fin (q ^ n), foldedGeomProb q n ρ t₀ = 1 :=
    sum_foldedGeomProb hq hq5 hρ0 hρ1
  have hfold_pos : ∀ t₀ : Fin (q ^ n), 0 < foldedGeomProb q n ρ t₀ := by
    intro t₀; unfold foldedGeomProb
    set θ : ℝ := (1 - ρ) ^ dq q
    have hθ0 : 0 < θ := pow_pos (by linarith) _
    have hθ1 : θ < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
    have hθN1 : θ ^ (q ^ n) < 1 := pow_lt_one₀ hθ0.le hθ1 hqN.ne'
    exact div_pos (mul_pos (by linarith) (pow_pos hθ0 _)) (by linarith)
  have hjoint_nn : ∀ z t₀ : Fin (q ^ n), 0 ≤ jointZT q n ρ z t₀ := fun z t₀ =>
    mul_nonneg (piFinTilted_nonneg q ρ n _) (hfold_pos t₀).le
  have hmarg : ∀ z : Fin (q ^ n), ∑ t₀ : Fin (q ^ n), jointZT q n ρ z t₀ = logConvProb q n ρ z := fun _ => rfl
  -- Step 1: `H(Z) + H(T mod q^n | Z) = -∑_z ∑_{t₀} joint(z, t₀) log(joint(z, t₀))`.
  have hlhs : shannonEntropyFin (logConvProb q n ρ) + condEntropyTModGivenZ q n ρ =
      -∑ z : Fin (q ^ n), ∑ t₀ : Fin (q ^ n), jointZT q n ρ z t₀ * Real.log (jointZT q n ρ z t₀) := by
    unfold shannonEntropyFin condEntropyTModGivenZ
    rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hpz : logConvProb q n ρ z = 0
    · have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun t₀ _ => hjoint_nn z t₀)).mp (hmarg z ▸ hpz)
      have h1 : ∑ t₀ : Fin (q ^ n), jointZT q n ρ z t₀ * Real.log (jointZT q n ρ z t₀ / logConvProb q n ρ z) = 0 :=
        Finset.sum_eq_zero fun t₀ _ => by simp [hall t₀ (Finset.mem_univ _)]
      have h2 : ∑ t₀ : Fin (q ^ n), jointZT q n ρ z t₀ * Real.log (jointZT q n ρ z t₀) = 0 :=
        Finset.sum_eq_zero fun t₀ _ => by simp [hall t₀ (Finset.mem_univ _)]
      rw [h1, h2, hpz, zero_mul, zero_add]
    · have hterm : ∀ t₀ : Fin (q ^ n),
          jointZT q n ρ z t₀ * Real.log (jointZT q n ρ z t₀ / logConvProb q n ρ z) =
            jointZT q n ρ z t₀ * Real.log (jointZT q n ρ z t₀) -
              jointZT q n ρ z t₀ * Real.log (logConvProb q n ρ z) := by
        intro t₀
        by_cases hj0 : jointZT q n ρ z t₀ = 0
        · simp [hj0]
        · rw [Real.log_div hj0 hpz]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hmarg z]
      ring
  -- Step 2: Expand `joint(z, t₀) = pW(z + t₀) * folded(t₀)` and reindex `w = z + t₀ mod q^n`!
  have hrhs : -∑ z : Fin (q ^ n), ∑ t₀ : Fin (q ^ n), jointZT q n ρ z t₀ * Real.log (jointZT q n ρ z t₀) =
      shannonEntropyFin (logBaseProb q n ρ) + shannonEntropyFin (foldedGeomProb q n ρ) := by
    have hsplit : ∀ z t₀ : Fin (q ^ n),
        jointZT q n ρ z t₀ * Real.log (jointZT q n ρ z t₀) =
          (logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hqN⟩ *
            Real.log (logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hqN⟩)) *
            foldedGeomProb q n ρ t₀ +
          logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hqN⟩ *
            (foldedGeomProb q n ρ t₀ * Real.log (foldedGeomProb q n ρ t₀)) := by
      intro z t₀
      unfold jointZT
      by_cases hw0 : logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hqN⟩ = 0
      · simp [hw0]
      · rw [Real.log_mul hw0 (hfold_pos t₀).ne']; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun z t₀ : Fin (q ^ n) =>
          logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hqN⟩ *
            (foldedGeomProb q n ρ t₀ * Real.log (foldedGeomProb q n ρ t₀)))]
    -- Cyclic shift `z ↦ (z + t₀) % q^n` is a bijection `Fin (q^n) → Fin (q^n)` for every fixed `t₀`.
    have hshift_bij : ∀ t₀ : Fin (q ^ n),
        Function.Bijective (fun z : Fin (q ^ n) => (⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hqN⟩ : Fin (q ^ n))) := by
      intro t₀
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro z₁ z₂ heq
      have hmod : (z₁.val + t₀.val) % q ^ n = (z₂.val + t₀.val) % q ^ n := congrArg Fin.val heq
      have : NeZero (q ^ n) := neZero_pow_of_five_le hq5 n
      have hz : ((z₁.val + t₀.val : ℕ) : ZMod (q ^ n)) = ((z₂.val + t₀.val : ℕ) : ZMod (q ^ n)) := by
        rw [ZMod.natCast_eq_natCast_iff']; exact hmod
      push_cast at hz
      have hc := add_right_cancel hz
      have hv := congrArg ZMod.val hc
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt z₁.isLt, Nat.mod_eq_of_lt z₂.isLt] at hv
      exact Fin.ext hv
    have hpart1 : ∀ t₀ : Fin (q ^ n),
        ∑ z : Fin (q ^ n),
          (logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hqN⟩ *
            Real.log (logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hqN⟩)) *
            foldedGeomProb q n ρ t₀ =
        (∑ w : Fin (q ^ n), logBaseProb q n ρ w * Real.log (logBaseProb q n ρ w)) *
          foldedGeomProb q n ρ t₀ := by
      intro t₀
      rw [← Finset.sum_mul]
      congr 1
      exact Fintype.sum_bijective _ (hshift_bij t₀) _ (fun w => logBaseProb q n ρ w * Real.log (logBaseProb q n ρ w))
        (fun _ => rfl)
    have hpart2 : ∀ t₀ : Fin (q ^ n),
        ∑ z : Fin (q ^ n),
          logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hqN⟩ *
            (foldedGeomProb q n ρ t₀ * Real.log (foldedGeomProb q n ρ t₀)) =
        foldedGeomProb q n ρ t₀ * Real.log (foldedGeomProb q n ρ t₀) := by
      intro t₀
      rw [← Finset.sum_mul, Fintype.sum_bijective _ (hshift_bij t₀) _ (logBaseProb q n ρ) (fun _ => rfl),
        hsum_pW, one_mul]
    rw [Finset.sum_congr rfl (fun t₀ _ => hpart1 t₀), Finset.sum_congr rfl (fun t₀ _ => hpart2 t₀),
      ← Finset.mul_sum, hsum_fold, mul_one]
    unfold shannonEntropyFin; ring
  exact hlhs.trans hrhs

/-- **Master `M1` Log-Fiber KL Increment Identity (`ringKL_succ_sub_ringKL_eq_condEntropy_sub_excess`):**
For every odd non-Wieferich prime `q ≥ 5`, every `ρ ∈ (0, 1)`, and every level `n : ℕ`:
`ringKL q (n + 1) ρ - ringKL q n ρ = condEntropyTGivenZ q n ρ - (geomEntropy ρ - log q)`. -/
theorem ringKL_succ_sub_ringKL_eq_condEntropy_sub_excess {q : ℕ} [NeZero q]
    (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ringKL q (n + 1) ρ - ringKL q n ρ =
      condEntropyTGivenZ q n ρ - (geomEntropy ρ - Real.log (q : ℝ)) := by
  have hodd := prime_odd_of_three_le hq (by omega)
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have hqN : 0 < q ^ n := Nat.pow_pos hq.pos
  -- Step 1: `H(π_{n+1}) = H(cosetWeight) + H(logConvProb)` from exact product factorization!
  have hH_succ : shannonEntropyFin (piFinTilted q ρ (n + 1)) =
      shannonEntropyFin (cosetWeight q ρ) + shannonEntropyFin (logConvProb q n ρ) := by
    let img : Finset (ZMod (q ^ (n + 1))) := Finset.univ.image (fiberCoord q n)
    have hsum_img : ∑ y : ZMod (q ^ (n + 1)),
        piFinTilted q ρ (n + 1) y * Real.log (piFinTilted q ρ (n + 1) y) =
        ∑ y ∈ img, piFinTilted q ρ (n + 1) y * Real.log (piFinTilted q ρ (n + 1) y) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      have hnot : y ∉ Set.range (fiberCoord q n) := by
        rintro ⟨p, rfl⟩; exact hy (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
      rw [piFinTilted_eq_zero_of_not_mem_range_fiberCoord hq hq5 hW hρ0 hρ1 hnot, zero_mul]
    have hprod_sum : ∑ y ∈ img, piFinTilted q ρ (n + 1) y * Real.log (piFinTilted q ρ (n + 1) y) =
        ∑ e : Fin (dq q), ∑ z : Fin (q ^ n),
          (cosetWeight q ρ e * logConvProb q n ρ z) *
            Real.log (cosetWeight q ρ e * logConvProb q n ρ z) := by
      rw [Finset.sum_image (fun p₁ _ p₂ _ h => fiberCoord_injective hq hq5 hW h),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => ?_
      rw [piFinTilted_fiberCoord_eq_mul hq hq5 hW hρ0 hρ1 e z]
    have hcw_pos : ∀ e : Fin (dq q), 0 < cosetWeight q ρ e := fun e => by
      unfold cosetWeight
      have h1 : (1 - ρ) ^ dq q < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
      exact div_pos (mul_pos hρ0 (pow_pos (by linarith) _)) (by linarith)
    have hsum_cw : ∑ e : Fin (dq q), cosetWeight q ρ e = 1 := sum_cosetWeight hq hq5 hρ0 hρ1
    have hsum_conv : ∑ z : Fin (q ^ n), logConvProb q n ρ z = 1 := by
      have htot := sum_piFinTilted hodd (by omega) hρ0 hρ1 (n + 1)
      have hsub : ∑ y : ZMod (q ^ (n + 1)), piFinTilted q ρ (n + 1) y =
          ∑ y ∈ img, piFinTilted q ρ (n + 1) y := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        have hnot : y ∉ Set.range (fiberCoord q n) := by
          rintro ⟨p, rfl⟩; exact hy (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
        exact piFinTilted_eq_zero_of_not_mem_range_fiberCoord hq hq5 hW hρ0 hρ1 hnot
      rw [hsub, Finset.sum_image (fun p₁ _ p₂ _ h => fiberCoord_injective hq hq5 hW h),
        Fintype.sum_prod_type] at htot
      have hrew : ∑ e : Fin (dq q), ∑ z : Fin (q ^ n), piFinTilted q ρ (n + 1) (fiberCoord q n (e, z)) =
          (∑ e : Fin (dq q), cosetWeight q ρ e) * (∑ z : Fin (q ^ n), logConvProb q n ρ z) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => piFinTilted_fiberCoord_eq_mul hq hq5 hW hρ0 hρ1 e z
      rw [hrew, hsum_cw, one_mul] at htot
      exact htot
    unfold shannonEntropyFin
    rw [hsum_img, hprod_sum]
    have hsplit : ∀ e : Fin (dq q), ∀ z : Fin (q ^ n),
        (cosetWeight q ρ e * logConvProb q n ρ z) * Real.log (cosetWeight q ρ e * logConvProb q n ρ z) =
          (cosetWeight q ρ e * Real.log (cosetWeight q ρ e)) * logConvProb q n ρ z +
          cosetWeight q ρ e * (logConvProb q n ρ z * Real.log (logConvProb q n ρ z)) := by
      intro e z
      by_cases hz : logConvProb q n ρ z = 0
      · simp [hz]
      · rw [Real.log_mul (hcw_pos e).ne' hz]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_conv, mul_one, ← Finset.sum_mul,
      hsum_cw, one_mul]
    ring
  -- Step 2: `H(logBaseProb) = H(π_n)` via `expToLift_bijective`!
  have hH_base : shannonEntropyFin (logBaseProb q n ρ) = shannonEntropyFin (piFinTilted q ρ n) := by
    unfold shannonEntropyFin logBaseProb
    congr 1
    exact Fintype.sum_bijective (expToLift q n) (expToLift_bijective hq hq5 hW) _ _ (fun _ => rfl)
  -- Step 3: `geomEntropy ρ = H(cosetWeight) + H(foldedGeomProb) + geomEntropy (1 - θ^{q^n})`!
  have hH_geom : geomEntropy ρ =
      shannonEntropyFin (cosetWeight q ρ) + shannonEntropyFin (foldedGeomProb q n ρ) +
        geomEntropy (1 - ((1 - ρ) ^ dq q) ^ (q ^ n)) := by
    have h1 := geomEntropy_decomp_mod (r := 1 - ρ) (by linarith) (by linarith) hd
    rw [sub_sub_cancel] at h1
    have hθ0 : 0 < (1 - ρ) ^ dq q := pow_pos (by linarith) _
    have hθ1 : (1 - ρ) ^ dq q < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
    have h2 := geomEntropy_decomp_mod (r := (1 - ρ) ^ dq q) hθ0 hθ1 hqN
    have hcw_eq : (fun j : Fin (dq q) => ρ * (1 - ρ) ^ j.val / (1 - (1 - ρ) ^ dq q)) =
        cosetWeight q ρ := rfl
    have hfg_eq : (fun j : Fin (q ^ n) =>
        (1 - (1 - ρ) ^ dq q) * ((1 - ρ) ^ dq q) ^ j.val / (1 - ((1 - ρ) ^ dq q) ^ (q ^ n))) =
        foldedGeomProb q n ρ := rfl
    rw [hcw_eq, h2, hfg_eq] at h1
    linarith
  -- Step 4: Combine via `ringKL_eq_sub_shannonEntropy` and `shannon_chain_rule_logConv`!
  have hchain := shannon_chain_rule_logConv (n := n) hq hq5 hW hρ0 hρ1
  rw [ringKL_eq_sub_shannonEntropy hodd (by omega) hρ0 hρ1 (n + 1),
    ringKL_eq_sub_shannonEntropy hodd (by omega) hρ0 hρ1 n, hH_succ]
  rw [hH_base] at hchain
  unfold condEntropyTGivenZ
  push_cast
  linarith

/-- **Nonnegativity of the `M1` Conditional-Entropy Excess (`condEntropyTGivenZ_ge_excess`):**
For every odd non-Wieferich prime `q ≥ 5`, `ρ ∈ (0, 1)`, and `n : ℕ`:
`geomEntropy ρ - Real.log q ≤ condEntropyTGivenZ q n ρ`. -/
theorem condEntropyTGivenZ_ge_excess {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    geomEntropy ρ - Real.log (q : ℝ) ≤ condEntropyTGivenZ q n ρ := by
  have hodd := prime_odd_of_three_le hq (by omega)
  have hmono := ringKL_mono hodd (by omega) (Nat.le_succ n) hρ0 hρ1
  have hid := ringKL_succ_sub_ringKL_eq_condEntropy_sub_excess hq hq5 hW hρ0 hρ1 n
  linarith

/-- Exact telescoping representation of `ringKL q n ρ` as the cumulative `M1` conditional-entropy deficit:
`ringKL q n ρ = ∑ k ∈ Finset.range n, (condEntropyTGivenZ q k ρ - (geomEntropy ρ - log q))`. -/
theorem ringKL_eq_sum_condEntropy_deficit {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ringKL q n ρ =
      ∑ k ∈ Finset.range n, (condEntropyTGivenZ q k ρ - (geomEntropy ρ - Real.log (q : ℝ))) := by
  induction n with
  | zero => simp [ringKL_zero q hρ0 hρ1]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← ringKL_succ_sub_ringKL_eq_condEntropy_sub_excess hq hq5 hW hρ0 hρ1 n]
    ring

/-- **`M1` Deficit-Tail Bridge to `L1MixingQ` (`l1MixingQ_of_condEntropy_deficit_tail`):**
If the per-level `M1` conditional-entropy excess `δ_k := H(T_{k+1} | Z_k) - (H(Geom(ρ)) - log q) ≥ 0`
is summable with polynomial tail `∑' j, δ_{m + j} ≤ C / m^(2 * A)` for all `m ≥ 1`,
then `L1MixingQ q _ lam A` holds! -/
theorem l1MixingQ_of_condEntropy_deficit_tail {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam A : ℝ} (hlam : 1 < lam)
    {C : ℝ} (hC : 0 ≤ C)
    (hsumm : Summable (fun k : ℕ =>
      condEntropyTGivenZ q k (1 - lam⁻¹) - (geomEntropy (1 - lam⁻¹) - Real.log (q : ℝ))))
    (htail : ∀ m : ℕ, 1 ≤ m →
      (∑' j : ℕ, (condEntropyTGivenZ q (m + j) (1 - lam⁻¹) -
        (geomEntropy (1 - lam⁻¹) - Real.log (q : ℝ)))) ≤ C / (m : ℝ) ^ (2 * A)) :
    Nonempty (L1MixingQ q (by omega) lam A) := by
  let ρ : ℝ := 1 - lam⁻¹
  have hρ0 : 0 < ρ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  have hρ1 : ρ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam))
  let δ : ℕ → ℝ := fun k => condEntropyTGivenZ q k ρ - (geomEntropy ρ - Real.log (q : ℝ))
  have hδ_nn : ∀ k, 0 ≤ δ k := fun k => sub_nonneg.mpr (condEntropyTGivenZ_ge_excess hq hq5 hW hρ0 hρ1 k)
  refine l1MixingQ_of_ringKL_tail_decay hq hq5 hW hlam hC (D_inf := ∑' k, δ k) ?_ ?_
  · intro n
    rw [ringKL_eq_sum_condEntropy_deficit hq hq5 hW hρ0 hρ1 n]
    exact hsumm.sum_le_tsum (Finset.range n) (fun k _ => hδ_nn k)
  · intro m hm
    rw [ringKL_eq_sum_condEntropy_deficit hq hq5 hW hρ0 hρ1 m]
    have hsplit := hsumm.sum_add_tsum_nat_add m
    have hcomm : (∑' j : ℕ, δ (j + m)) = ∑' j : ℕ, δ (m + j) := by
      congr 1; ext j; rw [Nat.add_comm]
    have hdiff : (∑' k, δ k) - ∑ k ∈ Finset.range m, δ k = ∑' j, δ (m + j) := by
      linarith [hsplit, hcomm]
    rw [hdiff]
    exact htail m hm

/-- **End-to-End `M1` + `SparseWordKernelQ` Master Bridge to Krasikov–Lagarias Convergence:**
If at every `lam ∈ (1, lamCrit q)` there exists `S ≥ 4` such that every admissible base block
length `b₀ ≥ 4 * S` admits `SparseWordKernelQ` (degree `κ`) together with summable `M1`
conditional-entropy deficit having polynomial tail `≤ C / m^(2 * A)` for some `A > κ`,
then `lambdaK_q q k → lamCrit q` unconditionally! -/
theorem tendsto_lambdaK_q_of_sparseWordKernelQ_and_condEntropy_deficit {q : ℕ} [NeZero q]
    (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (h_inputs : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      ∃ S : ℕ, 4 ≤ S ∧ ∀ b₀ : ℕ, 4 * S ≤ b₀ →
        ∃ (hK : SparseWordKernelQ q lam S b₀) (A : ℝ), hK.κ < A ∧
          ∃ C : ℝ, 0 ≤ C ∧
            Summable (fun k : ℕ =>
              condEntropyTGivenZ q k (1 - lam⁻¹) - (geomEntropy (1 - lam⁻¹) - Real.log (q : ℝ))) ∧
            ∀ m : ℕ, 1 ≤ m →
              (∑' j : ℕ, (condEntropyTGivenZ q (m + j) (1 - lam⁻¹) -
                (geomEntropy (1 - lam⁻¹) - Real.log (q : ℝ)))) ≤ C / (m : ℝ) ^ (2 * A)) :
    Filter.Tendsto
      (fun k : ℕ => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      Filter.atTop (nhds (lamCrit (q : ℝ))) := by
  refine tendsto_lambdaK_q_of_sparseWordKernelQ_and_l1MixingQ hq hq5 hW ?_
  intro lam hlam
  rcases h_inputs lam hlam with ⟨S, hS, hKM⟩
  refine ⟨S, hS, fun b₀ hb₀ => ?_⟩
  rcases hKM b₀ hb₀ with ⟨hK, A, hA, C, hC, hsumm, htail⟩
  exact ⟨hK, A, hA, l1MixingQ_of_condEntropy_deficit_tail hq hq5 hW hlam.1 hC hsumm htail⟩

end CollatzAnalytic
