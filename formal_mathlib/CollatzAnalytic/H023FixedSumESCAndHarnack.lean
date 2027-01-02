module

public import CollatzAnalytic.H022Wall11AndFeketeEntropy
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-!
# H023 (Module 1): Monotone `M1` Deficit, Exact Fixed-Sum `q`-Adic `ESC` & Disintegration, and Log-Fiber Harnack Good-Set Crossover

This module formalizes Pillars 1A, 1B, and 3 of Hypothesis `H023` completely self-contained in
`Mathlib4 v4.37.1` (`0` holes, standard Lean foundations only, `0` warnings):

1. **Section 1 (Pillar 1A — Monotone `M1` Deficit & Universal Upper Bound, all odd `q ≥ 3`, `0 < ρ < 1`):**
   - `ringKL_succ_sub_antitone`: `D_{n+2} - D_{n+1} ≤ D_{n+1} - D_n` via finite folding mod
     `orderOf (2 : ZMod (q^(n+2)))` and `H021.log_sum_ineq_finset`.
   - `shannonEntropy_piFinTilted_increment_mono`: `H(π_{n+1}) - H(π_n) ≤ H(π_{n+2}) - H(π_{n+1})`.
   - `tendsto_ringKL_step_deficit_eq_fekete` / `tendsto_ringKL_step_deficit_iff_tendsto_inv_mul`:
     pointwise step-deficit convergence `δ_n → L` coincides with the `H022` Fekete rate `D_n / n → L`.
   - `shannonEntropy_piFinTilted_le_mul_geomEntropy` and `max_sub_geomEntropy_le_inv_mul_ringKL`:
     `H(π_n) ≤ n * geomEntropy ρ` and `max 0 (log q - geomEntropy ρ) ≤ ringKL q n ρ / n`.

2. **Section 2 (Pillar 1B — Exact Fixed-Sum `q`-Adic `ESC`, Disintegration, Chebyshev & Binomial Rate):**
   - Exact Syracuse word numerator `syrWordNum`, shifted sum `syrWordSum`, and fixed-sum simplex
     `fixedSumWords L S` of cardinality `Nat.choose (S + L - 1) (L - 1)`.
   - `syrWordNum_injective_of_same_sum`: 5-line odd-`q` 2-adic injectivity on fixed-sum words.
   - `syrWordNum_lt_pow` and `syrWordNum_mod_injective_of_le`: `2^(S + L) * q^L ≤ q^K` implies
     exact injectivity of `u ↦ (syrWordNum q L u : ZMod (q^K))` on `fixedSumWords L S`.
   - Exact fixed-sum disintegration `hasSum_fixedSumWordLaw` of `H022.wordLaw`, sublinear negative-binomial
     sum entropy `negBinEntropy_le`, Chebyshev typicality `negBinProb_typical_ge`, and Stirling-free
     uniform binomial entropy rate `exists_binomial_entropy_rate_uniform`.

3. **Section 3 (Pillar 3 — Front B → Front A Crossover: Discrete Log-Fiber Harnack & Binary-KL Good Set):**
   - `logConvProb_harnack_le`: exact discrete Harnack inequality `p_Z(z + t) ≤ θ^{-t} p_Z(z)` from
     `H022.logConv_diff_identity` (zero wrap-around error).
   - `logConvProb_arc_lower_bound` and `min_logConvProb_arc_lower_bound`: corrected arc-to-point
     lower bound with exact constant `q * ρ * (1 - ρ)^(dq q - 1)` for `1 ≤ L ≤ q^n`.
   - `goodSet_haar_ge_of_ringKL`: binary-KL data processing via `log_sum_ineq_finset`:
     `-log 2 + (1 - exp(-ε n)) * log (1 / μ_G) ≤ ringKL q n ρ`.
-/

noncomputable section

open Filter Topology Set MeasureTheory Finset BigOperators
open scoped ENNReal NNReal Classical

namespace CollatzAnalytic

open ZAdic

/-! ## Section 0 — Elementary Finite Shannon Entropy Utilities -/

/-- Nonnegativity of finite Shannon entropy for any probability distribution. -/
lemma shannonEntropyFin_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hsum : ∑ x : α, p x = 1) :
    0 ≤ shannonEntropyFin p := by
  unfold shannonEntropyFin
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun x _ => ?_
  have hle1 : p x ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun y _ => hp_nn y) (Finset.mem_univ x)
  by_cases hx : p x = 0
  · simp [hx]
  · exact mul_nonpos_of_nonneg_of_nonpos (hp_nn x) (Real.log_nonpos (hp_nn x) hle1)

/-- Maximum entropy bound on any nonempty finite type: `H(p) ≤ log |α|`. -/
lemma shannonEntropyFin_le_log_card {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hsum : ∑ x : α, p x = 1) :
    shannonEntropyFin p ≤ Real.log (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let u : α → ℝ := fun _ => ((Fintype.card α : ℝ))⁻¹
  have hu_nn : ∀ x, 0 ≤ u x := fun _ => inv_nonneg.mpr hcard_pos.le
  have habs : ∀ x, u x = 0 → p x = 0 := fun _ h =>
    absurd h (inv_ne_zero hcard_pos.ne')
  have hsum_u : ∑ x : α, u x = 1 := by
    simp [u, Finset.sum_const, nsmul_eq_mul]
  have hkl := kl_nonneg_fin hp_nn hu_nn habs (hsum.trans hsum_u.symm)
  have hrew : ∑ x : α, p x * Real.log (p x / u x) =
      Real.log (Fintype.card α : ℝ) - shannonEntropyFin p := by
    unfold shannonEntropyFin
    have hpt : ∀ x : α, p x * Real.log (p x / u x) =
        p x * Real.log (p x) + p x * Real.log (Fintype.card α : ℝ) := by
      intro x
      by_cases hx : p x = 0
      · simp [hx]
      · dsimp only [u]
        rw [div_inv_eq_mul, Real.log_mul hx hcard_pos.ne']; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
    ring
  linarith

/-- Mixture upper bound for finite Shannon entropy:
`H(∑_i w_i P_i) ≤ H(w) + ∑_i w_i H(P_i)`. -/
lemma shannonEntropyFin_convex_comb_le {ι α : Type*} [Fintype ι] [Fintype α]
    {w : ι → ℝ} {P : ι → α → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hP_nn : ∀ i a, 0 ≤ P i a)
    (hsumP : ∀ i, ∑ a : α, P i a = 1) :
    shannonEntropyFin (fun a => ∑ i : ι, w i * P i a) ≤
      shannonEntropyFin w + ∑ i : ι, w i * shannonEntropyFin (P i) := by
  set Q : α → ℝ := fun a => ∑ i : ι, w i * P i a
  have hpt : ∀ a : α,
      ∑ i : ι, (w i * P i a) * Real.log (w i * P i a) ≤ Q a * Real.log (Q a) := by
    intro a
    have hQ_eq : Q a * Real.log (Q a) = ∑ i : ι, (w i * P i a) * Real.log (Q a) := by
      rw [← Finset.sum_mul]
    rw [hQ_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h0 : w i * P i a = 0
    · simp [h0]
    · have hpos : 0 < w i * P i a :=
        lt_of_le_of_ne (mul_nonneg (hw_nn i) (hP_nn i a)) (Ne.symm h0)
      have hle : w i * P i a ≤ Q a :=
        Finset.single_le_sum (f := fun j => w j * P j a)
          (fun j _ => mul_nonneg (hw_nn j) (hP_nn j a)) (Finset.mem_univ i)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) hpos.le
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun a _ => hpt a
  have hlhs : ∑ a : α, ∑ i : ι, (w i * P i a) * Real.log (w i * P i a) =
      (∑ i : ι, w i * Real.log (w i)) + ∑ i : ι, w i * (∑ a : α, P i a * Real.log (P i a)) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ∀ a : α,
        (w i * P i a) * Real.log (w i * P i a) =
          (w i * Real.log (w i)) * P i a + w i * (P i a * Real.log (P i a)) := by
      intro a
      by_cases hwi : w i = 0
      · simp [hwi]
      · by_cases hPa : P i a = 0
        · simp [hPa]
        · rw [Real.log_mul hwi hPa]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsumP i, mul_one]
  unfold shannonEntropyFin
  simp_rw [mul_neg, Finset.sum_neg_distrib]
  linarith

/-! ## Section 1 — Pillar 1A: Monotone `M1` Deficit & Universal Upper Bound (`q ≥ 3` Odd) -/

/-- For odd `q` and `m : ℕ`, the multiplicative order `orderOf (2 : ZMod (q ^ m))` is positive. -/
lemma orderOf_two_zmod_pow_pos {q : ℕ} (hq : Odd q) (m : ℕ) :
    0 < orderOf (2 : ZMod (q ^ m)) := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨k, rfl⟩; omega
  have : NeZero (q ^ m) := ⟨pow_ne_zero m hq0⟩
  have hu : IsUnit (2 : ZMod (q ^ m)) := ZAdic.isUnit_two_zmod hq m
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Fintype.card (ZMod (q ^ m))ˣ, Fintype.card_pos, by
      have := pow_card_eq_one (x := hu.unit)
      have hval := congrArg Units.val this
      rw [Units.val_pow_eq_pow_val, hu.unit_spec, Units.val_one] at hval
      exact hval⟩)

/-- Periodicity of `stepZMod q m a y` under shifting `a` by multiples of `M` whenever
`(2 : ZMod (q ^ (m + 1))) ^ M = 1`. -/
lemma stepZMod_add_mul_period {q m M : ℕ}
    (hper : (2 : ZMod (q ^ (m + 1))) ^ M = 1) (r k : ℕ) (y : ZMod (q ^ (m + 1))) :
    stepZMod q m (r + M * k) y = stepZMod q m r y := by
  unfold stepZMod
  have hpow : (2 : ZMod (q ^ (m + 1))) ^ (r + M * k + 1) = (2 : ZMod (q ^ (m + 1))) ^ (r + 1) := by
    rw [show r + M * k + 1 = (r + 1) + M * k by omega,
      pow_add (2 : ZMod (q ^ (m + 1))) (r + 1) (M * k), pow_mul, hper, one_pow, mul_one]
  rw [hpow]

private def equivFinMulNat (M : ℕ) (hM : 0 < M) : Fin M × ℕ ≃ ℕ where
  toFun p := p.1.val + M * p.2
  invFun a := (⟨a % M, Nat.mod_lt a hM⟩, a / M)
  left_inv p := Prod.ext
    (Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]))
    (by dsimp only; rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt p.1.isLt, zero_add])
  right_inv a := by dsimp only; rw [Nat.add_comm (a % M), Nat.div_add_mod]

private lemma tsum_equivFinMulNat {M : ℕ} (hM : 0 < M) {F : ℕ → ℝ} (hF : Summable F) :
    (∑' a : ℕ, F a) = ∑ r : Fin M, ∑' k : ℕ, F (r.val + M * k) := by
  let equivA := equivFinMulNat M hM
  rw [← Equiv.tsum_eq equivA F]
  have hsumm_p : Summable (fun p : Fin M × ℕ => F (equivA p)) :=
    (equivA.summable_iff).mpr hF
  rw [hsumm_p.tsum_prod' (fun r => hsumm_p.comp_injective (Prod.mk_right_injective r)), tsum_fintype]
  rfl

/-- Exact finite-folding identity for `piFinTilted q ρ (m + 1)`: whenever `M > 0` satisfies
`(2 : ZMod (q ^ (m + 1))) ^ M = 1`, `piFinTilted q ρ (m + 1) y` is the finite folded-geometric
mixture over `r : Fin M`. -/
lemma piFinTilted_eq_folded_stepZMod {q m M : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hM : 0 < M) (hper : (2 : ZMod (q ^ (m + 1))) ^ M = 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (y : ZMod (q ^ (m + 1))) :
    piFinTilted q ρ (m + 1) y =
      ∑ r : Fin M,
        (ρ * (1 - ρ) ^ r.val / (1 - (1 - ρ) ^ M)) *
          Option.elim' 0 (piFinTilted q ρ m) (stepZMod q m r.val y) := by
  have h1ρ0 : 0 < 1 - ρ := by linarith
  have h1ρ1 : 1 - ρ < 1 := by linarith
  have hM_lt1 : (1 - ρ) ^ M < 1 := pow_lt_one₀ h1ρ0.le h1ρ1 hM.ne'
  have hstep := piFinTilted_one_step_tsum hq hq3 m hρ0 hρ1 y
  rw [← hstep.tsum_eq, tsum_equivFinMulNat hM hstep.summable]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hterm : ∀ k : ℕ,
      ρ * (1 - ρ) ^ (r.val + M * k) *
          Option.elim' 0 (piFinTilted q ρ m) (stepZMod q m (r.val + M * k) y) =
        (ρ * (1 - ρ) ^ r.val * Option.elim' 0 (piFinTilted q ρ m) (stepZMod q m r.val y)) *
          ((1 - ρ) ^ M) ^ k := by
    intro k
    rw [stepZMod_add_mul_period hper r.val k y, pow_add, pow_mul]
    ring
  rw [tsum_congr hterm, tsum_mul_left,
    tsum_geometric_of_lt_one (pow_nonneg h1ρ0.le M) hM_lt1]
  ring

/-- **Pillar 1A Main Theorem (`ringKL_succ_sub_antitone`):**
For every odd `q ≥ 3`, every `ρ ∈ (0, 1)`, and every `n : ℕ`, the single-step `M1` KL increment
`δ_n := ringKL q (n + 1) ρ - ringKL q n ρ` is monotone decreasing:
`ringKL q (n + 2) ρ - ringKL q (n + 1) ρ ≤ ringKL q (n + 1) ρ - ringKL q n ρ`. -/
theorem ringKL_succ_sub_antitone {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ringKL q (n + 2) ρ - ringKL q (n + 1) ρ ≤ ringKL q (n + 1) ρ - ringKL q n ρ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1ρ0 : 0 < 1 - ρ := by linarith
  have h1ρ1 : 1 - ρ < 1 := by linarith
  set M : ℕ := orderOf (2 : ZMod (q ^ (n + 2)))
  have hM : 0 < M := orderOf_two_zmod_pow_pos hq (n + 2)
  have hper2 : (2 : ZMod (q ^ (n + 2))) ^ M = 1 := pow_orderOf_eq_one _
  have hper1 : (2 : ZMod (q ^ (n + 1))) ^ M = 1 := by
    have h := congrArg (projZMod q (n + 2) (n + 1) (Nat.le_succ (n + 1))) hper2
    unfold projZMod at h
    simpa only [map_pow, map_ofNat, map_one] using h
  have hden_pos : 0 < 1 - (1 - ρ) ^ M := sub_pos.mpr (pow_lt_one₀ h1ρ0.le h1ρ1 hM.ne')
  let w : Fin M → ℝ := fun r => ρ * (1 - ρ) ^ r.val / (1 - (1 - ρ) ^ M)
  have hw_pos : ∀ r : Fin M, 0 < w r := fun r =>
    div_pos (mul_pos hρ0 (pow_pos h1ρ0 r.val)) hden_pos
  have hsum_w : ∑ r : Fin M, w r = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (1 - ρ) ^ k) M,
      geom_sum_eq (ne_of_lt h1ρ1)]
    have hsub : 1 - ρ - 1 = -ρ := by ring
    rw [hsub]
    field_simp [hden_pos.ne', hρ0.ne']; ring
  let P : Fin M → ZMod (q ^ (n + 2)) → ℝ := fun r y =>
    Option.elim' 0 (piFinTilted q ρ (n + 1)) (stepZMod q (n + 1) r.val y)
  let Q : Fin M → ZMod (q ^ (n + 2)) → ℝ := fun r y =>
    Option.elim' 0 (fun z => (q : ℝ)⁻¹ * piFinTilted q ρ n (projZMod q (n + 1) n (Nat.le_succ n) z))
      (stepZMod q (n + 1) r.val y)
  have hP_sum : ∀ y : ZMod (q ^ (n + 2)), ∑ r : Fin M, w r * P r y = piFinTilted q ρ (n + 2) y :=
    fun y => (piFinTilted_eq_folded_stepZMod hq hq3 hM hper2 hρ0 hρ1 y).symm
  have hQ_eq : ∀ (r : Fin M) (y : ZMod (q ^ (n + 2))),
      Q r y = (q : ℝ)⁻¹ * Option.elim' 0 (piFinTilted q ρ n)
        (stepZMod q n r.val (projZMod q (n + 2) (n + 1) (Nat.le_succ (n + 1)) y)) := by
    intro r y
    dsimp only [Q]
    have hproj := projZMod_stepZMod (q := q) hq3 (n := n + 1) (m := n) (Nat.le_succ n) r.val y
    rw [← hproj]
    cases stepZMod q (n + 1) r.val y <;> simp
  have hQ_sum : ∀ y : ZMod (q ^ (n + 2)),
      ∑ r : Fin M, w r * Q r y =
        (q : ℝ)⁻¹ * piFinTilted q ρ (n + 1) (projZMod q (n + 2) (n + 1) (Nat.le_succ (n + 1)) y) := by
    intro y
    simp_rw [hQ_eq]
    have hpull : ∑ r : Fin M, w r * ((q : ℝ)⁻¹ *
        Option.elim' 0 (piFinTilted q ρ n)
          (stepZMod q n r.val (projZMod q (n + 2) (n + 1) (Nat.le_succ (n + 1)) y))) =
        (q : ℝ)⁻¹ * ∑ r : Fin M, w r *
          Option.elim' 0 (piFinTilted q ρ n)
            (stepZMod q n r.val (projZMod q (n + 2) (n + 1) (Nat.le_succ (n + 1)) y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hpull, ← piFinTilted_eq_folded_stepZMod hq hq3 hM hper1 hρ0 hρ1]
  have hP_nn : ∀ r y, 0 ≤ P r y := fun r y => by
    dsimp only [P]; cases stepZMod q (n + 1) r.val y <;> simp [piFinTilted_nonneg]
  have hQ_nn : ∀ r y, 0 ≤ Q r y := fun r y => by
    dsimp only [Q]; cases stepZMod q (n + 1) r.val y <;>
      simp [mul_nonneg (inv_nonneg.mpr hq_pos.le) (piFinTilted_nonneg _ _ _ _)]
  have habs : ∀ r y, w r * Q r y = 0 → w r * P r y = 0 := by
    intro r y h0
    have hQ0 : Q r y = 0 := (mul_eq_zero.mp h0).resolve_left (hw_pos r).ne'
    have hP0 : P r y = 0 := by
      dsimp only [P, Q] at hQ0 ⊢
      cases hs : stepZMod q (n + 1) r.val y with
      | none => rfl
      | some z =>
        rw [hs] at hQ0; simp only [Option.elim'] at hQ0 ⊢
        have hpm : piFinTilted q ρ n (projZMod q (n + 1) n (Nat.le_succ n) z) = 0 :=
          (mul_eq_zero.mp hQ0).resolve_left (inv_ne_zero hq_pos.ne')
        exact piFinTilted_eq_zero_of_projZMod_eq_zero (Nat.le_succ n) hρ0 hρ1 hpm
    rw [hP0, mul_zero]
  -- Apply `ringKL_sub_ringKL_eq_relEntropy` and `log_sum_ineq_finset` pointwise in `y`.
  rw [ringKL_sub_ringKL_eq_relEntropy (q := q) (m := n + 1) (n := n + 2) (Nat.le_succ (n + 1)) hρ0 hρ1,
    ringKL_sub_ringKL_eq_relEntropy (q := q) (m := n) (n := n + 1) (Nat.le_succ n) hρ0 hρ1]
  have hpt : ∀ y : ZMod (q ^ (n + 2)),
      piFinTilted q ρ (n + 2) y *
        Real.log (piFinTilted q ρ (n + 2) y /
          (((q : ℝ) ^ (n + 2 - (n + 1)))⁻¹ *
            piFinTilted q ρ (n + 1) (projZMod q (n + 2) (n + 1) (Nat.le_succ (n + 1)) y))) ≤
      ∑ r : Fin M, w r * (P r y * Real.log (P r y / Q r y)) := by
    intro y
    rw [show n + 2 - (n + 1) = 1 by omega, pow_one, ← hP_sum y, ← hQ_sum y]
    have hls := log_sum_ineq_finset (Finset.univ : Finset (Fin M))
      (P := fun r => w r * P r y) (Q := fun r => w r * Q r y)
      (fun r _ => mul_nonneg (hw_pos r).le (hP_nn r y))
      (fun r _ => mul_nonneg (hw_pos r).le (hQ_nn r y))
      (fun r _ h0 => habs r y h0)
    refine hls.trans_eq (Finset.sum_congr rfl fun r _ => ?_)
    rw [mul_div_mul_left _ _ (hw_pos r).ne', mul_assoc]
  calc
    ∑ y : ZMod (q ^ (n + 2)),
        piFinTilted q ρ (n + 2) y *
          Real.log (piFinTilted q ρ (n + 2) y /
            (((q : ℝ) ^ (n + 2 - (n + 1)))⁻¹ *
              piFinTilted q ρ (n + 1) (projZMod q (n + 2) (n + 1) (Nat.le_succ (n + 1)) y)))
      ≤ ∑ y : ZMod (q ^ (n + 2)), ∑ r : Fin M, w r * (P r y * Real.log (P r y / Q r y)) :=
          Finset.sum_le_sum fun y _ => hpt y
    _ = ∑ r : Fin M, w r * ∑ y : ZMod (q ^ (n + 2)), P r y * Real.log (P r y / Q r y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ r : Fin M, w r * ∑ z : ZMod (q ^ (n + 1)),
          piFinTilted q ρ (n + 1) z *
            Real.log (piFinTilted q ρ (n + 1) z /
              (((q : ℝ) ^ (n + 1 - n))⁻¹ * piFinTilted q ρ n (projZMod q (n + 1) n (Nat.le_succ n) z))) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          have hterm : ∀ y : ZMod (q ^ (n + 2)),
              P r y * Real.log (P r y / Q r y) =
                Option.elim' 0 (fun z =>
                  piFinTilted q ρ (n + 1) z *
                    Real.log (piFinTilted q ρ (n + 1) z /
                      (((q : ℝ) ^ (n + 1 - n))⁻¹ *
                        piFinTilted q ρ n (projZMod q (n + 1) n (Nat.le_succ n) z))))
                  (stepZMod q (n + 1) r.val y) := by
            intro y
            dsimp only [P, Q]
            cases stepZMod q (n + 1) r.val y with
            | none => simp
            | some z => simp
          simp_rw [hterm]
          exact sum_stepZMod hq hq3 r.val _
    _ = _ := by rw [← Finset.sum_mul, hsum_w, one_mul]

/-- Antitonicity of the `M1` step deficit `n ↦ ringKL q (n + 1) ρ - ringKL q n ρ`. -/
theorem antitone_ringKL_step_deficit {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Antitone (fun n : ℕ => ringKL q (n + 1) ρ - ringKL q n ρ) :=
  antitone_nat_of_succ_le fun n => ringKL_succ_sub_antitone hq hq3 hρ0 hρ1 n

/-- Equivalent monotone-increasing entropy increment:
`H(π_{n+1}) - H(π_n) ≤ H(π_{n+2}) - H(π_{n+1})`. -/
theorem shannonEntropy_piFinTilted_increment_mono {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    shannonEntropyFin (piFinTilted q ρ (n + 1)) - shannonEntropyFin (piFinTilted q ρ n) ≤
      shannonEntropyFin (piFinTilted q ρ (n + 2)) - shannonEntropyFin (piFinTilted q ρ (n + 1)) := by
  have h := ringKL_succ_sub_antitone hq hq3 hρ0 hρ1 n
  rw [ringKL_eq_sub_shannonEntropy hq hq3 hρ0 hρ1 (n + 2),
    ringKL_eq_sub_shannonEntropy hq hq3 hρ0 hρ1 (n + 1),
    ringKL_eq_sub_shannonEntropy hq hq3 hρ0 hρ1 n] at h
  push_cast at h
  linarith

/-- Telescoping representation `ringKL q n ρ = ∑ j ∈ range n, (ringKL q (j + 1) ρ - ringKL q j ρ)`. -/
lemma ringKL_eq_sum_step_deficit (q : ℕ) [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ringKL q n ρ = ∑ j ∈ Finset.range n, (ringKL q (j + 1) ρ - ringKL q j ρ) := by
  induction n with
  | zero => simp [ringKL_zero q hρ0 hρ1]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring

/-- Elementary Cesàro limit for any antitone sequence: if `a : ℕ → ℝ` is antitone and converges to
`L`, then `(∑ j ∈ range n, a j) / n → L`. -/
lemma tendsto_cesaro_of_antitone {a : ℕ → ℝ} {L : ℝ} (hanti : Antitone a)
    (htend : Filter.Tendsto a Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, a j) / (n : ℝ)) Filter.atTop (nhds L) := by
  have hgeL : ∀ j, L ≤ a j := fun j => le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨j, fun k hk => hanti hk⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) (ε / 2) (half_pos hε)
  have haN₀ : a N₀ ≤ L + ε / 2 := by
    have hdist := hN₀ N₀ le_rfl
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hgeL N₀))] at hdist
    linarith
  set C : ℝ := ∑ j ∈ Finset.range N₀, (a j - L)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hgeL j)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨max (N₀ + 1) N₁, fun n hn => ?_⟩
  have hn_gt_N₀ : N₀ < n := lt_of_lt_of_le (Nat.lt_succ_self N₀) (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hge : L ≤ (∑ j ∈ Finset.range n, a j) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    calc
      L * (n : ℝ) = ∑ _j ∈ Finset.range n, L := by simp [mul_comm]
      _ ≤ ∑ j ∈ Finset.range n, a j := Finset.sum_le_sum fun j _ => hgeL j
  have hsplit : ∑ j ∈ Finset.range n, (a j - L) =
      C + ∑ j ∈ Finset.range (n - N₀), (a (N₀ + j) - L) := by
    have hadd : n = N₀ + (n - N₀) := (Nat.add_sub_of_le hn_gt_N₀.le).symm
    conv_lhs => rw [hadd, Finset.sum_range_add]
  have htail_le : ∑ j ∈ Finset.range (n - N₀), (a (N₀ + j) - L) ≤ ((n - N₀ : ℕ) : ℝ) * (ε / 2) := by
    calc
      ∑ j ∈ Finset.range (n - N₀), (a (N₀ + j) - L)
        ≤ ∑ _j ∈ Finset.range (n - N₀), (ε / 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 : a (N₀ + j) ≤ a N₀ := hanti (Nat.le_add_right N₀ j)
            linarith
      _ = ((n - N₀ : ℕ) : ℝ) * (ε / 2) := by simp
  have hdiff : (∑ j ∈ Finset.range n, a j) / (n : ℝ) - L =
      (∑ j ∈ Finset.range n, (a j - L)) / (n : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ L hn_pos.ne']
  have hCn : C / (n : ℝ) < ε / 2 := by
    have hN₁_le : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : C / (ε / 2) < (n : ℝ) := lt_of_lt_of_le hN₁ hN₁_le
    rw [div_lt_iff₀ hn_pos]
    have h1 := (div_lt_iff₀ (half_pos hε)).mp hlt
    linarith
  have hsub_le : ((n - N₀ : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr (by exact_mod_cast Nat.sub_le n N₀)
  have hlt : (∑ j ∈ Finset.range n, a j) / (n : ℝ) - L < ε := by
    rw [hdiff, hsplit, add_div]
    have h2 : (∑ j ∈ Finset.range (n - N₀), (a (N₀ + j) - L)) / (n : ℝ) ≤ ε / 2 := by
      calc
        (∑ j ∈ Finset.range (n - N₀), (a (N₀ + j) - L)) / (n : ℝ)
          ≤ (((n - N₀ : ℕ) : ℝ) * (ε / 2)) / (n : ℝ) := div_le_div_of_nonneg_right htail_le hn_pos.le
        _ = (((n - N₀ : ℕ) : ℝ) / (n : ℝ)) * (ε / 2) := by ring
        _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hsub_le (half_pos hε).le
        _ = ε / 2 := one_mul _
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  exact hlt

/-- **Step-Deficit / Fekete Equivalence (`tendsto_ringKL_step_deficit_eq_fekete`):**
For every odd `q ≥ 3` and `ρ ∈ (0, 1)`, there exists a unique limit `L ∈ [0, log q]` to which
BOTH the pointwise step deficit `ringKL q (n + 1) ρ - ringKL q n ρ` AND the Fekete average
`ringKL q n ρ / n` converge, with `L ≤ ringKL q (n + 1) ρ - ringKL q n ρ` for all `n`. -/
theorem tendsto_ringKL_step_deficit_eq_fekete {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ Real.log (q : ℝ) ∧
      (∀ n : ℕ, L ≤ ringKL q (n + 1) ρ - ringKL q n ρ) ∧
      Filter.Tendsto (fun n : ℕ => ringKL q (n + 1) ρ - ringKL q n ρ) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun n : ℕ => ringKL q n ρ / (n : ℝ)) Filter.atTop (nhds L) := by
  let δ : ℕ → ℝ := fun n => ringKL q (n + 1) ρ - ringKL q n ρ
  have hanti : Antitone δ := antitone_ringKL_step_deficit hq hq3 hρ0 hρ1
  have hδ_nn : ∀ n, 0 ≤ δ n := fun n =>
    sub_nonneg.mpr (ringKL_mono hq hq3 (Nat.le_succ n) hρ0 hρ1)
  have hbdd : BddBelow (Set.range δ) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hδ_nn n⟩
  have htend_δ : Filter.Tendsto δ Filter.atTop (nhds (⨅ n, δ n)) :=
    tendsto_atTop_ciInf hanti hbdd
  have htend_ces : Filter.Tendsto (fun n : ℕ => ringKL q n ρ / (n : ℝ)) Filter.atTop (nhds (⨅ n, δ n)) := by
    have hfun : (fun n : ℕ => ringKL q n ρ / (n : ℝ)) =
        (fun n : ℕ => (∑ j ∈ Finset.range n, δ j) / (n : ℝ)) := by
      ext n; rw [ringKL_eq_sum_step_deficit q hρ0 hρ1 n]
    rw [hfun]
    exact tendsto_cesaro_of_antitone hanti htend_δ
  obtain ⟨L_fek, hL0, hLq, htend_fek⟩ := tendsto_inv_mul_ringKL hq hq3 hρ0 hρ1
  have hLeq : (⨅ n, δ n) = L_fek := tendsto_nhds_unique htend_ces htend_fek
  rw [hLeq] at htend_δ htend_ces
  refine ⟨L_fek, hL0, hLq, ?_, htend_δ, htend_ces⟩
  intro n
  rw [← hLeq]
  exact ciInf_le hbdd n

/-- Equivalence between pointwise step-deficit limit and Fekete limit. -/
theorem tendsto_ringKL_step_deficit_iff_tendsto_inv_mul {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {L : ℝ} :
    Filter.Tendsto (fun n : ℕ => ringKL q (n + 1) ρ - ringKL q n ρ) Filter.atTop (nhds L) ↔
      Filter.Tendsto (fun n : ℕ => ringKL q n ρ / (n : ℝ)) Filter.atTop (nhds L) := by
  obtain ⟨L₀, _, _, _, hδ, hfek⟩ := tendsto_ringKL_step_deficit_eq_fekete hq hq3 hρ0 hρ1
  constructor
  · intro h; rwa [tendsto_nhds_unique h hδ]
  · intro h; rwa [tendsto_nhds_unique h hfek]

/-- One-step entropy upper bound: `H(π_{n+1}) ≤ H(Geom(ρ)) + H(π_n)` for all odd `q ≥ 3`,
`ρ ∈ (0, 1)`, and `n : ℕ`. -/
theorem shannonEntropy_piFinTilted_succ_le {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    shannonEntropyFin (piFinTilted q ρ (n + 1)) ≤
      geomEntropy ρ + shannonEntropyFin (piFinTilted q ρ n) := by
  have h1ρ0 : 0 < 1 - ρ := by linarith
  have h1ρ1 : 1 - ρ < 1 := by linarith
  set M : ℕ := orderOf (2 : ZMod (q ^ (n + 1)))
  have hM : 0 < M := orderOf_two_zmod_pow_pos hq (n + 1)
  have hper : (2 : ZMod (q ^ (n + 1))) ^ M = 1 := pow_orderOf_eq_one _
  have hden_pos : 0 < 1 - (1 - ρ) ^ M := sub_pos.mpr (pow_lt_one₀ h1ρ0.le h1ρ1 hM.ne')
  let w : Fin M → ℝ := fun r => ρ * (1 - ρ) ^ r.val / (1 - (1 - ρ) ^ M)
  have hw_nn : ∀ r : Fin M, 0 ≤ w r := fun r =>
    div_nonneg (mul_nonneg hρ0.le (pow_nonneg h1ρ0.le r.val)) hden_pos.le
  have hsum_w : ∑ r : Fin M, w r = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (1 - ρ) ^ k) M,
      geom_sum_eq (ne_of_lt h1ρ1)]
    have hsub : 1 - ρ - 1 = -ρ := by ring
    rw [hsub]
    field_simp [hden_pos.ne', hρ0.ne']; ring
  let P : Fin M → ZMod (q ^ (n + 1)) → ℝ := fun r y =>
    Option.elim' 0 (piFinTilted q ρ n) (stepZMod q n r.val y)
  have hP_nn : ∀ r y, 0 ≤ P r y := fun r y => by
    dsimp only [P]; cases stepZMod q n r.val y <;> simp [piFinTilted_nonneg]
  have hsumP : ∀ r : Fin M, ∑ y : ZMod (q ^ (n + 1)), P r y = 1 := fun r => by
    dsimp only [P]
    rw [sum_stepZMod hq hq3 r.val (piFinTilted q ρ n)]
    exact sum_piFinTilted hq hq3 hρ0 hρ1 n
  have hHP : ∀ r : Fin M, shannonEntropyFin (P r) = shannonEntropyFin (piFinTilted q ρ n) := by
    intro r
    unfold shannonEntropyFin
    congr 1
    have hterm : ∀ y : ZMod (q ^ (n + 1)),
        P r y * Real.log (P r y) =
          Option.elim' 0 (fun z => piFinTilted q ρ n z * Real.log (piFinTilted q ρ n z))
            (stepZMod q n r.val y) := by
      intro y; dsimp only [P]; cases stepZMod q n r.val y <;> simp
    simp_rw [hterm]
    exact sum_stepZMod hq hq3 r.val _
  have hmix : piFinTilted q ρ (n + 1) = fun y => ∑ r : Fin M, w r * P r y := by
    ext y; exact piFinTilted_eq_folded_stepZMod hq hq3 hM hper hρ0 hρ1 y
  have hle_mix := shannonEntropyFin_convex_comb_le hw_nn hP_nn hsumP
  rw [← hmix] at hle_mix
  simp_rw [hHP, ← Finset.sum_mul, hsum_w, one_mul] at hle_mix
  -- Bound `H(w) ≤ geomEntropy ρ` via `H021.geomEntropy_decomp_mod`.
  have hdecomp := geomEntropy_decomp_mod (r := 1 - ρ) h1ρ0 h1ρ1 hM
  rw [sub_sub_cancel] at hdecomp
  have htail_pos : 0 < geomEntropy (1 - (1 - ρ) ^ M) :=
    geomEntropy_pos hden_pos (sub_lt_self 1 (pow_pos h1ρ0 M))
  have hw_eq : (fun j : Fin M => ρ * (1 - ρ) ^ j.val / (1 - (1 - ρ) ^ M)) = w := rfl
  rw [hw_eq] at hdecomp
  linarith

/-- **Universal Tilted Entropy Upper Bound (`shannonEntropy_piFinTilted_le_mul_geomEntropy`):**
For every odd `q ≥ 3`, `ρ ∈ (0, 1)`, and `n : ℕ`: `H(π_n) ≤ n * geomEntropy ρ`. -/
theorem shannonEntropy_piFinTilted_le_mul_geomEntropy {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    shannonEntropyFin (piFinTilted q ρ n) ≤ (n : ℝ) * geomEntropy ρ := by
  induction n with
  | zero =>
    have h0 : shannonEntropyFin (piFinTilted q ρ 0) = 0 := by
      have hkl := ringKL_eq_sub_shannonEntropy hq hq3 hρ0 hρ1 0
      rw [ringKL_zero q hρ0 hρ1] at hkl
      simp at hkl
      exact hkl
    rw [h0]; simp
  | succ n ih =>
    have hstep := shannonEntropy_piFinTilted_succ_le hq hq3 hρ0 hρ1 n
    push_cast
    linarith

/-- **Universal Lower Bound on Per-Digit KL Divergence (`max_sub_geomEntropy_le_inv_mul_ringKL`):**
For every odd `q ≥ 3`, `ρ ∈ (0, 1)`, and `n ≥ 1`:
`max 0 (log q - geomEntropy ρ) ≤ ringKL q n ρ / n`. -/
theorem max_sub_geomEntropy_le_inv_mul_ringKL {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {n : ℕ} (hn : 1 ≤ n) :
    max 0 (Real.log (q : ℝ) - geomEntropy ρ) ≤ ringKL q n ρ / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine max_le ?_ ?_
  · exact div_nonneg (ringKL_nonneg hq hq3 hρ0 hρ1 n) hn_pos.le
  · rw [le_div_iff₀ hn_pos, ringKL_eq_sub_shannonEntropy hq hq3 hρ0 hρ1 n]
    have hH := shannonEntropy_piFinTilted_le_mul_geomEntropy hq hq3 hρ0 hρ1 n
    linarith

/-! ## Section 2 — Pillar 1B: Exact Fixed-Sum `q`-Adic `ESC` & Disintegration -/

/-- Total shifted 2-adic exponent sum `∑_{i < L} (u i + 1) = (∑_{i < L} u i) + L`. -/
def syrWordSum : (L : ℕ) → (Fin L → ℕ) → ℕ
  | 0, _ => 0
  | L + 1, u => (u 0 + 1) + syrWordSum L (u ∘ Fin.succ)

/-- Exact natural-number Syracuse word numerator matching `invStepZMod` (`2^(u_i + 1)`):
`syrWordNum q 0 _ = 0` and `syrWordNum q (L + 1) u = 2^(syrWordSum L (u ∘ Fin.succ)) + q * syrWordNum q L (u ∘ Fin.succ)`. -/
def syrWordNum (q : ℕ) : (L : ℕ) → (Fin L → ℕ) → ℕ
  | 0, _ => 0
  | L + 1, u => 2 ^ (syrWordSum L (u ∘ Fin.succ)) + q * syrWordNum q L (u ∘ Fin.succ)

lemma syrWordSum_eq_sum_add (L : ℕ) (u : Fin L → ℕ) :
    syrWordSum L u = (∑ i : Fin L, u i) + L := by
  induction L with
  | zero => simp [syrWordSum]
  | succ L ih =>
    rw [syrWordSum, ih, Fin.sum_univ_succ]
    change u 0 + 1 + ((∑ i : Fin L, u i.succ) + L) = u 0 + (∑ i : Fin L, u i.succ) + (L + 1)
    omega

lemma syrWordSum_cons (L : ℕ) (a : ℕ) (u : Fin L → ℕ) :
    syrWordSum (L + 1) (Fin.cons a u) = (a + 1) + syrWordSum L u := by
  rfl

lemma syrWordNum_cons (q L : ℕ) (a : ℕ) (u : Fin L → ℕ) :
    syrWordNum q (L + 1) (Fin.cons a u) = 2 ^ (syrWordSum L u) + q * syrWordNum q L u := by
  rfl

lemma syrWordSum_snoc (L : ℕ) (u : Fin L → ℕ) (b : ℕ) :
    syrWordSum (L + 1) (Fin.snoc u b) = syrWordSum L u + (b + 1) := by
  rw [syrWordSum_eq_sum_add, syrWordSum_eq_sum_add, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  omega

/-- Back-peeling recurrence for `syrWordNum`: appending `b` at the end multiplies `N(u)` by `2^(b+1)`
and adds `q^L`. -/
lemma syrWordNum_snoc (q L : ℕ) (u : Fin L → ℕ) (b : ℕ) :
    syrWordNum q (L + 1) (Fin.snoc u b) = 2 ^ (b + 1) * syrWordNum q L u + q ^ L := by
  induction L with
  | zero =>
    have hu : u = Fin.elim0 := Subsingleton.elim _ _
    subst hu
    simp [syrWordNum, syrWordSum]
  | succ L ih =>
    have hcons : Fin.snoc (α := fun _ => ℕ) u b =
        Fin.cons (α := fun _ => ℕ) (u 0) (Fin.snoc (α := fun _ => ℕ) (u ∘ Fin.succ) b) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Fin.snoc]
      · refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [Fin.snoc]
        · rw [Fin.cons_succ, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          rfl
    have hcons_u : u = Fin.cons (α := fun _ => ℕ) (u 0) (u ∘ Fin.succ) := by
      ext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hcons, syrWordNum_cons, syrWordSum_snoc, ih (u ∘ Fin.succ)]
    conv_rhs => rw [hcons_u, syrWordNum_cons]
    rw [pow_add, pow_succ']
    ring

lemma odd_syrWordNum {q : ℕ} (hq : Odd q) :
    ∀ (L : ℕ), 1 ≤ L → ∀ (u : Fin L → ℕ), Odd (syrWordNum q L u) := by
  intro L hL u
  cases L with
  | zero => omega
  | succ L =>
    have hsnoc : u = Fin.snoc (Fin.init u) (u (Fin.last L)) := (Fin.snoc_init_self u).symm
    rw [hsnoc, syrWordNum_snoc]
    have heven : Even (2 ^ (u (Fin.last L) + 1) * syrWordNum q L (Fin.init u)) := by
      rw [pow_succ']
      exact Even.mul_right (even_two.mul_right _) _
    exact heven.add_odd (hq.pow)

private lemma eq_of_two_pow_mul_eq_of_odd {a b x y : ℕ} (hx : Odd x) (hy : Odd y)
    (heq : 2 ^ (a + 1) * x = 2 ^ (b + 1) * y) : a = b ∧ x = y := by
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exfalso
      have hpow : 2 ^ (b + 1) = 2 ^ (a + 1) * 2 ^ (b - a) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc] at heq
      have hx_eq : x = 2 ^ (b - a) * y := Nat.eq_of_mul_eq_mul_left (by positivity) heq
      have h2_dvd : 2 ∣ 2 ^ (b - a) := dvd_pow_self 2 (by omega)
      have hev : Even x := by
        rw [hx_eq]
        exact (even_iff_two_dvd.mpr h2_dvd).mul_right y
      exact (Nat.not_even_iff_odd.mpr hx) hev
    · rfl
    · exfalso
      have hpow : 2 ^ (a + 1) = 2 ^ (b + 1) * 2 ^ (a - b) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc] at heq
      have hy_eq : y = 2 ^ (a - b) * x := Nat.eq_of_mul_eq_mul_left (by positivity) heq.symm
      have h2_dvd : 2 ∣ 2 ^ (a - b) := dvd_pow_self 2 (by omega)
      have hev : Even y := by
        rw [hy_eq]
        exact (even_iff_two_dvd.mpr h2_dvd).mul_right x
      exact (Nat.not_even_iff_odd.mpr hy) hev
  subst hab
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) heq⟩

private lemma syrWordNum_eq_imp_tail_eq {q : ℕ} (hq : Odd q) :
    ∀ (L : ℕ) (u v : Fin L → ℕ), syrWordNum q L u = syrWordNum q L v →
      ∀ i : Fin L, 1 ≤ i.val → u i = v i := by
  intro L
  induction L with
  | zero => intro u v _ i; exact Fin.elim0 i
  | succ L ih =>
    cases L with
    | zero => intro u v _ i hi; omega
    | succ L' =>
      intro u v heq
      have hu : u = Fin.snoc (Fin.init u) (u (Fin.last (L' + 1))) := (Fin.snoc_init_self u).symm
      have hv : v = Fin.snoc (Fin.init v) (v (Fin.last (L' + 1))) := (Fin.snoc_init_self v).symm
      rw [hu, hv, syrWordNum_snoc, syrWordNum_snoc] at heq
      have hmul : 2 ^ (u (Fin.last (L' + 1)) + 1) * syrWordNum q (L' + 1) (Fin.init u) =
          2 ^ (v (Fin.last (L' + 1)) + 1) * syrWordNum q (L' + 1) (Fin.init v) :=
        Nat.add_right_cancel heq
      obtain ⟨hlast, hinit⟩ := eq_of_two_pow_mul_eq_of_odd
        (odd_syrWordNum hq (L' + 1) (by omega) (Fin.init u))
        (odd_syrWordNum hq (L' + 1) (by omega) (Fin.init v)) hmul
      intro i
      refine Fin.lastCases (fun _ => hlast) (fun j hj => ih (Fin.init u) (Fin.init v) hinit j hj) i

/-- **Exact 5-Line Fixed-Sum Syracuse Numerator Injectivity (`syrWordNum_injective_of_same_sum`):**
For odd `q`, two length-`L` words with equal coordinate sum and equal `syrWordNum` are equal. -/
theorem syrWordNum_injective_of_same_sum {q : ℕ} (hq : Odd q) {L : ℕ} {u v : Fin L → ℕ}
    (hsum : ∑ i : Fin L, u i = ∑ i : Fin L, v i)
    (hnum : syrWordNum q L u = syrWordNum q L v) :
    u = v := by
  cases L with
  | zero => exact Subsingleton.elim u v
  | succ L =>
    have htail : ∀ j : Fin L, u j.succ = v j.succ := fun j =>
      syrWordNum_eq_imp_tail_eq hq (L + 1) u v hnum j.succ (by simp)
    have hsum_succ : ∑ j : Fin L, u j.succ = ∑ j : Fin L, v j.succ :=
      Finset.sum_congr rfl fun j _ => htail j
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hsum_succ] at hsum
    have h0 : u 0 = v 0 := Nat.add_right_cancel hsum
    ext i
    exact Fin.cases h0 htail i

/-- Universal size bound `syrWordNum q L u < 2 ^ (syrWordSum L u) * q ^ L` for all `q ≥ 1`. -/
theorem syrWordNum_lt_pow {q : ℕ} (hq1 : 1 ≤ q) :
    ∀ (L : ℕ) (u : Fin L → ℕ), syrWordNum q L u < 2 ^ (syrWordSum L u) * q ^ L := by
  intro L
  induction L with
  | zero => intro u; simp [syrWordNum, syrWordSum]
  | succ L ih =>
    intro u
    rw [syrWordNum, syrWordSum, pow_add 2 (u 0 + 1), pow_succ' q L]
    have hih := ih (u ∘ Fin.succ)
    have h1 : 2 ^ syrWordSum L (u ∘ Fin.succ) ≤ 2 ^ syrWordSum L (u ∘ Fin.succ) * q ^ (L + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have h2 : q * syrWordNum q L (u ∘ Fin.succ) < 2 ^ syrWordSum L (u ∘ Fin.succ) * (q * q ^ L) := by
      calc
        q * syrWordNum q L (u ∘ Fin.succ)
          < q * (2 ^ syrWordSum L (u ∘ Fin.succ) * q ^ L) := Nat.mul_lt_mul_of_pos_left hih (by omega)
        _ = 2 ^ syrWordSum L (u ∘ Fin.succ) * (q * q ^ L) := by ring
    have h2pow : 2 ≤ 2 ^ (u 0 + 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (u 0 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow_succ : q ^ (L + 1) = q * q ^ L := pow_succ' q L
    rw [hpow_succ] at h1
    calc
      2 ^ syrWordSum L (u ∘ Fin.succ) + q * syrWordNum q L (u ∘ Fin.succ)
        < 2 ^ syrWordSum L (u ∘ Fin.succ) * (q * q ^ L) +
            2 ^ syrWordSum L (u ∘ Fin.succ) * (q * q ^ L) := by omega
      _ = 2 * (2 ^ syrWordSum L (u ∘ Fin.succ) * (q * q ^ L)) := by ring
      _ ≤ 2 ^ (u 0 + 1) * (2 ^ syrWordSum L (u ∘ Fin.succ) * (q * q ^ L)) :=
            Nat.mul_le_mul_right _ h2pow
      _ = 2 ^ (u 0 + 1) * 2 ^ syrWordSum L (u ∘ Fin.succ) * (q * q ^ L) := by ring

/-- **Exact Fixed-Sum `q`-Adic `ESC` (`syrWordNum_mod_injective_of_le`):**
If `q` is odd and `2^(S + L) * q^L ≤ q^K`, then `u ↦ (syrWordNum q L u : ZMod (q^K))` is
injective on all length-`L` words with coordinate sum `S`. -/
theorem syrWordNum_mod_injective_of_le {q : ℕ} (hq : Odd q) (hq1 : 1 ≤ q)
    {L S K : ℕ} (hK : 2 ^ (S + L) * q ^ L ≤ q ^ K) {u v : Fin L → ℕ}
    (hu : ∑ i : Fin L, u i = S) (hv : ∑ i : Fin L, v i = S)
    (hmod : (syrWordNum q L u : ZMod (q ^ K)) = (syrWordNum q L v : ZMod (q ^ K))) :
    u = v := by
  have : NeZero (q ^ K) := ⟨pow_ne_zero K (by omega)⟩
  have hlt_u : syrWordNum q L u < q ^ K := by
    have h := syrWordNum_lt_pow hq1 L u
    rw [syrWordSum_eq_sum_add, hu] at h
    exact lt_of_lt_of_le h hK
  have hlt_v : syrWordNum q L v < q ^ K := by
    have h := syrWordNum_lt_pow hq1 L v
    rw [syrWordSum_eq_sum_add, hv] at h
    exact lt_of_lt_of_le h hK
  have hval := congrArg ZMod.val hmod
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_u, Nat.mod_eq_of_lt hlt_v] at hval
  exact syrWordNum_injective_of_same_sum hq (hu.trans hv.symm) hval

/-- Exact affine offset `B_L(u) = 2^{-syrWordSum L u} * syrWordNum q L u` in `ZMod (q ^ (k + L))`. -/
noncomputable def syrWordOffset (q k L : ℕ) (u : Fin L → ℕ) : ZMod (q ^ (k + L)) :=
  (inv2Mod q (k + L)) ^ (syrWordSum L u) * (syrWordNum q L u : ZMod (q ^ (k + L)))

lemma syrWordOffset_zero (q k : ℕ) (u : Fin 0 → ℕ) :
    syrWordOffset q k 0 u = 0 := by
  simp [syrWordOffset, syrWordNum]

lemma syrWordOffset_cons {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (k L a : ℕ) (u : Fin L → ℕ) :
    syrWordOffset q k (L + 1) (Fin.cons a u) = invStepZMod q (k + L) a (syrWordOffset q k L u) := by
  have : NeZero (q ^ (k + L)) := ⟨pow_ne_zero _ (by omega)⟩
  have : NeZero (q ^ (k + L + 1)) := ⟨pow_ne_zero _ (by omega)⟩
  have hcast_inv : ZMod.castHom (pow_dvd_pow q (Nat.le_succ (k + L))) (ZMod (q ^ (k + L)))
      (inv2Mod q (k + L + 1)) = inv2Mod q (k + L) := by
    have h2 : (2 : ZMod (q ^ (k + L))) *
        ZMod.castHom (pow_dvd_pow q (Nat.le_succ (k + L))) (ZMod (q ^ (k + L))) (inv2Mod q (k + L + 1)) = 1 := by
      have h := congrArg (ZMod.castHom (pow_dvd_pow q (Nat.le_succ (k + L))) (ZMod (q ^ (k + L))))
        (ZAdic.two_mul_inv2Mod hq (k + L + 1))
      simpa only [map_mul, map_ofNat, map_one] using h
    calc
      ZMod.castHom (pow_dvd_pow q (Nat.le_succ (k + L))) (ZMod (q ^ (k + L))) (inv2Mod q (k + L + 1))
        = (inv2Mod q (k + L) * 2) *
            ZMod.castHom (pow_dvd_pow q (Nat.le_succ (k + L))) (ZMod (q ^ (k + L))) (inv2Mod q (k + L + 1)) := by
              rw [mul_comm (inv2Mod q (k + L)), ZAdic.two_mul_inv2Mod hq (k + L), one_mul]
      _ = inv2Mod q (k + L) := by rw [mul_assoc, h2, mul_one]
  -- Show `q * (syrWordOffset q k L u).val = q * (inv2Mod (k+L+1))^(S u) * N(u)` in `ZMod (q^(k+L+1))`.
  have hqmul : (q : ZMod (q ^ (k + L + 1))) * ((syrWordOffset q k L u).val : ZMod (q ^ (k + L + 1))) =
      (q : ZMod (q ^ (k + L + 1))) *
        ((inv2Mod q (k + L + 1)) ^ (syrWordSum L u) * (syrWordNum q L u : ZMod (q ^ (k + L + 1)))) := by
    set rhs : ZMod (q ^ (k + L + 1)) :=
      (inv2Mod q (k + L + 1)) ^ (syrWordSum L u) * (syrWordNum q L u : ZMod (q ^ (k + L + 1)))
    have hmod : (syrWordOffset q k L u).val ≡ rhs.val [MOD q ^ (k + L)] := by
      have hv : ((syrWordOffset q k L u).val : ZMod (q ^ (k + L))) = (rhs.val : ZMod (q ^ (k + L))) := by
        rw [ZMod.natCast_zmod_val]
        have hproj_rhs : ZMod.castHom (pow_dvd_pow q (Nat.le_succ (k + L))) (ZMod (q ^ (k + L))) rhs =
            syrWordOffset q k L u := by
          dsimp only [rhs]; unfold syrWordOffset
          simp only [map_mul, map_pow, map_natCast, hcast_inv]
        rw [← hproj_rhs]
        conv_lhs => rw [← ZMod.natCast_zmod_val rhs]
        rw [map_natCast]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hv
    have hqm := hmod.mul_left' q
    rw [← pow_succ'] at hqm
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hqm
    push_cast at hcast
    rwa [ZMod.natCast_zmod_val] at hcast
  unfold syrWordOffset invStepZMod
  rw [syrWordSum_cons, syrWordNum_cons, pow_add (inv2Mod q (k + (L + 1))) (a + 1)]
  change inv2Mod q (k + L + 1) ^ (a + 1) * inv2Mod q (k + L + 1) ^ syrWordSum L u *
      (((2 ^ syrWordSum L u + q * syrWordNum q L u : ℕ) : ZMod (q ^ (k + L + 1)))) =
    inv2Mod q (k + L + 1) ^ (a + 1) * ((1 + q * (syrWordOffset q k L u).val : ℕ) : ZMod (q ^ (k + L + 1)))
  push_cast
  rw [hqmul]
  have hcancel : (inv2Mod q (k + L + 1)) ^ (syrWordSum L u) *
      (2 : ZMod (q ^ (k + L + 1))) ^ (syrWordSum L u) = 1 := by
    rw [← mul_pow, ZAdic.inv2Mod_mul_two hq (k + L + 1), one_pow]
  calc
    inv2Mod q (k + L + 1) ^ (a + 1) * inv2Mod q (k + L + 1) ^ syrWordSum L u *
        ((2 : ZMod (q ^ (k + L + 1))) ^ syrWordSum L u +
          (q : ZMod (q ^ (k + L + 1))) * (syrWordNum q L u : ZMod (q ^ (k + L + 1))))
      = inv2Mod q (k + L + 1) ^ (a + 1) *
          ((inv2Mod q (k + L + 1) ^ syrWordSum L u * (2 : ZMod (q ^ (k + L + 1))) ^ syrWordSum L u) +
            (q : ZMod (q ^ (k + L + 1))) *
              (inv2Mod q (k + L + 1) ^ syrWordSum L u * (syrWordNum q L u : ZMod (q ^ (k + L + 1))))) := by
            ring
    _ = inv2Mod q (k + L + 1) ^ (a + 1) *
          (1 + (q : ZMod (q ^ (k + L + 1))) *
            (inv2Mod q (k + L + 1) ^ syrWordSum L u * (syrWordNum q L u : ZMod (q ^ (k + L + 1))))) := by
            rw [hcancel]

/-- Injectivity of `syrWordOffset q k L` on fixed-sum words whenever `2^(S + L) ≤ q^k`. -/
theorem syrWordOffset_injective_of_le {q : ℕ} (hq : Odd q) (hq1 : 1 ≤ q)
    {k L S : ℕ} (hk : 2 ^ (S + L) ≤ q ^ k) {u v : Fin L → ℕ}
    (hu : ∑ i : Fin L, u i = S) (hv : ∑ i : Fin L, v i = S)
    (heq : syrWordOffset q k L u = syrWordOffset q k L v) :
    u = v := by
  have hSu : syrWordSum L u = S + L := by rw [syrWordSum_eq_sum_add, hu]
  have hSv : syrWordSum L v = S + L := by rw [syrWordSum_eq_sum_add, hv]
  unfold syrWordOffset at heq
  rw [hSu, hSv] at heq
  have h2_cancel : (2 : ZMod (q ^ (k + L))) ^ (S + L) * (inv2Mod q (k + L)) ^ (S + L) = 1 := by
    rw [← mul_pow, ZAdic.two_mul_inv2Mod hq (k + L), one_pow]
  have hmod : (syrWordNum q L u : ZMod (q ^ (k + L))) = (syrWordNum q L v : ZMod (q ^ (k + L))) := by
    have h := congrArg ((2 : ZMod (q ^ (k + L))) ^ (S + L) * ·) heq
    rwa [← mul_assoc, ← mul_assoc, h2_cancel, one_mul, one_mul] at h
  have hK : 2 ^ (S + L) * q ^ L ≤ q ^ (k + L) := by
    rw [pow_add q k L]; exact Nat.mul_le_mul_right (q ^ L) hk
  exact syrWordNum_mod_injective_of_le hq hq1 hK hu hv hmod

/-- Non-dependent `Fin.cons` for `ℕ`-valued words. -/
abbrev consNat {L : ℕ} (a : ℕ) (u : Fin L → ℕ) : Fin (L + 1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) a u

lemma consNat_injective {L : ℕ} (a : ℕ) : Function.Injective (consNat (L := L) a) :=
  fun _ _ h => by ext i; have := congrFun h i.succ; simpa [consNat] using this

/-- Finite set of all length-`L` natural-number words `u : Fin L → ℕ` with coordinate sum `S`. -/
def fixedSumWords : (L S : ℕ) → Finset (Fin L → ℕ)
  | 0, 0 => {Fin.elim0}
  | 0, _ + 1 => ∅
  | L + 1, S =>
      (Finset.range (S + 1)).biUnion fun a =>
        (fixedSumWords L (S - a)).image (consNat a)

lemma mem_fixedSumWords : ∀ (L S : ℕ) (u : Fin L → ℕ),
    u ∈ fixedSumWords L S ↔ ∑ i : Fin L, u i = S := by
  intro L
  induction L with
  | zero =>
    intro S u
    have hu : u = Fin.elim0 := Subsingleton.elim _ _
    subst hu
    cases S with
    | zero => simp [fixedSumWords]
    | succ S => simp [fixedSumWords]
  | succ L ih =>
    intro S u
    simp only [fixedSumWords, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, ih]
    constructor
    · rintro ⟨a, ha, u', hu', rfl⟩
      rw [Fin.sum_univ_succ]
      simp only [consNat, Fin.cons_zero, Fin.cons_succ]
      omega
    · intro hsum
      rw [Fin.sum_univ_succ] at hsum
      refine ⟨u 0, by omega, u ∘ Fin.succ, ?_, ?_⟩
      · change ∑ i : Fin L, u i.succ = S - u 0; omega
      · ext i; exact Fin.cases rfl (fun _ => rfl) i

private lemma sum_range_choose_add (L S : ℕ) :
    ∑ b ∈ Finset.range (S + 1), Nat.choose (b + L) L = Nat.choose (S + L + 1) (L + 1) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Finset.sum_range_succ, ih, show S + 1 + L + 1 = (S + L + 1) + 1 by omega,
      show S + 1 + L = S + L + 1 by omega]
    rw [Nat.choose_succ_succ (S + L + 1) L]
    ring

/-- Exact cardinality of the fixed-sum simplex: `|fixedSumWords L S| = choose (S + L - 1) (L - 1)`
for all `L ≥ 1`. -/
theorem card_fixedSumWords : ∀ (L : ℕ), 1 ≤ L → ∀ (S : ℕ),
    (fixedSumWords L S).card = Nat.choose (S + L - 1) (L - 1) := by
  intro L hL
  induction L with
  | zero => omega
  | succ L ih =>
    intro S
    cases L with
    | zero =>
      have hcard : (fixedSumWords 1 S).card = 1 := by
        have heq : fixedSumWords 1 S = {fun _ => S} := by
          ext u
          rw [mem_fixedSumWords, Finset.mem_singleton]
          constructor
          · intro h; ext i
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi; simpa using h
          · rintro rfl; simp
        rw [heq, Finset.card_singleton]
      simpa using hcard
    | succ L' =>
      conv_lhs => rw [fixedSumWords]
      have hdisj : Set.PairwiseDisjoint (Finset.range (S + 1) : Set ℕ)
          (fun a => (fixedSumWords (L' + 1) (S - a)).image (consNat a)) := by
        intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu₁ hu₂
        rcases Finset.mem_image.mp hu₁ with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨u₂, _, heq⟩
        have h0 := congrFun heq 0
        simp [consNat] at h0
        exact hne h0.symm
      rw [Finset.card_biUnion hdisj]
      have hterm : ∀ a ∈ Finset.range (S + 1),
          ((fixedSumWords (L' + 1) (S - a)).image (consNat a)).card =
            Nat.choose ((S - a) + L') L' := fun a _ => by
        rw [Finset.card_image_of_injective _ (consNat_injective a), ih (by omega) (S - a)]
        simp
      rw [Finset.sum_congr rfl hterm]
      have href : ∑ a ∈ Finset.range (S + 1), Nat.choose ((S - a) + L') L' =
          ∑ b ∈ Finset.range (S + 1), Nat.choose (b + L') L' := by
        simpa using Finset.sum_range_reflect (fun b => Nat.choose (b + L') L') (S + 1)
      rw [href, sum_range_choose_add L' S]
      simp [show S + (L' + 2) - 1 = S + L' + 1 by omega]

/-- Fixed-sum slice of `H022.wordLaw` at sum `S`: every word `u ∈ fixedSumWords L S` has identical
geometric weight `ρ^L (1 - ρ)^S` and identical unit scaling `inv2UnitPow hq k ^ (S + L)`. -/
noncomputable def fixedSumWordLaw {q : ℕ} (hq : Odd q) (ρ : ℝ) (k L S : ℕ)
    (p : ZMod (q ^ (k + L)) × (ZMod (q ^ k))ˣ) : ℝ :=
  if p.2 = inv2UnitPow hq k ^ (S + L) then
    ρ ^ L * (1 - ρ) ^ S *
      ((fixedSumWords L S).filter (fun u => syrWordOffset q k L u = p.1)).card
  else 0

lemma fixedSumWordLaw_nonneg {q : ℕ} (hq : Odd q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (k L S : ℕ) (p : ZMod (q ^ (k + L)) × (ZMod (q ^ k))ˣ) :
    0 ≤ fixedSumWordLaw hq ρ k L S p := by
  unfold fixedSumWordLaw
  split_ifs
  · positivity
  · exact le_rfl

/-- Total mass of the sum-`S` slice `fixedSumWordLaw hq ρ k L S`. -/
lemma sum_fixedSumWordLaw {q : ℕ} [NeZero q] (hq : Odd q) (ρ : ℝ) (k L S : ℕ) :
    ∑ p : ZMod (q ^ (k + L)) × (ZMod (q ^ k))ˣ, fixedSumWordLaw hq ρ k L S p =
      ρ ^ L * (1 - ρ) ^ S * ((fixedSumWords L S).card : ℝ) := by
  rw [Fintype.sum_prod_type]
  unfold fixedSumWordLaw
  have hinner : ∀ b : ZMod (q ^ (k + L)),
      ∑ γ : (ZMod (q ^ k))ˣ,
        (if γ = inv2UnitPow hq k ^ (S + L) then
          ρ ^ L * (1 - ρ) ^ S *
            (((fixedSumWords L S).filter (fun u => syrWordOffset q k L u = b)).card : ℝ)
        else 0) =
      ρ ^ L * (1 - ρ) ^ S *
        (((fixedSumWords L S).filter (fun u => syrWordOffset q k L u = b)).card : ℝ) := by
    intro b
    rw [Finset.sum_ite_eq' Finset.univ (inv2UnitPow hq k ^ (S + L))]
    simp
  simp_rw [hinner, ← Finset.mul_sum, ← Nat.cast_sum]
  congr 1
  have hpart := Finset.sum_card_fiberwise_eq_card_filter (s := fixedSumWords L S)
    (t := (Finset.univ : Finset (ZMod (q ^ (k + L))))) (g := syrWordOffset q k L)
  simp only [Finset.mem_univ, Finset.filter_true] at hpart
  exact congrArg Nat.cast hpart

/-- Exact recursion for `fixedSumWordLaw` matching `H022.wordLaw`. -/
lemma fixedSumWordLaw_succ {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (ρ : ℝ) (k L S : ℕ)
    (p : ZMod (q ^ (k + (L + 1))) × (ZMod (q ^ k))ˣ) :
    fixedSumWordLaw hq ρ k (L + 1) S p =
      ∑ a ∈ Finset.range (S + 1),
        ρ * (1 - ρ) ^ a *
          Option.elim' 0
            (fun b => fixedSumWordLaw hq ρ k L (S - a) (b, twoUnitPow hq k ^ (a + 1) * p.2))
            (stepZMod q (k + L) a p.1) := by
  have hunit_iff : ∀ a ∈ Finset.range (S + 1),
      (twoUnitPow hq k ^ (a + 1) * p.2 = inv2UnitPow hq k ^ (S - a + L)) ↔
        (p.2 = inv2UnitPow hq k ^ (S + (L + 1))) := by
    intro a ha
    have haS : a ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hexp : (a + 1) + (S - a + L) = S + (L + 1) := by omega
    constructor
    · intro h
      have h' := congrArg (inv2UnitPow hq k ^ (a + 1) * ·) h
      rw [← mul_assoc, ← mul_pow, inv2UnitPow, inv_mul_cancel, one_pow, one_mul,
        ← pow_add, hexp] at h'
      exact h'
    · intro h
      rw [h, ← hexp, pow_add (inv2UnitPow hq k) (a + 1), ← mul_assoc, ← mul_pow, inv2UnitPow,
        mul_inv_cancel, one_pow, one_mul]
  by_cases hp2 : p.2 = inv2UnitPow hq k ^ (S + (L + 1))
  · unfold fixedSumWordLaw
    simp only [hp2, ↓reduceIte]
    have hrhs : ∀ a ∈ Finset.range (S + 1),
        ρ * (1 - ρ) ^ a *
          Option.elim' 0
            (fun b => if twoUnitPow hq k ^ (a + 1) * inv2UnitPow hq k ^ (S + (L + 1)) =
                inv2UnitPow hq k ^ (S - a + L) then
              ρ ^ L * (1 - ρ) ^ (S - a) *
                (((fixedSumWords L (S - a)).filter (fun u => syrWordOffset q k L u = b)).card : ℝ)
            else 0)
            (stepZMod q (k + L) a p.1) =
        ρ ^ (L + 1) * (1 - ρ) ^ S *
          ((((fixedSumWords L (S - a)).image (consNat a)).filter
            (fun u => syrWordOffset q k (L + 1) u = p.1)).card : ℝ) := by
      intro a ha
      have haS : a ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hcond : twoUnitPow hq k ^ (a + 1) * inv2UnitPow hq k ^ (S + (L + 1)) =
          inv2UnitPow hq k ^ (S - a + L) := (hunit_iff a ha).mpr hp2 |>.trans rfl |> fun h => by
            rwa [hp2] at h
      have hpow_r : ρ * (1 - ρ) ^ a * (ρ ^ L * (1 - ρ) ^ (S - a)) = ρ ^ (L + 1) * (1 - ρ) ^ S := by
        calc
          ρ * (1 - ρ) ^ a * (ρ ^ L * (1 - ρ) ^ (S - a))
            = (ρ * ρ ^ L) * ((1 - ρ) ^ a * (1 - ρ) ^ (S - a)) := by ring
          _ = ρ ^ (L + 1) * (1 - ρ) ^ S := by rw [← pow_succ', ← pow_add, Nat.add_sub_of_le haS]
      cases hst : stepZMod q (k + L) a p.1 with
      | none =>
        simp only [Option.elim', mul_zero]
        have hempty : ((fixedSumWords L (S - a)).image (consNat a)).filter
            (fun u => syrWordOffset q k (L + 1) u = p.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro u hu heq
          rcases Finset.mem_image.mp hu with ⟨u', _, rfl⟩
          rw [show consNat a u' = Fin.cons a u' from rfl, syrWordOffset_cons hq hq3 k L a u'] at heq
          have hs : stepZMod q (k + L) a p.1 = some (syrWordOffset q k L u') :=
            (stepZMod_eq_some_iff hq hq3 a p.1 (syrWordOffset q k L u')).mpr heq.symm
          rw [hst] at hs; simp at hs
        rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
      | some b =>
        simp only [Option.elim', hcond, ↓reduceIte]
        have hcard_eq : (((fixedSumWords L (S - a)).image (consNat a)).filter
            (fun u => syrWordOffset q k (L + 1) u = p.1)).card =
            ((fixedSumWords L (S - a)).filter (fun u' => syrWordOffset q k L u' = b)).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ (consNat_injective a)]
          congr 1
          ext u'
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro _
          rw [show consNat a u' = Fin.cons a u' from rfl, syrWordOffset_cons hq hq3 k L a u']
          constructor
          · intro h
            have hs : stepZMod q (k + L) a p.1 = some (syrWordOffset q k L u') :=
              (stepZMod_eq_some_iff hq hq3 a p.1 (syrWordOffset q k L u')).mpr h.symm
            rw [hst] at hs; exact Option.some.inj hs.symm
          · intro h
            rw [h]
            exact ((stepZMod_eq_some_iff hq hq3 a p.1 b).mp hst).symm
        rw [hcard_eq, ← mul_assoc, hpow_r]
    rw [Finset.sum_congr rfl hrhs, ← Finset.mul_sum, ← Nat.cast_sum]
    congr 1
    -- Split `fixedSumWords (L + 1) S` by `a = u 0 ∈ range (S + 1)`.
    have hdisj : Set.PairwiseDisjoint (Finset.range (S + 1) : Set ℕ)
        (fun a => ((fixedSumWords L (S - a)).image (consNat a)).filter
          (fun u => syrWordOffset q k (L + 1) u = p.1)) := by
      intro a₁ _ a₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hu₁).1 with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hu₂).1 with ⟨u₂, _, heq⟩
      have h0 := congrFun heq 0; simp [consNat] at h0; exact hne h0.symm
    have hbiU : (fixedSumWords (L + 1) S).filter (fun u => syrWordOffset q k (L + 1) u = p.1) =
        (Finset.range (S + 1)).biUnion fun a =>
          ((fixedSumWords L (S - a)).image (consNat a)).filter
            (fun u => syrWordOffset q k (L + 1) u = p.1) := by
      conv_lhs => rw [fixedSumWords]
      rw [Finset.filter_biUnion]
    rw [hbiU, Finset.card_biUnion hdisj]
  · unfold fixedSumWordLaw
    simp only [hp2, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun a ha => ?_
    have hne : twoUnitPow hq k ^ (a + 1) * p.2 ≠ inv2UnitPow hq k ^ (S - a + L) := fun h =>
      hp2 ((hunit_iff a ha).mp h)
    cases stepZMod q (k + L) a p.1 <;> simp [hne]

/-- **Exact Fixed-Sum Disintegration of `H022.wordLaw` (`hasSum_fixedSumWordLaw`):**
For every odd `q ≥ 3`, `ρ ∈ (0, 1)`, `k, L : ℕ`, and `p`,
`∑'_{S : ℕ} fixedSumWordLaw hq ρ k L S p = wordLaw hq ρ k L p`. -/
theorem hasSum_fixedSumWordLaw {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∀ (L : ℕ) (p : ZMod (q ^ (k + L)) × (ZMod (q ^ k))ˣ),
      HasSum (fun S : ℕ => fixedSumWordLaw hq ρ k L S p) (wordLaw hq ρ k L p) := by
  intro L
  induction L with
  | zero =>
    intro p
    have honly : ∀ S : ℕ, S ≠ 0 → fixedSumWordLaw hq ρ k 0 S p = 0 := by
      intro S hS
      unfold fixedSumWordLaw
      split_ifs with h2
      · cases S with
        | zero => exact absurd rfl hS
        | succ S' => simp [fixedSumWords]
      · rfl
    have h0 : fixedSumWordLaw hq ρ k 0 0 p = wordLaw hq ρ k 0 p := by
      unfold fixedSumWordLaw wordLaw
      by_cases hp : p = (0, 1)
      · subst hp
        have h1 : (1 : (ZMod (q ^ k))ˣ) = inv2UnitPow hq k ^ (0 + 0) := by simp
        have hfw : fixedSumWords 0 0 = {Fin.elim0} := rfl
        rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), ite_eq_left_iff.mpr (fun hn => absurd rfl hn), hfw]
        simp [syrWordOffset_zero]
      · simp only [hp, ↓reduceIte]
        split_ifs with h2
        · have hp1 : p.1 ≠ 0 := by
            intro h1; apply hp; exact Prod.ext h1 (by simpa using h2)
          have hfilt : (fixedSumWords 0 0).filter (fun u => syrWordOffset q k 0 u = p.1) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro u _ h
            rw [syrWordOffset_zero] at h
            exact hp1 h.symm
          rw [hfilt, Finset.card_empty, Nat.cast_zero, mul_zero]
        · rfl
    rw [← h0]
    exact hasSum_single 0 honly
  | succ L ih =>
    intro p
    -- Combine `ih` over `(a, S') : ℕ × ℕ` and reindex along `(a, S') ↦ a + S' = S`!
    let f : ℕ × ℕ → ℝ := fun q' =>
      ρ * (1 - ρ) ^ q'.1 *
        Option.elim' 0
          (fun b => fixedSumWordLaw hq ρ k L q'.2 (b, twoUnitPow hq k ^ (q'.1 + 1) * p.2))
          (stepZMod q (k + L) q'.1 p.1)
    have hf_nn : ∀ q' : ℕ × ℕ, 0 ≤ f q' := fun ⟨a, S'⟩ => by
      dsimp only [f]
      refine mul_nonneg (mul_nonneg hρ0.le (pow_nonneg (by linarith) a)) ?_
      cases stepZMod q (k + L) a p.1 with
      | none => exact le_rfl
      | some b => exact fixedSumWordLaw_nonneg hq hρ0 hρ1 k L S' _
    have hrow : ∀ a : ℕ, HasSum (fun S' : ℕ => f (a, S'))
        (ρ * (1 - ρ) ^ a *
          Option.elim' 0 (fun b => wordLaw hq ρ k L (b, twoUnitPow hq k ^ (a + 1) * p.2))
            (stepZMod q (k + L) a p.1)) := by
      intro a
      cases hst : stepZMod q (k + L) a p.1 with
      | none =>
        simp [f, hst]
      | some b =>
        simpa [f, hst] using (ih (b, twoUnitPow hq k ^ (a + 1) * p.2)).mul_left (ρ * (1 - ρ) ^ a)
    have houter : HasSum (fun a : ℕ =>
        ρ * (1 - ρ) ^ a *
          Option.elim' 0 (fun b => wordLaw hq ρ k L (b, twoUnitPow hq k ^ (a + 1) * p.2))
            (stepZMod q (k + L) a p.1)) (wordLaw hq ρ k (L + 1) p) :=
      (wordLaw_summable_step hq hρ0 hρ1 k L p).hasSum
    -- Prove `HasSum (fun S => fixedSumWordLaw hq ρ k (L + 1) S p) (wordLaw hq ρ k (L + 1) p)`
    -- directly via `hasSum_iff_tendsto_nat_of_nonneg` using diagonal-to-rectangle containment!
    let h : ℕ → ℝ := fun S => fixedSumWordLaw hq ρ k (L + 1) S p
    have hh_nn : ∀ S, 0 ≤ h S := fun S => fixedSumWordLaw_nonneg hq hρ0 hρ1 k (L + 1) S p
    have hh_eq : ∀ S, h S = ∑ a ∈ Finset.range (S + 1), f (a, S - a) := fun S =>
      fixedSumWordLaw_succ hq hq3 ρ k L S p
    let g : ℕ → ℝ := fun a =>
      ρ * (1 - ρ) ^ a *
        Option.elim' 0 (fun b => wordLaw hq ρ k L (b, twoUnitPow hq k ^ (a + 1) * p.2))
          (stepZMod q (k + L) a p.1)
    have hg_nn : ∀ a, 0 ≤ g a := fun a => (hrow a).nonneg fun S' => hf_nn (a, S')
    -- Upper bound: for every `N`, `∑_{S < N} h S ≤ wordLaw (L + 1) p`.
    have hupper : ∀ N : ℕ, ∑ S ∈ Finset.range N, h S ≤ wordLaw hq ρ k (L + 1) p := by
      intro N
      let tri : Finset (ℕ × ℕ) := (Finset.range N).sigma (fun S => Finset.range (S + 1)) |>.image
        (fun x => (x.2, x.1 - x.2))
      have htri_sum : ∑ S ∈ Finset.range N, h S = ∑ q' ∈ tri, f q' := by
        simp_rw [hh_eq]
        symm
        rw [Finset.sum_image]
        · rw [Finset.sum_sigma]
        · intro x₁ hx₁ x₂ hx₂ heq
          rcases Finset.mem_sigma.mp hx₁ with ⟨_, ha₁⟩
          rcases Finset.mem_sigma.mp hx₂ with ⟨_, ha₂⟩
          have h1 : x₁.2 = x₂.2 := congrArg Prod.fst heq
          have h2 : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Prod.snd heq
          have hle₁ : x₁.2 ≤ x₁.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
          have hle₂ : x₂.2 ≤ x₂.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
          exact Sigma.ext (by omega) (heq_of_eq h1)
      have htri_sub : tri ⊆ Finset.range N ×ˢ Finset.range N := by
        intro q' hq'
        rcases Finset.mem_image.mp hq' with ⟨⟨S, a⟩, hSa, rfl⟩
        rcases Finset.mem_sigma.mp hSa with ⟨hS, ha⟩
        have hSN : S < N := Finset.mem_range.mp hS
        have haS : a ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        dsimp only
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      calc
        ∑ S ∈ Finset.range N, h S = ∑ q' ∈ tri, f q' := htri_sum
        _ ≤ ∑ q' ∈ Finset.range N ×ˢ Finset.range N, f q' :=
            Finset.sum_le_sum_of_subset_of_nonneg htri_sub (fun q' _ _ => hf_nn q')
        _ = ∑ a ∈ Finset.range N, ∑ S' ∈ Finset.range N, f (a, S') := Finset.sum_product _ _ _
        _ ≤ ∑ a ∈ Finset.range N, g a :=
            Finset.sum_le_sum fun a _ =>
              (hrow a).summable.sum_le_tsum (Finset.range N) (fun S' _ => hf_nn (a, S')) |>.trans_eq
                (hrow a).tsum_eq
        _ ≤ wordLaw hq ρ k (L + 1) p :=
            houter.summable.sum_le_tsum (Finset.range N) (fun a _ => hg_nn a) |>.trans_eq houter.tsum_eq
    -- Lower bound: for every `ε > 0`, eventually `wordLaw (L + 1) p - ε < ∑_{S < N} h S`.
    rw [hasSum_iff_tendsto_nat_of_nonneg hh_nn, Metric.tendsto_atTop]
    intro ε hε
    have htend_g := (hasSum_iff_tendsto_nat_of_nonneg hg_nn _).mp houter
    obtain ⟨A, hA⟩ := (Metric.tendsto_atTop.mp htend_g) (ε / 2) (half_pos hε)
    have hsumA_gt : wordLaw hq ρ k (L + 1) p - ε / 2 < ∑ a ∈ Finset.range A, g a := by
      have hdist := hA A le_rfl
      rw [Real.dist_eq] at hdist
      have := abs_lt.mp hdist
      linarith
    -- For each `a < A`, pick `B a` so `∑_{S' < B a} f (a, S') > g a - ε / (2 * (A + 1))`.
    have hexB : ∀ a : ℕ, ∃ B : ℕ,
        g a - ε / (2 * ((A + 1 : ℕ) : ℝ)) < ∑ S' ∈ Finset.range B, f (a, S') := by
      intro a
      have htend_row := (hasSum_iff_tendsto_nat_of_nonneg (fun S' => hf_nn (a, S')) _).mp (hrow a)
      obtain ⟨B, hB⟩ := (Metric.tendsto_atTop.mp htend_row) (ε / (2 * ((A + 1 : ℕ) : ℝ))) (by positivity)
      refine ⟨B, ?_⟩
      have hdist := hB B le_rfl
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).1]
    choose B_of hB_of using hexB
    set B : ℕ := (Finset.range A).sup B_of
    refine ⟨A + B, fun N hN => ?_⟩
    have hrect_le : ∑ a ∈ Finset.range A, ∑ S' ∈ Finset.range B, f (a, S') ≤
        ∑ S ∈ Finset.range N, h S := by
      let tri : Finset (ℕ × ℕ) := (Finset.range N).sigma (fun S => Finset.range (S + 1)) |>.image
        (fun x => (x.2, x.1 - x.2))
      have htri_sum : ∑ S ∈ Finset.range N, h S = ∑ q' ∈ tri, f q' := by
        simp_rw [hh_eq]
        symm
        rw [Finset.sum_image]
        · rw [Finset.sum_sigma]
        · intro x₁ hx₁ x₂ hx₂ heq
          rcases Finset.mem_sigma.mp hx₁ with ⟨_, ha₁⟩
          rcases Finset.mem_sigma.mp hx₂ with ⟨_, ha₂⟩
          have h1 : x₁.2 = x₂.2 := congrArg Prod.fst heq
          have h2 : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Prod.snd heq
          have hle₁ : x₁.2 ≤ x₁.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
          have hle₂ : x₂.2 ≤ x₂.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
          exact Sigma.ext (by omega) (heq_of_eq h1)
      have hrect_sub : Finset.range A ×ˢ Finset.range B ⊆ tri := by
        intro ⟨a, S'⟩ hq'
        rcases Finset.mem_product.mp hq' with ⟨ha, hS'⟩
        have haA : a < A := Finset.mem_range.mp ha
        have hS'B : S' < B := Finset.mem_range.mp hS'
        refine Finset.mem_image.mpr ⟨⟨a + S', a⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_range.mpr (show a + S' < N by omega),
           Finset.mem_range.mpr (show a < a + S' + 1 by omega)⟩, ?_⟩
        simp
      rw [← Finset.sum_product, htri_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hrect_sub (fun q' _ _ => hf_nn q')
    have hrect_gt : wordLaw hq ρ k (L + 1) p - ε < ∑ a ∈ Finset.range A, ∑ S' ∈ Finset.range B, f (a, S') := by
      have hrow_ge : ∀ a ∈ Finset.range A,
          g a - ε / (2 * ((A + 1 : ℕ) : ℝ)) ≤ ∑ S' ∈ Finset.range B, f (a, S') := by
        intro a ha
        have hBa_le : B_of a ≤ B := Finset.le_sup (f := B_of) ha
        have hmono : ∑ S' ∈ Finset.range (B_of a), f (a, S') ≤ ∑ S' ∈ Finset.range B, f (a, S') :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hBa_le) (fun _ _ _ => hf_nn _)
        exact (hB_of a).le.trans hmono
      have hsum_ge := Finset.sum_le_sum hrow_ge
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
      have hA_le : (A : ℝ) * (ε / (2 * ((A + 1 : ℕ) : ℝ))) ≤ ε / 2 := by
        have hA1_pos : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos A)
        have hrat : (A : ℝ) / ((A + 1 : ℕ) : ℝ) ≤ 1 :=
          (div_le_one hA1_pos).mpr (by exact_mod_cast Nat.le_succ A)
        calc
          (A : ℝ) * (ε / (2 * ((A + 1 : ℕ) : ℝ))) = ((A : ℝ) / ((A + 1 : ℕ) : ℝ)) * (ε / 2) := by ring
          _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hrat (half_pos hε).le
          _ = ε / 2 := one_mul _
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hupper N]

/-! ### Negative-Binomial PMF, Moments, Sublinear Entropy, Chebyshev & Stirling-Free Binomial Rate -/

/-- Negative-binomial PMF `P(∑_{i < L} U_i = S) = choose (S + L - 1) (L - 1) * ρ^L * (1 - ρ)^S`
for `L ≥ 1` (and `1_{S = 0}` for `L = 0`). -/
noncomputable def negBinPMF (L : ℕ) (ρ : ℝ) (S : ℕ) : ℝ :=
  ρ ^ L * (1 - ρ) ^ S * ((fixedSumWords L S).card : ℝ)

lemma negBinPMF_nonneg (L : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (S : ℕ) :
    0 ≤ negBinPMF L ρ S := by
  unfold negBinPMF; positivity

lemma negBinPMF_eq_choose {L : ℕ} (hL : 1 ≤ L) (ρ : ℝ) (S : ℕ) :
    negBinPMF L ρ S = ρ ^ L * (1 - ρ) ^ S * (Nat.choose (S + L - 1) (L - 1) : ℝ) := by
  unfold negBinPMF; rw [card_fixedSumWords L hL S]

lemma hasSum_negBinPMF {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) :
    HasSum (negBinPMF L ρ) 1 := by
  -- Follows directly from summing `hasSum_fixedSumWordLaw` over `p : ZMod (q^(0+L)) × (ZMod (q^0))ˣ`!
  have h1 := hasSum_sum (s := (Finset.univ : Finset (ZMod (q ^ (0 + L)) × (ZMod (q ^ 0))ˣ)))
    (fun p _ => hasSum_fixedSumWordLaw hq hq3 hρ0 hρ1 0 L p)
  have hsum_L : ∑ p : ZMod (q ^ (0 + L)) × (ZMod (q ^ 0))ˣ, wordLaw hq ρ 0 L p = 1 := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (ZMod (q ^ (0 + L)) × (ZMod (q ^ 0))ˣ)))
      (t := (Finset.univ : Finset (ZMod (q ^ L))))
      (g := fun p => projZMod q (0 + L) L (Nat.le_add_left L 0) p.1)
      (f := wordLaw hq ρ 0 L) (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    simp_rw [sum_wordLaw_proj hq hq3 hρ0 hρ1 0 L]
    exact sum_piFinTilted hq hq3 hρ0 hρ1 L
  rw [hsum_L] at h1
  refine h1.congr_fun fun S => ?_
  exact (sum_fixedSumWordLaw hq ρ 0 L S).symm

/-- Exact binomial identity `S * choose (S + L - 1) (L - 1) = L * choose (S + L - 1) L` for `L ≥ 1`. -/
private lemma mul_choose_eq_mul_choose {L : ℕ} (hL : 1 ≤ L) (S : ℕ) :
    S * Nat.choose (S + L - 1) (L - 1) = L * Nat.choose (S + L - 1) L := by
  cases S with
  | zero =>
    simp only [zero_mul, zero_add]
    have hlt : L - 1 < L := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
  | succ S' =>
    have h1 := Nat.add_one_mul_choose_eq (S' + L) (L - 1)
    have hsub1 : S' + L + 1 = S' + 1 + L := by omega
    have hsub2 : L - 1 + 1 = L := by omega
    have hsub3 : S' + 1 + L - 1 = S' + L := by omega
    rw [hsub3]
    -- Use `Nat.choose_mul_succ_eq` / `Nat.succ_mul_choose_eq`!
    -- Specifically `(S' + L).choose L * L = (S' + L) * (S' + L - 1).choose (L - 1)` is wrong;
    -- use `n.choose k * (n - k) = n.choose (k + 1) * (k + 1)`:
    have hsym := Nat.choose_mul_succ_eq (S' + L) (L - 1)
    -- Wait: `(S'+L).choose (L-1) * (S' + L - (L - 1)) = (S'+L).choose L * L`!
    -- Let's check with `Nat.choose_succ_right_eq`:
    have hcr := Nat.choose_succ_right_eq (S' + L) (L - 1)
    rw [hsub2, show S' + L - (L - 1) = S' + 1 by omega] at hcr
    linarith

/-- Exact mean of `NegBin_0(L, ρ)`: `∑'_S S * negBinPMF L ρ S = L * (1 - ρ) / ρ`. -/
theorem hasSum_mul_negBinPMF {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {L : ℕ} (hL : 1 ≤ L) :
    HasSum (fun S : ℕ => (S : ℝ) * negBinPMF L ρ S) ((L : ℝ) * ((1 - ρ) / ρ)) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hbase : HasSum (negBinPMF (L + 1) ρ) 1 :=
    hasSum_negBinPMF (q := 3) (by decide) (by omega) hρ0 hρ1 (L + 1)
  have hscaled := hbase.mul_left ((L : ℝ) * ((1 - ρ) / ρ))
  rw [mul_one] at hscaled
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine hscaled.congr_fun fun S' => ?_
  rw [negBinPMF_eq_choose hL, negBinPMF_eq_choose (by omega : 1 ≤ L + 1)]
  have hmul : ((S' + 1 : ℕ) : ℝ) * (Nat.choose ((S' + 1) + L - 1) (L - 1) : ℝ) =
      (L : ℝ) * (Nat.choose ((S' + 1) + L - 1) L : ℝ) := by
    exact_mod_cast mul_choose_eq_mul_choose hL (S' + 1)
  have hidx : (S' + 1) + L - 1 = S' + (L + 1) - 1 := by omega
  have hidx2 : L + 1 - 1 = L := by omega
  rw [hidx] at hmul ⊢
  rw [hidx2]
  rw [pow_succ ρ L, pow_succ (1 - ρ) S']
  have h1 : ((S' + 1 : ℕ) : ℝ) * (ρ ^ L * ((1 - ρ) ^ S' * (1 - ρ)) * (Nat.choose (S' + (L + 1) - 1) (L - 1) : ℝ)) =
      ρ ^ L * ((1 - ρ) ^ S' * (1 - ρ)) * (((S' + 1 : ℕ) : ℝ) * (Nat.choose (S' + (L + 1) - 1) (L - 1) : ℝ)) := by
    ring
  rw [h1, hmul]
  field_simp [hρ0.ne']

/-- Exact second factorial moment `∑'_S S*(S-1) * negBinPMF L ρ S = L*(L+1)*((1-ρ)/ρ)^2`. -/
theorem hasSum_factorial2_negBinPMF {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {L : ℕ} (hL : 1 ≤ L) :
    HasSum (fun S : ℕ => (S : ℝ) * ((S : ℝ) - 1) * negBinPMF L ρ S)
      ((L : ℝ) * ((L : ℝ) + 1) * ((1 - ρ) / ρ) ^ 2) := by
  have hbase : HasSum (negBinPMF (L + 2) ρ) 1 :=
    hasSum_negBinPMF (q := 3) (by decide) (by omega) hρ0 hρ1 (L + 2)
  have hscaled := hbase.mul_left ((L : ℝ) * ((L : ℝ) + 1) * ((1 - ρ) / ρ) ^ 2)
  rw [mul_one] at hscaled
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) * negBinPMF L ρ i = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  rw [h01, sub_zero]
  refine hscaled.congr_fun fun S' => ?_
  rw [negBinPMF_eq_choose hL, negBinPMF_eq_choose (by omega : 1 ≤ L + 2)]
  have h1 := mul_choose_eq_mul_choose hL (S' + 2)
  have h2 := mul_choose_eq_mul_choose (L := L + 1) (by omega) (S' + 1)
  have hidx1 : (S' + 2) + L - 1 = S' + L + 1 := by omega
  have hidx2 : (S' + 1) + (L + 1) - 1 = S' + L + 1 := by omega
  have hidx3 : S' + (L + 2) - 1 = S' + L + 1 := by omega
  rw [hidx1] at h1
  rw [hidx2, show L + 1 - 1 = L by omega] at h2
  have hcomb : (S' + 2) * (S' + 1) * Nat.choose (S' + L + 1) (L - 1) =
      L * (L + 1) * Nat.choose (S' + L + 1) (L + 1) := by
    calc
      (S' + 2) * (S' + 1) * Nat.choose (S' + L + 1) (L - 1)
        = (S' + 1) * ((S' + 2) * Nat.choose (S' + L + 1) (L - 1)) := by ring
      _ = (S' + 1) * (L * Nat.choose (S' + L + 1) L) := by rw [h1]
      _ = L * ((S' + 1) * Nat.choose (S' + L + 1) L) := by ring
      _ = L * ((L + 1) * Nat.choose (S' + L + 1) (L + 1)) := by rw [h2]
      _ = L * (L + 1) * Nat.choose (S' + L + 1) (L + 1) := by ring
  have hcomb_r : ((S' + 2 : ℕ) : ℝ) * (((S' + 2 : ℕ) : ℝ) - 1) * (Nat.choose (S' + L + 1) (L - 1) : ℝ) =
      (L : ℝ) * ((L : ℝ) + 1) * (Nat.choose (S' + L + 1) (L + 1) : ℝ) := by
    have hcast : (((S' + 2) * (S' + 1) * Nat.choose (S' + L + 1) (L - 1) : ℕ) : ℝ) =
        ((L * (L + 1) * Nat.choose (S' + L + 1) (L + 1) : ℕ) : ℝ) := by exact_mod_cast hcomb
    push_cast at hcast ⊢
    linarith
  rw [hidx1, hidx3, show L + 2 - 1 = L + 1 by omega]
  rw [show ρ ^ (L + 2) = ρ ^ L * ρ ^ 2 by ring,
    show (1 - ρ) ^ (S' + 2) = (1 - ρ) ^ S' * (1 - ρ) ^ 2 by ring]
  have hrhs : ((S' + 2 : ℕ) : ℝ) * (((S' + 2 : ℕ) : ℝ) - 1) *
      (ρ ^ L * ((1 - ρ) ^ S' * (1 - ρ) ^ 2) * (Nat.choose (S' + L + 1) (L - 1) : ℝ)) =
      ρ ^ L * ((1 - ρ) ^ S' * (1 - ρ) ^ 2) *
        (((S' + 2 : ℕ) : ℝ) * (((S' + 2 : ℕ) : ℝ) - 1) * (Nat.choose (S' + L + 1) (L - 1) : ℝ)) := by
    ring
  rw [hrhs, hcomb_r]
  field_simp [hρ0.ne']

/-- Exact variance of `NegBin_0(L, ρ)`: `∑'_S (S - μ L)^2 * negBinPMF L ρ S = L * (1 - ρ) / ρ^2`. -/
theorem hasSum_var_negBinPMF {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {L : ℕ} (hL : 1 ≤ L) :
    HasSum (fun S : ℕ => ((S : ℝ) - (L : ℝ) * ((1 - ρ) / ρ)) ^ 2 * negBinPMF L ρ S)
      ((L : ℝ) * (1 - ρ) / ρ ^ 2) := by
  set μ : ℝ := (1 - ρ) / ρ
  have h0 : HasSum (negBinPMF L ρ) 1 :=
    hasSum_negBinPMF (q := 3) (by decide) (by omega) hρ0 hρ1 L
  have h1 := hasSum_mul_negBinPMF hρ0 hρ1 hL
  have h2 := hasSum_factorial2_negBinPMF hρ0 hρ1 hL
  have hcomb := (h2.add (h1.mul_left (1 - 2 * ((L : ℝ) * μ)))).add (h0.mul_left (((L : ℝ) * μ) ^ 2))
  have hval : (L : ℝ) * ((L : ℝ) + 1) * μ ^ 2 + (1 - 2 * ((L : ℝ) * μ)) * ((L : ℝ) * μ) +
      ((L : ℝ) * μ) ^ 2 * 1 = (L : ℝ) * (1 - ρ) / ρ ^ 2 := by
    dsimp only [μ]
    field_simp [hρ0.ne']; ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun S => ?_
  ring

/-- **Chebyshev Typicality on `|S - μ L| ≤ ε L` (`negBinProb_typical_ge`):**
For every `ρ ∈ (0, 1)`, `ε > 0`, `L ≥ 1`, and cutoff `S_max ≥ (μ + ε) * L`:
`1 - (1 - ρ) / (ρ^2 * ε^2 * L) ≤ ∑_{S ≤ S_max, |S - μ L| ≤ ε L} negBinPMF L ρ S`. -/
theorem negBinProb_typical_ge {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    {L S_max : ℕ} (hL : 1 ≤ L) (hSmax : (L : ℝ) * ((1 - ρ) / ρ) + ε * (L : ℝ) ≤ (S_max : ℝ)) :
    1 - (1 - ρ) / (ρ ^ 2 * ε ^ 2 * (L : ℝ)) ≤
      ∑ S ∈ (Finset.range (S_max + 1)).filter (fun S : ℕ => |(S : ℝ) - (L : ℝ) * ((1 - ρ) / ρ)| ≤ ε * (L : ℝ)),
        negBinPMF L ρ S := by
  set μ : ℝ := (1 - ρ) / ρ
  set typ : Finset ℕ :=
    (Finset.range (S_max + 1)).filter (fun S : ℕ => |(S : ℝ) - (L : ℝ) * μ| ≤ ε * (L : ℝ))
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h0 : HasSum (negBinPMF L ρ) 1 :=
    hasSum_negBinPMF (q := 3) (by decide) (by omega) hρ0 hρ1 L
  have hvar := hasSum_var_negBinPMF hρ0 hρ1 hL
  -- Every `S ∉ typ` satisfies `ε * L < |S - μ L|`, hence `(ε * L)^2 * P(S) ≤ (S - μ L)^2 * P(S)`.
  have hout : ∀ S : ℕ, S ∉ typ →
      (ε * (L : ℝ)) ^ 2 * negBinPMF L ρ S ≤ ((S : ℝ) - (L : ℝ) * μ) ^ 2 * negBinPMF L ρ S := by
    intro S hS
    have hgt : ε * (L : ℝ) < |(S : ℝ) - (L : ℝ) * μ| := by
      by_contra hle
      push Not at hle
      have hle_Smax : (S : ℝ) ≤ (S_max : ℝ) := by
        have habs := abs_le.mp hle
        linarith
      have hS_range : S ∈ Finset.range (S_max + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (by exact_mod_cast hle_Smax))
      exact hS (Finset.mem_filter.mpr ⟨hS_range, hle⟩)
    have hsq : (ε * (L : ℝ)) ^ 2 ≤ ((S : ℝ) - (L : ℝ) * μ) ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg hε.le hL_pos.le) hgt.le 2
      simpa [sq_abs] using this
    exact mul_le_mul_of_nonneg_right hsq (negBinPMF_nonneg L hρ0 hρ1 S)
  -- Compare `∑'_S (if S ∈ typ then 0 else (ε L)^2 * P(S))` with `Var`.
  let bad : ℕ → ℝ := fun S => if S ∈ typ then 0 else negBinPMF L ρ S
  have hbad_sum : HasSum bad (1 - ∑ S ∈ typ, negBinPMF L ρ S) := by
    have hfin : HasSum (fun S => if S ∈ typ then negBinPMF L ρ S else 0) (∑ S ∈ typ, negBinPMF L ρ S) := by
      have h := hasSum_sum (s := typ) (f := fun S₀ S => if S = S₀ then negBinPMF L ρ S₀ else 0)
        (fun S₀ _ => hasSum_single S₀ (fun S hne => by simp [hne]))
      simp only [↓reduceIte] at h
      refine h.congr_fun fun S => ?_
      exact (Finset.sum_ite_eq typ S (fun S₀ => negBinPMF L ρ S₀)).symm
    have hsub := h0.sub hfin
    refine hsub.congr_fun fun S => ?_
    dsimp only [bad]; split_ifs <;> ring
  have hbad_le : (ε * (L : ℝ)) ^ 2 * (1 - ∑ S ∈ typ, negBinPMF L ρ S) ≤ (L : ℝ) * (1 - ρ) / ρ ^ 2 := by
    have h1 := hbad_sum.mul_left ((ε * (L : ℝ)) ^ 2)
    refine hasSum_le (fun S => ?_) h1 hvar
    dsimp only [bad]
    split_ifs with hS
    · rw [mul_zero]; exact mul_nonneg (sq_nonneg _) (negBinPMF_nonneg L hρ0 hρ1 S)
    · exact hout S hS
  have heL_pos : 0 < (ε * (L : ℝ)) ^ 2 := sq_pos_of_pos (mul_pos hε hL_pos)
  have hdiv : 1 - ∑ S ∈ typ, negBinPMF L ρ S ≤ (1 - ρ) / (ρ ^ 2 * ε ^ 2 * (L : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : (ε * (L : ℝ)) ^ 2 * (1 - ∑ S ∈ typ, negBinPMF L ρ S) * ρ ^ 2 ≤ (L : ℝ) * (1 - ρ) := by
      have := mul_le_mul_of_nonneg_right hbad_le (sq_nonneg ρ)
      rwa [div_mul_cancel₀ _ (sq_pos_of_pos hρ0).ne'] at this
    nlinarith [hL_pos]
  linarith

/-- Negative-binomial sum entropy `H(NegBin_0(L, ρ)) = -∑'_S P_L(S) log P_L(S)` satisfies the
sublinear upper bound `H(NegBin_0(L, ρ)) ≤ log(L * (1 - ρ) / ρ + 1) + 1 = O(log L) = o(L)`. -/
noncomputable def negBinEntropy (L : ℕ) (ρ : ℝ) : ℝ :=
  ∑' S : ℕ, -(negBinPMF L ρ S * Real.log (negBinPMF L ρ S))

theorem negBinEntropy_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {L : ℕ} (hL : 1 ≤ L) :
    negBinEntropy L ρ ≤ Real.log ((L : ℝ) * ((1 - ρ) / ρ) + 1) + 1 := by
  set M : ℝ := (L : ℝ) * ((1 - ρ) / ρ)
  have hM_pos : 0 < M := mul_pos (Nat.cast_pos.mpr (by omega)) (div_pos (by linarith) hρ0)
  set p : ℝ := (M + 1)⁻¹
  have hp0 : 0 < p := inv_pos.mpr (by linarith)
  have hp1 : p < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1p0 : 0 < 1 - p := by linarith
  let q_geom : ℕ → ℝ := fun S => p * (1 - p) ^ S
  have hq_pos : ∀ S, 0 < q_geom S := fun S => mul_pos hp0 (pow_pos h1p0 S)
  have hq_sum : HasSum q_geom 1 := by
    have h := (hasSum_geometric_of_lt_one h1p0.le (by linarith)).mul_left p
    have hval : p * (1 - (1 - p))⁻¹ = 1 := by
      have : 1 - (1 - p) = p := by ring
      rw [this, mul_inv_cancel₀ hp0.ne']
    rwa [hval] at h
  have hP_sum : HasSum (negBinPMF L ρ) 1 :=
    hasSum_negBinPMF (q := 3) (by decide) (by omega) hρ0 hρ1 L
  have hS_sum : HasSum (fun S : ℕ => (S : ℝ) * negBinPMF L ρ S) M :=
    hasSum_mul_negBinPMF hρ0 hρ1 hL
  -- Pointwise Gibbs bound: `-P(S) log P(S) ≤ -P(S) log q_geom(S) + q_geom(S) - P(S)`.
  have hpt : ∀ S : ℕ,
      -(negBinPMF L ρ S * Real.log (negBinPMF L ρ S)) ≤
        (-Real.log p) * negBinPMF L ρ S + (-Real.log (1 - p)) * ((S : ℝ) * negBinPMF L ρ S) +
          q_geom S - negBinPMF L ρ S := by
    intro S
    have hP_nn := negBinPMF_nonneg L hρ0 hρ1 S
    have hlogq : Real.log (q_geom S) = Real.log p + (S : ℝ) * Real.log (1 - p) := by
      dsimp only [q_geom]
      rw [Real.log_mul hp0.ne' (pow_pos h1p0 S).ne', Real.log_pow]
    by_cases hP0 : negBinPMF L ρ S = 0
    · simp only [hP0, mul_zero, zero_mul, neg_zero, add_zero, sub_zero, zero_add]
      exact (hq_pos S).le
    · have hP_pos : 0 < negBinPMF L ρ S := lt_of_le_of_ne hP_nn (Ne.symm hP0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos S) hP_pos)
      rw [Real.log_div (hq_pos S).ne' hP_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hP_pos.le
      have hrhs : negBinPMF L ρ S * (q_geom S / negBinPMF L ρ S - 1) = q_geom S - negBinPMF L ρ S := by
        field_simp [hP_pos.ne']
      rw [hrhs, hlogq] at hmul
      linarith
  have hterm_nn : ∀ S : ℕ, 0 ≤ -(negBinPMF L ρ S * Real.log (negBinPMF L ρ S)) := by
    intro S
    have hP_nn := negBinPMF_nonneg L hρ0 hρ1 S
    have hP_le1 : negBinPMF L ρ S ≤ 1 := by
      have hle := hP_sum.summable.le_tsum S (fun k _ => negBinPMF_nonneg L hρ0 hρ1 k)
      rwa [hP_sum.tsum_eq] at hle
    rw [neg_nonneg]
    by_cases h0 : negBinPMF L ρ S = 0
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos hP_nn (Real.log_nonpos hP_nn hP_le1)
  have hrhs_hasSum : HasSum (fun S : ℕ =>
      (-Real.log p) * negBinPMF L ρ S + (-Real.log (1 - p)) * ((S : ℝ) * negBinPMF L ρ S) +
        q_geom S - negBinPMF L ρ S)
      ((-Real.log p) * 1 + (-Real.log (1 - p)) * M + 1 - 1) :=
    (((hP_sum.mul_left (-Real.log p)).add (hS_sum.mul_left (-Real.log (1 - p)))).add hq_sum).sub hP_sum
  have hsumm_lhs : Summable (fun S : ℕ => -(negBinPMF L ρ S * Real.log (negBinPMF L ρ S))) :=
    hrhs_hasSum.summable.of_nonneg_of_le hterm_nn hpt
  have hle_tsum : negBinEntropy L ρ ≤ (-Real.log p) * 1 + (-Real.log (1 - p)) * M + 1 - 1 := by
    unfold negBinEntropy
    rw [← hrhs_hasSum.tsum_eq]
    exact hsumm_lhs.tsum_le_tsum hpt hrhs_hasSum.summable
  have hlogp : -Real.log p = Real.log (M + 1) := by
    dsimp only [p]; rw [Real.log_inv, neg_neg]
  have hlog1p : -Real.log (1 - p) * M ≤ 1 := by
    have h1peq : 1 - p = M / (M + 1) := by dsimp only [p]; field_simp [(by linarith : M + 1 ≠ 0)]; ring
    rw [h1peq, ← Real.log_inv, inv_div]
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < M + 1) hM_pos)
    have hsub : (M + 1) / M - 1 = 1 / M := by field_simp [hM_pos.ne']; ring
    rw [hsub] at hlog_le
    have := mul_le_mul_of_nonneg_right hlog_le hM_pos.le
    rwa [one_div_mul_cancel hM_pos.ne'] at this
  linarith

/-- **Stirling-Free Exact Two-Sided Binomial Entropy Bound (`abs_log_choose_sub_binaryEntropy_le`):**
For all `L ≥ 2` and `S ≥ 1`, letting `N = S + L - 1` and `p = (L - 1) / N`:
`N * binaryEntropy p - log (S + L) ≤ log (choose N (L - 1)) ≤ N * binaryEntropy p`. -/
theorem log_choose_bounds_stirling_free {L S : ℕ} (hL : 2 ≤ L) (hS : 1 ≤ S) :
    let N : ℕ := S + L - 1
    let p : ℝ := ((L - 1 : ℕ) : ℝ) / (N : ℝ)
    (N : ℝ) * binaryEntropy p - Real.log ((S + L : ℕ) : ℝ) ≤ Real.log (Nat.choose N (L - 1) : ℝ) ∧
    Real.log (Nat.choose N (L - 1) : ℝ) ≤ (N : ℝ) * binaryEntropy p := by
  intro N p
  set k : ℕ := L - 1
  have hk_pos : 0 < k := by omega
  have hN_eq : N = S + k := by omega
  have hN_pos : 0 < N := by omega
  have hk_lt_N : k < N := by omega
  have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hS_r : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 < p := div_pos hk_r hN_r
  have h1p_eq : 1 - p = (S : ℝ) / (N : ℝ) := by
    dsimp only [p]
    have hcast : (N : ℝ) = (S : ℝ) + (k : ℝ) := by exact_mod_cast hN_eq
    field_simp [hN_r.ne']; linarith
  have hp1 : p < 1 := by linarith [div_pos hS_r hN_r]
  have h1p0 : 0 < 1 - p := by linarith
  let T : ℕ → ℝ := fun j => (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j)
  have hT_nn : ∀ j, 0 ≤ T j := fun j => by dsimp only [T]; positivity
  have hsum_T : ∑ j ∈ Finset.range (N + 1), T j = 1 := by
    have hbin := add_pow p (1 - p) N
    rw [add_sub_cancel, one_pow] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [T]; ring
  have hTk_pos : 0 < T k := by
    dsimp only [T]
    have hc : 0 < Nat.choose N k := Nat.choose_pos hk_lt_N.le
    positivity
  -- Exact identity: `log (T k) = log (choose N k) - N * binaryEntropy p`.
  have hlog_Tk : Real.log (T k) = Real.log (Nat.choose N k : ℝ) - (N : ℝ) * binaryEntropy p := by
    dsimp only [T]
    have hc_pos : (0 : ℝ) < (Nat.choose N k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk_lt_N.le)
    rw [Real.log_mul (mul_pos hc_pos (pow_pos hp0 k)).ne' (pow_pos h1p0 (N - k)).ne',
      Real.log_mul hc_pos.ne' (pow_pos hp0 k).ne', Real.log_pow, Real.log_pow]
    unfold binaryEntropy
    have hNk : ((N - k : ℕ) : ℝ) = (N : ℝ) * (1 - p) := by
      rw [h1p_eq, mul_div_cancel₀ _ hN_r.ne']
      exact_mod_cast (show N - k = S by omega)
    have hk_eq : (k : ℝ) = (N : ℝ) * p := by dsimp only [p, k]; field_simp [hN_r.ne']
    rw [hNk, hk_eq]; ring
  -- Upper bound: `T k ≤ ∑_{j ≤ N} T j = 1`, hence `log (T k) ≤ 0`.
  have hupper : Real.log (Nat.choose N k : ℝ) ≤ (N : ℝ) * binaryEntropy p := by
    have hle1 : T k ≤ 1 := by
      rw [← hsum_T]
      exact Finset.single_le_sum (fun j _ => hT_nn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_lt_N.le))
    have hlog0 : Real.log (T k) ≤ 0 := Real.log_nonpos hTk_pos.le hle1
    linarith
  -- Lower bound: `T k` maximizes `T j` over `j ≤ N`, hence `1 = ∑_{j ≤ N} T j ≤ (N + 1) * T k`.
  have hstep_le : ∀ j < k, T j ≤ T (j + 1) := by
    intro j hj
    have hjN : j < N := lt_trans hj hk_lt_N
    have hchoose : ((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ) =
        ((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ) := by
      have hnat : (j + 1) * Nat.choose N (j + 1) = (N - j) * Nat.choose N j := by
        have h' := Nat.choose_succ_right_eq N j
        linarith
      exact_mod_cast hnat
    have hpow1 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hpow2 : (1 - p) ^ (N - j) = (1 - p) ^ (N - (j + 1)) * (1 - p) := by
      rw [← pow_succ]; congr 1; omega
    have hratio : (1 - p) * ((j + 1 : ℕ) : ℝ) ≤ p * ((N - j : ℕ) : ℝ) := by
      rw [h1p_eq]; dsimp only [p]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN_r]
      have hcast : (S : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) * ((N - j : ℕ) : ℝ) := by
        have hnat : S * (j + 1) ≤ k * (N - j) := by
          have hSN : S + k = N := hN_eq.symm
          have hNj : (N - j) + j = N := Nat.sub_add_cancel hjN.le
          nlinarith
        exact_mod_cast hnat
      exact hcast
    have hmul_j : ((j + 1 : ℕ) : ℝ) * T j ≤ ((j + 1 : ℕ) : ℝ) * T (j + 1) := by
      dsimp only [T]
      rw [hpow1, hpow2]
      calc
        ((j + 1 : ℕ) : ℝ) * ((Nat.choose N j : ℝ) * p ^ j * ((1 - p) ^ (N - (j + 1)) * (1 - p)))
          = ((Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) * ((1 - p) * ((j + 1 : ℕ) : ℝ)) := by ring
        _ ≤ ((Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) * (p * ((N - j : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = (((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ)) * (p ^ j * p * (1 - p) ^ (N - (j + 1))) := by ring
        _ = (((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ)) * (p ^ j * p * (1 - p) ^ (N - (j + 1))) := by
            rw [hchoose]
        _ = ((j + 1 : ℕ) : ℝ) * ((Nat.choose N (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1))) := by ring
    exact le_of_mul_le_mul_left hmul_j (by positivity)
  have hstep_ge : ∀ j, k ≤ j → j < N → T (j + 1) ≤ T j := by
    intro j hkj hjN
    have hchoose : ((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ) =
        ((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ) := by
      have hnat : (j + 1) * Nat.choose N (j + 1) = (N - j) * Nat.choose N j := by
        have h' := Nat.choose_succ_right_eq N j
        linarith
      exact_mod_cast hnat
    have hpow1 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hpow2 : (1 - p) ^ (N - j) = (1 - p) ^ (N - (j + 1)) * (1 - p) := by
      rw [← pow_succ]; congr 1; omega
    have hratio : p * ((N - j : ℕ) : ℝ) ≤ (1 - p) * ((j + 1 : ℕ) : ℝ) := by
      rw [h1p_eq]; dsimp only [p]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN_r]
      have hnat : k * (N - j) ≤ S * (j + 1) := by
        have hSN : S + k = N := hN_eq.symm
        have hNj : (N - j) + j = N := Nat.sub_add_cancel hjN.le
        nlinarith
      exact_mod_cast hnat
    have hmul_j : ((j + 1 : ℕ) : ℝ) * T (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * T j := by
      dsimp only [T]
      rw [hpow1, hpow2]
      calc
        ((j + 1 : ℕ) : ℝ) * ((Nat.choose N (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1)))
          = (((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ)) * (p ^ j * p * (1 - p) ^ (N - (j + 1))) := by ring
        _ = (((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ)) * (p ^ j * p * (1 - p) ^ (N - (j + 1))) := by
            rw [hchoose]
        _ = ((Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) * (p * ((N - j : ℕ) : ℝ)) := by ring
        _ ≤ ((Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) * ((1 - p) * ((j + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = ((j + 1 : ℕ) : ℝ) * ((Nat.choose N j : ℝ) * p ^ j * ((1 - p) ^ (N - (j + 1)) * (1 - p))) := by ring
    exact le_of_mul_le_mul_left hmul_j (by positivity)
  have hT_le_Tk : ∀ j ≤ N, T j ≤ T k := by
    intro j hjN
    rcases le_total j k with hjk | hkj
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
      rw [hd]
      have hinc : ∀ m ≤ d, T j ≤ T (j + m) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          exact (ihm (by omega)).trans (hstep_le (j + m) (by omega))
      exact hinc d le_rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      induction d with
      | zero => simp
      | succ d ih =>
        exact (hstep_ge (k + d) (by omega) (by omega)).trans (ih (by omega) (by omega))
  have h1_le : 1 ≤ ((S + L : ℕ) : ℝ) * T k := by
    have hsum_le : ∑ j ∈ Finset.range (N + 1), T j ≤ ((N + 1 : ℕ) : ℝ) * T k := by
      calc
        ∑ j ∈ Finset.range (N + 1), T j
          ≤ ∑ _j ∈ Finset.range (N + 1), T k :=
              Finset.sum_le_sum fun j hj => hT_le_Tk j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        _ = ((N + 1 : ℕ) : ℝ) * T k := by simp
    rw [hsum_T, show N + 1 = S + L by omega] at hsum_le
    exact hsum_le
  have hSL_pos : (0 : ℝ) < ((S + L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge : 0 ≤ Real.log ((S + L : ℕ) : ℝ) + Real.log (T k) := by
    rw [← Real.log_mul hSL_pos.ne' hTk_pos.ne']
    exact Real.log_nonneg h1_le
  exact ⟨by linarith, hupper⟩

/-- **Uniform Binomial Entropy Rate (`exists_binomial_entropy_rate_uniform`):**
For every `ρ ∈ (0, 1)` and `η > 0`, there exist `ε ∈ (0, min 1 (μ / 2)]` and `L₀ ≥ 2` such that
for all `L ≥ L₀` and all `S : ℕ` with `|S - μ L| ≤ ε L` (where `μ = (1 - ρ) / ρ`),
`|(1 / L) * log (choose (S + L - 1) (L - 1)) - geomEntropy ρ| ≤ η`. -/
theorem exists_binomial_entropy_rate_uniform {ρ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 < η) :
    ∃ (ε : ℝ) (L₀ : ℕ), 0 < ε ∧ ε ≤ 1 ∧ ε ≤ ((1 - ρ) / ρ) / 2 ∧ 2 ≤ L₀ ∧
      ∀ (L S : ℕ), L₀ ≤ L → |(S : ℝ) - (L : ℝ) * ((1 - ρ) / ρ)| ≤ ε * (L : ℝ) →
        |(Real.log (Nat.choose (S + L - 1) (L - 1) : ℝ)) / (L : ℝ) - geomEntropy ρ| ≤ η := by
  set μ : ℝ := (1 - ρ) / ρ
  have hμ_pos : 0 < μ := div_pos (by linarith) hρ0
  -- Define `g(a, b) = (a + b) * binaryEntropy (b / (a + b))` which is continuous at `(μ, 1)` with value `geomEntropy ρ`.
  let g : ℝ × ℝ → ℝ := fun p => (p.1 + p.2) * binaryEntropy (p.2 / (p.1 + p.2))
  have hg_val : g (μ, 1) = geomEntropy ρ := by
    dsimp only [g, μ]
    have hsum : (1 - ρ) / ρ + 1 = 1 / ρ := by field_simp [hρ0.ne']; ring
    have hdiv : (1 : ℝ) / (1 / ρ) = ρ := by field_simp [hρ0.ne']
    rw [hsum, hdiv, one_div, inv_mul_eq_iff_eq_mul₀ hρ0.ne', rho_mul_geomEntropy hρ0.ne']
  have hg_cont : ContinuousAt g (μ, 1) := by
    have hsum_ne : μ + 1 ≠ 0 := by linarith
    have hdiv_val : (1 : ℝ) / (μ + 1) = ρ := by
      dsimp only [μ]; field_simp [hρ0.ne']; ring
    have hbin_cont : ContinuousAt binaryEntropy ((fun p : ℝ × ℝ => p.2 / (p.1 + p.2)) (μ, 1)) := by
      dsimp only
      rw [hdiv_val]; exact (hasDerivAt_binaryEntropy hρ0 hρ1).continuousAt
    have h1 : ContinuousAt (fun p : ℝ × ℝ => p.1 + p.2) (μ, 1) :=
      continuousAt_fst.add continuousAt_snd
    have h2 : ContinuousAt (fun p : ℝ × ℝ => p.2 / (p.1 + p.2)) (μ, 1) :=
      continuousAt_snd.div h1 hsum_ne
    have hcomp : ContinuousAt (fun p : ℝ × ℝ => binaryEntropy (p.2 / (p.1 + p.2))) (μ, 1) :=
      ContinuousAt.comp (g := binaryEntropy) (f := fun p : ℝ × ℝ => p.2 / (p.1 + p.2)) hbin_cont h2
    exact h1.mul hcomp
  rw [Metric.continuousAt_iff] at hg_cont
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hg_cont (η / 2) (half_pos hη)
  set ε : ℝ := min (δ / 2) (min 1 (μ / 2))
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (lt_min one_pos (half_pos hμ_pos))
  have hε1 : ε ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hεμ : ε ≤ μ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  -- Find `L₁` so that `log ((μ + 2) * L) / L ≤ η / 2` for `L ≥ L₁`.
  have hlog_tend : Filter.Tendsto (fun L : ℕ => Real.log ((μ + 2) * (L : ℝ)) / (L : ℝ)) Filter.atTop (nhds 0) := by
    have hlog_div : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp := (hlog_div.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : (0 : ℝ) < μ + 2))).mul_const (μ + 2)
    rw [zero_mul] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    dsimp only [Function.comp_apply]
    field_simp [(by linarith : μ + 2 ≠ 0), hL_pos.ne']
  obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp hlog_tend) (η / 2) (half_pos hη)
  obtain ⟨L₂, hL₂⟩ := exists_nat_gt (max (2 / μ) (2 / δ))
  set L₀ : ℕ := max 2 (max L₁ L₂)
  refine ⟨ε, L₀, hε_pos, hε1, hεμ, le_max_left _ _, fun L S hL hS_typ => ?_⟩
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_gt2μ : 2 / μ < (L : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hL₂ (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL))
  have hL_gt2δ : 2 / δ < (L : ℝ) := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hL₂ (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL))
  have hS_pos_r : (1 : ℝ) ≤ (S : ℝ) := by
    have habs := abs_le.mp hS_typ
    have h1 : (μ / 2) * (L : ℝ) ≤ (S : ℝ) := by nlinarith
    have h2 : 1 < (μ / 2) * (L : ℝ) := by
      have := (div_lt_iff₀ hμ_pos).mp hL_gt2μ
      linarith
    linarith
  have hS1 : 1 ≤ S := by exact_mod_cast hS_pos_r
  have hbounds := log_choose_bounds_stirling_free hL2 hS1
  dsimp only at hbounds
  -- Check `g (S / L, (L - 1) / L)` is within `η / 2` of `geomEntropy ρ`.
  have hdist_p : dist ((S : ℝ) / (L : ℝ), ((L - 1 : ℕ) : ℝ) / (L : ℝ)) (μ, 1) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq]
      have h1 : (S : ℝ) / (L : ℝ) - μ = ((S : ℝ) - (L : ℝ) * μ) / (L : ℝ) := by field_simp [hL_pos.ne']
      rw [h1, abs_div, abs_of_pos hL_pos, div_lt_iff₀ hL_pos]
      exact lt_of_le_of_lt hS_typ (mul_lt_mul_of_pos_right hεδ hL_pos)
    · rw [Real.dist_eq]
      have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        have h1 : 1 ≤ L := by omega
        exact_mod_cast Nat.cast_sub (R := ℝ) h1
      rw [hcast]
      have h1 : ((L : ℝ) - 1) / (L : ℝ) - 1 = -(1 / (L : ℝ)) := by field_simp [hL_pos.ne']; ring
      rw [h1, abs_neg, abs_of_pos (div_pos one_pos hL_pos), div_lt_iff₀ hL_pos]
      have := (div_lt_iff₀ hδ_pos).mp hL_gt2δ
      linarith
  have hg_close : |g ((S : ℝ) / (L : ℝ), ((L - 1 : ℕ) : ℝ) / (L : ℝ)) - geomEntropy ρ| < η / 2 := by
    rw [← hg_val, ← Real.dist_eq]
    exact hδ_ball hdist_p
  -- Relate `((S + L - 1) : ℝ) * binaryEntropy ((L - 1) / (S + L - 1)) / L` to `g (S / L, (L - 1) / L)`.
  have hg_eq : ((S + L - 1 : ℕ) : ℝ) * binaryEntropy (((L - 1 : ℕ) : ℝ) / ((S + L - 1 : ℕ) : ℝ)) / (L : ℝ) =
      g ((S : ℝ) / (L : ℝ), ((L - 1 : ℕ) : ℝ) / (L : ℝ)) := by
    dsimp only [g]
    have hsum_N : ((S + L - 1 : ℕ) : ℝ) = (S : ℝ) + ((L - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show S + L - 1 = S + (L - 1) by omega)
    have hsum_div : (S : ℝ) / (L : ℝ) + ((L - 1 : ℕ) : ℝ) / (L : ℝ) = ((S + L - 1 : ℕ) : ℝ) / (L : ℝ) := by
      rw [← add_div, ← hsum_N]
    rw [hsum_div, div_div_div_cancel_right₀ hL_pos.ne']
    ring
  -- Bound `log (S + L) / L ≤ η / 2`.
  have hlog_SL : Real.log ((S + L : ℕ) : ℝ) / (L : ℝ) ≤ η / 2 := by
    have hSL_le : ((S + L : ℕ) : ℝ) ≤ (μ + 2) * (L : ℝ) := by
      have habs := abs_le.mp hS_typ
      push_cast; nlinarith
    have hSL_pos : (0 : ℝ) < ((S + L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : Real.log ((S + L : ℕ) : ℝ) / (L : ℝ) ≤ Real.log ((μ + 2) * (L : ℝ)) / (L : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log hSL_pos hSL_le) hL_pos.le
    have h2 := hL₁ L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
    rw [Real.dist_eq, sub_zero] at h2
    have h3 : Real.log ((μ + 2) * (L : ℝ)) / (L : ℝ) ≤ η / 2 := le_trans (le_abs_self _) h2.le
    exact h1.trans h3
  have hlo : g ((S : ℝ) / (L : ℝ), ((L - 1 : ℕ) : ℝ) / (L : ℝ)) - Real.log ((S + L : ℕ) : ℝ) / (L : ℝ) ≤
      Real.log (Nat.choose (S + L - 1) (L - 1) : ℝ) / (L : ℝ) := by
    rw [← hg_eq, ← sub_div]
    exact div_le_div_of_nonneg_right hbounds.1 hL_pos.le
  have hhi : Real.log (Nat.choose (S + L - 1) (L - 1) : ℝ) / (L : ℝ) ≤
      g ((S : ℝ) / (L : ℝ), ((L - 1 : ℕ) : ℝ) / (L : ℝ)) := by
    rw [← hg_eq]
    exact div_le_div_of_nonneg_right hbounds.2 hL_pos.le
  have habs_g := abs_le.mp hg_close.le
  rw [abs_le]
  constructor <;> linarith

/-! ## Section 3 — Pillar 3: Discrete Log-Fiber Harnack & Binary-KL Good-Set Crossover -/

/-- **Exact Discrete Log-Fiber Harnack Inequality (`logConvProb_harnack_mul_le`):**
For every prime `q ≥ 5`, `ρ ∈ (0, 1)`, `n : ℕ`, `z : Fin (q^n)`, and `t : ℕ`:
`((1 - ρ) ^ dq q) ^ t * logConvProb q n ρ (z + t mod q^n) ≤ logConvProb q n ρ z`
(zero wrap-around error, directly from `H022.logConv_diff_identity`). -/
theorem logConvProb_harnack_mul_le {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) (z : Fin (q ^ n)) (t : ℕ) :
    ((1 - ρ) ^ dq q) ^ t *
      logConvProb q n ρ ⟨(z.val + t) % q ^ n, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ ≤
      logConvProb q n ρ z := by
  have hN : 0 < q ^ n := Nat.pow_pos hq.pos
  set θ : ℝ := (1 - ρ) ^ dq q
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have hθ0 : 0 < θ := pow_pos (by linarith) _
  have hθ1 : θ < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
  have hstep : ∀ u : Fin (q ^ n),
      θ * logConvProb q n ρ ⟨(u.val + 1) % q ^ n, Nat.mod_lt _ hN⟩ ≤ logConvProb q n ρ u := by
    intro u
    have hid := logConv_diff_identity hq hq5 hρ0 hρ1 n (logBaseProb q n ρ) u
    dsimp only at hid
    have hnn : 0 ≤ (1 - θ) * logBaseProb q n ρ u :=
      mul_nonneg (by linarith) (piFinTilted_nonneg q ρ n _)
    change logConvProb q n ρ u - θ * logConvProb q n ρ ⟨(u.val + 1) % q ^ n, Nat.mod_lt _ hN⟩ =
      (1 - θ) * logBaseProb q n ρ u at hid
    linarith
  induction t generalizing z with
  | zero =>
    simp only [pow_zero, one_mul, Nat.add_zero, Nat.mod_eq_of_lt z.isLt, Fin.eta, le_refl]
  | succ t ih =>
    set z1 : Fin (q ^ n) := ⟨(z.val + 1) % q ^ n, Nat.mod_lt _ hN⟩
    have hidx : (⟨(z1.val + t) % q ^ n, Nat.mod_lt _ hN⟩ : Fin (q ^ n)) =
        ⟨(z.val + (t + 1)) % q ^ n, Nat.mod_lt _ hN⟩ := by
      apply Fin.ext; dsimp only [z1]
      rw [Nat.mod_add_mod]; congr 1; omega
    have h1 := ih z1
    rw [hidx] at h1
    calc
      θ ^ (t + 1) * logConvProb q n ρ ⟨(z.val + (t + 1)) % q ^ n, Nat.mod_lt _ hN⟩
        = θ * (θ ^ t * logConvProb q n ρ ⟨(z.val + (t + 1)) % q ^ n, Nat.mod_lt _ hN⟩) := by
            rw [pow_succ']; ring
      _ ≤ θ * logConvProb q n ρ z1 := mul_le_mul_of_nonneg_left h1 hθ0.le
      _ ≤ logConvProb q n ρ z := hstep z

/-- Equivalent inverse-power form of the discrete log-fiber Harnack inequality:
`logConvProb q n ρ (z + t mod q^n) ≤ ((1 - ρ) ^ dq q)⁻¹ ^ t * logConvProb q n ρ z`. -/
theorem logConvProb_harnack_le {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) (z : Fin (q ^ n)) (t : ℕ) :
    logConvProb q n ρ ⟨(z.val + t) % q ^ n, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ ≤
      (((1 - ρ) ^ dq q)⁻¹) ^ t * logConvProb q n ρ z := by
  have hθ0 : 0 < (1 - ρ) ^ dq q := pow_pos (by linarith) _
  have hmul := logConvProb_harnack_mul_le hq hq5 hρ0 hρ1 n z t
  have h := mul_le_mul_of_nonneg_left hmul (pow_nonneg (inv_nonneg.mpr hθ0.le) t)
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hθ0.ne', one_pow, one_mul] at h
  exact h

/-- Arc-to-point lower bound for `logConvProb`: for `1 ≤ L ≤ q^n`,
`(1 - θ) * θ^(L - 1) * ∑_{t < L} logBaseProb(z + t) ≤ logConvProb(z)`. -/
theorem logConvProb_arc_lower_bound {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {n L : ℕ} (hL1 : 1 ≤ L) (hLle : L ≤ q ^ n)
    (z : Fin (q ^ n)) :
    (1 - (1 - ρ) ^ dq q) * ((1 - ρ) ^ dq q) ^ (L - 1) *
      (∑ t ∈ Finset.range L, logBaseProb q n ρ ⟨(z.val + t) % q ^ n, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩) ≤
      logConvProb q n ρ z := by
  have _ := hL1
  have hN : 0 < q ^ n := Nat.pow_pos hq.pos
  set θ : ℝ := (1 - ρ) ^ dq q
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have hθ0 : 0 < θ := pow_pos (by linarith) _
  have hθ1 : θ < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
  have hden_pos : 0 < 1 - θ ^ (q ^ n) := sub_pos.mpr (pow_lt_one₀ hθ0.le hθ1 hN.ne')
  have hden_le1 : 1 - θ ^ (q ^ n) ≤ 1 := by linarith [pow_pos hθ0 (q ^ n)]
  unfold logConvProb
  let s : Finset (Fin (q ^ n)) := Finset.univ.filter (fun t₀ : Fin (q ^ n) => t₀.val < L)
  have hsub_le : ∑ t₀ ∈ s,
      logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hN⟩ * foldedGeomProb q n ρ t₀ ≤
      ∑ t₀ : Fin (q ^ n),
        logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hN⟩ * foldedGeomProb q n ρ t₀ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun t₀ _ _ => ?_
    refine mul_nonneg (piFinTilted_nonneg _ _ _ _) ?_
    unfold foldedGeomProb
    exact div_nonneg (mul_nonneg (sub_pos.mpr hθ1).le (pow_nonneg hθ0.le _)) hden_pos.le
  have hterm_ge : ∀ t₀ ∈ s,
      (1 - θ) * θ ^ (L - 1) * logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hN⟩ ≤
        logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hN⟩ * foldedGeomProb q n ρ t₀ := by
    intro t₀ ht₀
    have htL : t₀.val < L := (Finset.mem_filter.mp ht₀).2
    have hpow_ge : θ ^ (L - 1) ≤ θ ^ t₀.val :=
      pow_le_pow_of_le_one hθ0.le hθ1.le (Nat.le_sub_one_of_lt htL)
    have hfg_ge : (1 - θ) * θ ^ (L - 1) ≤ foldedGeomProb q n ρ t₀ := by
      unfold foldedGeomProb
      have h1 : (1 - θ) * θ ^ (L - 1) ≤ (1 - θ) * θ ^ t₀.val :=
        mul_le_mul_of_nonneg_left hpow_ge (sub_pos.mpr hθ1).le
      have h2 : (1 - θ) * θ ^ t₀.val ≤ (1 - θ) * θ ^ t₀.val / (1 - θ ^ (q ^ n)) :=
        le_div_iff₀ hden_pos |>.mpr (by nlinarith [mul_nonneg (sub_pos.mpr hθ1).le (pow_nonneg hθ0.le t₀.val)])
      exact h1.trans h2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hfg_ge (piFinTilted_nonneg _ _ _ _)
  have hbij : ∑ t ∈ Finset.range L, logBaseProb q n ρ ⟨(z.val + t) % q ^ n, Nat.mod_lt _ hN⟩ =
      ∑ t₀ ∈ s, logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hN⟩ := by
    refine Finset.sum_nbij'
      (fun t => if h : t < q ^ n then (⟨t, h⟩ : Fin (q ^ n)) else ⟨0, hN⟩)
      (fun t₀ => t₀.val) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      have htL : t < L := Finset.mem_range.mp ht
      have htN : t < q ^ n := lt_of_lt_of_le htL hLle
      simp [s, htN, htL]
    · intro t₀ ht₀
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ht₀).2
    · intro t ht
      have htN : t < q ^ n := lt_of_lt_of_le (Finset.mem_range.mp ht) hLle
      simp [htN]
    · intro t₀ _
      simp [t₀.isLt]
    · intro t ht
      have htN : t < q ^ n := lt_of_lt_of_le (Finset.mem_range.mp ht) hLle
      simp [htN]
  calc
    (1 - θ) * θ ^ (L - 1) * ∑ t ∈ Finset.range L, logBaseProb q n ρ ⟨(z.val + t) % q ^ n, Nat.mod_lt _ hN⟩
      = ∑ t₀ ∈ s, (1 - θ) * θ ^ (L - 1) * logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hN⟩ := by
          rw [hbij, Finset.mul_sum]
    _ ≤ ∑ t₀ ∈ s, logBaseProb q n ρ ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hN⟩ * foldedGeomProb q n ρ t₀ :=
          Finset.sum_le_sum hterm_ge
    _ ≤ _ := hsub_le

/-- **Corrected Arc-to-Point Density Lower Bound (`min_logConvProb_arc_lower_bound`):**
For every non-Wieferich prime `q ≥ 5`, `ρ ∈ (0, 1)`, `1 ≤ L ≤ q^n`, `e : Fin (dq q)`, and
`z : Fin (q^n)`, the exact cancellation of `1 - θ` between `cosetWeight` and `foldedGeomProb`
yields the exact constant `q * ρ * (1 - ρ)^(dq q - 1)`:
`q * ρ * (1 - ρ)^(dq q - 1) * θ^(L - 1) * ∑_{t < L} (q^n * logBaseProb(z + t)) ≤ ringDensityQ(fiberCoord(e, z))`. -/
theorem min_logConvProb_arc_lower_bound {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {n L : ℕ} (hL1 : 1 ≤ L) (hLle : L ≤ q ^ n)
    (e : Fin (dq q)) (z : Fin (q ^ n)) :
    (q : ℝ) * ρ * (1 - ρ) ^ (dq q - 1) * ((1 - ρ) ^ dq q) ^ (L - 1) *
      (∑ t ∈ Finset.range L,
        (q : ℝ) ^ n * logBaseProb q n ρ ⟨(z.val + t) % q ^ n, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩) ≤
      ringDensityQ q ρ (n + 1) (fiberCoord q n (e, z)) := by
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  set θ : ℝ := (1 - ρ) ^ dq q
  have h1ρ0 : 0 < 1 - ρ := by linarith
  have h1ρ1 : 1 - ρ < 1 := by linarith
  have hθ0 : 0 < θ := pow_pos h1ρ0 _
  have hθ1 : θ < 1 := pow_lt_one₀ h1ρ0.le h1ρ1 hd.ne'
  have hcw_ge : ρ * (1 - ρ) ^ (dq q - 1) / (1 - θ) ≤ cosetWeight q ρ e := by
    unfold cosetWeight
    refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hθ1).le
    refine mul_le_mul_of_nonneg_left ?_ hρ0.le
    exact pow_le_pow_of_le_one h1ρ0.le h1ρ1.le (Nat.le_sub_one_of_lt e.isLt)
  have harc := logConvProb_arc_lower_bound hq hq5 hρ0 hρ1 hL1 hLle z
  have hlc_nn : 0 ≤ logConvProb q n ρ z := by
    unfold logConvProb
    refine Finset.sum_nonneg fun t₀ _ => mul_nonneg (piFinTilted_nonneg _ _ _ _) ?_
    unfold foldedGeomProb
    have hden : 0 < 1 - θ ^ (q ^ n) := sub_pos.mpr (pow_lt_one₀ hθ0.le hθ1 (Nat.pow_pos hq.pos).ne')
    exact div_nonneg (mul_nonneg (sub_pos.mpr hθ1).le (pow_nonneg hθ0.le _)) hden.le
  unfold ringDensityQ
  rw [piFinTilted_fiberCoord_eq_mul hq hq5 hW hρ0 hρ1 e z, pow_succ', ← Finset.mul_sum]
  have h1 : (q : ℝ) * (q : ℝ) ^ n * (ρ * (1 - ρ) ^ (dq q - 1) / (1 - θ) *
      ((1 - θ) * θ ^ (L - 1) * ∑ t ∈ Finset.range L,
        logBaseProb q n ρ ⟨(z.val + t) % q ^ n, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩)) ≤
      (q : ℝ) * (q : ℝ) ^ n * (cosetWeight q ρ e * logConvProb q n ρ z) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul hcw_ge harc (mul_nonneg (mul_nonneg (sub_pos.mpr hθ1).le (pow_nonneg hθ0.le _))
      (Finset.sum_nonneg fun _ _ => piFinTilted_nonneg _ _ _ _))
      (div_nonneg (mul_nonneg hρ0.le (pow_nonneg h1ρ0.le _)) (sub_pos.mpr hθ1).le |>.trans hcw_ge)
  have h1θ_ne : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
  have heq : (q : ℝ) * ρ * (1 - ρ) ^ (dq q - 1) * θ ^ (L - 1) *
      ((q : ℝ) ^ n * ∑ t ∈ Finset.range L,
        logBaseProb q n ρ ⟨(z.val + t) % q ^ n, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩) =
      (q : ℝ) * (q : ℝ) ^ n * (ρ * (1 - ρ) ^ (dq q - 1) / (1 - θ) *
      ((1 - θ) * θ ^ (L - 1) * ∑ t ∈ Finset.range L,
        logBaseProb q n ρ ⟨(z.val + t) % q ^ n, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩)) := by
    field_simp [h1θ_ne]
  linarith

/-- Good-point set at level `n` and threshold exponent `ε`:
`G = {y : ZMod (q^n) | q^n * π_n(y) ≥ exp(-ε * n)}`. -/
noncomputable def goodSet (q n : ℕ) [NeZero q] (ρ ε : ℝ) : Finset (ZMod (q ^ n)) :=
  Finset.univ.filter (fun y : ZMod (q ^ n) => Real.exp (-ε * (n : ℝ)) ≤ ringDensityQ q ρ n y)

/-- Uniform (Haar) measure of the good set: `μ_G = |G| / q^n`. -/
noncomputable def goodSetHaar (q n : ℕ) [NeZero q] (ρ ε : ℝ) : ℝ :=
  ((goodSet q n ρ ε).card : ℝ) / (q : ℝ) ^ n

lemma goodSetHaar_pos_and_le_one {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    0 < goodSetHaar q n ρ ε ∧ goodSetHaar q n ρ ε ≤ 1 := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero n (by omega)⟩
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hle1 : goodSetHaar q n ρ ε ≤ 1 := by
    unfold goodSetHaar
    rw [div_le_one hqn_pos]
    have hc : (goodSet q n ρ ε).card ≤ Fintype.card (ZMod (q ^ n)) := Finset.card_le_univ _
    rw [ZMod.card] at hc
    exact_mod_cast hc
  have hpos : 0 < goodSetHaar q n ρ ε := by
    unfold goodSetHaar
    refine div_pos ?_ hqn_pos
    by_contra h0
    have hcard0 : (goodSet q n ρ ε).card = 0 := by
      have : ((goodSet q n ρ ε).card : ℝ) ≤ 0 := not_lt.mp h0
      have : (goodSet q n ρ ε).card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast this)
      exact this
    have hempty : goodSet q n ρ ε = ∅ := Finset.card_eq_zero.mp hcard0
    have hall : ∀ y : ZMod (q ^ n), ringDensityQ q ρ n y < Real.exp (-ε * (n : ℝ)) := by
      intro y
      by_contra hge
      push Not at hge
      have hmem : y ∈ goodSet q n ρ ε := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge⟩
      rw [hempty] at hmem; simp at hmem
    have hmean := ringMeanQ_ringDensityQ hq hq3 hρ0 hρ1 n
    unfold ringMeanQ at hmean
    have hlt_sum : ∑ y : ZMod (q ^ n), ringDensityQ q ρ n y <
        ∑ _y : ZMod (q ^ n), Real.exp (-ε * (n : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ => hall y
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow] at hlt_sum
    have h1 : 1 < Real.exp (-ε * (n : ℝ)) := by
      have := div_lt_div_of_pos_right hlt_sum hqn_pos
      rw [hmean, mul_div_cancel_left₀ _ hqn_pos.ne'] at this
      exact this
    have hneg : -ε * (n : ℝ) < 0 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    have hlt1 : Real.exp (-ε * (n : ℝ)) < 1 := Real.exp_lt_one_iff.mpr hneg
    linarith
  exact ⟨hpos, hle1⟩

/-- **Binary-KL Good-Set Crossover (`goodSet_haar_ge_of_ringKL`):**
For every odd `q ≥ 3`, `ρ ∈ (0, 1)`, `ε > 0`, and `n ≥ 1`, letting `μ_G = goodSetHaar q n ρ ε`:
`-Real.log 2 + (1 - Real.exp (-ε * n)) * Real.log (1 / μ_G) ≤ ringKL q n ρ`. -/
theorem goodSet_haar_ge_of_ringKL {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    -Real.log 2 + (1 - Real.exp (-ε * (n : ℝ))) * Real.log (1 / goodSetHaar q n ρ ε) ≤
      ringKL q n ρ := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero n (by omega)⟩
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  set G : Finset (ZMod (q ^ n)) := goodSet q n ρ ε
  set Gc : Finset (ZMod (q ^ n)) := Finset.univ \ G
  let P : ZMod (q ^ n) → ℝ := piFinTilted q ρ n
  let Q : ZMod (q ^ n) → ℝ := fun _ => ((q : ℝ) ^ n)⁻¹
  have hP_nn : ∀ y, 0 ≤ P y := fun y => piFinTilted_nonneg q ρ n y
  have hQ_pos : ∀ y, 0 < Q y := fun _ => inv_pos.mpr hqn_pos
  have habs : ∀ y, Q y = 0 → P y = 0 := fun y h => absurd h (hQ_pos y).ne'
  -- Rewrite `ringKL q n ρ = ∑ y ∈ G, P y log(P y / Q y) + ∑ y ∈ Gc, P y log(P y / Q y)`.
  have hkl_eq : ringKL q n ρ =
      (∑ y ∈ G, P y * Real.log (P y / Q y)) + ∑ y ∈ Gc, P y * Real.log (P y / Q y) := by
    have hsplit : ∑ y : ZMod (q ^ n), P y * Real.log (P y / Q y) =
        (∑ y ∈ G, P y * Real.log (P y / Q y)) + ∑ y ∈ Gc, P y * Real.log (P y / Q y) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ G)]
    rw [← hsplit]
    unfold ringKL ringDensityQ
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [P, Q]
    rw [div_inv_eq_mul, mul_comm (piFinTilted q ρ n y) ((q : ℝ) ^ n)]
  set pG : ℝ := ∑ y ∈ G, P y
  set pGc : ℝ := ∑ y ∈ Gc, P y
  set μG : ℝ := ∑ y ∈ G, Q y
  set μGc : ℝ := ∑ y ∈ Gc, Q y
  have hμG_eq : μG = goodSetHaar q n ρ ε := by
    dsimp only [μG, Q]; unfold goodSetHaar
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hμ_sum : μG + μGc = 1 := by
    dsimp only [μG, μGc, Q]
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ G),
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
      mul_inv_cancel₀ hqn_pos.ne']
  have hp_sum : pG + pGc = 1 := by
    dsimp only [pG, pGc, P]
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ G)]
    exact sum_piFinTilted hq hq3 hρ0 hρ1 n
  have hls1 := log_sum_ineq_finset G (fun y _ => hP_nn y) (fun y _ => (hQ_pos y).le) (fun y _ => habs y)
  have hls2 := log_sum_ineq_finset Gc (fun y _ => hP_nn y) (fun y _ => (hQ_pos y).le) (fun y _ => habs y)
  have hμG_bounds := goodSetHaar_pos_and_le_one hq hq3 hρ0 hρ1 hε hn
  have hμG_pos : 0 < μG := hμG_eq ▸ hμG_bounds.1
  have hμG_le1 : μG ≤ 1 := hμG_eq ▸ hμG_bounds.2
  have hpG_nn : 0 ≤ pG := Finset.sum_nonneg fun y _ => hP_nn y
  have hpGc_nn : 0 ≤ pGc := Finset.sum_nonneg fun y _ => hP_nn y
  have hμGc_nn : 0 ≤ μGc := Finset.sum_nonneg fun y _ => (hQ_pos y).le
  -- Bound `pGc ≤ exp(-ε * n)`, hence `1 - exp(-ε * n) ≤ pG`.
  have hpGc_le : pGc ≤ Real.exp (-ε * (n : ℝ)) := by
    calc
      pGc = ∑ y ∈ Gc, P y := rfl
      _ ≤ ∑ y ∈ Gc, Real.exp (-ε * (n : ℝ)) * Q y := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hnotG : y ∉ G := (Finset.mem_sdiff.mp hy).2
          have hlt : ringDensityQ q ρ n y < Real.exp (-ε * (n : ℝ)) := by
            by_contra hge; push Not at hge
            exact hnotG (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge⟩)
          unfold ringDensityQ at hlt
          dsimp only [P, Q]
          have := mul_le_mul_of_nonneg_right hlt.le (inv_nonneg.mpr hqn_pos.le)
          rwa [mul_comm ((q : ℝ) ^ n), mul_assoc, mul_inv_cancel₀ hqn_pos.ne', mul_one] at this
      _ = Real.exp (-ε * (n : ℝ)) * μGc := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-ε * (n : ℝ)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          linarith
      _ = Real.exp (-ε * (n : ℝ)) := mul_one _
  have hpG_ge : 1 - Real.exp (-ε * (n : ℝ)) ≤ pG := by linarith
  -- Show `pG * log (pG / μG) + pGc * log (pGc / μGc) ≥ -log 2 + pG * log (1 / μG)`.
  have hterm1 : pG * Real.log (pG / μG) = pG * Real.log pG + pG * Real.log (1 / μG) := by
    by_cases hpG0 : pG = 0
    · simp [hpG0]
    · rw [Real.log_div hpG0 hμG_pos.ne', one_div, Real.log_inv]; ring
  have hterm2 : pGc * Real.log pGc ≤ pGc * Real.log (pGc / μGc) := by
    by_cases hpGc0 : pGc = 0
    · simp [hpGc0]
    · have hpGc_pos : 0 < pGc := lt_of_le_of_ne hpGc_nn (Ne.symm hpGc0)
      have hμGc_ne : μGc ≠ 0 := by
        intro h0
        have hGc_empty : Gc = ∅ := by
          by_contra hne
          rcases Finset.ne_empty_iff_nonempty.mp hne with ⟨y, hy⟩
          have hpos_sum : 0 < μGc := lt_of_lt_of_le (hQ_pos y)
            (Finset.single_le_sum (fun x _ => (hQ_pos x).le) hy)
          linarith
        have : pGc = 0 := by dsimp only [pGc]; rw [hGc_empty, Finset.sum_empty]
        exact hpGc0 this
      have hμGc_pos : 0 < μGc := lt_of_le_of_ne hμGc_nn (Ne.symm hμGc_ne)
      have hμGc_le1 : μGc ≤ 1 := by linarith
      rw [Real.log_div hpGc0 hμGc_ne]
      have hlog_np : Real.log μGc ≤ 0 := Real.log_nonpos hμGc_pos.le hμGc_le1
      nlinarith
  have hbin_ge : -Real.log 2 ≤ pG * Real.log pG + pGc * Real.log pGc := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hpG0 : pG = 0
    · have hpGc1 : pGc = 1 := by linarith
      simp [hpG0, hpGc1]; linarith
    · by_cases hpG1 : pG = 1
      · have hpGc0 : pGc = 0 := by linarith
        simp [hpG1, hpGc0]; linarith
      · have hpG_pos : 0 < pG := lt_of_le_of_ne hpG_nn (Ne.symm hpG0)
        have hpG_lt1 : pG < 1 := lt_of_le_of_ne (by linarith) hpG1
        have hpGc_eq : pGc = 1 - pG := by linarith
        rw [hpGc_eq]
        have hbin_le : binaryEntropy pG ≤ Real.log 2 := by
          by_cases hhalf : pG = 1 / 2
          · rw [hhalf, binaryEntropy_half]
          · exact (binaryEntropy_lt_log_two hpG_pos hpG_lt1 hhalf).le
        unfold binaryEntropy at hbin_le
        linarith
  have hlog_inv_nn : 0 ≤ Real.log (1 / μG) :=
    Real.log_nonneg ((one_le_div hμG_pos).mpr hμG_le1)
  have hmon : (1 - Real.exp (-ε * (n : ℝ))) * Real.log (1 / μG) ≤ pG * Real.log (1 / μG) :=
    mul_le_mul_of_nonneg_right hpG_ge hlog_inv_nn
  rw [← hμG_eq]
  linarith

end CollatzAnalytic
