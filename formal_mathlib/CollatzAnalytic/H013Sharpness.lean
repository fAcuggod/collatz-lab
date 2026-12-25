module

public import CollatzAnalytic.H013SpineCore
public import CollatzAnalytic.H013KLOperator

@[expose] public section

noncomputable section

open Finset Filter Topology Set

namespace CollatzAnalytic

/-!
# H013 Strict Ceiling (`T2`), Universal Exact Equality & Sharpness (`T3`), and Strict Monotonicity (`T4`)

This module proves Theorems `T2`, `T3`, and `T4` for every level `k ≥ 2` strictly acyclically:
* `sum_G_KL_le` & `descent_of_fiberConst`: sum identity via `shift4_bijective`, `tau2_bijective`,
  `tau8_bijective`, and repaired `forall j -> min_t` descent via `tau2_lift_coverage`/`tau8_lift_coverage`.
* **`T2` (`lamSup_lt_two`)**: non-circular proof that `lamSup k hk < 2` for all `k ≥ 2`.
* **`T3` (`feasible_at_lamSup_eq`, `sharpness_exact_solution_Ik`)**: every feasible vector `c` at
  `lamSup k hk` satisfies exact equality `c = G_KL k hk (lamSup k hk) c`, giving an exact positive
  monotone solution `phiExact` of the min-form difference system `I_k` that cannot be beaten by any
  exponential `Δ * μ^y` with `μ > lamSup k hk`.
* **`T4` (`lamSup_strictMono`)**: strict monotonicity `lamSup k hk < lamSup (k + 1) _` for all `k ≥ 2`.
-/

/-! ## 1. Sum identities and fiber-constancy descent -/

lemma two_rpow_alphaKL_sub_two : (2 : ℝ) ^ (alphaKL - 2) = 3 / 4 := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), two_rpow_alphaKL]
  norm_num

lemma two_rpow_alphaKL_sub_one : (2 : ℝ) ^ (alphaKL - 1) = 3 / 2 := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), two_rpow_alphaKL]
  norm_num

lemma sum_filter_tau2 (k : Nat) (hk : 2 ≤ k) (g : Fin (3 ^ (k - 2)) → ℝ) :
    ∑ i : Fin (3 ^ (k - 1)), (if res k i % 9 = 2 then g (tau2 k hk i) else 0) =
      ∑ r : Fin (3 ^ (k - 2)), g r := by
  rw [← Finset.sum_filter]
  have hsub :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k - 1)) => res k i % 9 = 2), g (tau2 k hk i) =
        ∑ x : {i : Fin (3 ^ (k - 1)) // res k i % 9 = 2}, g (tau2 k hk x.1) :=
    Finset.sum_subtype (Finset.univ.filter (fun i : Fin (3 ^ (k - 1)) => res k i % 9 = 2))
      (p := fun i : Fin (3 ^ (k - 1)) => res k i % 9 = 2)
      (fun _ => by simp) (fun i => g (tau2 k hk i))
  rw [hsub]
  exact Fintype.sum_bijective _ (tau2_bijective k hk) _ _ (fun _ => rfl)

lemma sum_filter_tau8 (k : Nat) (hk : 2 ≤ k) (g : Fin (3 ^ (k - 2)) → ℝ) :
    ∑ i : Fin (3 ^ (k - 1)), (if res k i % 9 = 8 then g (tau8 k hk i) else 0) =
      ∑ r : Fin (3 ^ (k - 2)), g r := by
  rw [← Finset.sum_filter]
  have hsub :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k - 1)) => res k i % 9 = 8), g (tau8 k hk i) =
        ∑ x : {i : Fin (3 ^ (k - 1)) // res k i % 9 = 8}, g (tau8 k hk x.1) :=
    Finset.sum_subtype (Finset.univ.filter (fun i : Fin (3 ^ (k - 1)) => res k i % 9 = 8))
      (p := fun i : Fin (3 ^ (k - 1)) => res k i % 9 = 8)
      (fun _ => by simp) (fun i => g (tau8 k hk i))
  rw [hsub]
  exact Fintype.sum_bijective _ (tau8_bijective k hk) _ _ (fun _ => rfl)

theorem sum_f_KL (k : Nat) (hk : 2 ≤ k) (lam : ℝ) (c : Fin (3 ^ (k - 1)) → ℝ) :
    ∑ i : Fin (3 ^ (k - 1)), f_KL k hk lam c i =
      (lam ^ (alphaKL - 1) + lam ^ (alphaKL - 2)) *
        ∑ r : Fin (3 ^ (k - 2)), fiberMin k hk c r := by
  have hsplit : ∀ i : Fin (3 ^ (k - 1)),
      f_KL k hk lam c i =
        (if res k i % 9 = 2 then lam ^ (alphaKL - 2) * fiberMin k hk c (tau2 k hk i) else 0) +
        (if res k i % 9 = 8 then lam ^ (alphaKL - 1) * fiberMin k hk c (tau8 k hk i) else 0) := by
    intro i
    unfold f_KL
    split_ifs with h2 h8
    · omega
    · simp
    · simp
    · simp
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib,
    sum_filter_tau2 k hk (fun r => lam ^ (alphaKL - 2) * fiberMin k hk c r),
    sum_filter_tau8 k hk (fun r => lam ^ (alphaKL - 1) * fiberMin k hk c r),
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem sum_G_KL_eq_sum (k : Nat) (hk : 2 ≤ k) (lam : ℝ) (c : Fin (3 ^ (k - 1)) → ℝ) :
    ∑ i : Fin (3 ^ (k - 1)), G_KL k hk lam c i =
      (lam ^ 2)⁻¹ * (∑ i : Fin (3 ^ (k - 1)), c i) +
        (lam ^ (alphaKL - 1) + lam ^ (alphaKL - 2)) *
          ∑ r : Fin (3 ^ (k - 2)), fiberMin k hk c r := by
  unfold G_KL
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Fintype.sum_bijective _ (shift4_bijective k hk) _ _ (fun _ => rfl),
    sum_f_KL k hk lam c]

/-- Summing `c ≤ G_KL k hk lam c` over `[3^k]` via shift and branch bijections. -/
theorem sum_G_KL_le (k : Nat) (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    {c : Fin (3 ^ (k - 1)) → ℝ} (hc : ∀ i, c i ≤ G_KL k hk lam c i) :
    ∑ i : Fin (3 ^ (k - 1)), c i ≤
      lam ^ (-2 : ℝ) * (∑ i : Fin (3 ^ (k - 1)), c i) +
        (lam ^ (alphaKL - 1) + lam ^ (alphaKL - 2)) *
          ∑ r : Fin (3 ^ (k - 2)), fiberMin k hk c r := by
  rw [rpow_neg_two_eq_inv_sq hlam, ← sum_G_KL_eq_sum k hk lam c]
  exact Finset.sum_le_sum (fun i _ => hc i)

/-- Exact equality version of `sum_G_KL_le` when `c = G_KL k hk lam c` pointwise. -/
theorem sum_G_KL_eq (k : Nat) (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    {c : Fin (3 ^ (k - 1)) → ℝ} (hc : ∀ i, c i = G_KL k hk lam c i) :
    ∑ i : Fin (3 ^ (k - 1)), c i =
      lam ^ (-2 : ℝ) * (∑ i : Fin (3 ^ (k - 1)), c i) +
        (lam ^ (alphaKL - 1) + lam ^ (alphaKL - 2)) *
          ∑ r : Fin (3 ^ (k - 2)), fiberMin k hk c r := by
  rw [rpow_neg_two_eq_inv_sq hlam, ← sum_G_KL_eq_sum k hk lam c]
  exact Finset.sum_congr rfl (fun i _ => hc i)

theorem sum_fiber_eq (k : Nat) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ) :
    ∑ r : Fin (3 ^ (k - 2)), ∑ j : Fin 3, c (lift k hk r j) =
      ∑ i : Fin (3 ^ (k - 1)), c i := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (fiberEquiv k hk) _ _ (fun _ => rfl)

theorem sum_fiberOsc_eq (k : Nat) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ) :
    ∑ r : Fin (3 ^ (k - 2)), fiberOsc k hk c r =
      (1 / 3 : ℝ) * (∑ i : Fin (3 ^ (k - 1)), c i) -
        ∑ r : Fin (3 ^ (k - 2)), fiberMin k hk c r := by
  unfold fiberOsc
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fiber_eq k hk c]

lemma fiberConst_of_fiberOsc_eq_zero (k : Nat) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ)
    (r : Fin (3 ^ (k - 2))) (hosc : fiberOsc k hk c r = 0) :
    ∀ j : Fin 3, c (lift k hk r j) = fiberMin k hk c r := by
  unfold fiberOsc at hosc
  rw [Fin.sum_univ_three] at hosc
  have h0 := fiberMin_le k hk c r 0
  have h1 := fiberMin_le k hk c r 1
  have h2 := fiberMin_le k hk c r 2
  intro j
  match j with
  | ⟨0, _⟩ => change c (lift k hk r 0) = fiberMin k hk c r; linarith
  | ⟨1, _⟩ => change c (lift k hk r 1) = fiberMin k hk c r; linarith
  | ⟨2, _⟩ => change c (lift k hk r 2) = fiberMin k hk c r; linarith

lemma exists_fiberMin_eq (k : Nat) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ)
    (r : Fin (3 ^ (k - 2))) :
    ∃ j : Fin 3, fiberMin k hk c r = c (lift k hk r j) := by
  unfold fiberMin
  rcases min_choice (c (lift k hk r 0)) (min (c (lift k hk r 1)) (c (lift k hk r 2))) with h | h
  · exact ⟨0, h⟩
  · rcases min_choice (c (lift k hk r 1)) (c (lift k hk r 2)) with h1 | h2
    · exact ⟨1, h.trans h1⟩
    · exact ⟨2, h.trans h2⟩

/-- Repaired `forall j -> min_t` descent: a fiber-constant feasible solution at level `k ≥ 3`
descends to a feasible solution `d` at level `k - 1`. -/
theorem descent_of_fiberConst (k : Nat) (hk : 2 ≤ k) (hk3 : 3 ≤ k) {lam : ℝ}
    {c : Fin (3 ^ (k - 1)) → ℝ} {d : Fin (3 ^ (k - 2)) → ℝ}
    (hc : IsFeasible k hk lam c)
    (hconst : ∀ r j, c (lift k hk r j) = d r) :
    IsFeasible (k - 1) (by omega) lam d := by
  have hc_proj : ∀ i : Fin (3 ^ (k - 1)), c i = d (proj k hk i) := by
    intro i
    have := hconst (proj k hk i) (fiberIdx k hk i)
    rwa [lift_proj_fiberIdx] at this
  have hmin_eq : ∀ r : Fin (3 ^ (k - 2)), fiberMin k hk c r = d r := by
    intro r
    unfold fiberMin
    simp only [hconst, min_self]
  refine ⟨fun r => ?_, fun r => ?_⟩
  · rw [← hconst r 0]
    exact hc.1 _
  · have hshift : ∀ j : Fin 3,
        c (shift4 k hk (lift k hk r j)) = d (shift4 (k - 1) (by omega) r) := by
      intro j
      rw [hc_proj, proj_shift4 k hk3, proj_lift]
    by_cases h2 : res (k - 1) r % 9 = 2
    · rcases exists_fiberMin_eq (k - 1) (by omega) d (tau2 (k - 1) (by omega) r) with ⟨t, ht⟩
      rcases tau2_lift_coverage k hk3 r t with ⟨j, hj⟩
      have hineq := hc.2 (lift k hk r j)
      rw [hconst r j] at hineq
      unfold G_KL f_KL at hineq ⊢
      have hmod9 : res k (lift k hk r j) % 9 = 2 := by
        rw [res_lift_mod9 k hk3 r j, h2]
      simp only [hmod9, h2, ↓reduceIte] at hineq ⊢
      rw [hshift j, hmin_eq, hj, ← ht] at hineq
      exact hineq
    · by_cases h8 : res (k - 1) r % 9 = 8
      · rcases exists_fiberMin_eq (k - 1) (by omega) d (tau8 (k - 1) (by omega) r) with ⟨t, ht⟩
        rcases tau8_lift_coverage k hk3 r t with ⟨j, hj⟩
        have hineq := hc.2 (lift k hk r j)
        rw [hconst r j] at hineq
        unfold G_KL f_KL at hineq ⊢
        have hmod9 : res k (lift k hk r j) % 9 = 8 := by
          rw [res_lift_mod9 k hk3 r j, h8]
        simp only [hmod9, h8, show (8 : Nat) ≠ 2 by decide, ↓reduceIte] at hineq ⊢
        rw [hshift j, hmin_eq, hj, ← ht] at hineq
        exact hineq
      · have hineq := hc.2 (lift k hk r 0)
        rw [hconst r 0] at hineq
        unfold G_KL f_KL at hineq ⊢
        have hmod9 : res k (lift k hk r 0) % 9 = res (k - 1) r % 9 :=
          res_lift_mod9 k hk3 r 0
        simp only [hmod9, h2, h8, ↓reduceIte] at hineq ⊢
        rw [hshift 0] at hineq
        exact hineq

lemma not_fiberConst_at_k2 {lam : ℝ} (hlam : 1 < lam)
    {c : Fin (3 ^ (2 - 1)) → ℝ} (hc : IsFeasible 2 (by omega) lam c)
    (hconst : ∀ r j, c (lift 2 (by omega) r j) = fiberMin 2 (by omega) c r) : False := by
  have h0 : c ⟨0, by decide⟩ = fiberMin 2 (by omega) c ⟨0, by decide⟩ :=
    hconst ⟨0, by decide⟩ 0
  have h1 : c ⟨1, by decide⟩ = fiberMin 2 (by omega) c ⟨0, by decide⟩ :=
    hconst ⟨0, by decide⟩ 1
  have hineq := hc.2 ⟨1, by decide⟩
  have hres2 : res 2 ⟨1, by decide⟩ % 9 ≠ 2 := by decide
  have hres8 : res 2 ⟨1, by decide⟩ % 9 ≠ 8 := by decide
  have hsh : shift4 2 (by omega) ⟨1, by decide⟩ = ⟨0, by decide⟩ := by decide
  unfold G_KL f_KL at hineq
  simp only [hres2, hres8, ↓reduceIte, hsh, add_zero] at hineq
  rw [h0, ← h1] at hineq
  have hc1_pos : 0 < c ⟨1, by decide⟩ := by linarith [hc.1 ⟨1, by decide⟩]
  have hinv_lt : (lam ^ 2)⁻¹ < 1 := (inv_sq_mem_Ioo hlam).2
  nlinarith

/-! ## 2. Theorem `T2` — Non-circular strict ceiling `λ_k < 2` (`∀ k ≥ 2`) -/

/-- **Theorem `T2` (`lamSup_lt_two`)**: For every `k ≥ 2`, `λ_k < 2` strictly (proved without `T3`). -/
theorem lamSup_lt_two (k : Nat) (hk : 2 ≤ k) : lamSup k hk < 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    by_contra hnot
    have heq : lamSup 2 (by omega) = 2 := le_antisymm (lamSup_le_two 2 (by omega)) (by linarith)
    rcases lamSup_attained 2 (by omega) with ⟨c, hc, _⟩
    rw [heq] at hc
    have hsum := sum_G_KL_le 2 (by omega) (by norm_num : (0 : ℝ) ≤ 2) hc.2
    rw [rpow_neg_two_eq_inv_sq (by norm_num : (0 : ℝ) ≤ 2),
      two_rpow_alphaKL_sub_one, two_rpow_alphaKL_sub_two] at hsum
    have hosc_sum := sum_fiberOsc_eq 2 (by omega) c
    have hosc_le : ∑ r : Fin (3 ^ (2 - 2)), fiberOsc 2 (by omega) c r ≤ 0 := by linarith
    have hosc_ge : 0 ≤ ∑ r : Fin (3 ^ (2 - 2)), fiberOsc 2 (by omega) c r :=
      Finset.sum_nonneg (fun r _ => fiberOsc_nonneg 2 (by omega) c r)
    have hosc_zero : ∀ r : Fin (3 ^ (2 - 2)), fiberOsc 2 (by omega) c r = 0 := by
      have hz := le_antisymm hosc_le hosc_ge
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun r _ => fiberOsc_nonneg 2 (by omega) c r)] at hz
      exact fun r => hz r (Finset.mem_univ r)
    exact not_fiberConst_at_k2 (by norm_num : (1 : ℝ) < 2) hc
      (fun r j => fiberConst_of_fiberOsc_eq_zero 2 (by omega) c r (hosc_zero r) j)
  | succ k hk ih =>
    by_contra hnot
    have heq : lamSup (k + 1) (by omega) = 2 :=
      le_antisymm (lamSup_le_two (k + 1) (by omega)) (by linarith)
    rcases lamSup_attained (k + 1) (by omega) with ⟨c, hc, _⟩
    rw [heq] at hc
    have hsum := sum_G_KL_le (k + 1) (by omega) (by norm_num : (0 : ℝ) ≤ 2) hc.2
    rw [rpow_neg_two_eq_inv_sq (by norm_num : (0 : ℝ) ≤ 2),
      two_rpow_alphaKL_sub_one, two_rpow_alphaKL_sub_two] at hsum
    have hosc_sum := sum_fiberOsc_eq (k + 1) (by omega) c
    have hosc_le : ∑ r : Fin (3 ^ (k + 1 - 2)), fiberOsc (k + 1) (by omega) c r ≤ 0 := by linarith
    have hosc_ge : 0 ≤ ∑ r : Fin (3 ^ (k + 1 - 2)), fiberOsc (k + 1) (by omega) c r :=
      Finset.sum_nonneg (fun r _ => fiberOsc_nonneg (k + 1) (by omega) c r)
    have hosc_zero : ∀ r : Fin (3 ^ (k + 1 - 2)), fiberOsc (k + 1) (by omega) c r = 0 := by
      have hz := le_antisymm hosc_le hosc_ge
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun r _ => fiberOsc_nonneg (k + 1) (by omega) c r)] at hz
      exact fun r => hz r (Finset.mem_univ r)
    have hdesc : IsFeasible k hk 2 (fiberMin (k + 1) (by omega) c) :=
      descent_of_fiberConst (k + 1) (by omega) (by omega) hc
        (fun r j => fiberConst_of_fiberOsc_eq_zero (k + 1) (by omega) c r (hosc_zero r) j)
    have hmem : (2 : ℝ) ∈ feasibleSet k hk := ⟨by norm_num, le_refl 2, _, hdesc⟩
    have hge2 : (2 : ℝ) ≤ lamSup k hk := le_csSup (feasibleSet_bddAbove k hk) hmem
    linarith

/-! ## 3. Theorem `T3` — Universal exact equality & sharpness corollary (`∀ k ≥ 2`) -/

lemma continuousAt_f_KL_lam (k : Nat) (hk : 2 ≤ k) {L : ℝ} (hL : 0 < L)
    (c : Fin (3 ^ (k - 1)) → ℝ) (i : Fin (3 ^ (k - 1))) :
    ContinuousAt (fun lam => f_KL k hk lam c i) L := by
  unfold f_KL
  split_ifs
  · exact (continuousAt_id.rpow_const (Or.inl (ne_of_gt hL))).mul continuousAt_const
  · exact (continuousAt_id.rpow_const (Or.inl (ne_of_gt hL))).mul continuousAt_const
  · exact continuousAt_const

lemma continuousAt_F_KL_lam (k : Nat) (hk : 2 ≤ k) {L : ℝ} (hL : 1 < L)
    (c : Fin (3 ^ (k - 1)) → ℝ) (i : Fin (3 ^ (k - 1))) :
    ContinuousAt (fun lam => F_KL k hk lam c i) L := by
  unfold F_KL spineInv
  have hL_pos : 0 < L := by linarith
  have hq_cont : ContinuousAt (fun lam : ℝ => (lam ^ 2)⁻¹) L :=
    (continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (ne_of_gt hL_pos))
  rcases inv_sq_mem_Ioo hL with ⟨hq0, hq1⟩
  have hden_ne : 1 - ((L ^ 2)⁻¹) ^ (3 ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hq0) hq1 (Nat.pow_pos (by decide)))
  have hpref : ContinuousAt (fun lam : ℝ => (1 - ((lam ^ 2)⁻¹) ^ (3 ^ (k - 1)))⁻¹) L :=
    (continuousAt_const.sub (hq_cont.pow (3 ^ (k - 1)))).inv₀ hden_ne
  have hsum : ContinuousAt (fun lam : ℝ =>
      ∑ t : Fin (3 ^ (k - 1)),
        ((lam ^ 2)⁻¹) ^ t.val * f_KL k hk lam c ((shift4 k hk)^[t.val] i)) L := by
    refine Finset.induction_on (s := (Finset.univ : Finset (Fin (3 ^ (k - 1))))) ?_ ?_
    · simpa using (continuousAt_const (y := (0 : ℝ)))
    · intro a s ha ih
      have hterm : ContinuousAt (fun lam : ℝ =>
          ((lam ^ 2)⁻¹) ^ a.val * f_KL k hk lam c ((shift4 k hk)^[a.val] i)) L :=
        (hq_cont.pow a.val).mul (continuousAt_f_KL_lam k hk hL_pos c _)
      simp_rw [Finset.sum_insert ha]
      exact hterm.add ih
  exact hpref.mul hsum

/-- **Theorem `T3` (`feasible_at_lamSup_eq`)**: Every feasible vector `c` at `λ_k` satisfies
exact equality `c i = (G_{k,λ_k} c)(i)` at every residue `i ∈ [3^k]`. -/
theorem feasible_at_lamSup_eq (k : Nat) (hk : 2 ≤ k) {c : Fin (3 ^ (k - 1)) → ℝ}
    (hc : IsFeasible k hk (lamSup k hk) c) :
    ∀ i, c i = G_KL k hk (lamSup k hk) c i := by
  set L := lamSup k hk
  have hL_gt1 : 1 < L := by linarith [four_thirds_le_lamSup k hk]
  have hL_lt2 : L < 2 := lamSup_lt_two k hk
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨i₀, hi₀⟩
  have hstrict : ∃ i₀, c i₀ < G_KL k hk L c i₀ :=
    ⟨i₀, lt_of_le_of_ne (hc.2 i₀) hi₀⟩
  have hF_gt : ∀ i, c i < F_KL k hk L c i :=
    F_KL_strict_pos_of_strict k hk hL_gt1 hc.2 hstrict
  have hev : ∀ i, ∀ᶠ lam in 𝓝 L, c i < F_KL k hk lam c i := by
    intro i
    exact (continuousAt_F_KL_lam k hk hL_gt1 c i).eventually (eventually_gt_nhds (hF_gt i))
  have hev_all : ∀ᶠ lam in 𝓝 L, ∀ i, c i < F_KL k hk lam c i :=
    Filter.eventually_all.mpr hev
  rw [Metric.eventually_nhds_iff] at hev_all
  rcases hev_all with ⟨δ, hδ_pos, hδ⟩
  set lam' := min 2 (L + δ / 2)
  have hlam'_gt_L : L < lam' := lt_min hL_lt2 (by linarith)
  have hlam'_gt1 : 1 < lam' := by linarith
  have hlam'_le2 : lam' ≤ 2 := min_le_left _ _
  have hdist : dist lam' L < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have hle : lam' ≤ L + δ / 2 := min_le_right _ _
    linarith
  have hc_lt_y' : ∀ i, c i < F_KL k hk lam' c i := hδ hdist
  set y' := F_KL k hk lam' c
  have hy'_ge_c : ∀ i, c i ≤ y' i := fun i => le_of_lt (hc_lt_y' i)
  rcases inv_sq_mem_Ioo hlam'_gt1 with ⟨hq0, hq1⟩
  have hden' : 1 - ((lam' ^ 2)⁻¹) ^ (3 ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hq0) hq1 (Nat.pow_pos (by decide)))
  have hy'_feas : IsFeasible k hk lam' y' := by
    refine ⟨fun i => (hc.1 i).trans (hy'_ge_c i), fun i => ?_⟩
    have hid : y' i - (lam' ^ 2)⁻¹ * y' (shift4 k hk i) = f_KL k hk lam' c i :=
      spineInv_shift_identity k hk hden' (f_KL k hk lam' c) i
    have hmono : f_KL k hk lam' c i ≤ f_KL k hk lam' y' i :=
      f_KL_mono k hk (by linarith) hy'_ge_c i
    unfold G_KL
    linarith
  have hmem : lam' ∈ feasibleSet k hk := ⟨by linarith, hlam'_le2, y', hy'_feas⟩
  have hlam'_le_L : lam' ≤ L := le_csSup (feasibleSet_bddAbove k hk) hmem
  linarith

/-- Exact Krasikov–Lagarias exponential test function `φ_k^i(y) = c(i) · λ_k^y`. -/
def phiExact (k : Nat) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) (y : ℝ) : ℝ :=
  c i * (lamSup k hk) ^ y

/-- **Theorem `T3` Sharpness Corollary (`sharpness_exact_solution_Ik`)**: For every `k ≥ 2` and
any feasible `c` at `λ_k`, `φ_k^i(y) = c(i) λ_k^y` is strictly positive, monotone nondecreasing,
and satisfies the min-form Krasikov–Lagarias difference system `I_k` with **exact equality**
for all `y : ℝ`. -/
theorem sharpness_exact_solution_Ik (k : Nat) (hk : 2 ≤ k) {c : Fin (3 ^ (k - 1)) → ℝ}
    (hc : IsFeasible k hk (lamSup k hk) c) :
    (∀ i y, 0 < phiExact k hk c i y) ∧
    (∀ i, Monotone (phiExact k hk c i)) ∧
    (∀ i y,
      (res k i % 9 = 2 →
        phiExact k hk c i y =
          phiExact k hk c (shift4 k hk i) (y - 2) +
            fiberMin k hk (fun j => phiExact k hk c j (y + alphaKL - 2)) (tau2 k hk i)) ∧
      (res k i % 9 = 5 →
        phiExact k hk c i y = phiExact k hk c (shift4 k hk i) (y - 2)) ∧
      (res k i % 9 = 8 →
        phiExact k hk c i y =
          phiExact k hk c (shift4 k hk i) (y - 2) +
            fiberMin k hk (fun j => phiExact k hk c j (y + alphaKL - 1)) (tau8 k hk i))) := by
  set L := lamSup k hk
  have hL_ge1 : 1 ≤ L := by linarith [four_thirds_le_lamSup k hk]
  have hL_pos : 0 < L := by linarith
  have heq_all : ∀ i, c i = G_KL k hk L c i := feasible_at_lamSup_eq k hk hc
  refine ⟨?_, ?_, ?_⟩
  · intro i y
    exact mul_pos (by linarith [hc.1 i]) (Real.rpow_pos_of_pos hL_pos y)
  · intro i y1 y2 hle
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL_ge1 hle) (by linarith [hc.1 i])
  · intro i y
    have hci := heq_all i
    have hshift_rpow : (L ^ 2)⁻¹ * L ^ y = L ^ (y - 2) := by
      rw [← rpow_neg_two_eq_inv_sq (le_of_lt hL_pos), ← Real.rpow_add hL_pos]
      congr 1
      ring
    refine ⟨?_, ?_, ?_⟩
    · intro h2
      unfold G_KL f_KL at hci
      simp only [h2, ↓reduceIte] at hci
      have hrpow2 : L ^ (alphaKL - 2) * L ^ y = L ^ (y + alphaKL - 2) := by
        rw [← Real.rpow_add hL_pos]
        congr 1
        ring
      have hmin_scale :
          fiberMin k hk (fun j => phiExact k hk c j (y + alphaKL - 2)) (tau2 k hk i) =
            L ^ (y + alphaKL - 2) * fiberMin k hk c (tau2 k hk i) := by
        have hfun : (fun j => phiExact k hk c j (y + alphaKL - 2)) =
            (fun j => L ^ (y + alphaKL - 2) * c j) := by
          funext j
          unfold phiExact
          ring
        rw [hfun, fiberMin_smul_nonneg k hk (le_of_lt (Real.rpow_pos_of_pos hL_pos _))]
      rw [hmin_scale]
      unfold phiExact
      calc c i * L ^ y
          = ((L ^ 2)⁻¹ * c (shift4 k hk i) +
              L ^ (alphaKL - 2) * fiberMin k hk c (tau2 k hk i)) * L ^ y := by rw [hci]
        _ = c (shift4 k hk i) * ((L ^ 2)⁻¹ * L ^ y) +
              (L ^ (alphaKL - 2) * L ^ y) * fiberMin k hk c (tau2 k hk i) := by ring
        _ = c (shift4 k hk i) * L ^ (y - 2) +
              L ^ (y + alphaKL - 2) * fiberMin k hk c (tau2 k hk i) := by rw [hshift_rpow, hrpow2]
    · intro h5
      unfold G_KL f_KL at hci
      simp only [h5, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 8 by decide,
        ↓reduceIte, add_zero] at hci
      unfold phiExact
      calc c i * L ^ y
          = ((L ^ 2)⁻¹ * c (shift4 k hk i)) * L ^ y := by rw [hci]
        _ = c (shift4 k hk i) * ((L ^ 2)⁻¹ * L ^ y) := by ring
        _ = c (shift4 k hk i) * L ^ (y - 2) := by rw [hshift_rpow]
    · intro h8
      unfold G_KL f_KL at hci
      simp only [h8, show (8 : Nat) ≠ 2 by decide, ↓reduceIte] at hci
      have hrpow8 : L ^ (alphaKL - 1) * L ^ y = L ^ (y + alphaKL - 1) := by
        rw [← Real.rpow_add hL_pos]
        congr 1
        ring
      have hmin_scale :
          fiberMin k hk (fun j => phiExact k hk c j (y + alphaKL - 1)) (tau8 k hk i) =
            L ^ (y + alphaKL - 1) * fiberMin k hk c (tau8 k hk i) := by
        have hfun : (fun j => phiExact k hk c j (y + alphaKL - 1)) =
            (fun j => L ^ (y + alphaKL - 1) * c j) := by
          funext j
          unfold phiExact
          ring
        rw [hfun, fiberMin_smul_nonneg k hk (le_of_lt (Real.rpow_pos_of_pos hL_pos _))]
      rw [hmin_scale]
      unfold phiExact
      calc c i * L ^ y
          = ((L ^ 2)⁻¹ * c (shift4 k hk i) +
              L ^ (alphaKL - 1) * fiberMin k hk c (tau8 k hk i)) * L ^ y := by rw [hci]
        _ = c (shift4 k hk i) * ((L ^ 2)⁻¹ * L ^ y) +
              (L ^ (alphaKL - 1) * L ^ y) * fiberMin k hk c (tau8 k hk i) := by ring
        _ = c (shift4 k hk i) * L ^ (y - 2) +
              L ^ (y + alphaKL - 1) * fiberMin k hk c (tau8 k hk i) := by rw [hshift_rpow, hrpow8]

/-- No lower bound `Δ · μ^y` with `Δ > 0` and `μ > λ_k` can hold for the exact solution `phiExact`
of `I_k` on `[2, ∞)`. -/
theorem sharpness_no_larger_exponent (k : Nat) (hk : 2 ≤ k) {c : Fin (3 ^ (k - 1)) → ℝ}
    (i : Fin (3 ^ (k - 1))) {Δ μ : ℝ} (hΔ : 0 < Δ) (hμ : lamSup k hk < μ) :
    ¬ (∀ y : ℝ, 2 ≤ y → Δ * μ ^ y ≤ phiExact k hk c i y) := by
  intro hbound
  set L := lamSup k hk
  have hL_pos : 0 < L := by linarith [four_thirds_le_lamSup k hk]
  have hμ_pos : 0 < μ := by linarith
  have hratio_gt1 : 1 < μ / L := (one_lt_div hL_pos).mpr hμ
  set x := μ / L - 1
  have hx_pos : 0 < x := by linarith
  rcases exists_nat_gt (max 2 ((c i / Δ) / x)) with ⟨n, hn⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := le_of_lt ((le_max_left _ _).trans_lt hn)
  have hn_big : (c i / Δ) / x < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hbern : 1 + (n : ℝ) * x ≤ (μ / L) ^ n := by
    have h1 : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := one_add_mul_le_pow (by linarith) n
    simpa [x] using h1
  have hpow_gt : c i / Δ < (μ / L) ^ n := by
    have hnx : c i / Δ < (n : ℝ) * x := by
      have := (div_lt_iff₀ hx_pos).mp hn_big
      linarith
    linarith
  have hbn := hbound (n : ℝ) hn2
  unfold phiExact at hbn
  rw [Real.rpow_natCast, Real.rpow_natCast] at hbn
  have hdiv_le : (μ / L) ^ n ≤ c i / Δ := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hL_pos n) hΔ]
    linarith
  linarith

/-! ## 4. Theorem `T4` — Strict monotonicity `λ_k < λ_{k+1}` (`∀ k ≥ 2`) -/

lemma fiberConst_of_lamSup_eq (k : Nat) (hk : 2 ≤ k)
    (heq : lamSup (k + 1) (by omega) = lamSup k hk)
    {c : Fin (3 ^ (k - 1)) → ℝ} (hc : IsFeasible k hk (lamSup k hk) c) :
    ∀ r j, c (lift k hk r j) = fiberMin k hk c r := by
  set L := lamSup k hk
  have hL_pos : 0 < L := by linarith [four_thirds_le_lamSup k hk]
  let u : Fin (3 ^ k) → ℝ := fun i => c (proj (k + 1) (by omega) i)
  have hu_feas : IsFeasible (k + 1) (by omega) L u :=
    isFeasible_lift k hk (le_of_lt hL_pos) hc
  have hu_eq : ∀ M : Fin (3 ^ k), u M = G_KL (k + 1) (by omega) L u M := by
    have h := feasible_at_lamSup_eq (k + 1) (by omega) (heq.symm ▸ hu_feas)
    simpa [heq] using h
  have hc_eq : ∀ m : Fin (3 ^ (k - 1)), c m = G_KL k hk L c m :=
    feasible_at_lamSup_eq k hk hc
  intro r t
  rcases (tau8_bijective k hk).2 r with ⟨⟨m, hm8⟩, htau_m⟩
  rcases tau8_lift_coverage (k + 1) (by omega) m t with ⟨j, hj⟩
  set M := lift (k + 1) (by omega) m j
  have hM_eq := hu_eq M
  have hm_eq := hc_eq m
  have huM : u M = c m := by simp only [u, M, proj_lift]
  have hu_sh : u (shift4 (k + 1) (by omega) M) = c (shift4 k hk m) := by
    simp only [u, M]
    congr 1
    rw [proj_shift4 (k + 1) (by omega), proj_lift]
    rfl
  have hM_mod9 : res (k + 1) M % 9 = 8 := by
    rw [res_lift_mod9 (k + 1) (by omega) m j]
    exact hm8
  have hfm : fiberMin (k + 1) (by omega) u (tau8 (k + 1) (by omega) M) =
      c (tau8 (k + 1) (by omega) M) := fiberMin_lift_const k hk c _
  unfold G_KL f_KL at hM_eq hm_eq
  simp only [hM_mod9, hm8, show (8 : Nat) ≠ 2 by decide, ↓reduceIte] at hM_eq hm_eq
  rw [huM, hu_sh, hfm] at hM_eq
  have hpow_pos : 0 < L ^ (alphaKL - 1) := Real.rpow_pos_of_pos hL_pos _
  have hprod : L ^ (alphaKL - 1) * c (tau8 (k + 1) (by omega) M) =
      L ^ (alphaKL - 1) * fiberMin k hk c (tau8 k hk m) := by linarith
  have hcancel : c (tau8 (k + 1) (by omega) M) = fiberMin k hk c (tau8 k hk m) :=
    mul_left_cancel₀ (ne_of_gt hpow_pos) hprod
  rw [hj] at hcancel
  dsimp only at htau_m
  change c (lift k hk (tau8 k hk m) t) = fiberMin k hk c (tau8 k hk m) at hcancel
  rw [htau_m] at hcancel
  exact hcancel

/-- **Theorem `T4` (`lamSup_strictMono`)**: Strict monotonicity `λ_k < λ_{k+1}` for all `k ≥ 2`
(resolving Krasikov–Lagarias §6 Open Problem). -/
theorem lamSup_strictMono (k : Nat) (hk : 2 ≤ k) :
    lamSup k hk < lamSup (k + 1) (by omega) := by
  induction k, hk using Nat.le_induction with
  | base =>
    by_contra hnot
    have heq : lamSup 3 (by omega) = lamSup 2 (by omega) :=
      le_antisymm (by linarith) (lamSup_mono 2 (by omega))
    rcases lamSup_attained 2 (by omega) with ⟨c, hc, _⟩
    have hconst := fiberConst_of_lamSup_eq 2 (by omega) heq hc
    have hgt1 : 1 < lamSup 2 (by omega) := by linarith [four_thirds_le_lamSup 2 (by omega)]
    exact not_fiberConst_at_k2 hgt1 hc hconst
  | succ k hk ih =>
    by_contra hnot
    have heq : lamSup (k + 1 + 1) (by omega) = lamSup (k + 1) (by omega) :=
      le_antisymm (by linarith) (lamSup_mono (k + 1) (by omega))
    rcases lamSup_attained (k + 1) (by omega) with ⟨c, hc, _⟩
    have hconst := fiberConst_of_lamSup_eq (k + 1) (by omega) heq hc
    have hdesc : IsFeasible k hk (lamSup (k + 1) (by omega)) (fiberMin (k + 1) (by omega) c) :=
      descent_of_fiberConst (k + 1) (by omega) (by omega) hc hconst
    have hmem : lamSup (k + 1) (by omega) ∈ feasibleSet k hk :=
      ⟨by linarith [four_thirds_le_lamSup (k + 1) (by omega)],
        lamSup_le_two (k + 1) (by omega), _, hdesc⟩
    have hle : lamSup (k + 1) (by omega) ≤ lamSup k hk :=
      le_csSup (feasibleSet_bddAbove k hk) hmem
    linarith

end CollatzAnalytic
