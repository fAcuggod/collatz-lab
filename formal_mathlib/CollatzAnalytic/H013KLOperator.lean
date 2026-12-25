module

public import CollatzAnalytic.H013SpineCore
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section

open Finset Filter Topology Set

namespace CollatzAnalytic

/-!
# H013 Nonlinear Krasikov–Lagarias Operator, Spine-Folded Inverse & `T1` Attainment

This module formalizes the Krasikov–Lagarias operator `G_KL`, the spine-folded nonlinear
operator `F_KL = (I - λ⁻² S)⁻¹ ∘ f_KL`, feasibility `IsFeasible`, the critical supremum
`lamSup k`, and **Theorem `T1` (`lamSup_attained`)**:

* `isFeasible_k2_four_thirds` and `lamSup_mono`: explicit base witness at `k = 2, λ = 4/3`
  and fiber-constant lifting monotonicity, giving `4/3 ≤ lamSup k ≤ 2` for all `k ≥ 2`.
* `F_KL_ge_self`, `F_KL_feasible`, `F_KL_strict_pos_of_strict`: exact spine-folded operator
  equivalence and strict global positivity under any single strict inequality (key for `T3`).
* `F_KL_apriori_bound`: a priori cone spread bound `y i ≤ 4^(3^(k-1) - 1) * y j`.
* `lamSup_attained` (`T1`): compactness attainment of `lamSup k` inside `[1, 4^(3^(k-1) - 1)]^N`.
-/

/-! ## 1. Exponent `alphaKL = log 3 / log 2` and basic inequalities -/

/-- The Collatz scaling exponent `α = log_2 3 = log 3 / log 2`. -/
def alphaKL : ℝ :=
  Real.log 3 / Real.log 2

lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

lemma three_halves_lt_alphaKL : (3 / 2 : ℝ) < alphaKL := by
  unfold alphaKL
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) log_two_pos]
  have h1 : (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by
    rw [Real.log_pow]
    norm_num
  have h2 : Real.log 3 * 2 = Real.log ((3 : ℝ) ^ (2 : ℕ)) := by
    rw [Real.log_pow]
    ring
  rw [h1, h2]
  exact Real.log_lt_log (by norm_num) (by norm_num)

lemma one_lt_alphaKL : (1 : ℝ) < alphaKL := by
  linarith [three_halves_lt_alphaKL]

lemma alphaKL_lt_two : alphaKL < 2 := by
  unfold alphaKL
  rw [div_lt_iff₀ log_two_pos]
  have h2 : (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
    rw [Real.log_pow]
    norm_num
  rw [h2]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem two_rpow_alphaKL : (2 : ℝ) ^ alphaKL = 3 := by
  unfold alphaKL
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [mul_div_cancel₀ _ (ne_of_gt log_two_pos)]
  exact Real.exp_log (by norm_num)

/-! ## 2. Weights, fiber minimum, oscillation, and operators `G_KL`, `spineInv`, `F_KL` -/

/-- Branch weight `σ_m(λ)`: `λ^(α-2)` for `m ≡ 2 (mod 9)`, `λ^(α-1)` for `m ≡ 8 (mod 9)`, `0` for `m ≡ 5 (mod 9)`. -/
def sigmaKL (k : Nat) (_hk : 2 ≤ k) (lam : ℝ) (i : Fin (3 ^ (k - 1))) : ℝ :=
  if res k i % 9 = 2 then lam ^ (alphaKL - 2)
  else if res k i % 9 = 8 then lam ^ (alphaKL - 1)
  else 0

lemma sigmaKL_nonneg (k : Nat) (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (i : Fin (3 ^ (k - 1))) : 0 ≤ sigmaKL k hk lam i := by
  unfold sigmaKL
  split_ifs
  · exact Real.rpow_nonneg hlam _
  · exact Real.rpow_nonneg hlam _
  · exact le_refl 0

/-- Fiber minimum `c̄_{k-1}(r) = min_{j ∈ Fin 3} c(r + j · 3^(k-1))`. -/
def fiberMin (k : Nat) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ)
    (r : Fin (3 ^ (k - 2))) : ℝ :=
  min (c (lift k hk r 0)) (min (c (lift k hk r 1)) (c (lift k hk r 2)))

lemma fiberMin_le (k : Nat) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ)
    (r : Fin (3 ^ (k - 2))) (j : Fin 3) :
    fiberMin k hk c r ≤ c (lift k hk r j) := by
  unfold fiberMin
  match j with
  | ⟨0, _⟩ => exact min_le_left _ _
  | ⟨1, _⟩ => exact (min_le_right _ _).trans (min_le_left _ _)
  | ⟨2, _⟩ => exact (min_le_right _ _).trans (min_le_right _ _)

lemma le_fiberMin (k : Nat) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ)
    (r : Fin (3 ^ (k - 2))) {x : ℝ} (h : ∀ j : Fin 3, x ≤ c (lift k hk r j)) :
    x ≤ fiberMin k hk c r := by
  unfold fiberMin
  exact le_min (h 0) (le_min (h 1) (h 2))

lemma fiberMin_mono (k : Nat) (hk : 2 ≤ k) {c1 c2 : Fin (3 ^ (k - 1)) → ℝ}
    (hle : ∀ i, c1 i ≤ c2 i) (r : Fin (3 ^ (k - 2))) :
    fiberMin k hk c1 r ≤ fiberMin k hk c2 r :=
  le_fiberMin k hk c2 r (fun j => (fiberMin_le k hk c1 r j).trans (hle _))

lemma fiberMin_nonneg (k : Nat) (hk : 2 ≤ k) {c : Fin (3 ^ (k - 1)) → ℝ}
    (hc : ∀ i, 0 ≤ c i) (r : Fin (3 ^ (k - 2))) :
    0 ≤ fiberMin k hk c r :=
  le_fiberMin k hk c r (fun _ => hc _)

lemma fiberMin_smul_nonneg (k : Nat) (hk : 2 ≤ k) {a : ℝ} (ha : 0 ≤ a)
    (c : Fin (3 ^ (k - 1)) → ℝ) (r : Fin (3 ^ (k - 2))) :
    fiberMin k hk (fun i => a * c i) r = a * fiberMin k hk c r := by
  unfold fiberMin
  rw [← mul_min_of_nonneg _ _ ha, ← mul_min_of_nonneg _ _ ha]

lemma fiberMin_lift_const (k : Nat) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ)
    (r : Fin (3 ^ (k - 1))) :
    fiberMin (k + 1) (by omega) (fun i => c (proj (k + 1) (by omega) i)) r = c r := by
  unfold fiberMin
  simp only [proj_lift, min_self]

/-- Fiber oscillation `osc_k(c; r) = (1/3) ∑_{j ∈ Fin 3} c(lift r j) - fiberMin c r`. -/
def fiberOsc (k : Nat) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ)
    (r : Fin (3 ^ (k - 2))) : ℝ :=
  (1 / 3 : ℝ) * (∑ j : Fin 3, c (lift k hk r j)) - fiberMin k hk c r

theorem fiberOsc_nonneg (k : Nat) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ)
    (r : Fin (3 ^ (k - 2))) : 0 ≤ fiberOsc k hk c r := by
  unfold fiberOsc
  rw [Fin.sum_univ_three]
  have h0 := fiberMin_le k hk c r 0
  have h1 := fiberMin_le k hk c r 1
  have h2 := fiberMin_le k hk c r 2
  linarith

/-- Branch forcing term `f_{k,λ}(c)(i) = σ_i(λ) · c̄_{k-1}(τ_k(i))` (and `0` at `5 mod 9`). -/
def f_KL (k : Nat) (hk : 2 ≤ k) (lam : ℝ) (c : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) : ℝ :=
  if res k i % 9 = 2 then lam ^ (alphaKL - 2) * fiberMin k hk c (tau2 k hk i)
  else if res k i % 9 = 8 then lam ^ (alphaKL - 1) * fiberMin k hk c (tau8 k hk i)
  else 0

lemma f_KL_nonneg (k : Nat) (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    {c : Fin (3 ^ (k - 1)) → ℝ} (hc : ∀ i, 0 ≤ c i) (i : Fin (3 ^ (k - 1))) :
    0 ≤ f_KL k hk lam c i := by
  unfold f_KL
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg hlam _) (fiberMin_nonneg k hk hc _)
  · exact mul_nonneg (Real.rpow_nonneg hlam _) (fiberMin_nonneg k hk hc _)
  · exact le_refl 0

lemma f_KL_mono (k : Nat) (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    {c1 c2 : Fin (3 ^ (k - 1)) → ℝ} (hle : ∀ i, c1 i ≤ c2 i) (i : Fin (3 ^ (k - 1))) :
    f_KL k hk lam c1 i ≤ f_KL k hk lam c2 i := by
  unfold f_KL
  split_ifs
  · exact mul_le_mul_of_nonneg_left (fiberMin_mono k hk hle _) (Real.rpow_nonneg hlam _)
  · exact mul_le_mul_of_nonneg_left (fiberMin_mono k hk hle _) (Real.rpow_nonneg hlam _)
  · exact le_refl 0

lemma f_KL_smul_nonneg (k : Nat) (hk : 2 ≤ k) (lam : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (c : Fin (3 ^ (k - 1)) → ℝ) (i : Fin (3 ^ (k - 1))) :
    f_KL k hk lam (fun j => a * c j) i = a * f_KL k hk lam c i := by
  unfold f_KL
  split_ifs
  · rw [fiberMin_smul_nonneg k hk ha]; ring
  · rw [fiberMin_smul_nonneg k hk ha]; ring
  · ring

/-- Nonlinear Krasikov–Lagarias operator `(G_{k,λ} c)(i) = λ⁻² c(shift4 i) + f_{k,λ}(c)(i)`. -/
def G_KL (k : Nat) (hk : 2 ≤ k) (lam : ℝ) (c : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) : ℝ :=
  (lam ^ 2)⁻¹ * c (shift4 k hk i) + f_KL k hk lam c i

lemma rpow_neg_two_eq_inv_sq {lam : ℝ} (hlam : 0 ≤ lam) :
    lam ^ (-2 : ℝ) = (lam ^ 2)⁻¹ := by
  rw [Real.rpow_neg hlam, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma G_KL_eq_rpow (k : Nat) (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (c : Fin (3 ^ (k - 1)) → ℝ) (i : Fin (3 ^ (k - 1))) :
    G_KL k hk lam c i = lam ^ (-2 : ℝ) * c (shift4 k hk i) + f_KL k hk lam c i := by
  unfold G_KL
  rw [rpow_neg_two_eq_inv_sq hlam]

lemma G_KL_smul_nonneg (k : Nat) (hk : 2 ≤ k) (lam : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (c : Fin (3 ^ (k - 1)) → ℝ) (i : Fin (3 ^ (k - 1))) :
    G_KL k hk lam (fun j => a * c j) i = a * G_KL k hk lam c i := by
  unfold G_KL
  rw [f_KL_smul_nonneg k hk lam ha]
  ring

/-- Exact linear spine inverse `(I - q S)⁻¹ v` along the single Hamiltonian `shift4` cycle. -/
def spineInv (k : Nat) (hk : 2 ≤ k) (q : ℝ) (v : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) : ℝ :=
  (1 - q ^ (3 ^ (k - 1)))⁻¹ *
    ∑ t : Fin (3 ^ (k - 1)), q ^ t.val * v ((shift4 k hk)^[t.val] i)

/-- Spine-folded nonlinear operator `F_{k,λ}(c) = (I - λ⁻² S)⁻¹ f_{k,λ}(c)`. -/
def F_KL (k : Nat) (hk : 2 ≤ k) (lam : ℝ) (c : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) : ℝ :=
  spineInv k hk (lam ^ 2)⁻¹ (f_KL k hk lam c) i

lemma rpow_neg_two_mul_nat {lam : ℝ} (hlam : 0 ≤ lam) (t : Nat) :
    lam ^ (-(2 * (t : ℝ))) = ((lam ^ 2)⁻¹) ^ t := by
  rw [Real.rpow_neg hlam, show (2 * (t : ℝ)) = ((2 * t : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_mul, inv_pow]

theorem F_KL_eq_rpow (k : Nat) (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (c : Fin (3 ^ (k - 1)) → ℝ) (i : Fin (3 ^ (k - 1))) :
    F_KL k hk lam c i =
      (1 - lam ^ (-(2 * (3 ^ (k - 1) : ℝ))))⁻¹ *
        ∑ t : Fin (3 ^ (k - 1)),
          lam ^ (-(2 * (t.val : ℝ))) * f_KL k hk lam c ((shift4 k hk)^[t.val] i) := by
  unfold F_KL spineInv
  have hN : lam ^ (-(2 * (3 ^ (k - 1) : ℝ))) = ((lam ^ 2)⁻¹) ^ (3 ^ (k - 1)) := by
    simpa [Nat.cast_pow] using rpow_neg_two_mul_nat hlam (3 ^ (k - 1))
  rw [hN]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [rpow_neg_two_mul_nat hlam t.val]

/-- Feasibility of the untruncated Krasikov–Lagarias system `L_k^NT(λ)`. -/
def IsFeasible (k : Nat) (hk : 2 ≤ k) (lam : ℝ) (c : Fin (3 ^ (k - 1)) → ℝ) : Prop :=
  (∀ i, 1 ≤ c i) ∧ (∀ i, c i ≤ G_KL k hk lam c i)

/-- The set of feasible parameters `λ ∈ [1, 2]` at level `k`. -/
def feasibleSet (k : Nat) (hk : 2 ≤ k) : Set ℝ :=
  {lam | 1 ≤ lam ∧ lam ≤ 2 ∧ ∃ c, IsFeasible k hk lam c}

/-- The critical Krasikov–Lagarias exponent `λ_k = sup {λ ∈ [1, 2] | L_k^NT(λ) feasible}`. -/
def lamSup (k : Nat) (hk : 2 ≤ k) : ℝ :=
  sSup (feasibleSet k hk)

/-! ## 3. Base witness `k = 2, λ = 4/3` and fiber-constant lifting monotonicity -/

lemma eight_sevenths_le_rpow_four_thirds :
    (8 / 7 : ℝ) ≤ (4 / 3 : ℝ) ^ (alphaKL - 1) := by
  have h_exp : (1 : ℝ) ≤ 2 * (alphaKL - 1) := by linarith [three_halves_lt_alphaKL]
  have h_rpow : (4 / 3 : ℝ) ^ (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (2 * (alphaKL - 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h_exp
  have h_sq_eq : (4 / 3 : ℝ) ^ (2 * (alphaKL - 1)) = ((4 / 3 : ℝ) ^ (alphaKL - 1)) ^ (2 : ℕ) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_num : (8 / 7 : ℝ) ^ (2 : ℕ) ≤ (4 / 3 : ℝ) ^ (1 : ℝ) := by norm_num
  have h_sq : (8 / 7 : ℝ) ^ (2 : ℕ) ≤ ((4 / 3 : ℝ) ^ (alphaKL - 1)) ^ (2 : ℕ) :=
    h_num.trans (h_sq_eq ▸ h_rpow)
  have h_nonneg : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ (alphaKL - 1) := Real.rpow_nonneg (by norm_num) _
  nlinarith

lemma six_sevenths_le_rpow_four_thirds :
    (6 / 7 : ℝ) ≤ (4 / 3 : ℝ) ^ (alphaKL - 2) := by
  have h8 := eight_sevenths_le_rpow_four_thirds
  have hsplit : (4 / 3 : ℝ) ^ (alphaKL - 2) = (4 / 3 : ℝ) ^ (alphaKL - 1) * (4 / 3 : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4 / 3)]
    congr 1
    ring
  have hinv : (4 / 3 : ℝ) ^ (-1 : ℝ) = (3 / 4 : ℝ) := by
    rw [Real.rpow_neg_one]
    norm_num
  rw [hsplit, hinv]
  linarith

/-- Explicit rational witness certifying feasibility of `L_2^NT(4/3)`. -/
theorem isFeasible_k2_four_thirds :
    ∃ c : Fin (3 ^ (2 - 1)) → ℝ, IsFeasible 2 (by omega) (4 / 3) c := by
  let c : Fin (3 ^ (2 - 1)) → ℝ := fun i =>
    match i.val with
    | 0 => (16 / 9 : ℝ)
    | 1 => 1
    | _ => (191 / 112 : ℝ)
  refine ⟨c, ?_, ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ => simp only [c]; norm_num
    | ⟨1, _⟩ => simp only [c]; norm_num
    | ⟨2, _⟩ => simp only [c]; norm_num
  · have hmin : fiberMin 2 (by omega) c ⟨0, by decide⟩ = 1 := by
      unfold fiberMin
      have h0 : c (lift 2 (by omega) ⟨0, by decide⟩ 0) = 16 / 9 := rfl
      have h1 : c (lift 2 (by omega) ⟨0, by decide⟩ 1) = 1 := rfl
      have h2 : c (lift 2 (by omega) ⟨0, by decide⟩ 2) = 191 / 112 := rfl
      rw [h0, h1, h2]
      norm_num
    have h87 := eight_sevenths_le_rpow_four_thirds
    have h67 := six_sevenths_le_rpow_four_thirds
    intro i
    match i with
    | ⟨0, _⟩ =>
      have hres : res 2 ⟨0, by decide⟩ % 9 = 2 := by decide
      have hsh : shift4 2 (by omega) ⟨0, by decide⟩ = ⟨2, by decide⟩ := by decide
      have htau : tau2 2 (by omega) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
      simp only [G_KL, f_KL, hres, ↓reduceIte, hsh, htau, hmin, mul_one]
      have hc0 : c ⟨0, by decide⟩ = 16 / 9 := rfl
      have hc2 : c ⟨2, by decide⟩ = 191 / 112 := rfl
      rw [hc0, hc2]
      linarith
    | ⟨1, _⟩ =>
      have hres2 : res 2 ⟨1, by decide⟩ % 9 ≠ 2 := by decide
      have hres8 : res 2 ⟨1, by decide⟩ % 9 ≠ 8 := by decide
      have hsh : shift4 2 (by omega) ⟨1, by decide⟩ = ⟨0, by decide⟩ := by decide
      simp only [G_KL, f_KL, hres2, hres8, ↓reduceIte, hsh, add_zero]
      have hc1 : c ⟨1, by decide⟩ = 1 := rfl
      have hc0 : c ⟨0, by decide⟩ = 16 / 9 := rfl
      rw [hc1, hc0]
      norm_num
    | ⟨2, _⟩ =>
      have hres8 : res 2 ⟨2, by decide⟩ % 9 = 8 := by decide
      have hsh : shift4 2 (by omega) ⟨2, by decide⟩ = ⟨1, by decide⟩ := by decide
      have htau : tau8 2 (by omega) ⟨2, by decide⟩ = ⟨0, by decide⟩ := by decide
      simp only [G_KL, f_KL, hres8, show (8 : Nat) ≠ 2 by decide, ↓reduceIte, hsh, htau, hmin,
        mul_one]
      have hc2 : c ⟨2, by decide⟩ = 191 / 112 := rfl
      have hc1 : c ⟨1, by decide⟩ = 1 := rfl
      rw [hc2, hc1]
      linarith

/-- Fiber-constant lifting `u(m + j · 3^k) = c(m)` preserves feasibility from level `k` to `k + 1`. -/
theorem isFeasible_lift (k : Nat) (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    {c : Fin (3 ^ (k - 1)) → ℝ} (hc : IsFeasible k hk lam c) :
    IsFeasible (k + 1) (by omega) lam (fun i => c (proj (k + 1) (by omega) i)) := by
  let u : Fin (3 ^ k) → ℝ := fun i => c (proj (k + 1) (by omega) i)
  refine ⟨fun i => hc.1 (proj (k + 1) (by omega) i), ?_⟩
  intro i
  set m := proj (k + 1) (by omega) i
  have hm_ineq : c m ≤ G_KL k hk lam c m := hc.2 m
  have hsh : u (shift4 (k + 1) (by omega) i) = c (shift4 k hk m) := by
    simp only [u, m]
    congr 1
    exact proj_shift4 (k + 1) (by omega) i
  have hmod9 : res (k + 1) i % 9 = res k m % 9 := res_proj_mod9 (k + 1) (by omega) i
  have hf_le : f_KL k hk lam c m ≤ f_KL (k + 1) (by omega) lam u i := by
    unfold f_KL
    rw [hmod9]
    split_ifs with h2 h8
    · refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hlam _)
      have hfm : fiberMin (k + 1) (by omega) u (tau2 (k + 1) (by omega) i) =
          c (tau2 (k + 1) (by omega) i) := fiberMin_lift_const k hk c _
      rw [hfm]
      have hproj : proj k hk (tau2 (k + 1) (by omega) i) = tau2 k hk m :=
        proj_tau2 (k + 1) (by omega) i
      have hdecomp := lift_proj_fiberIdx k hk (tau2 (k + 1) (by omega) i)
      rw [hproj] at hdecomp
      rw [← hdecomp]
      exact fiberMin_le k hk c (tau2 k hk m) (fiberIdx k hk (tau2 (k + 1) (by omega) i))
    · refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hlam _)
      have hfm : fiberMin (k + 1) (by omega) u (tau8 (k + 1) (by omega) i) =
          c (tau8 (k + 1) (by omega) i) := fiberMin_lift_const k hk c _
      rw [hfm]
      have hproj : proj k hk (tau8 (k + 1) (by omega) i) = tau8 k hk m :=
        proj_tau8 (k + 1) (by omega) i
      have hdecomp := lift_proj_fiberIdx k hk (tau8 (k + 1) (by omega) i)
      rw [hproj] at hdecomp
      rw [← hdecomp]
      exact fiberMin_le k hk c (tau8 k hk m) (fiberIdx k hk (tau8 (k + 1) (by omega) i))
    · exact le_refl 0
  change c m ≤ G_KL (k + 1) (by omega) lam u i
  unfold G_KL at hm_ineq ⊢
  rw [hsh]
  linarith

lemma feasibleSet_mono (k : Nat) (hk : 2 ≤ k) :
    feasibleSet k hk ⊆ feasibleSet (k + 1) (by omega) := by
  intro lam ⟨h1, h2, c, hc⟩
  exact ⟨h1, h2, _, isFeasible_lift k hk (by linarith) hc⟩

lemma four_thirds_mem_feasibleSet (k : Nat) (hk : 2 ≤ k) :
    (4 / 3 : ℝ) ∈ feasibleSet k hk := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨by norm_num, by norm_num, isFeasible_k2_four_thirds⟩
  | succ k hk ih =>
    exact feasibleSet_mono k hk ih

lemma feasibleSet_nonempty (k : Nat) (hk : 2 ≤ k) :
    (feasibleSet k hk).Nonempty :=
  ⟨4 / 3, four_thirds_mem_feasibleSet k hk⟩

lemma feasibleSet_bddAbove (k : Nat) (hk : 2 ≤ k) :
    BddAbove (feasibleSet k hk) :=
  ⟨2, fun _ h => h.2.1⟩

/-- Weak monotonicity of the critical supremum: `λ_k ≤ λ_{k+1}` for all `k ≥ 2`. -/
theorem lamSup_mono (k : Nat) (hk : 2 ≤ k) :
    lamSup k hk ≤ lamSup (k + 1) (by omega) :=
  csSup_le_csSup (feasibleSet_bddAbove (k + 1) (by omega))
    (feasibleSet_nonempty k hk) (feasibleSet_mono k hk)

/-- Uniform lower bound `4/3 ≤ λ_k` for all `k ≥ 2`. -/
theorem four_thirds_le_lamSup (k : Nat) (hk : 2 ≤ k) :
    (4 / 3 : ℝ) ≤ lamSup k hk :=
  le_csSup (feasibleSet_bddAbove k hk) (four_thirds_mem_feasibleSet k hk)

/-- Uniform upper bound `λ_k ≤ 2` for all `k ≥ 2`. -/
theorem lamSup_le_two (k : Nat) (hk : 2 ≤ k) :
    lamSup k hk ≤ 2 :=
  csSup_le (feasibleSet_nonempty k hk) (fun _ h => h.2.1)

/-! ## 4. Spine-folded inverse identities, strict positivity, and a priori cone bound -/

lemma sum_range_sub_shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, (f t - f (t + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma one_sub_pow_pos_of_mem_Ico {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N : Nat} (hN : 0 < N) :
    0 < 1 - q ^ N := by
  have hlt : q ^ N < 1 := pow_lt_one₀ hq0 hq1 (by omega)
  linarith

lemma inv_sq_mem_Ioo {lam : ℝ} (hlam : 1 < lam) :
    0 < (lam ^ 2)⁻¹ ∧ (lam ^ 2)⁻¹ < 1 := by
  have hsq : 1 < lam ^ 2 := by nlinarith
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hsq⟩

/-- Exact right-inverse identity: `(I - q S) (spineInv q v) = v`. -/
theorem spineInv_shift_identity (k : Nat) (hk : 2 ≤ k) {q : ℝ}
    (hq : 1 - q ^ (3 ^ (k - 1)) ≠ 0) (v : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) :
    spineInv k hk q v i - q * spineInv k hk q v (shift4 k hk i) = v i := by
  unfold spineInv
  have hmul :
      ∑ t : Fin (3 ^ (k - 1)), q ^ t.val * v ((shift4 k hk)^[t.val] i) -
        q * ∑ t : Fin (3 ^ (k - 1)), q ^ t.val * v ((shift4 k hk)^[t.val] (shift4 k hk i)) =
      (1 - q ^ (3 ^ (k - 1))) * v i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm :
        (∑ t : Fin (3 ^ (k - 1)),
            (q ^ t.val * v ((shift4 k hk)^[t.val] i) -
              q * (q ^ t.val * v ((shift4 k hk)^[t.val] (shift4 k hk i))))) =
          ∑ t ∈ Finset.range (3 ^ (k - 1)),
            (q ^ t * v ((shift4 k hk)^[t] i) - q ^ (t + 1) * v ((shift4 k hk)^[t + 1] i)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Function.iterate_succ_apply (shift4 k hk) t.val i, Nat.succ_eq_add_one, pow_succ']
      ring
    rw [hterm, sum_range_sub_shift (fun t => q ^ t * v ((shift4 k hk)^[t] i)) (3 ^ (k - 1))]
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]
    rw [shift4_iter_period k hk i]
    ring
  calc (1 - q ^ (3 ^ (k - 1)))⁻¹ *
          ∑ t : Fin (3 ^ (k - 1)), q ^ t.val * v ((shift4 k hk)^[t.val] i) -
        q * ((1 - q ^ (3 ^ (k - 1)))⁻¹ *
          ∑ t : Fin (3 ^ (k - 1)), q ^ t.val * v ((shift4 k hk)^[t.val] (shift4 k hk i)))
      = (1 - q ^ (3 ^ (k - 1)))⁻¹ *
          (∑ t : Fin (3 ^ (k - 1)), q ^ t.val * v ((shift4 k hk)^[t.val] i) -
          q * ∑ t : Fin (3 ^ (k - 1)),
            q ^ t.val * v ((shift4 k hk)^[t.val] (shift4 k hk i))) := by ring
    _ = (1 - q ^ (3 ^ (k - 1)))⁻¹ * ((1 - q ^ (3 ^ (k - 1))) * v i) := by rw [hmul]
    _ = v i := inv_mul_cancel_left₀ hq (v i)

/-- Exact left-inverse identity: `spineInv q ((I - q S) c) = c`. -/
theorem spineInv_self_sub_shift (k : Nat) (hk : 2 ≤ k) {q : ℝ}
    (hq : 1 - q ^ (3 ^ (k - 1)) ≠ 0) (c : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) :
    spineInv k hk q (fun j => c j - q * c (shift4 k hk j)) i = c i := by
  unfold spineInv
  dsimp only
  have hsum :
      ∑ t : Fin (3 ^ (k - 1)),
        q ^ t.val * (c ((shift4 k hk)^[t.val] i) - q * c (shift4 k hk ((shift4 k hk)^[t.val] i))) =
      (1 - q ^ (3 ^ (k - 1))) * c i := by
    have hterm :
        (∑ t : Fin (3 ^ (k - 1)),
          q ^ t.val * (c ((shift4 k hk)^[t.val] i) - q * c (shift4 k hk ((shift4 k hk)^[t.val] i)))) =
          ∑ t ∈ Finset.range (3 ^ (k - 1)),
            (q ^ t * c ((shift4 k hk)^[t] i) - q ^ (t + 1) * c ((shift4 k hk)^[t + 1] i)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Function.iterate_succ_apply' (shift4 k hk) t.val i, Nat.succ_eq_add_one, pow_succ']
      ring
    rw [hterm, sum_range_sub_shift (fun t => q ^ t * c ((shift4 k hk)^[t] i)) (3 ^ (k - 1))]
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]
    rw [shift4_iter_period k hk i]
    ring
  rw [hsum, inv_mul_cancel_left₀ hq (c i)]

lemma spineInv_sub (k : Nat) (hk : 2 ≤ k) (q : ℝ) (v w : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) :
    spineInv k hk q (fun j => v j - w j) i = spineInv k hk q v i - spineInv k hk q w i := by
  unfold spineInv
  have h : (∑ t : Fin (3 ^ (k - 1)), q ^ t.val * (v ((shift4 k hk)^[t.val] i) - w ((shift4 k hk)^[t.val] i))) =
      (∑ t : Fin (3 ^ (k - 1)), q ^ t.val * v ((shift4 k hk)^[t.val] i)) -
      (∑ t : Fin (3 ^ (k - 1)), q ^ t.val * w ((shift4 k hk)^[t.val] i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [h]
  ring

lemma spineInv_mono (k : Nat) (hk : 2 ≤ k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {v w : Fin (3 ^ (k - 1)) → ℝ} (hle : ∀ j, v j ≤ w j) (i : Fin (3 ^ (k - 1))) :
    spineInv k hk q v i ≤ spineInv k hk q w i := by
  unfold spineInv
  have hden : 0 < 1 - q ^ (3 ^ (k - 1)) :=
    one_sub_pow_pos_of_mem_Ico hq0 hq1 (Nat.pow_pos (by decide))
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hden))
  refine Finset.sum_le_sum fun t _ => ?_
  exact mul_le_mul_of_nonneg_left (hle _) (pow_nonneg hq0 _)

lemma spineInv_nonneg (k : Nat) (hk : 2 ≤ k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {v : Fin (3 ^ (k - 1)) → ℝ} (hv : ∀ j, 0 ≤ v j) (i : Fin (3 ^ (k - 1))) :
    0 ≤ spineInv k hk q v i := by
  have h0 : spineInv k hk q (fun _ => 0) i = 0 := by simp [spineInv]
  rw [← h0]
  exact spineInv_mono k hk hq0 hq1 hv i

lemma spineInv_pos_of_nonneg_of_pos (k : Nat) (hk : 2 ≤ k) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {v : Fin (3 ^ (k - 1)) → ℝ} (hv : ∀ j, 0 ≤ v j) (hpos : ∃ j₀, 0 < v j₀)
    (i : Fin (3 ^ (k - 1))) :
    0 < spineInv k hk q v i := by
  rcases hpos with ⟨j₀, hj₀⟩
  rcases shift4_orbit_surj k hk i j₀ with ⟨t, ht, hreach⟩
  unfold spineInv
  have hden : 0 < 1 - q ^ (3 ^ (k - 1)) :=
    one_sub_pow_pos_of_mem_Ico (le_of_lt hq0) hq1 (Nat.pow_pos (by decide))
  refine mul_pos (inv_pos.mpr hden) ?_
  have hterm_pos : 0 < q ^ t * v ((shift4 k hk)^[t] i) := by
    rw [hreach]
    exact mul_pos (pow_pos hq0 t) hj₀
  have hle : q ^ t * v ((shift4 k hk)^[t] i) ≤
      ∑ s : Fin (3 ^ (k - 1)), q ^ s.val * v ((shift4 k hk)^[s.val] i) :=
    Finset.single_le_sum (f := fun s : Fin (3 ^ (k - 1)) => q ^ s.val * v ((shift4 k hk)^[s.val] i))
      (fun s _ => mul_nonneg (pow_nonneg (le_of_lt hq0) s.val) (hv _))
      (Finset.mem_univ ⟨t, ht⟩)
  linarith

/-- Spine-folded domination: for `λ > 1`, `c ≤ G_{k,λ}(c)` implies `c ≤ F_{k,λ}(c)`. -/
theorem F_KL_ge_self (k : Nat) (hk : 2 ≤ k) {lam : ℝ} (hlam : 1 < lam)
    {c : Fin (3 ^ (k - 1)) → ℝ} (hc : ∀ i, c i ≤ G_KL k hk lam c i) :
    ∀ i, c i ≤ F_KL k hk lam c i := by
  rcases inv_sq_mem_Ioo hlam with ⟨hq0, hq1⟩
  have hden : 1 - ((lam ^ 2)⁻¹) ^ (3 ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hq0) hq1 (Nat.pow_pos (by decide)))
  intro i
  rw [← spineInv_self_sub_shift k hk hden c i]
  refine spineInv_mono k hk (le_of_lt hq0) hq1 ?_ i
  intro j
  have hj := hc j
  unfold G_KL at hj
  linarith

/-- Spine-folded self-feasibility: for `λ > 1`, `c ≤ G_{k,λ}(c)` implies `y := F_{k,λ}(c)` satisfies `y ≤ G_{k,λ}(y)`. -/
theorem F_KL_le_G_KL (k : Nat) (hk : 2 ≤ k) {lam : ℝ} (hlam : 1 < lam)
    {c : Fin (3 ^ (k - 1)) → ℝ} (hc : ∀ i, c i ≤ G_KL k hk lam c i) :
    ∀ i, F_KL k hk lam c i ≤ G_KL k hk lam (F_KL k hk lam c) i := by
  rcases inv_sq_mem_Ioo hlam with ⟨hq0, hq1⟩
  have hden : 1 - ((lam ^ 2)⁻¹) ^ (3 ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hq0) hq1 (Nat.pow_pos (by decide)))
  have hge : ∀ j, c j ≤ F_KL k hk lam c j := F_KL_ge_self k hk hlam hc
  intro i
  have hid : F_KL k hk lam c i - (lam ^ 2)⁻¹ * F_KL k hk lam c (shift4 k hk i) =
      f_KL k hk lam c i := spineInv_shift_identity k hk hden (f_KL k hk lam c) i
  have hmono : f_KL k hk lam c i ≤ f_KL k hk lam (F_KL k hk lam c) i :=
    f_KL_mono k hk (by linarith) hge i
  unfold G_KL
  linarith

/-- Feasibility preservation under `F_KL`: `IsFeasible k hk lam c → IsFeasible k hk lam (F_KL k hk lam c)`. -/
theorem F_KL_feasible (k : Nat) (hk : 2 ≤ k) {lam : ℝ} (hlam : 1 < lam)
    {c : Fin (3 ^ (k - 1)) → ℝ} (hc : IsFeasible k hk lam c) :
    IsFeasible k hk lam (F_KL k hk lam c) :=
  ⟨fun i => (hc.1 i).trans (F_KL_ge_self k hk hlam hc.2 i), F_KL_le_G_KL k hk hlam hc.2⟩

/-- Global strict positivity under a single strict inequality (key lemma for `T3`). -/
theorem F_KL_strict_pos_of_strict (k : Nat) (hk : 2 ≤ k) {lam : ℝ} (hlam : 1 < lam)
    {c : Fin (3 ^ (k - 1)) → ℝ} (hc : ∀ i, c i ≤ G_KL k hk lam c i)
    (hstrict : ∃ i₀, c i₀ < G_KL k hk lam c i₀) :
    ∀ i, c i < F_KL k hk lam c i := by
  rcases inv_sq_mem_Ioo hlam with ⟨hq0, hq1⟩
  have hden : 1 - ((lam ^ 2)⁻¹) ^ (3 ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hq0) hq1 (Nat.pow_pos (by decide)))
  let v : Fin (3 ^ (k - 1)) → ℝ :=
    fun j => f_KL k hk lam c j - (c j - (lam ^ 2)⁻¹ * c (shift4 k hk j))
  have hv_nonneg : ∀ j, 0 ≤ v j := by
    intro j
    have hj := hc j
    unfold G_KL at hj
    dsimp only [v]
    linarith
  have hv_pos : ∃ j₀, 0 < v j₀ := by
    rcases hstrict with ⟨i₀, hi₀⟩
    unfold G_KL at hi₀
    exact ⟨i₀, by dsimp only [v]; linarith⟩
  intro i
  have hpos := spineInv_pos_of_nonneg_of_pos k hk hq0 hq1 hv_nonneg hv_pos i
  have hsub : spineInv k hk (lam ^ 2)⁻¹ v i = F_KL k hk lam c i - c i := by
    dsimp only [v, F_KL]
    rw [spineInv_sub, spineInv_self_sub_shift k hk hden c i]
  linarith

/-- A priori cone spread bound along the single Hamiltonian `shift4` cycle:
for `1 < λ ≤ 2` and `c ≥ 0`, `y = F_{k,λ}(c)` satisfies `y i ≤ 4^(3^(k-1) - 1) * y j`. -/
theorem F_KL_apriori_bound (k : Nat) (hk : 2 ≤ k) {lam : ℝ} (hlam1 : 1 < lam) (hlam2 : lam ≤ 2)
    {c : Fin (3 ^ (k - 1)) → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ∀ i j, F_KL k hk lam c i ≤ (4 : ℝ) ^ (3 ^ (k - 1) - 1) * F_KL k hk lam c j := by
  rcases inv_sq_mem_Ioo hlam1 with ⟨hq0, hq1⟩
  have hden : 1 - ((lam ^ 2)⁻¹) ^ (3 ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hq0) hq1 (Nat.pow_pos (by decide)))
  set y := F_KL k hk lam c
  have hy_nonneg : ∀ j, 0 ≤ y j := fun j =>
    spineInv_nonneg k hk (le_of_lt hq0) hq1 (fun l => f_KL_nonneg k hk (by linarith) hc l) j
  have hstep : ∀ u, y (shift4 k hk u) ≤ lam ^ 2 * y u := by
    intro u
    have hid := spineInv_shift_identity k hk hden (f_KL k hk lam c) u
    have hf0 : 0 ≤ f_KL k hk lam c u := f_KL_nonneg k hk (by linarith) hc u
    have hge : (lam ^ 2)⁻¹ * y (shift4 k hk u) ≤ y u := by
      change (lam ^ 2)⁻¹ * spineInv k hk (lam ^ 2)⁻¹ (f_KL k hk lam c) (shift4 k hk u) ≤
        spineInv k hk (lam ^ 2)⁻¹ (f_KL k hk lam c) u
      linarith
    have hsq_pos : 0 < lam ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hsq_pos)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hsq_pos), one_mul] at hmul
  have hiter : ∀ t u, y ((shift4 k hk)^[t] u) ≤ (lam ^ 2) ^ t * y u := by
    intro t
    induction t with
    | zero =>
      intro u
      simp
    | succ t ih =>
      intro u
      rw [Function.iterate_succ_apply']
      calc y (shift4 k hk ((shift4 k hk)^[t] u))
          ≤ lam ^ 2 * y ((shift4 k hk)^[t] u) := hstep _
        _ ≤ lam ^ 2 * ((lam ^ 2) ^ t * y u) :=
            mul_le_mul_of_nonneg_left (ih u) (by nlinarith)
        _ = (lam ^ 2) ^ (t + 1) * y u := by rw [pow_succ']; ring
  intro i j
  rcases shift4_orbit_surj k hk j i with ⟨t, ht, hreach⟩
  have ht_le : t ≤ 3 ^ (k - 1) - 1 := by omega
  have hsq_le : lam ^ 2 ≤ 4 := by nlinarith
  have hpow_le : (lam ^ 2) ^ t ≤ (4 : ℝ) ^ (3 ^ (k - 1) - 1) := by
    calc (lam ^ 2) ^ t
        ≤ (4 : ℝ) ^ t := pow_le_pow_left₀ (by nlinarith) hsq_le t
      _ ≤ (4 : ℝ) ^ (3 ^ (k - 1) - 1) := pow_le_pow_right₀ (by norm_num) ht_le
  calc y i = y ((shift4 k hk)^[t] j) := by rw [hreach]
    _ ≤ (lam ^ 2) ^ t * y j := hiter t j
    _ ≤ (4 : ℝ) ^ (3 ^ (k - 1) - 1) * y j :=
        mul_le_mul_of_nonneg_right hpow_le (hy_nonneg j)

/-! ## 5. Continuity of `G_KL` and Theorem `T1` (`lamSup_attained`) -/

lemma tendsto_fiberMin (k : Nat) (hk : 2 ≤ k) {cSeq : ℕ → Fin (3 ^ (k - 1)) → ℝ}
    {c : Fin (3 ^ (k - 1)) → ℝ} (hc : Tendsto cSeq atTop (𝓝 c))
    (r : Fin (3 ^ (k - 2))) :
    Tendsto (fun n => fiberMin k hk (cSeq n) r) atTop (𝓝 (fiberMin k hk c r)) := by
  have hcoord := tendsto_pi_nhds.mp hc
  unfold fiberMin
  exact (hcoord (lift k hk r 0)).min ((hcoord (lift k hk r 1)).min (hcoord (lift k hk r 2)))

lemma tendsto_f_KL (k : Nat) (hk : 2 ≤ k) {lamSeq : ℕ → ℝ} {L : ℝ}
    (hlam : Tendsto lamSeq atTop (𝓝 L)) (hL : 0 < L)
    {cSeq : ℕ → Fin (3 ^ (k - 1)) → ℝ} {c : Fin (3 ^ (k - 1)) → ℝ}
    (hc : Tendsto cSeq atTop (𝓝 c)) (i : Fin (3 ^ (k - 1))) :
    Tendsto (fun n => f_KL k hk (lamSeq n) (cSeq n) i) atTop (𝓝 (f_KL k hk L c i)) := by
  unfold f_KL
  split_ifs
  · exact (hlam.rpow_const (Or.inl (ne_of_gt hL))).mul (tendsto_fiberMin k hk hc (tau2 k hk i))
  · exact (hlam.rpow_const (Or.inl (ne_of_gt hL))).mul (tendsto_fiberMin k hk hc (tau8 k hk i))
  · exact tendsto_const_nhds

lemma tendsto_G_KL (k : Nat) (hk : 2 ≤ k) {lamSeq : ℕ → ℝ} {L : ℝ}
    (hlam : Tendsto lamSeq atTop (𝓝 L)) (hL : 0 < L)
    {cSeq : ℕ → Fin (3 ^ (k - 1)) → ℝ} {c : Fin (3 ^ (k - 1)) → ℝ}
    (hc : Tendsto cSeq atTop (𝓝 c)) (i : Fin (3 ^ (k - 1))) :
    Tendsto (fun n => G_KL k hk (lamSeq n) (cSeq n) i) atTop (𝓝 (G_KL k hk L c i)) := by
  unfold G_KL
  have hsq : Tendsto (fun n => (lamSeq n ^ 2)⁻¹) atTop (𝓝 ((L ^ 2)⁻¹)) :=
    (hlam.pow 2).inv₀ (by positivity)
  have hsh : Tendsto (fun n => cSeq n (shift4 k hk i)) atTop (𝓝 (c (shift4 k hk i))) :=
    (tendsto_pi_nhds.mp hc) (shift4 k hk i)
  exact (hsq.mul hsh).add (tendsto_f_KL k hk hlam hL hc i)

/-- **Theorem `T1` (`lamSup_attained`)**: For every `k ≥ 2`, the supremum `λ_k` is attained
by a feasible solution `c*` bounded above by the a priori spread constant `4^(3^(k-1) - 1)`. -/
theorem lamSup_attained (k : Nat) (hk : 2 ≤ k) :
    ∃ c : Fin (3 ^ (k - 1)) → ℝ,
      IsFeasible k hk (lamSup k hk) c ∧ ∀ i, c i ≤ (4 : ℝ) ^ (3 ^ (k - 1) - 1) := by
  set L := lamSup k hk
  have hL_ge : (4 / 3 : ℝ) ≤ L := four_thirds_le_lamSup k hk
  have hL_le : L ≤ 2 := lamSup_le_two k hk
  have hL_gt1 : 1 < L := by linarith
  have hL_pos : 0 < L := by linarith
  have hne : (feasibleSet k hk).Nonempty := feasibleSet_nonempty k hk
  have hbdd : BddAbove (feasibleSet k hk) := feasibleSet_bddAbove k hk
  -- Choose a supremum sequence `lamSeq n ∈ feasibleSet k hk` with `1 < lamSeq n` and `lamSeq → L`.
  have hex : ∀ n : ℕ, ∃ lam ∈ feasibleSet k hk,
      L - min (1 / ((n : ℝ) + 1)) ((L - 1) / 2) < lam := by
    intro n
    have heps : 0 < min (1 / ((n : ℝ) + 1)) ((L - 1) / 2) :=
      lt_min (by positivity) (by linarith)
    exact exists_lt_of_lt_csSup hne (show L - min (1 / ((n : ℝ) + 1)) ((L - 1) / 2) < L by linarith)
  choose lamSeq hlam_mem hlam_gt using hex
  have hlam_gt1 : ∀ n, 1 < lamSeq n := by
    intro n
    have hle : min (1 / ((n : ℝ) + 1)) ((L - 1) / 2) ≤ (L - 1) / 2 := min_le_right _ _
    linarith [hlam_gt n]
  have hlam_le_L : ∀ n, lamSeq n ≤ L := fun n => le_csSup hbdd (hlam_mem n)
  have hlam_le2 : ∀ n, lamSeq n ≤ 2 := fun n => (hlam_mem n).2.1
  have hlam_tendsto : Tendsto lamSeq atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ => L - 1 / ((n : ℝ) + 1))
      (h := fun _ : ℕ => L) ?_ tendsto_const_nhds ?_ hlam_le_L
    · simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · intro n
      have hle : min (1 / ((n : ℝ) + 1)) ((L - 1) / 2) ≤ 1 / ((n : ℝ) + 1) := min_le_left _ _
      linarith [hlam_gt n]
  -- Extract feasible witnesses `c_n`, apply `F_KL`, and normalize to the compact box `[1, 4^(N-1)]^N`.
  have hex_c : ∀ n, ∃ c : Fin (3 ^ (k - 1)) → ℝ, IsFeasible k hk (lamSeq n) c :=
    fun n => (hlam_mem n).2.2
  choose cSeq hcSeq using hex_c
  let ySeq : ℕ → Fin (3 ^ (k - 1)) → ℝ := fun n => F_KL k hk (lamSeq n) (cSeq n)
  have hyFeas : ∀ n, IsFeasible k hk (lamSeq n) (ySeq n) :=
    fun n => F_KL_feasible k hk (hlam_gt1 n) (hcSeq n)
  have hyBound : ∀ n i j, ySeq n i ≤ (4 : ℝ) ^ (3 ^ (k - 1) - 1) * ySeq n j := fun n =>
    F_KL_apriori_bound k hk (hlam_gt1 n) (hlam_le2 n) (fun i => by linarith [(hcSeq n).1 i])
  have huniv_ne : (Finset.univ : Finset (Fin (3 ^ (k - 1)))).Nonempty :=
    ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  let mSeq : ℕ → ℝ := fun n => Finset.univ.inf' huniv_ne (ySeq n)
  have hm_le : ∀ n i, mSeq n ≤ ySeq n i := fun n i =>
    Finset.inf'_le (ySeq n) (Finset.mem_univ i)
  have hm_exists : ∀ n, ∃ j₀ : Fin (3 ^ (k - 1)), ySeq n j₀ = mSeq n := by
    intro n
    rcases Finset.exists_mem_eq_inf' huniv_ne (ySeq n) with ⟨j₀, _, hj₀⟩
    exact ⟨j₀, hj₀.symm⟩
  have hm_ge1 : ∀ n, 1 ≤ mSeq n := by
    intro n
    rcases hm_exists n with ⟨j₀, hj₀⟩
    rw [← hj₀]
    exact (hyFeas n).1 j₀
  let uSeq : ℕ → Fin (3 ^ (k - 1)) → ℝ := fun n i => (mSeq n)⁻¹ * ySeq n i
  let B : Set (Fin (3 ^ (k - 1)) → ℝ) :=
    Set.pi Set.univ (fun _ => Set.Icc (1 : ℝ) ((4 : ℝ) ^ (3 ^ (k - 1) - 1)))
  have hB_compact : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hu_mem : ∀ n, uSeq n ∈ B := by
    intro n i _
    have hm_pos : 0 < mSeq n := by linarith [hm_ge1 n]
    refine ⟨?_, ?_⟩
    · dsimp only [uSeq]
      rw [one_le_inv_mul₀ hm_pos]
      exact hm_le n i
    · dsimp only [uSeq]
      rcases hm_exists n with ⟨j₀, hj₀⟩
      have hbd : ySeq n i ≤ (4 : ℝ) ^ (3 ^ (k - 1) - 1) * mSeq n := by
        rw [← hj₀]
        exact hyBound n i j₀
      calc (mSeq n)⁻¹ * ySeq n i
          ≤ (mSeq n)⁻¹ * ((4 : ℝ) ^ (3 ^ (k - 1) - 1) * mSeq n) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (le_of_lt hm_pos))
        _ = (4 : ℝ) ^ (3 ^ (k - 1) - 1) := by
            rw [← mul_assoc, mul_comm (mSeq n)⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt hm_pos),
              mul_one]
  have hu_feas : ∀ n i, uSeq n i ≤ G_KL k hk (lamSeq n) (uSeq n) i := by
    intro n i
    have hm_pos : 0 < mSeq n := by linarith [hm_ge1 n]
    have hinv_nonneg : 0 ≤ (mSeq n)⁻¹ := inv_nonneg.mpr (le_of_lt hm_pos)
    dsimp only [uSeq]
    rw [G_KL_smul_nonneg k hk (lamSeq n) hinv_nonneg (ySeq n) i]
    exact mul_le_mul_of_nonneg_left ((hyFeas n).2 i) hinv_nonneg
  -- Extract a convergent subsequence via compactness of the box `B`.
  rcases hB_compact.tendsto_subseq hu_mem with ⟨cStar, hcStar_mem, φ, hφ_mono, hu_tendsto⟩
  have hlam_sub : Tendsto (lamSeq ∘ φ) atTop (𝓝 L) :=
    hlam_tendsto.comp hφ_mono.tendsto_atTop
  refine ⟨cStar, ⟨fun i => (hcStar_mem i (Set.mem_univ i)).1, ?_⟩,
    fun i => (hcStar_mem i (Set.mem_univ i)).2⟩
  intro i
  have h_lhs : Tendsto (fun n => uSeq (φ n) i) atTop (𝓝 (cStar i)) :=
    (tendsto_pi_nhds.mp hu_tendsto) i
  have h_rhs : Tendsto (fun n => G_KL k hk (lamSeq (φ n)) (uSeq (φ n)) i) atTop
      (𝓝 (G_KL k hk L cStar i)) :=
    tendsto_G_KL k hk hlam_sub hL_pos hu_tendsto i
  exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall (fun n => hu_feas (φ n) i))

end CollatzAnalytic
