module

public import CollatzAnalytic.H013SpineCore
public import CollatzAnalytic.H013KLOperator
public import CollatzAnalytic.H013Sharpness

@[expose] public section

noncomputable section

open Finset Filter Topology Set

namespace CollatzAnalytic

/-!
# H013 `KL`–`H010` Operator Unification (`T5a`), Fiber-Oscillation Identity (`T5b`), and Supercritical Wall (`T5d`)

This module completes Track 1 of `H013`:
* `PhiKL`, `phiBalance`, `PhiKL_eq_phiBalance_three`: exact algebraic simplification of the
  Krasikov–Lagarias balance function `Φ(λ) = 3(1 - λ⁻²) / (λ^(α-1) + λ^(α-2)) = 3(λ-1)/λ^α`.
* **`T5b` (`fiberOsc_identity`)**: exact normalized fiber-oscillation law
  `(∑ r, fiberOsc k hk c r) / ((1/3) ∑ i, c i) = 1 - PhiKL (lamSup k hk)`.
* **`T5a` (`A_KL_sum_preserve`, `A_KL_eigenvector_unique`, `rhoH010_pos`,
  `rhoH010_marginal_consistent`, `A_KL_rhoH010_eq`, `rhoH010_eq_H010_full_stationary`)**:
  exact column-stochasticity and 1-dimensional eigenvalue-1 eigenspace of the averaged linear
  operator `A_KL`, cross-level marginal consistency of `H010`'s recursive stationary density
  `rhoH010`, and full identification with the `H010` stationary measure `piH010` on `Z/3^k Z`.
* **`T5d` (`phiBalance_three_lt_one`, `phiBalance_five_gt_one`, `phiBalance_seven_gt_one`)**:
  subcriticality of `q = 3` on `(1, 2)` vs. supercritical infeasibility wall crossing for `q = 5, 7`.
-/

/-! ## 1. Balance functions `PhiKL`, `phiBalance`, and Theorem `T5b` (`fiberOsc_identity`) -/

/-- The Krasikov–Lagarias balance function `Φ(λ) = 3(1 - λ⁻²) / (λ^(α-1) + λ^(α-2))`. -/
def PhiKL (lam : ℝ) : ℝ :=
  3 * (1 - lam ^ (-2 : ℝ)) / (lam ^ (alphaKL - 1) + lam ^ (alphaKL - 2))

/-- Generalized `q`-adic balance function `Φ_q(λ) = q (λ - 1) / λ^(log_2 q)`. -/
def phiBalance (q lam : ℝ) : ℝ :=
  q * (lam - 1) / lam ^ (Real.log q / Real.log 2)

/-- Exact cancellation of `(1 + λ⁻¹)`: `PhiKL lam = phiBalance 3 lam` for all `λ > 0`. -/
theorem PhiKL_eq_phiBalance_three {lam : ℝ} (hlam : 0 < lam) :
    PhiKL lam = phiBalance 3 lam := by
  unfold PhiKL phiBalance alphaKL
  rw [rpow_neg_two_eq_inv_sq (le_of_lt hlam)]
  set a := Real.log 3 / Real.log 2
  have h1 : lam ^ (a - 1) = lam ^ a / lam := by
    rw [Real.rpow_sub hlam, Real.rpow_one]
  have h2 : lam ^ (a - 2) = lam ^ a / lam ^ 2 := by
    rw [Real.rpow_sub hlam, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h1, h2]
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hlam1_ne : lam + 1 ≠ 0 := by linarith
  have hrpow_ne : lam ^ a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlam a)
  field_simp [hlam_ne, hlam1_ne, hrpow_ne]
  ring

/-- **Theorem `T5b` (`fiberOsc_identity`)**: For every `k ≥ 2` and any feasible `c` at `λ_k`,
the normalized total fiber oscillation equals `1 - Φ(λ_k)` identically. -/
theorem fiberOsc_identity (k : Nat) (hk : 2 ≤ k) {c : Fin (3 ^ (k - 1)) → ℝ}
    (hc : IsFeasible k hk (lamSup k hk) c) :
    (∑ r : Fin (3 ^ (k - 2)), fiberOsc k hk c r) /
        ((1 / 3 : ℝ) * ∑ i : Fin (3 ^ (k - 1)), c i) =
      1 - PhiKL (lamSup k hk) := by
  set L := lamSup k hk
  have hL_pos : 0 < L := by linarith [four_thirds_le_lamSup k hk]
  have heq_all : ∀ i, c i = G_KL k hk L c i := feasible_at_lamSup_eq k hk hc
  have hsum := sum_G_KL_eq k hk (le_of_lt hL_pos) heq_all
  have hosc := sum_fiberOsc_eq k hk c
  set S := ∑ i : Fin (3 ^ (k - 1)), c i
  set M := ∑ r : Fin (3 ^ (k - 2)), fiberMin k hk c r
  have hS_pos : 0 < S := by
    have hcard : (0 : ℝ) < (3 ^ (k - 1) : ℝ) := by positivity
    have hge : (3 ^ (k - 1) : ℝ) ≤ S := by
      have h1 : ∑ _i : Fin (3 ^ (k - 1)), (1 : ℝ) ≤ ∑ i : Fin (3 ^ (k - 1)), c i :=
        Finset.sum_le_sum (fun i _ => hc.1 i)
      simpa using h1
    linarith
  have hD_pos : 0 < L ^ (alphaKL - 1) + L ^ (alphaKL - 2) :=
    add_pos (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hL_pos _)
  have hrel : (1 - L ^ (-2 : ℝ)) * S = (L ^ (alphaKL - 1) + L ^ (alphaKL - 2)) * M := by
    linarith
  rw [hosc]
  unfold PhiKL
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  have hD_ne : L ^ (alphaKL - 1) + L ^ (alphaKL - 2) ≠ 0 := ne_of_gt hD_pos
  have hM_eq : M = (1 - L ^ (-2 : ℝ)) * S / (L ^ (alphaKL - 1) + L ^ (alphaKL - 2)) := by
    rw [eq_div_iff hD_ne]
    linarith
  rw [hM_eq]
  field_simp [hS_ne, hD_ne]

/-! ## 2. Theorem `T5a` — Linear averaged operator `A_KL` and exact `H010` unification -/

/-- Uniform 3-lift fiber average `(1/3) ∑_{j ∈ Fin 3} v(lift r j)`. -/
def fiberAvg (k : Nat) (hk : 2 ≤ k) (v : Fin (3 ^ (k - 1)) → ℝ)
    (r : Fin (3 ^ (k - 2))) : ℝ :=
  (1 / 3 : ℝ) * ∑ j : Fin 3, v (lift k hk r j)

/-- Linear averaged `H010` twin operator `A_k` obtained by replacing `fiberMin` with `fiberAvg`
inside `G_{k, 2}`. -/
def A_KL (k : Nat) (hk : 2 ≤ k) (v : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) : ℝ :=
  (1 / 4 : ℝ) * v (shift4 k hk i) +
    if res k i % 9 = 2 then
      (sigmaKL k hk 2 i / 3) * ∑ j : Fin 3, v (lift k hk (tau2 k hk i) j)
    else if res k i % 9 = 8 then
      (sigmaKL k hk 2 i / 3) * ∑ j : Fin 3, v (lift k hk (tau8 k hk i) j)
    else 0

lemma A_KL_eq_fiberAvg (k : Nat) (hk : 2 ≤ k) (v : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) :
    A_KL k hk v i =
      (1 / 4 : ℝ) * v (shift4 k hk i) +
        if res k i % 9 = 2 then (3 / 4 : ℝ) * fiberAvg k hk v (tau2 k hk i)
        else if res k i % 9 = 8 then (3 / 2 : ℝ) * fiberAvg k hk v (tau8 k hk i)
        else 0 := by
  unfold A_KL fiberAvg sigmaKL
  split_ifs with h2 h8
  · rw [two_rpow_alphaKL_sub_two]; ring
  · rw [two_rpow_alphaKL_sub_one]; ring
  · rfl

lemma A_KL_sub (k : Nat) (hk : 2 ≤ k) (v w : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) :
    A_KL k hk (fun j => v j - w j) i = A_KL k hk v i - A_KL k hk w i := by
  simp only [A_KL_eq_fiberAvg, fiberAvg]
  split_ifs <;> (try simp only [Finset.sum_sub_distrib]) <;> ring

lemma A_KL_smul (k : Nat) (hk : 2 ≤ k) (t : ℝ) (v : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) :
    A_KL k hk (fun j => t * v j) i = t * A_KL k hk v i := by
  simp only [A_KL_eq_fiberAvg, fiberAvg]
  split_ifs <;> (try simp only [← Finset.mul_sum]) <;> ring

/-- Column-stochasticity of `A_k` (`1^T A_k = 1^T`): total sum is preserved identically. -/
theorem A_KL_sum_preserve (k : Nat) (hk : 2 ≤ k) (v : Fin (3 ^ (k - 1)) → ℝ) :
    ∑ i : Fin (3 ^ (k - 1)), A_KL k hk v i = ∑ i : Fin (3 ^ (k - 1)), v i := by
  have hsplit : ∀ i : Fin (3 ^ (k - 1)),
      A_KL k hk v i =
        (1 / 4 : ℝ) * v (shift4 k hk i) +
          ((if res k i % 9 = 2 then (3 / 4 : ℝ) * fiberAvg k hk v (tau2 k hk i) else 0) +
           (if res k i % 9 = 8 then (3 / 2 : ℝ) * fiberAvg k hk v (tau8 k hk i) else 0)) := by
    intro i
    rw [A_KL_eq_fiberAvg]
    split_ifs with h2 h8
    · omega
    · ring
    · ring
    · ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Fintype.sum_bijective _ (shift4_bijective k hk) _ _ (fun _ => rfl),
    sum_filter_tau2 k hk (fun r => (3 / 4 : ℝ) * fiberAvg k hk v r),
    sum_filter_tau8 k hk (fun r => (3 / 2 : ℝ) * fiberAvg k hk v r),
    ← Finset.mul_sum, ← Finset.mul_sum]
  have havg : ∑ r : Fin (3 ^ (k - 2)), fiberAvg k hk v r =
      (1 / 3 : ℝ) * ∑ i : Fin (3 ^ (k - 1)), v i := by
    unfold fiberAvg
    rw [← Finset.mul_sum, sum_fiber_eq k hk v]
  rw [havg]
  ring

/-- **1-dimensionality of the eigenvalue-1 right eigenspace of `A_k`**: any fixed point `w` of
`A_k` is a scalar multiple of any strictly positive fixed point `v`. -/
theorem A_KL_eigenvector_unique (k : Nat) (hk : 2 ≤ k) {v w : Fin (3 ^ (k - 1)) → ℝ}
    (hv : A_KL k hk v = v) (hw : A_KL k hk w = w) (hv_pos : ∀ i, 0 < v i) :
    ∃ t : ℝ, ∀ i, w i = t * v i := by
  have huniv_ne : (Finset.univ : Finset (Fin (3 ^ (k - 1)))).Nonempty :=
    ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  let r : Fin (3 ^ (k - 1)) → ℝ := fun i => w i / v i
  let t : ℝ := Finset.univ.sup' huniv_ne r
  rcases Finset.exists_mem_eq_sup' huniv_ne r with ⟨i₀, _, hi₀⟩
  let u : Fin (3 ^ (k - 1)) → ℝ := fun i => t * v i - w i
  have hu_nonneg : ∀ i, 0 ≤ u i := by
    intro i
    have hle : w i / v i ≤ t := Finset.le_sup' r (Finset.mem_univ i)
    have hmul := (div_le_iff₀ (hv_pos i)).mp hle
    dsimp only [u]
    linarith
  have hu_i0 : u i₀ = 0 := by
    dsimp only [u]
    have ht_eq : t = w i₀ / v i₀ := hi₀
    rw [ht_eq, div_mul_cancel₀ _ (ne_of_gt (hv_pos i₀)), sub_self]
  have hu_fix : ∀ i, A_KL k hk u i = u i := by
    intro i
    dsimp only [u]
    rw [A_KL_sub, A_KL_smul, hv, hw]
  have hstep : ∀ i, u i = 0 → u (shift4 k hk i) = 0 := by
    intro i hui
    have hfix := hu_fix i
    rw [hui, A_KL_eq_fiberAvg] at hfix
    have hbr_nonneg :
        0 ≤ (if res k i % 9 = 2 then (3 / 4 : ℝ) * fiberAvg k hk u (tau2 k hk i)
          else if res k i % 9 = 8 then (3 / 2 : ℝ) * fiberAvg k hk u (tau8 k hk i)
          else 0) := by
      split_ifs
      · exact mul_nonneg (by norm_num)
          (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => hu_nonneg _)))
      · exact mul_nonneg (by norm_num)
          (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => hu_nonneg _)))
      · exact le_refl 0
    have hsh_nonneg := hu_nonneg (shift4 k hk i)
    linarith
  have hiter : ∀ n : Nat, u ((shift4 k hk)^[n] i₀) = 0 := by
    intro n
    induction n with
    | zero => simpa using hu_i0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  refine ⟨t, fun i => ?_⟩
  rcases shift4_orbit_surj k hk i₀ i with ⟨n, _, hn⟩
  have hui : u i = 0 := by
    rw [← hn]
    exact hiter n
  dsimp only [u] at hui
  linarith

/-! ## 3. Recursive `H010` stationary density `rhoH010`, marginal consistency, and `piH010` -/

/-- Recursive `H010` spine-folded branch forcing term at level `n + 2` from level `n + 1`. -/
def h010Branch (n : Nat) (prev : Fin (3 ^ n) → ℝ) (j : Fin (3 ^ (n + 1))) : ℝ :=
  if res (n + 2) j % 9 = 2 then (3 / 4 : ℝ) * prev (tau2 (n + 2) (by omega) j)
  else if res (n + 2) j % 9 = 8 then (3 / 2 : ℝ) * prev (tau8 (n + 2) (by omega) j)
  else 0

/-- Recursive `H010` stationary density on `[3^(n+1)] = Fin (3^n)` with average `1`. -/
def rhoH010Aux : (n : Nat) → Fin (3 ^ n) → ℝ
  | 0, _ => 1
  | n + 1, i => spineInv (n + 2) (by omega) (1 / 4 : ℝ) (h010Branch n (rhoH010Aux n)) i

/-- `H010` stationary density restricted to `[3^k]` (`k ≥ 1`), normalized to average `1`. -/
def rhoH010 (k : Nat) (_hk : 1 ≤ k) : Fin (3 ^ (k - 1)) → ℝ :=
  rhoH010Aux (k - 1)

lemma quarter_den_ne_zero (k : Nat) (_hk : 2 ≤ k) :
    (1 : ℝ) - ((1 / 4 : ℝ) ^ (3 ^ (k - 1))) ≠ 0 :=
  ne_of_gt (one_sub_pow_pos_of_mem_Ico (by norm_num) (by norm_num) (Nat.pow_pos (by decide)))

lemma rhoH010Aux_step (n : Nat) (i : Fin (3 ^ (n + 1))) :
    rhoH010Aux (n + 1) i - (1 / 4 : ℝ) * rhoH010Aux (n + 1) (shift4 (n + 2) (by omega) i) =
      h010Branch n (rhoH010Aux n) i := by
  unfold rhoH010Aux
  exact spineInv_shift_identity (n + 2) (by omega) (quarter_den_ne_zero (n + 2) (by omega))
    (h010Branch n (rhoH010Aux n)) i

lemma rhoH010Aux_pos (n : Nat) : ∀ i : Fin (3 ^ n), 0 < rhoH010Aux n i := by
  induction n with
  | zero =>
    intro i
    simp [rhoH010Aux]
  | succ n ih =>
    intro i
    unfold rhoH010Aux
    refine spineInv_pos_of_nonneg_of_pos (n + 2) (by omega) (by norm_num) (by norm_num) ?_ ?_ i
    · intro j
      unfold h010Branch
      split_ifs
      · exact mul_nonneg (by norm_num) (le_of_lt (ih _))
      · exact mul_nonneg (by norm_num) (le_of_lt (ih _))
      · exact le_refl 0
    · refine ⟨⟨0, Nat.pow_pos (by decide)⟩, ?_⟩
      unfold h010Branch
      have h0 : res (n + 2) ⟨0, Nat.pow_pos (by decide)⟩ % 9 = 2 := by simp [res]
      simp only [h0, ↓reduceIte]
      exact mul_pos (by norm_num) (ih _)

/-- Strict positivity of `rhoH010` at every level `k ≥ 1` and residue `i ∈ [3^k]`. -/
theorem rhoH010_pos (k : Nat) (hk : 1 ≤ k) (i : Fin (3 ^ (k - 1))) :
    0 < rhoH010 k hk i :=
  rhoH010Aux_pos (k - 1) i

lemma sum_lift_shift4 (k : Nat) (hk : 3 ≤ k) (v : Fin (3 ^ (k - 1)) → ℝ)
    (r : Fin (3 ^ (k - 2))) :
    ∑ j : Fin 3, v (shift4 k (by omega) (lift k (by omega) r j)) =
      ∑ t : Fin 3, v (lift k (by omega) (shift4 (k - 1) (by omega) r) t) := by
  let f : Fin 3 → Fin 3 := fun j => fiberIdx k (by omega) (shift4 k (by omega) (lift k (by omega) r j))
  have hf_eq : ∀ j : Fin 3,
      shift4 k (by omega) (lift k (by omega) r j) =
        lift k (by omega) (shift4 (k - 1) (by omega) r) (f j) := by
    intro j
    have hproj : proj k (by omega) (shift4 k (by omega) (lift k (by omega) r j)) =
        shift4 (k - 1) (by omega) r := by
      rw [proj_shift4 k hk, proj_lift]
    have hdecomp := lift_proj_fiberIdx k (by omega) (shift4 k (by omega) (lift k (by omega) r j))
    rw [hproj] at hdecomp
    exact hdecomp.symm
  have hf_bij : Function.Bijective f := by
    refine Finite.injective_iff_bijective.mp ?_
    intro j1 j2 h
    have hsh : shift4 k (by omega) (lift k (by omega) r j1) =
        shift4 k (by omega) (lift k (by omega) r j2) := by
      rw [hf_eq j1, hf_eq j2, h]
    have hlift : lift k (by omega) r j1 = lift k (by omega) r j2 :=
      (shift4_bijective k (by omega)).1 hsh
    have hidx := congrArg (fiberIdx k (by omega)) hlift
    simpa [fiberIdx_lift] using hidx
  have hcongr : ∑ j : Fin 3, v (shift4 k (by omega) (lift k (by omega) r j)) =
      ∑ j : Fin 3, v (lift k (by omega) (shift4 (k - 1) (by omega) r) (f j)) :=
    Finset.sum_congr rfl (fun j _ => by rw [hf_eq j])
  rw [hcongr]
  exact Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)

lemma sum_lift_tau2 (k : Nat) (hk : 3 ≤ k) (v : Fin (3 ^ (k - 2)) → ℝ)
    (r : Fin (3 ^ (k - 2))) :
    ∑ j : Fin 3, v (tau2 k (by omega) (lift k (by omega) r j)) =
      ∑ t : Fin 3, v (lift (k - 1) (by omega) (tau2 (k - 1) (by omega) r) t) := by
  let f : Fin 3 → Fin 3 :=
    fun j => fiberIdx (k - 1) (by omega) (tau2 k (by omega) (lift k (by omega) r j))
  have hf_eq : ∀ j : Fin 3,
      tau2 k (by omega) (lift k (by omega) r j) =
        lift (k - 1) (by omega) (tau2 (k - 1) (by omega) r) (f j) := by
    intro j
    have hproj := proj_tau2_lift k hk r j
    have hdecomp := lift_proj_fiberIdx (k - 1) (by omega) (tau2 k (by omega) (lift k (by omega) r j))
    rw [hproj] at hdecomp
    exact hdecomp.symm
  have hf_bij : Function.Bijective f := by
    refine Finite.surjective_iff_bijective.mp ?_
    intro t
    rcases tau2_lift_coverage k hk r t with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    dsimp only [f]
    rw [hj, fiberIdx_lift]
  have hcongr : ∑ j : Fin 3, v (tau2 k (by omega) (lift k (by omega) r j)) =
      ∑ j : Fin 3, v (lift (k - 1) (by omega) (tau2 (k - 1) (by omega) r) (f j)) :=
    Finset.sum_congr rfl (fun j _ => by rw [hf_eq j])
  rw [hcongr]
  exact Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)

lemma sum_lift_tau8 (k : Nat) (hk : 3 ≤ k) (v : Fin (3 ^ (k - 2)) → ℝ)
    (r : Fin (3 ^ (k - 2))) :
    ∑ j : Fin 3, v (tau8 k (by omega) (lift k (by omega) r j)) =
      ∑ t : Fin 3, v (lift (k - 1) (by omega) (tau8 (k - 1) (by omega) r) t) := by
  let f : Fin 3 → Fin 3 :=
    fun j => fiberIdx (k - 1) (by omega) (tau8 k (by omega) (lift k (by omega) r j))
  have hf_eq : ∀ j : Fin 3,
      tau8 k (by omega) (lift k (by omega) r j) =
        lift (k - 1) (by omega) (tau8 (k - 1) (by omega) r) (f j) := by
    intro j
    have hproj := proj_tau8_lift k hk r j
    have hdecomp := lift_proj_fiberIdx (k - 1) (by omega) (tau8 k (by omega) (lift k (by omega) r j))
    rw [hproj] at hdecomp
    exact hdecomp.symm
  have hf_bij : Function.Bijective f := by
    refine Finite.surjective_iff_bijective.mp ?_
    intro t
    rcases tau8_lift_coverage k hk r t with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    dsimp only [f]
    rw [hj, fiberIdx_lift]
  have hcongr : ∑ j : Fin 3, v (tau8 k (by omega) (lift k (by omega) r j)) =
      ∑ j : Fin 3, v (lift (k - 1) (by omega) (tau8 (k - 1) (by omega) r) (f j)) :=
    Finset.sum_congr rfl (fun j _ => by rw [hf_eq j])
  rw [hcongr]
  exact Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)

lemma spineInv_smul (k : Nat) (hk : 2 ≤ k) (q t : ℝ) (v : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) :
    spineInv k hk q (fun j => t * v j) i = t * spineInv k hk q v i := by
  unfold spineInv
  have h : ∑ s : Fin (3 ^ (k - 1)), q ^ s.val * (t * v ((shift4 k hk)^[s.val] i)) =
      t * ∑ s : Fin (3 ^ (k - 1)), q ^ s.val * v ((shift4 k hk)^[s.val] i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  ring

lemma rhoH010Aux_marginal_consistent (n : Nat) :
    ∀ r : Fin (3 ^ n),
      ∑ j : Fin 3, rhoH010Aux (n + 1) (lift (n + 2) (by omega) r j) = 3 * rhoH010Aux n r := by
  induction n with
  | zero =>
    intro r
    have hr : r = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hr
    have hlift_eq : ∀ j : Fin 3, lift 2 (by omega) ⟨0, by decide⟩ j = j := by
      intro j
      apply Fin.ext
      simp [lift]
    simp_rw [hlift_eq]
    have hsum_step :
        ∑ i : Fin 3,
          (rhoH010Aux 1 i - (1 / 4 : ℝ) * rhoH010Aux 1 (shift4 2 (by omega) i)) =
        ∑ i : Fin 3, h010Branch 0 (rhoH010Aux 0) i :=
      Finset.sum_congr rfl (fun i _ => rhoH010Aux_step 0 i)
    have hsh2 : ∑ i : Fin 3, rhoH010Aux 1 (shift4 2 (by omega) i) =
        ∑ i : Fin 3, rhoH010Aux 1 i :=
      Fintype.sum_bijective _ (shift4_bijective 2 (by omega)) _ _ (fun _ => rfl)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsh2] at hsum_step
    have hrhs : ∑ i : Fin 3, h010Branch 0 (rhoH010Aux 0) i = 9 / 4 := by
      rw [Fin.sum_univ_three]
      have h0 : res 2 (0 : Fin 3) % 9 = 2 := by decide
      have h1a : res 2 (1 : Fin 3) % 9 ≠ 2 := by decide
      have h1b : res 2 (1 : Fin 3) % 9 ≠ 8 := by decide
      have h2b : res 2 (2 : Fin 3) % 9 = 8 := by decide
      simp only [h010Branch, rhoH010Aux, h0, h1a, h1b, h2b, show (8 : Nat) ≠ 2 by decide,
        ↓reduceIte]
      norm_num
    rw [hrhs] at hsum_step
    have h0_eq : rhoH010Aux 0 ⟨0, by decide⟩ = 1 := rfl
    rw [h0_eq]
    change ∑ x : Fin 3, rhoH010Aux 1 x = 3 * 1
    linarith
  | succ m ih =>
    let S : Fin (3 ^ (m + 1)) → ℝ :=
      fun r => ∑ j : Fin 3, rhoH010Aux (m + 2) (lift (m + 3) (by omega) r j)
    have hS_step : ∀ r : Fin (3 ^ (m + 1)),
        S r - (1 / 4 : ℝ) * S (shift4 (m + 2) (by omega) r) =
          3 * h010Branch m (rhoH010Aux m) r := by
      intro r
      have hsh :
          ∑ j : Fin 3, rhoH010Aux (m + 2)
              (shift4 (m + 3) (by omega) (lift (m + 3) (by omega) r j)) =
            ∑ t : Fin 3, rhoH010Aux (m + 2)
              (lift (m + 3) (by omega) (shift4 (m + 2) (by omega) r) t) :=
        sum_lift_shift4 (m + 3) (by omega) (rhoH010Aux (m + 2)) r
      have hdiff : S r - (1 / 4 : ℝ) * S (shift4 (m + 2) (by omega) r) =
          ∑ j : Fin 3,
            (rhoH010Aux (m + 2) (lift (m + 3) (by omega) r j) -
              (1 / 4 : ℝ) * rhoH010Aux (m + 2)
                (shift4 (m + 3) (by omega) (lift (m + 3) (by omega) r j))) := by
        dsimp only [S]
        rw [← hsh, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hdiff]
      have hbr :
          ∑ j : Fin 3,
            (rhoH010Aux (m + 2) (lift (m + 3) (by omega) r j) -
              (1 / 4 : ℝ) * rhoH010Aux (m + 2)
                (shift4 (m + 3) (by omega) (lift (m + 3) (by omega) r j))) =
          ∑ j : Fin 3, h010Branch (m + 1) (rhoH010Aux (m + 1)) (lift (m + 3) (by omega) r j) :=
        Finset.sum_congr rfl (fun j _ => rhoH010Aux_step (m + 1) _)
      rw [hbr]
      by_cases h2 : res (m + 2) r % 9 = 2
      · have hmod : ∀ j : Fin 3, res (m + 3) (lift (m + 3) (by omega) r j) % 9 = 2 := by
          intro j
          rw [res_lift_mod9 (m + 3) (by omega) r j]
          exact h2
        have hcongr :
            ∑ j : Fin 3, h010Branch (m + 1) (rhoH010Aux (m + 1)) (lift (m + 3) (by omega) r j) =
              (3 / 4 : ℝ) *
                ∑ j : Fin 3,
                  rhoH010Aux (m + 1) (tau2 (m + 3) (by omega) (lift (m + 3) (by omega) r j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold h010Branch
          simp only [hmod j, ↓reduceIte]
        have htau2 :
            ∑ j : Fin 3,
                rhoH010Aux (m + 1) (tau2 (m + 3) (by omega) (lift (m + 3) (by omega) r j)) =
              ∑ t : Fin 3,
                rhoH010Aux (m + 1) (lift (m + 2) (by omega) (tau2 (m + 2) (by omega) r) t) :=
          sum_lift_tau2 (m + 3) (by omega) (rhoH010Aux (m + 1)) r
        rw [hcongr, htau2, ih (tau2 (m + 2) (by omega) r)]
        unfold h010Branch
        simp only [h2, ↓reduceIte]
        ring
      · by_cases h8 : res (m + 2) r % 9 = 8
        · have hmod : ∀ j : Fin 3, res (m + 3) (lift (m + 3) (by omega) r j) % 9 = 8 := by
            intro j
            rw [res_lift_mod9 (m + 3) (by omega) r j]
            exact h8
          have hcongr :
              ∑ j : Fin 3, h010Branch (m + 1) (rhoH010Aux (m + 1)) (lift (m + 3) (by omega) r j) =
                (3 / 2 : ℝ) *
                  ∑ j : Fin 3,
                    rhoH010Aux (m + 1) (tau8 (m + 3) (by omega) (lift (m + 3) (by omega) r j)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold h010Branch
            simp only [hmod j, show (8 : Nat) ≠ 2 by decide, ↓reduceIte]
          have htau8 :
              ∑ j : Fin 3,
                  rhoH010Aux (m + 1) (tau8 (m + 3) (by omega) (lift (m + 3) (by omega) r j)) =
                ∑ t : Fin 3,
                  rhoH010Aux (m + 1) (lift (m + 2) (by omega) (tau8 (m + 2) (by omega) r) t) :=
            sum_lift_tau8 (m + 3) (by omega) (rhoH010Aux (m + 1)) r
          rw [hcongr, htau8, ih (tau8 (m + 2) (by omega) r)]
          unfold h010Branch
          simp only [h8, show (8 : Nat) ≠ 2 by decide, ↓reduceIte]
          ring
        · have hzero :
              ∑ j : Fin 3, h010Branch (m + 1) (rhoH010Aux (m + 1)) (lift (m + 3) (by omega) r j) =
                0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            unfold h010Branch
            have hmod : res (m + 3) (lift (m + 3) (by omega) r j) % 9 = res (m + 2) r % 9 :=
              res_lift_mod9 (m + 3) (by omega) r j
            simp only [hmod, h2, h8, ↓reduceIte]
          rw [hzero]
          unfold h010Branch
          simp only [h2, h8, ↓reduceIte, mul_zero]
    intro r
    have hinv := spineInv_self_sub_shift (m + 2) (by omega)
      (quarter_den_ne_zero (m + 2) (by omega)) S r
    have hcongr :
        spineInv (m + 2) (by omega) (1 / 4 : ℝ)
            (fun j => S j - (1 / 4 : ℝ) * S (shift4 (m + 2) (by omega) j)) r =
          spineInv (m + 2) (by omega) (1 / 4 : ℝ)
            (fun j => 3 * h010Branch m (rhoH010Aux m) j) r := by
      congr 1
      exact funext hS_step
    rw [hcongr, spineInv_smul] at hinv
    exact hinv.symm

/-- **Cross-level marginal consistency of `H010`**: for all `k ≥ 2` and `r ∈ [3^(k-1)]`,
the sum of `rhoH010 k` over the 3 lifts of `r` equals `3 * rhoH010 (k - 1) r`. -/
theorem rhoH010_marginal_consistent (k : Nat) (hk : 2 ≤ k) (r : Fin (3 ^ (k - 2))) :
    ∑ j : Fin 3, rhoH010 k (by omega) (lift k hk r j) =
      3 * rhoH010 (k - 1) (by omega) r := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  exact rhoH010Aux_marginal_consistent n r

/-- Total mass of `rhoH010 k` on `[3^k]` equals `3^(k-1)` (exact average `1`). -/
theorem rhoH010_sum (k : Nat) (hk : 1 ≤ k) :
    ∑ i : Fin (3 ^ (k - 1)), rhoH010 k hk i = (3 ^ (k - 1) : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [rhoH010, rhoH010Aux]
  | succ k hk ih =>
    rw [← sum_fiber_eq (k + 1) (by omega) (rhoH010 (k + 1) (by omega))]
    have hcongr :
        ∑ r : Fin (3 ^ (k + 1 - 2)),
          ∑ j : Fin 3, rhoH010 (k + 1) (by omega) (lift (k + 1) (by omega) r j) =
        ∑ r : Fin (3 ^ (k - 1)), 3 * rhoH010 k hk r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      exact rhoH010_marginal_consistent (k + 1) (by omega) r
    rw [hcongr, ← Finset.mul_sum, ih]
    have hpow : (k + 1 - 1) = (k - 1) + 1 := by omega
    rw [hpow, pow_succ]
    ring

/-- **Theorem `T5a` (`A_KL_rhoH010_eq`)**: For every `k ≥ 2`, `rhoH010 k` is an exact fixed point
of the averaged linear Krasikov–Lagarias operator `A_KL k`. -/
theorem A_KL_rhoH010_eq (k : Nat) (hk : 2 ≤ k) :
    A_KL k hk (rhoH010 k (by omega)) = rhoH010 k (by omega) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  funext i
  rw [A_KL_eq_fiberAvg]
  have hstep := rhoH010Aux_step n i
  have havg : ∀ r : Fin (3 ^ n), fiberAvg (n + 2) (by omega) (rhoH010 (n + 2) (by omega)) r =
      rhoH010Aux n r := by
    intro r
    unfold fiberAvg
    have hm := rhoH010Aux_marginal_consistent n r
    change (1 / 3 : ℝ) * ∑ j : Fin 3, rhoH010Aux (n + 1) (lift (n + 2) (by omega) r j) = _
    rw [hm]
    ring
  rw [havg, havg]
  unfold h010Branch at hstep
  change (1 / 4 : ℝ) * rhoH010Aux (n + 1) (shift4 (n + 2) (by omega) i) +
      (if res (n + 2) i % 9 = 2 then (3 / 4 : ℝ) * rhoH010Aux n (tau2 (n + 2) (by omega) i)
       else if res (n + 2) i % 9 = 8 then (3 / 2 : ℝ) * rhoH010Aux n (tau8 (n + 2) (by omega) i)
       else 0) = rhoH010Aux (n + 1) i
  linarith

/-! ### Full `H010` stationary measure `piH010` on `Z/3^k Z` -/

/-- The `H010` Syracuse ancestor map `c0(y)`. -/
def c0H010 (y : Nat) : Nat :=
  if y % 3 = 1 then (4 * y - 1) / 3
  else if y % 3 = 2 then (2 * y - 1) / 3
  else 0

/-- Full `H010` probability measure `π_k` on `Z/3^k Z` (`Fin (3^k)`):
`0` on `3 ∣ y`, `(2 / (3 · 3^(k-1))) ρ_k` on `y ≡ 2 (mod 3)`, and half of `π_k(2y)` on `y ≡ 1 (mod 3)`. -/
def piH010 (k : Nat) (hk : 1 ≤ k) (y : Fin (3 ^ k)) : ℝ :=
  if y.val % 3 = 2 then
    (2 / (3 * (3 ^ (k - 1) : ℝ))) *
      rhoH010 k hk ⟨y.val / 3, by
        have hmul := three_pow_sub_one_mul_three hk
        omega⟩
  else if y.val % 3 = 1 then
    (1 / (3 * (3 ^ (k - 1) : ℝ))) *
      rhoH010 k hk ⟨((2 * y.val) % 3 ^ k) / 3, by
        have hmul := three_pow_sub_one_mul_three hk
        have hlt : (2 * y.val) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
        omega⟩
  else 0

/-- 3-lift marginal sum on `Z/3^k Z` above `m : Fin (3 ^ (k - 1))`. -/
def marginalH010 (k : Nat) (hk : 1 ≤ k) (pi : Fin (3 ^ k) → ℝ)
    (m : Fin (3 ^ (k - 1))) : ℝ :=
  ∑ j : Fin 3,
    pi ⟨m.val + j.val * 3 ^ (k - 1), by
      have hmul := three_pow_sub_one_mul_three hk
      have hj : j.val ≤ 2 := by omega
      have hle : j.val * 3 ^ (k - 1) ≤ 2 * 3 ^ (k - 1) := Nat.mul_le_mul_right _ hj
      omega⟩

lemma piH010_res (k : Nat) (hk : 1 ≤ k) (i : Fin (3 ^ (k - 1))) :
    piH010 k hk ⟨res k i, res_lt k hk i⟩ =
      (2 / (3 * (3 ^ (k - 1) : ℝ))) * rhoH010 k hk i := by
  unfold piH010
  have hmod : res k i % 3 = 2 := res_mod3 k i
  simp only [hmod, ↓reduceIte]
  congr 1
  apply congrArg (rhoH010 k hk)
  apply Fin.ext
  dsimp only
  unfold res
  omega

lemma piH010_mul2_mod1 (k : Nat) (hk : 1 ≤ k) (y : Fin (3 ^ k)) (hy1 : y.val % 3 = 1) :
    piH010 k hk ⟨(2 * y.val) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      2 * piH010 k hk y := by
  have hdvd3 : 3 ∣ 3 ^ k := by simpa using Nat.pow_dvd_pow 3 hk
  have h2mod : ((2 * y.val) % 3 ^ k) % 3 = 2 := by
    rw [Nat.mod_mod_of_dvd _ hdvd3]
    omega
  unfold piH010
  simp only [h2mod, hy1, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
  ring

lemma mul2_mod3_bijective (k : Nat) (hk : 1 ≤ k) :
    Function.Bijective
      (fun x : {y : Fin (3 ^ k) // y.val % 3 = 1} =>
        (⟨⟨(2 * x.1.val) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩, by
          dsimp only
          have hdvd3 : 3 ∣ 3 ^ k := by simpa using Nat.pow_dvd_pow 3 hk
          rw [Nat.mod_mod_of_dvd _ hdvd3]
          have := x.2
          omega⟩ : {z : Fin (3 ^ k) // z.val % 3 = 2})) := by
  have hcard : Fintype.card {y : Fin (3 ^ k) // y.val % 3 = 1} =
      Fintype.card {z : Fin (3 ^ k) // z.val % 3 = 2} := by
    let e1 : Fin (3 ^ (k - 1)) ≃ {y : Fin (3 ^ k) // y.val % 3 = 1} :=
      { toFun := fun i => ⟨⟨3 * i.val + 1, by
            have hmul := three_pow_sub_one_mul_three hk; omega⟩, by dsimp; omega⟩
        invFun := fun x => ⟨x.1.val / 3, by
            have hmul := three_pow_sub_one_mul_three hk; omega⟩
        left_inv := fun i => Fin.ext (by dsimp; omega)
        right_inv := fun x => Subtype.ext (Fin.ext (by dsimp; have := x.2; omega)) }
    let e2 : Fin (3 ^ (k - 1)) ≃ {z : Fin (3 ^ k) // z.val % 3 = 2} :=
      { toFun := fun i => ⟨⟨3 * i.val + 2, by
            have hmul := three_pow_sub_one_mul_three hk; omega⟩, by dsimp; omega⟩
        invFun := fun x => ⟨x.1.val / 3, by
            have hmul := three_pow_sub_one_mul_three hk; omega⟩
        left_inv := fun i => Fin.ext (by dsimp; omega)
        right_inv := fun x => Subtype.ext (Fin.ext (by dsimp; have := x.2; omega)) }
    rw [← Fintype.card_congr e1, ← Fintype.card_congr e2]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro x1 x2 h
  wlog hle : x1.1.val ≤ x2.1.val generalizing x1 x2
  · exact (this h.symm (by omega)).symm
  have hval : (2 * x1.1.val) % 3 ^ k = (2 * x2.1.val) % 3 ^ k :=
    congrArg (fun z => z.1.val) h
  have hdvd : 3 ^ k ∣ 2 * x2.1.val - 2 * x1.1.val :=
    (Nat.modEq_iff_dvd' (by omega)).mp hval
  have hfac : 2 * x2.1.val - 2 * x1.1.val = 2 * (x2.1.val - x1.1.val) := by omega
  rw [hfac] at hdvd
  have hcop : Nat.Coprime (3 ^ k) 2 := Nat.Coprime.pow_left _ (by decide)
  have hdvd_diff : 3 ^ k ∣ x2.1.val - x1.1.val := hcop.dvd_of_dvd_mul_left hdvd
  have hzero : x2.1.val - x1.1.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff (by omega)
  exact Subtype.ext (Fin.ext (by omega))

lemma piH010_sum_one (k : Nat) (hk : 1 ≤ k) :
    ∑ y : Fin (3 ^ k), piH010 k hk y = 1 := by
  have hsplit : ∀ y : Fin (3 ^ k),
      piH010 k hk y =
        (if y.val % 3 = 2 then piH010 k hk y else 0) +
        (if y.val % 3 = 1 then piH010 k hk y else 0) := by
    intro y
    by_cases h2 : y.val % 3 = 2
    · simp only [h2, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, add_zero]
    · by_cases h1 : y.val % 3 = 1
      · simp only [h1, show (1 : Nat) ≠ 2 by decide, ↓reduceIte, zero_add]
      · simp only [h2, h1, ↓reduceIte, add_zero]
        unfold piH010
        simp only [h2, h1, ↓reduceIte]
  have hsum_split : ∑ y : Fin (3 ^ k), piH010 k hk y =
      ∑ y : Fin (3 ^ k),
        ((if y.val % 3 = 2 then piH010 k hk y else 0) +
         (if y.val % 3 = 1 then piH010 k hk y else 0)) :=
    Finset.sum_congr rfl (fun y _ => hsplit y)
  rw [hsum_split, Finset.sum_add_distrib]
  have hsum2 : ∑ y : Fin (3 ^ k), (if y.val % 3 = 2 then piH010 k hk y else 0) = 2 / 3 := by
    rw [← Finset.sum_filter]
    have hsub :
        ∑ y ∈ Finset.univ.filter (fun y : Fin (3 ^ k) => y.val % 3 = 2), piH010 k hk y =
          ∑ x : {y : Fin (3 ^ k) // y.val % 3 = 2}, piH010 k hk x.1 :=
      Finset.sum_subtype _ (p := fun y : Fin (3 ^ k) => y.val % 3 = 2)
        (fun _ => by simp) (fun y => piH010 k hk y)
    rw [hsub]
    let e2 : Fin (3 ^ (k - 1)) ≃ {y : Fin (3 ^ k) // y.val % 3 = 2} :=
      { toFun := fun i => ⟨⟨res k i, res_lt k hk i⟩, res_mod3 k i⟩
        invFun := fun x => ⟨x.1.val / 3, by
          have hmul := three_pow_sub_one_mul_three hk; omega⟩
        left_inv := fun i => Fin.ext (by dsimp [res]; omega)
        right_inv := fun x => Subtype.ext (Fin.ext (by dsimp [res]; have := x.2; omega)) }
    rw [← Fintype.sum_equiv e2 (fun i => piH010 k hk (e2 i).1)
      (fun x => piH010 k hk x.1) (fun _ => rfl)]
    have hcongr : ∑ i : Fin (3 ^ (k - 1)), piH010 k hk (e2 i).1 =
        (2 / (3 * (3 ^ (k - 1) : ℝ))) * ∑ i : Fin (3 ^ (k - 1)), rhoH010 k hk i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => piH010_res k hk i)
    rw [hcongr, rhoH010_sum k hk]
    have hpos : (3 ^ (k - 1) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  have hsum1 : ∑ y : Fin (3 ^ k), (if y.val % 3 = 1 then piH010 k hk y else 0) = 1 / 3 := by
    rw [← Finset.sum_filter]
    have hsub :
        ∑ y ∈ Finset.univ.filter (fun y : Fin (3 ^ k) => y.val % 3 = 1), piH010 k hk y =
          ∑ x : {y : Fin (3 ^ k) // y.val % 3 = 1}, piH010 k hk x.1 :=
      Finset.sum_subtype _ (p := fun y : Fin (3 ^ k) => y.val % 3 = 1)
        (fun _ => by simp) (fun y => piH010 k hk y)
    rw [hsub]
    have hhalf : ∑ x : {y : Fin (3 ^ k) // y.val % 3 = 1}, piH010 k hk x.1 =
        (1 / 2 : ℝ) * ∑ x : {y : Fin (3 ^ k) // y.val % 3 = 1},
          piH010 k hk ⟨(2 * x.1.val) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [piH010_mul2_mod1 k hk x.1 x.2]
      ring
    rw [hhalf,
      Fintype.sum_bijective _ (mul2_mod3_bijective k hk) _
        (fun z : {y : Fin (3 ^ k) // y.val % 3 = 2} => piH010 k hk z.1) (fun _ => rfl)]
    have hsub2 :
        ∑ z : {y : Fin (3 ^ k) // y.val % 3 = 2}, piH010 k hk z.1 =
          ∑ y : Fin (3 ^ k), (if y.val % 3 = 2 then piH010 k hk y else 0) := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (p := fun y : Fin (3 ^ k) => y.val % 3 = 2)
        (fun _ => by simp) (fun y => piH010 k hk y)).symm
    rw [hsub2, hsum2]
    norm_num
  rw [hsum2, hsum1]
  norm_num

lemma piH010_spine_step_mod2 (k : Nat) (hk : 2 ≤ k) (y : Fin (3 ^ k)) (hy2 : y.val % 3 = 2) :
    2 * piH010 k (by omega) y =
      marginalH010 k (by omega) (piH010 k (by omega))
        ⟨c0H010 y.val % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ +
      piH010 k (by omega) ⟨(2 * y.val) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
  have hmul := three_pow_sub_one_mul_three (by omega : 1 ≤ k)
  let i : Fin (3 ^ (k - 1)) := ⟨y.val / 3, by omega⟩
  have hy_res : y = ⟨res k i, res_lt k (by omega) i⟩ := by
    apply Fin.ext
    simp only [res, i]
    omega
  rw [hy_res]
  have hpi_y : piH010 k (by omega) ⟨res k i, res_lt k (by omega) i⟩ =
      (2 / (3 * (3 ^ (k - 1) : ℝ))) * rhoH010 k (by omega) i := piH010_res k (by omega) i
  have hpi_2y : piH010 k (by omega)
      ⟨(2 * res k i) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      (1 / (3 * (3 ^ (k - 1) : ℝ))) * rhoH010 k (by omega) (shift4 k hk i) := by
    have hdvd3 : 3 ∣ 3 ^ k := by simpa using Nat.pow_dvd_pow 3 (by omega : 1 ≤ k)
    have h2mod1 : ((2 * res k i) % 3 ^ k) % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd _ hdvd3]
      have := res_mod3 k i
      omega
    have hmul2 := piH010_mul2_mod1 k (by omega)
      ⟨(2 * res k i) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ h2mod1
    have h4eq : (2 * ((2 * res k i) % 3 ^ k)) % 3 ^ k = res k (shift4 k hk i) := by
      rw [res_shift4 k hk i, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      ring
    have hfin : (⟨(2 * ((2 * res k i) % 3 ^ k)) % 3 ^ k,
        Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ k)) =
        ⟨res k (shift4 k hk i), res_lt k (by omega) (shift4 k hk i)⟩ := Fin.ext h4eq
    rw [hfin, piH010_res k (by omega) (shift4 k hk i)] at hmul2
    have hhalf :
        (2 / (3 * (3 ^ (k - 1) : ℝ))) * rhoH010 k (by omega) (shift4 k hk i) =
          2 * ((1 / (3 * (3 ^ (k - 1) : ℝ))) * rhoH010 k (by omega) (shift4 k hk i)) := by ring
    linarith
  have hrho_step : rhoH010 k (by omega) i - (1 / 4 : ℝ) * rhoH010 k (by omega) (shift4 k hk i) =
      if res k i % 9 = 2 then (3 / 4 : ℝ) * rhoH010 (k - 1) (by omega) (tau2 k hk i)
      else if res k i % 9 = 8 then (3 / 2 : ℝ) * rhoH010 (k - 1) (by omega) (tau8 k hk i)
      else 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    exact rhoH010Aux_step n i
  have hc0_eq : c0H010 (res k i) = (2 * res k i - 1) / 3 := by
    unfold c0H010
    have h3 := res_mod3 k i
    simp [h3]
  have hdvd3_prev : 3 ∣ 3 ^ (k - 1) := by simpa using Nat.pow_dvd_pow 3 (by omega : 1 ≤ k - 1)
  rcases res_mod9_cases k i with h2 | h5 | h8
  · -- Case `res k i % 9 = 2`
    set m := c0H010 (res k i) % 3 ^ (k - 1)
    have hm_lt : m < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hm_mod3 : m % 3 = 1 := by
      simp only [m, hc0_eq]
      rw [Nat.mod_mod_of_dvd _ hdvd3_prev]
      omega
    have h2m_mod : (2 * m) % 3 ^ (k - 1) = res (k - 1) (tau2 k hk i) := by
      rw [res_tau2 k hk i h2]
      have h2c0 : 2 * c0H010 (res k i) = (4 * res k i - 2) / 3 := by
        rw [hc0_eq]
        omega
      calc (2 * m) % 3 ^ (k - 1)
          = (2 * c0H010 (res k i)) % 3 ^ (k - 1) := by
            simp only [m]
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((4 * res k i - 2) / 3) % 3 ^ (k - 1) := by rw [h2c0]
    set q0 := (2 * m) / 3 ^ (k - 1)
    have hdiv2m : 3 ^ (k - 1) * q0 + res (k - 1) (tau2 k hk i) = 2 * m := by
      rw [← h2m_mod]
      exact Nat.div_add_mod (2 * m) (3 ^ (k - 1))
    let f : Fin 3 → Fin 3 := fun j => ⟨(q0 + 2 * j.val) % 3, Nat.mod_lt _ (by decide)⟩
    have hf_bij : Function.Bijective f := by
      refine Finite.injective_iff_bijective.mp ?_
      intro j1 j2 h
      have hval : (q0 + 2 * j1.val) % 3 = (q0 + 2 * j2.val) % 3 := congrArg Fin.val h
      exact Fin.ext (by omega)
    have hmarg :
        marginalH010 k (by omega) (piH010 k (by omega)) ⟨m, hm_lt⟩ =
          (1 / (3 ^ (k - 1) : ℝ)) * rhoH010 (k - 1) (by omega) (tau2 k hk i) := by
      unfold marginalH010
      have hterm : ∀ j : Fin 3,
          piH010 k (by omega) ⟨m + j.val * 3 ^ (k - 1), by
            have hj : j.val ≤ 2 := by omega
            have hle : j.val * 3 ^ (k - 1) ≤ 2 * 3 ^ (k - 1) := Nat.mul_le_mul_right _ hj
            omega⟩ =
          (1 / (3 * (3 ^ (k - 1) : ℝ))) *
            rhoH010 k (by omega) (lift k hk (tau2 k hk i) (f j)) := by
        intro j
        have hj_mod1 : (m + j.val * 3 ^ (k - 1)) % 3 = 1 := by
          rcases hdvd3_prev with ⟨a, ha⟩
          rw [ha]
          have : j.val * (3 * a) = (j.val * a) * 3 := by ring
          rw [this, Nat.add_mul_mod_self_right, hm_mod3]
        unfold piH010
        simp only [hj_mod1, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
        congr 1
        apply congrArg (rhoH010 k (by omega))
        apply Fin.ext
        have h2mod : (2 * (m + j.val * 3 ^ (k - 1))) % 3 ^ k =
            res k (lift k hk (tau2 k hk i) (f j)) := by
          rw [res_lift k hk (tau2 k hk i) (f j)]
          have hdiv3 := Nat.div_add_mod (q0 + 2 * j.val) 3
          have hfval : (f j).val = (q0 + 2 * j.val) % 3 := rfl
          have hexpr : 2 * (m + j.val * 3 ^ (k - 1)) =
              (res (k - 1) (tau2 k hk i) + (f j).val * 3 ^ (k - 1)) +
                ((q0 + 2 * j.val) / 3) * 3 ^ k := by
            rw [← hmul]
            nlinarith
          have hlt : res (k - 1) (tau2 k hk i) + (f j).val * 3 ^ (k - 1) < 3 ^ k := by
            rw [← res_lift k hk (tau2 k hk i) (f j)]
            exact res_lt k (by omega) _
          rw [hexpr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        dsimp only
        rw [h2mod]
        unfold res
        omega
      have hsum_eq :
          ∑ j : Fin 3,
            piH010 k (by omega) ⟨m + j.val * 3 ^ (k - 1), by
              have hj : j.val ≤ 2 := by omega
              have hle : j.val * 3 ^ (k - 1) ≤ 2 * 3 ^ (k - 1) := Nat.mul_le_mul_right _ hj
              omega⟩ =
          (1 / (3 * (3 ^ (k - 1) : ℝ))) *
            ∑ j : Fin 3, rhoH010 k (by omega) (lift k hk (tau2 k hk i) (f j)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => hterm j)
      rw [hsum_eq,
        Fintype.sum_bijective f hf_bij _
          (fun t => rhoH010 k (by omega) (lift k hk (tau2 k hk i) t)) (fun _ => rfl),
        rhoH010_marginal_consistent k hk (tau2 k hk i)]
      have hpos : (3 ^ (k - 1) : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    rw [hpi_y, hpi_2y, hmarg]
    simp only [h2, ↓reduceIte] at hrho_step
    have hpos : (3 ^ (k - 1) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
    linarith
  · -- Case `res k i % 9 = 5` (dead leaf ancestor)
    set m := c0H010 (res k i) % 3 ^ (k - 1)
    have hm_lt : m < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hm_mod3 : m % 3 = 0 := by
      simp only [m, hc0_eq]
      rw [Nat.mod_mod_of_dvd _ hdvd3_prev]
      omega
    have hmarg : marginalH010 k (by omega) (piH010 k (by omega)) ⟨m, hm_lt⟩ = 0 := by
      unfold marginalH010
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj_mod0 : (m + j.val * 3 ^ (k - 1)) % 3 = 0 := by
        rcases hdvd3_prev with ⟨a, ha⟩
        rw [ha]
        have : j.val * (3 * a) = (j.val * a) * 3 := by ring
        rw [this, Nat.add_mul_mod_self_right, hm_mod3]
      unfold piH010
      simp only [hj_mod0, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
    rw [hpi_y, hpi_2y, hmarg]
    simp only [h5, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 8 by decide,
      ↓reduceIte] at hrho_step
    have hpos : (3 ^ (k - 1) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
    linarith
  · -- Case `res k i % 9 = 8`
    set m := c0H010 (res k i) % 3 ^ (k - 1)
    have hm_lt : m < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hm_eq : m = res (k - 1) (tau8 k hk i) := by
      simp only [m, hc0_eq]
      exact (res_tau8 k hk i h8).symm
    have hmarg :
        marginalH010 k (by omega) (piH010 k (by omega)) ⟨m, hm_lt⟩ =
          (2 / (3 ^ (k - 1) : ℝ)) * rhoH010 (k - 1) (by omega) (tau8 k hk i) := by
      unfold marginalH010
      have hterm : ∀ j : Fin 3,
          piH010 k (by omega) ⟨m + j.val * 3 ^ (k - 1), by
            have hj : j.val ≤ 2 := by omega
            have hle : j.val * 3 ^ (k - 1) ≤ 2 * 3 ^ (k - 1) := Nat.mul_le_mul_right _ hj
            omega⟩ =
          (2 / (3 * (3 ^ (k - 1) : ℝ))) *
            rhoH010 k (by omega) (lift k hk (tau8 k hk i) j) := by
        intro j
        have hfin : (⟨m + j.val * 3 ^ (k - 1), by
            have hj : j.val ≤ 2 := by omega
            have hle : j.val * 3 ^ (k - 1) ≤ 2 * 3 ^ (k - 1) := Nat.mul_le_mul_right _ hj
            omega⟩ : Fin (3 ^ k)) =
            ⟨res k (lift k hk (tau8 k hk i) j), res_lt k (by omega) _⟩ := by
          apply Fin.ext
          dsimp only
          rw [hm_eq, res_lift k hk (tau8 k hk i) j]
        rw [hfin, piH010_res k (by omega)]
      have hsum_eq :
          ∑ j : Fin 3,
            piH010 k (by omega) ⟨m + j.val * 3 ^ (k - 1), by
              have hj : j.val ≤ 2 := by omega
              have hle : j.val * 3 ^ (k - 1) ≤ 2 * 3 ^ (k - 1) := Nat.mul_le_mul_right _ hj
              omega⟩ =
          (2 / (3 * (3 ^ (k - 1) : ℝ))) *
            ∑ j : Fin 3, rhoH010 k (by omega) (lift k hk (tau8 k hk i) j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => hterm j)
      rw [hsum_eq, rhoH010_marginal_consistent k hk (tau8 k hk i)]
      have hpos : (3 ^ (k - 1) : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    rw [hpi_y, hpi_2y, hmarg]
    simp only [h8, show (8 : Nat) ≠ 2 by decide, ↓reduceIte] at hrho_step
    have hpos : (3 ^ (k - 1) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
    linarith

/-- **Full `H010` stationary law identification (`rhoH010_eq_H010_full_stationary`)**:
`piH010 k` is a normalized probability measure on `Z/3^k Z` vanishing on `3 ∣ y`, obeying
`π(2y) = 2 π(y)` on `y ≡ 1 (mod 3)`, satisfying the exact `H010` spine-step equations
`4 π(y) = marginal(c0(y)) + π(4y)` (and `2 π(y) = marginal(c0(y)) + π(2y)` on `y ≡ 2`),
and whose restriction `v_k(m) = (3/2) π_k(m)` is a fixed point of `A_KL k`. -/
theorem rhoH010_eq_H010_full_stationary (k : Nat) (hk : 2 ≤ k) :
    (∑ y : Fin (3 ^ k), piH010 k (by omega) y = 1) ∧
    (∀ y : Fin (3 ^ k), y.val % 3 = 0 → piH010 k (by omega) y = 0) ∧
    (∀ y : Fin (3 ^ k), y.val % 3 = 1 →
      piH010 k (by omega) ⟨(2 * y.val) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
        2 * piH010 k (by omega) y) ∧
    (∀ y : Fin (3 ^ k), y.val % 3 = 1 →
      4 * piH010 k (by omega) y =
        marginalH010 k (by omega) (piH010 k (by omega))
          ⟨c0H010 y.val % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ +
        piH010 k (by omega) ⟨(4 * y.val) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ∧
    A_KL k hk (fun i => (3 / 2 : ℝ) * piH010 k (by omega) ⟨res k i, res_lt k (by omega) i⟩) =
      (fun i => (3 / 2 : ℝ) * piH010 k (by omega) ⟨res k i, res_lt k (by omega) i⟩) := by
  refine ⟨piH010_sum_one k (by omega), ?_, ?_, ?_, ?_⟩
  · intro y hy0
    unfold piH010
    simp [hy0]
  · intro y hy1
    exact piH010_mul2_mod1 k (by omega) y hy1
  · intro y hy1
    have hdvd3 : 3 ∣ 3 ^ k := by simpa using Nat.pow_dvd_pow 3 (by omega : 1 ≤ k)
    let z : Fin (3 ^ k) := ⟨(2 * y.val) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have hz2 : z.val % 3 = 2 := by
      dsimp only [z]
      rw [Nat.mod_mod_of_dvd _ hdvd3]
      omega
    have hmul2 := piH010_mul2_mod1 k (by omega) y hy1
    have hstep := piH010_spine_step_mod2 k hk z hz2
    have h2z : (2 * z.val) % 3 ^ k = (4 * y.val) % 3 ^ k := by
      dsimp only [z]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      ring
    have hc0_eq : c0H010 z.val % 3 ^ (k - 1) = c0H010 y.val % 3 ^ (k - 1) := by
      have hmul := three_pow_sub_one_mul_three (by omega : 1 ≤ k)
      have hdiv := Nat.div_add_mod (2 * y.val) (3 ^ k)
      set q := (2 * y.val) / 3 ^ k
      have hz_val : z.val = (2 * y.val) % 3 ^ k := rfl
      have hc0z : c0H010 z.val = (2 * z.val - 1) / 3 := by
        unfold c0H010
        simp [hz2]
      have hc0y : c0H010 y.val = (4 * y.val - 1) / 3 := by
        unfold c0H010
        simp [hy1]
      have hrel : c0H010 y.val = c0H010 z.val + (2 * q) * 3 ^ (k - 1) := by
        rw [hc0y, hc0z]
        have h3z : 3 * ((2 * z.val - 1) / 3) + 1 = 2 * z.val := by omega
        have h3y : 3 * ((4 * y.val - 1) / 3) + 1 = 4 * y.val := by omega
        nlinarith
      rw [hrel, Nat.add_mul_mod_self_right]
    have hfin4 : (⟨(2 * z.val) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ k)) =
        ⟨(4 * y.val) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := Fin.ext h2z
    have hfinc0 : (⟨c0H010 z.val % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
        Fin (3 ^ (k - 1))) =
        ⟨c0H010 y.val % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := Fin.ext hc0_eq
    rw [hfin4, hfinc0] at hstep
    change piH010 k (by omega) z = 2 * piH010 k (by omega) y at hmul2
    linarith
  · have hscale : (fun i : Fin (3 ^ (k - 1)) =>
        (3 / 2 : ℝ) * piH010 k (by omega) ⟨res k i, res_lt k (by omega) i⟩) =
        (fun i => (1 / (3 ^ (k - 1) : ℝ)) * rhoH010 k (by omega) i) := by
      funext i
      rw [piH010_res k (by omega) i]
      ring
    rw [hscale]
    funext i
    rw [A_KL_smul, A_KL_rhoH010_eq k hk]

/-! ## 4. Theorem `T5d` — Subcritical `q = 3` vs. supercritical wall crossing for `q = 5, 7` -/

/-- For `q = 3`, the balance function satisfies `Φ_3(λ) < 1` strictly for all `λ ∈ (1, 2)`. -/
theorem phiBalance_three_lt_one {lam : ℝ} (h1 : 1 < lam) (h2 : lam < 2) :
    phiBalance 3 lam < 1 := by
  unfold phiBalance
  have hlam_pos : 0 < lam := by linarith
  have hrpow_pos : 0 < lam ^ (Real.log 3 / Real.log 2) := Real.rpow_pos_of_pos hlam_pos _
  rw [div_lt_one hrpow_pos]
  have hhalf_pos : 0 < lam / 2 := by linarith
  have hhalf_lt1 : lam / 2 < 1 := by linarith
  have hsplit : lam ^ (Real.log 3 / Real.log 2) = 3 * (lam / 2) ^ alphaKL := by
    change lam ^ alphaKL = 3 * (lam / 2) ^ alphaKL
    rw [← two_rpow_alphaKL, ← Real.mul_rpow (by norm_num) (le_of_lt hhalf_pos)]
    congr 1
    ring
  rw [hsplit]
  have hlt_pow : (lam / 2) ^ (2 : ℝ) < (lam / 2) ^ alphaKL :=
    Real.rpow_lt_rpow_of_exponent_gt hhalf_pos hhalf_lt1 alphaKL_lt_two
  have hsq : (lam / 2) ^ (2 : ℝ) = lam ^ 2 / 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [hsq] at hlt_pow
  have hquad : lam - 1 < lam ^ 2 / 4 := by nlinarith
  linarith

/-- **`T5d` (`q = 5`)**: `Φ_5(7/4) > 1`, certifying that `q = 5` crosses the supercritical
infeasibility wall strictly below `λ = 2`. -/
theorem phiBalance_five_gt_one : 1 < phiBalance 5 (7 / 4) := by
  unfold phiBalance
  have hbase_pos : (0 : ℝ) < 7 / 4 := by norm_num
  have hrpow_pos : 0 < (7 / 4 : ℝ) ^ (Real.log 5 / Real.log 2) :=
    Real.rpow_pos_of_pos hbase_pos _
  rw [one_lt_div hrpow_pos]
  have hexp : Real.log 5 / Real.log 2 < 7 / 3 := by
    rw [div_lt_div_iff₀ log_two_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 : Real.log 5 * 3 = Real.log ((5 : ℝ) ^ (3 : ℕ)) := by
      rw [Real.log_pow]
      ring
    have h2 : 7 * Real.log 2 = Real.log ((2 : ℝ) ^ (7 : ℕ)) := by
      rw [Real.log_pow]
      norm_num
    rw [h1, h2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlt1 : (7 / 4 : ℝ) ^ (Real.log 5 / Real.log 2) < (7 / 4 : ℝ) ^ (7 / 3 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
  have hcube_lt : ((7 / 4 : ℝ) ^ (7 / 3 : ℝ)) ^ (3 : ℕ) < (5 * (7 / 4 - 1) : ℝ) ^ (3 : ℕ) := by
    have hpow : ((7 / 4 : ℝ) ^ (7 / 3 : ℝ)) ^ (3 : ℕ) = (7 / 4 : ℝ) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7 / 4),
        show (7 / 3 : ℝ) * (3 : ℕ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow]
    norm_num
  have hlt2 : (7 / 4 : ℝ) ^ (7 / 3 : ℝ) < 5 * (7 / 4 - 1) := by
    by_contra hge
    push Not at hge
    have hnonneg : (0 : ℝ) ≤ 5 * (7 / 4 - 1) := by norm_num
    have hpow_ge : (5 * (7 / 4 - 1) : ℝ) ^ (3 : ℕ) ≤ ((7 / 4 : ℝ) ^ (7 / 3 : ℝ)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hnonneg hge 3
    linarith
  exact hlt1.trans hlt2

/-- **`T5d` (`q = 7`)**: `Φ_7(3/2) > 1`, certifying that `q = 7` crosses the supercritical
infeasibility wall strictly below `λ = 2`. -/
theorem phiBalance_seven_gt_one : 1 < phiBalance 7 (3 / 2) := by
  unfold phiBalance
  have hbase_pos : (0 : ℝ) < 3 / 2 := by norm_num
  have hrpow_pos : 0 < (3 / 2 : ℝ) ^ (Real.log 7 / Real.log 2) :=
    Real.rpow_pos_of_pos hbase_pos _
  rw [one_lt_div hrpow_pos]
  have hexp : Real.log 7 / Real.log 2 < 3 := by
    rw [div_lt_iff₀ log_two_pos]
    have h2 : 3 * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by
      rw [Real.log_pow]
      norm_num
    rw [h2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlt1 : (3 / 2 : ℝ) ^ (Real.log 7 / Real.log 2) < (3 / 2 : ℝ) ^ (3 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
  have hpow3 : (3 / 2 : ℝ) ^ (3 : ℝ) = (27 / 8 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hpow3] at hlt1
  linarith

end CollatzAnalytic
