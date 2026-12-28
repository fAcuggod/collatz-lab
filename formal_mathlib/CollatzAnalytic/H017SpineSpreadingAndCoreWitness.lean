module

public import CollatzAnalytic.H016GoldenBridgeAndBarrier

@[expose] public section

noncomputable section

open Finset Filter Topology Set

namespace CollatzAnalytic

/-!
# H017: Non-Wieferich Spine Spreading, Monotone Minimum Dichotomy, and Constructive `CoreWitnessQ` Reductions

This module formalizes Track 1 of H017 (100% Rumbo B), connecting base-coset cylinder lower bounds
for the linear tilted Syracuse densities `tiltedDensity_q` directly into the Multiscale Golden
Bridge (`G3A` / `G3B`) of `H016GoldenBridgeAndBarrier`:

## Pillar 1A — Exact Non-Wieferich Spine Spreading (`S1`–`S2`)
* **`projToQ_shiftQ_iter`**, **`projToQ_projToQ`**: modular projection compatibility along
  arbitrary iterates of `shiftQ` and across nested levels `m ≤ ℓ ≤ k`.
* **`tiltedDensity_q_fiber_avg`**, **`tiltedDensity_q_pullback_ge`**: exact marginal pullback of
  rescaled densities from level `k` down to any coarser level `m ≤ k`.
* **`spine_spreading_single_level_of_exp`**, **`spine_spreading_single_level`**: exact single-level
  spine spreading from any cylinder `u0 : Fin (q ^ (m - 1))` (`1 ≤ m`, `m + 1 ≤ k`) to every
  residue `i : Fin (q ^ (k - 1))`, with sharp factor
  `(1 - (lam ^ dq q)⁻¹ ^ (q ^ (k - 1)))⁻¹ * (lam ^ (dq q * (q ^ m - 1) + e.val))⁻¹ * q * (1 - lam⁻¹) * κ`.
* **`spine_spreading_persistent`**: any persistent positive cylinder `(m, u0, κ)` spreads to a
  uniform positive lower bound `betaSpread q lam m κ` across **all** levels `k ≥ 1` (covering
  `1 ≤ k ≤ m` with the exact same constant via marginal pullback).

## Pillar 1B — Monotone Minimum Dichotomy & Fekete–`C1_q` Obstruction (`M1`–`M2`)
* **`minTiltedDensity_q`**, **`minTiltedDensity_q_antitone`**, **`exists_minTiltedDensity_q_limit`**,
  **`uniform_floor_iff_persistent_cylinder`**: unconditional antitonicity, existence of the exact
  limit `ℓ(q, lam) = lim_{k → ∞} min_i f_k^(lam)(i) ∈ [0, C1_q q lam]`, and exact equivalence
  between a uniform positive atom floor and a persistent positive cylinder.
* **`two_le_dq_of_prime_five`**, **`C1_q_lt_one_of_prime_five`**, **`fekete_supermult_obstruction`**:
  for every odd prime `q ≥ 5` and `1 < lam`, `C1_q q lam < 1` strictly, so `minTiltedDensity_q ≤ C1_q < 1`
  and pure Fekete supermultiplicativity (`a_1 ^ k` with `a_1 ≤ C1_q`) fails `G3A` at every
  `δ ∈ (0, -log (C1_q q lam))`.

## Pillar 1C — Quantifier-Exact Bridges into `H016` (`B_G3A` & `B_G3B`)
* **`tendsto_lambdaK_q_of_dynamic_cylinder`**, **`tendsto_lambdaK_q_of_persistent_cylinder`**:
  feeds `H016` Corollary `G3A` with **no** uniformity in `lam`, allowing dynamic cylinder depths
  `q ^ (m (k - 1)) / k → 0` and sub-exponential cylinder floors `κ_k ≥ exp (-δ k)`.
* **`lambdaCrit_sub_lambdaK_q_le_inv_k_of_uniform_cylinder`**: feeds `H016` Corollary `G3B` from a
  persistent positive cylinder uniform on `[lam0, lamCrit q)` to prove `lamCrit q - lambdaK_q q k ≤ M_q / k`.

## Pillar 1D — Constructive Cylinder-Extraction Criteria (`E1` & `E2`)
* **`tvInf_q`**, **`persistent_cylinder_of_summable_linf_tv`**, **`tendsto_lambdaK_q_of_summable_linf_tv`**:
  exact `L^∞` fiber-oscillation shortcut producing a persistent cylinder with `κ = C1_q q lam / 2`.
* **`CoreWitnessQ`**, **`persistent_cylinder_of_coreWitnessQ`**, **`tendsto_lambdaK_q_of_coreWitnessQ`**:
  generalized `q ≥ 5` tilted analogue of `CoreWitness`, proving that any monotone lower-approximant
  schedule with positive mean mark and summable pointwise increments produces a persistent cylinder
  across **all** levels `ℓ ≥ d_{N0}` (via marginal consistency on intermediate levels).

## Pillar 1E — Unconditional Exact `L^∞` Spike Blow-Up & No-Go Theorem above `q / (q - 1)` (`E1-NoGo`)
* **`q_div_pred_lt_lamCrit`**: proves `q / (q - 1) < lamCrit q` strictly for every real `q > 4`.
* **`fixedSpike_q`**, **`linf_spike_exponential_blowup`**: proves exponential blow-up
  `(q * (1 - λ⁻¹)) ^ (k - 1) * C1_q q lam ≤ tiltedDensity_q q k k lam (fixedSpike_q q k)` along
  the projective `e = 0` fixed point `2 * (q - 2) * x ≡ 1 - q (mod q^{k-1})`.
* **`not_summable_tvInf_of_gt_q_div_pred`**, **`not_summable_tvInf_at_lamCrit`**: proves
  `¬ Summable (tvInf_q q lam)` unconditionally whenever `λ > q / (q - 1)` (including at
  `λ = lamCrit q`), proving that `CoreWitnessQ` smoothing (`E2`) is structurally unavoidable.
-/

/-! ## Pillar 1A — Section 1: Projection & Marginal Pullback Helpers -/

lemma projToQ_projToQ {q k l m : Nat} (hq : 3 ≤ q) (hml : m ≤ l)
    (i : Fin (q ^ (k - 1))) :
    projToQ q l m hq (projToQ q k l hq i) = projToQ q k m hq i := by
  apply Fin.ext
  simp only [projToQ]
  have hdvd : q ^ (m - 1) ∣ q ^ (l - 1) := Nat.pow_dvd_pow q (by omega)
  exact Nat.mod_mod_of_dvd i.val hdvd

lemma projToQ_shiftQ_iter {q k m : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (hm : 2 ≤ m) (hmk : m ≤ k) :
    ∀ (t : Nat) (i : Fin (q ^ (k - 1))),
      projToQ q k m hq ((shiftQ q k hq hk)^[t] i) =
        (shiftQ q m hq hm)^[t] (projToQ q k m hq i)
  | 0, _ => rfl
  | t + 1, i => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      projToQ_shiftQ hq hk hm hmk, projToQ_shiftQ_iter hq hk hm hmk t i]

/-- Exact one-step fiber average identity for `tiltedDensity_q` (from `rhoTilted_marginal_consistent`). -/
theorem tiltedDensity_q_fiber_avg_one {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    {lam : ℝ} (hlam : 1 < lam) (r : Fin (q ^ (k - 2))) :
    ((q : ℝ)⁻¹) *
        ∑ j : Fin q,
          tiltedDensity_q q k k (by omega) (by omega) lam (liftQ q k (by omega) hk r j) =
      tiltedDensity_q q (k - 1) (k - 1) (by omega) (by omega) lam r := by
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hρ0 : 0 < 1 - lam⁻¹ := by linarith
  have hρ1 : 1 - lam⁻¹ < 1 := by linarith
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  unfold tiltedDensity_q
  simp_rw [projToQ_self]
  rw [← Finset.mul_sum]
  rw [rhoTilted_marginal_consistent hq hq5 hW hk hρ0 hρ1 r]
  have hqpow : (q : ℝ) ^ (k - 1) = (q : ℝ) * (q : ℝ) ^ (k - 1 - 1) := by
    have h1 : k - 1 = (k - 1 - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  rw [hqpow]
  field_simp [hq_ne]

/-- Exact sum of `tiltedDensity_q` over the full base coset equals `q ^ (k - 1) * C1_q q lam`. -/
theorem tiltedDensity_q_sum {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 1 ≤ k)
    {lam : ℝ} (hlam : 1 < lam) :
    ∑ i : Fin (q ^ (k - 1)), tiltedDensity_q q k k (by omega) hk lam i =
      (q : ℝ) ^ (k - 1) * C1_q q lam := by
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hρ0 : 0 < 1 - lam⁻¹ := by linarith
  have hρ1 : 1 - lam⁻¹ < 1 := by linarith
  unfold tiltedDensity_q
  simp_rw [projToQ_self]
  rw [← Finset.mul_sum, rhoTilted_sum hq hq5 hW hk hρ0 hρ1]
  unfold C1_q
  have h1m : 1 - (1 - lam⁻¹) = lam⁻¹ := by ring
  rw [h1m, inv_pow]

/-- One-step marginal pullback of a cylinder lower bound from level `k + 1` down to level `k`. -/
lemma tiltedDensity_q_pullback_one {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 1 ≤ k)
    {lam b : ℝ} (hlam : 1 < lam) (r : Fin (q ^ (k - 1)))
    (hge : ∀ z : Fin (q ^ k), projToQ q (k + 1) k (by omega) z = r →
      b ≤ tiltedDensity_q q (k + 1) (k + 1) (by omega) (by omega) lam z) :
    b ≤ tiltedDensity_q q k k (by omega) hk lam r := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have havg := tiltedDensity_q_fiber_avg_one hq hq5 hW (k := k + 1) (by omega) hlam r
  change ((q : ℝ)⁻¹) *
      ∑ j : Fin q,
        tiltedDensity_q q (k + 1) (k + 1) (by omega) (by omega) lam
          (liftQ q (k + 1) (by omega) (by omega) r j) =
      tiltedDensity_q q k k (by omega) hk lam r at havg
  rw [← havg]
  have hsum : (q : ℝ) * b ≤
      ∑ j : Fin q,
        tiltedDensity_q q (k + 1) (k + 1) (by omega) (by omega) lam
          (liftQ q (k + 1) (by omega) (by omega) r j) := by
    calc (q : ℝ) * b
        = ∑ _j : Fin q, b := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin q,
            tiltedDensity_q q (k + 1) (k + 1) (by omega) (by omega) lam
              (liftQ q (k + 1) (by omega) (by omega) r j) := by
            refine Finset.sum_le_sum fun j _ => hge _ ?_
            have hl := projToQ_liftQ_of_le (q := q) (k := k + 1) (m := k)
              (by omega) (by omega) (le_refl k) r j
            simpa [projToQ_self] using hl
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hq_pos))
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hq_pos), one_mul] at hmul

/-- Multi-step marginal pullback: any lower bound `b` on all level-`k` refinements of a
level-`m` residue `r` (`1 ≤ m ≤ k`) holds automatically at `(m, r)` with the exact same `b`. -/
theorem tiltedDensity_q_pullback_ge {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam b : ℝ} (hlam : 1 < lam)
    {m k : Nat} (hm : 1 ≤ m) (hmk : m ≤ k) :
    ∀ r : Fin (q ^ (m - 1)),
      (∀ z : Fin (q ^ (k - 1)), projToQ q k m (by omega) z = r →
        b ≤ tiltedDensity_q q k k (by omega) (by omega) lam z) →
      b ≤ tiltedDensity_q q m m (by omega) hm lam r := by
  induction k, hmk using Nat.le_induction with
  | base =>
    intro r hge
    exact hge r (projToQ_self (by omega) r)
  | succ k hmk ih =>
    intro r hge
    refine ih r fun y hy => ?_
    refine tiltedDensity_q_pullback_one hq hq5 hW (by omega) hlam y fun z hz => ?_
    refine hge z ?_
    rw [← projToQ_projToQ (q := q) (k := k + 1) (l := k) (m := m) (by omega) hmk z, hz, hy]

/-! ## Pillar 1A — Section 2: Exact Non-Wieferich Spine Spreading (`S1`–`S2`) -/

/-- Exact spreading constant `β_sp(q, λ, m, κ) = λ^{-d_q (q^m - 1)} * q * (1 - λ⁻¹) * κ`. -/
def betaSpread (q : Nat) (lam : ℝ) (m : Nat) (κ : ℝ) : ℝ :=
  (lam ^ (dq q * (q ^ m - 1)))⁻¹ * (q : ℝ) * (1 - lam⁻¹) * κ

lemma betaSpread_pos {q m : Nat} (_hq : Nat.Prime q) (hq5 : 5 ≤ q) {lam κ : ℝ}
    (hlam : 1 < lam) (hκ : 0 < κ) :
    0 < betaSpread q lam m κ := by
  unfold betaSpread
  have h1 : 0 < (lam ^ (dq q * (q ^ m - 1)))⁻¹ := inv_pos.mpr (pow_pos (by linarith) _)
  have h2 : 0 < (q : ℝ) := by positivity
  have h3 : 0 < 1 - lam⁻¹ := by
    have := inv_lt_one_of_one_lt₀ hlam
    linarith
  positivity

private lemma phiBalance_mul_branch_weight_h017 {q : Nat} {lam : ℝ} (hlam : 1 < lam) (e : Nat) :
    phiBalance (q : ℝ) lam * lam ^ (alphaQ q - ((e : ℝ) + 1)) =
      (q : ℝ) * (1 - lam⁻¹) * (lam⁻¹) ^ e := by
  have hlam_pos : 0 < lam := by linarith
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hrpow_ne : lam ^ alphaQ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlam_pos _)
  unfold phiBalance alphaQ
  rw [Real.rpow_sub hlam_pos, Real.rpow_add hlam_pos, Real.rpow_natCast, Real.rpow_one, inv_pow]
  field_simp [hlam_ne, hrpow_ne]

/-- **Theorem S1 (Exact Form, General Exponent `e ∈ Fin (dq q)`):**
For any non-Wieferich odd prime `q ≥ 5`, `1 ≤ m`, `m + 1 ≤ k`, `1 < lam`, cylinder `u0` at level `m`,
and lower bound `κ ≥ 0` on all level-`(k - 1)` refinements of `u0`, every level-`k` residue `i`
satisfies the exact spine-spreading lower bound with denominator `(1 - λ^{-d_q q^{k-1}})⁻¹`. -/
theorem spine_spreading_single_level_of_exp {q k m : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hm : 1 ≤ m) (hk : m + 1 ≤ k)
    {lam κ : ℝ} (hlam : 1 < lam) (hκ : 0 ≤ κ)
    (e : Fin (dq q)) (u0 : Fin (q ^ (m - 1)))
    (hfloor : ∀ y : Fin (q ^ (k - 2)), projToQ q (k - 1) m (by omega) y = u0 →
      κ ≤ tiltedDensity_q q (k - 1) (k - 1) (by omega) (by omega) lam y)
    (i : Fin (q ^ (k - 1))) :
    (1 - ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)))⁻¹ *
        (lam ^ (dq q * (q ^ m - 1) + e.val))⁻¹ * (q : ℝ) * (1 - lam⁻¹) * κ ≤
      tiltedDensity_q q k k (by omega) (by omega) lam i := by
  have hk2 : 2 ≤ k := by omega
  have hlam_pos : 0 < lam := by linarith
  have hphi_pos : 0 < phiBalance (q : ℝ) lam := phiBalance_pos_of_one_lt (by positivity) hlam
  rcases inv_dq_mem_Ioo hq (by omega) hlam with ⟨hr0, hr1⟩
  set r : ℝ := (lam ^ dq q)⁻¹
  have hden_pos : 0 < 1 - r ^ (q ^ (k - 1)) :=
    one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos)
  -- Step 1: Pick `j0 ∈ Fin (q ^ m)` on active branch `e` mapping to `u0` under `tauQOfExp`.
  have hsurj_tau := (tauQOfExp_bijective hq (by omega) (k := m + 1) (by omega) e).2 u0
  rcases hsurj_tau with ⟨⟨j0, hj0_br⟩, hj0_tau⟩
  -- Step 2: Reach `j0` from `projToQ q k (m + 1) i` in `t < q ^ m` shifts along `shiftQ`.
  rcases shiftQ_orbit_surj hq hq5 hW (k := m + 1) (by omega)
      (projToQ q k (m + 1) (by omega) i) j0 with ⟨t, ht_lt_m, ht_eq⟩
  have hqm_le : q ^ m ≤ q ^ (k - 1) := Nat.pow_le_pow_right hq.pos (by omega)
  have ht_lt_k : t < q ^ (k - 1) := lt_of_lt_of_le ht_lt_m hqm_le
  set tFin : Fin (q ^ (k - 1)) := ⟨t, ht_lt_k⟩
  set i' : Fin (q ^ (k - 1)) := (shiftQ q k (by omega) hk2)^[t] i
  have hi'_proj : projToQ q k (m + 1) (by omega) i' = j0 := by
    dsimp only [i']
    rw [projToQ_shiftQ_iter (by omega) hk2 (by omega) hk t i]
    exact ht_eq
  -- Step 3: `i'` inherits active branch `e` and its `tauQOfExp` target projects to `u0`.
  have hi'_br : branchExpQ q i'.val = some e := by
    rw [← branchExpQ_projToQ (k := k) (m := m + 1) (by omega) (by omega) i', hi'_proj]
    exact hj0_br
  have hi'_tau : projToQ q (k - 1) m (by omega) (tauQOfExp q k (by omega) hk2 e.val i') = u0 := by
    have hpt := projToQ_tauQOfExp (q := q) (k := k) (m := m + 1) (by omega) hk2 (by omega) hk e.val i'
    dsimp only at hj0_tau
    rw [hi'_proj] at hpt
    exact hpt.trans hj0_tau
  -- Step 4: Expand `tiltedDensity_q q k k lam i` via `F_KL_q_tilted_level_eq` and keep term `tFin`.
  have hshift := F_KL_q_tilted_level_eq hq hq5 hW hk2 hk2 (le_refl k) hlam i
  have hdens_eq :
      tiltedDensity_q q k k (by omega) (by omega) lam i =
        phiBalance (q : ℝ) lam *
          F_KL_q q k (by omega) hk2 lam
            (tiltedDensity_q q k (k - 1) (by omega) (by omega) lam) i := by
    rw [hshift, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hphi_pos), one_mul]
  rw [hdens_eq]
  unfold F_KL_q spineInv_q
  change (1 - r ^ (q ^ (k - 1)))⁻¹ *
      (lam ^ (dq q * (q ^ m - 1) + e.val))⁻¹ * (q : ℝ) * (1 - lam⁻¹) * κ ≤
    phiBalance (q : ℝ) lam *
      ((1 - r ^ (q ^ (k - 1)))⁻¹ *
        ∑ s : Fin (q ^ (k - 1)),
          r ^ s.val *
            f_KL_q q k (by omega) hk2 lam
              (tiltedDensity_q q k (k - 1) (by omega) (by omega) lam)
              ((shiftQ q k (by omega) hk2)^[s.val] i))
  have hterm_nonneg : ∀ s ∈ (Finset.univ : Finset (Fin (q ^ (k - 1)))),
      0 ≤ r ^ s.val *
        f_KL_q q k (by omega) hk2 lam
          (tiltedDensity_q q k (k - 1) (by omega) (by omega) lam)
          ((shiftQ q k (by omega) hk2)^[s.val] i) := by
    intro s _
    refine mul_nonneg (pow_nonneg (le_of_lt hr0) _) ?_
    unfold f_KL_q
    cases branchExpQ q ((shiftQ q k (by omega) hk2)^[s.val] i).val with
    | none => exact le_refl 0
    | some e' =>
      dsimp only
      refine mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hlam_pos _)) ?_
      rw [fiberMin_q_tiltedDensity_q (by omega) hk2 (by omega) (le_refl (k - 1)) lam]
      have hpos := tiltedDensity_q_pos hq hq5 hW (k := k - 1) (m := k - 1) (by omega) hlam
        (tauQOfExp q k (by omega) hk2 e'.val ((shiftQ q k (by omega) hk2)^[s.val] i))
      unfold tiltedDensity_q at hpos
      simpa [projToQ_self] using le_of_lt hpos
  have hsingle :
      r ^ t *
          f_KL_q q k (by omega) hk2 lam
            (tiltedDensity_q q k (k - 1) (by omega) (by omega) lam) i' ≤
        ∑ s : Fin (q ^ (k - 1)),
          r ^ s.val *
            f_KL_q q k (by omega) hk2 lam
              (tiltedDensity_q q k (k - 1) (by omega) (by omega) lam)
              ((shiftQ q k (by omega) hk2)^[s.val] i) :=
    Finset.single_le_sum hterm_nonneg (Finset.mem_univ tFin)
  -- Step 5: Evaluate `phiBalance * f_KL_q ... i'` explicitly and lower-bound `r ^ t` and `f_{k-1}`.
  have hf_i' :
      phiBalance (q : ℝ) lam *
          f_KL_q q k (by omega) hk2 lam
            (tiltedDensity_q q k (k - 1) (by omega) (by omega) lam) i' =
        (q : ℝ) * (1 - lam⁻¹) * (lam⁻¹) ^ e.val *
          tiltedDensity_q q (k - 1) (k - 1) (by omega) (by omega) lam
            (tauQOfExp q k (by omega) hk2 e.val i') := by
    unfold f_KL_q
    rw [hi'_br]
    dsimp only
    rw [fiberMin_q_tiltedDensity_q (by omega) hk2 (by omega) (le_refl (k - 1)) lam]
    have hwt := phiBalance_mul_branch_weight_h017 (q := q) hlam e.val
    unfold tiltedDensity_q
    simp_rw [projToQ_self]
    calc phiBalance (q : ℝ) lam *
            (lam ^ (alphaQ q - ((e.val : ℝ) + 1)) *
              ((q : ℝ) ^ (k - 1 - 1) *
                rhoTilted q (by omega) (1 - lam⁻¹) (k - 1) (by omega)
                  (tauQOfExp q k (by omega) hk2 e.val i')))
        = (phiBalance (q : ℝ) lam * lam ^ (alphaQ q - ((e.val : ℝ) + 1))) *
            ((q : ℝ) ^ (k - 1 - 1) *
              rhoTilted q (by omega) (1 - lam⁻¹) (k - 1) (by omega)
                (tauQOfExp q k (by omega) hk2 e.val i')) := by ring
      _ = ((q : ℝ) * (1 - lam⁻¹) * (lam⁻¹) ^ e.val) *
            ((q : ℝ) ^ (k - 1 - 1) *
              rhoTilted q (by omega) (1 - lam⁻¹) (k - 1) (by omega)
                (tauQOfExp q k (by omega) hk2 e.val i')) := by rw [hwt]
      _ = _ := by ring
  have ht_lt_m' : t < q ^ m := by simpa only [Nat.add_sub_cancel] using ht_lt_m
  have ht_le : t ≤ q ^ m - 1 := Nat.le_sub_one_of_lt ht_lt_m'
  have hr_pow : r ^ (q ^ m - 1) ≤ r ^ t := pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) ht_le
  have hpow_eq :
      (lam ^ (dq q * (q ^ m - 1) + e.val))⁻¹ = r ^ (q ^ m - 1) * (lam⁻¹) ^ e.val := by
    dsimp only [r]
    rw [pow_add, pow_mul, mul_inv, inv_pow, inv_pow]
  have h1m_pos : 0 < 1 - lam⁻¹ := by
    have := inv_lt_one_of_one_lt₀ hlam
    linarith
  have hfl := hfloor (tauQOfExp q k (by omega) hk2 e.val i') hi'_tau
  have hmid :
      (lam ^ (dq q * (q ^ m - 1) + e.val))⁻¹ * (q : ℝ) * (1 - lam⁻¹) * κ ≤
        r ^ t *
          (phiBalance (q : ℝ) lam *
            f_KL_q q k (by omega) hk2 lam
              (tiltedDensity_q q k (k - 1) (by omega) (by omega) lam) i') := by
    rw [hf_i', hpow_eq]
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) * (1 - lam⁻¹) * (lam⁻¹) ^ e.val := by positivity
    calc r ^ (q ^ m - 1) * (lam⁻¹) ^ e.val * (q : ℝ) * (1 - lam⁻¹) * κ
        = r ^ (q ^ m - 1) * (((q : ℝ) * (1 - lam⁻¹) * (lam⁻¹) ^ e.val) * κ) := by ring
      _ ≤ r ^ t * (((q : ℝ) * (1 - lam⁻¹) * (lam⁻¹) ^ e.val) * κ) :=
          mul_le_mul_of_nonneg_right hr_pow (mul_nonneg hq_nonneg hκ)
      _ ≤ r ^ t *
            (((q : ℝ) * (1 - lam⁻¹) * (lam⁻¹) ^ e.val) *
              tiltedDensity_q q (k - 1) (k - 1) (by omega) (by omega) lam
                (tauQOfExp q k (by omega) hk2 e.val i')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfl hq_nonneg)
            (pow_nonneg (le_of_lt hr0) _)
      _ = _ := by ring
  have hmul_sum := mul_le_mul_of_nonneg_left hsingle (le_of_lt hphi_pos)
  have hmul_den := mul_le_mul_of_nonneg_left (le_trans hmid (by
      calc r ^ t * (phiBalance (q : ℝ) lam *
              f_KL_q q k (by omega) hk2 lam
                (tiltedDensity_q q k (k - 1) (by omega) (by omega) lam) i')
          = phiBalance (q : ℝ) lam *
              (r ^ t *
                f_KL_q q k (by omega) hk2 lam
                  (tiltedDensity_q q k (k - 1) (by omega) (by omega) lam) i') := by ring
        _ ≤ phiBalance (q : ℝ) lam *
              ∑ s : Fin (q ^ (k - 1)),
                r ^ s.val *
                  f_KL_q q k (by omega) hk2 lam
                    (tiltedDensity_q q k (k - 1) (by omega) (by omega) lam)
                    ((shiftQ q k (by omega) hk2)^[s.val] i) := hmul_sum))
    (inv_nonneg.mpr (le_of_lt hden_pos))
  calc (1 - r ^ (q ^ (k - 1)))⁻¹ *
          (lam ^ (dq q * (q ^ m - 1) + e.val))⁻¹ * (q : ℝ) * (1 - lam⁻¹) * κ
      = (1 - r ^ (q ^ (k - 1)))⁻¹ *
          ((lam ^ (dq q * (q ^ m - 1) + e.val))⁻¹ * (q : ℝ) * (1 - lam⁻¹) * κ) := by ring
    _ ≤ (1 - r ^ (q ^ (k - 1)))⁻¹ *
          (phiBalance (q : ℝ) lam *
            ∑ s : Fin (q ^ (k - 1)),
              r ^ s.val *
                f_KL_q q k (by omega) hk2 lam
                  (tiltedDensity_q q k (k - 1) (by omega) (by omega) lam)
                  ((shiftQ q k (by omega) hk2)^[s.val] i)) := hmul_den
    _ = _ := by ring

/-- **Theorem S1 (`spine_spreading_single_level`, sharp `e = 0` specialization):**
Dropping the `> 1` denominator factor `(1 - λ^{-d_q q^{k-1}})⁻¹` gives the clean bound
`betaSpread q lam m κ ≤ tiltedDensity_q q k k lam i` for every `i : Fin (q ^ (k - 1))`. -/
theorem spine_spreading_single_level {q k m : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hm : 1 ≤ m) (hk : m + 1 ≤ k)
    {lam κ : ℝ} (hlam : 1 < lam) (hκ : 0 ≤ κ) (u0 : Fin (q ^ (m - 1)))
    (hfloor : ∀ y : Fin (q ^ (k - 2)), projToQ q (k - 1) m (by omega) y = u0 →
      κ ≤ tiltedDensity_q q (k - 1) (k - 1) (by omega) (by omega) lam y)
    (i : Fin (q ^ (k - 1))) :
    betaSpread q lam m κ ≤ tiltedDensity_q q k k (by omega) (by omega) lam i := by
  have hdq : 0 < dq q := dq_pos hq (by omega)
  have hmain := spine_spreading_single_level_of_exp hq hq5 hW hm hk hlam hκ ⟨0, hdq⟩ u0 hfloor i
  rcases inv_dq_mem_Ioo hq (by omega) hlam with ⟨hr0, hr1⟩
  have hden_pos : 0 < 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)) :=
    one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos)
  have hden_le1 : 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)) ≤ 1 := by
    have : 0 ≤ ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)) := pow_nonneg (le_of_lt hr0) _
    linarith
  have hinv_ge1 : 1 ≤ (1 - ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)))⁻¹ :=
    (one_le_inv₀ hden_pos).mpr hden_le1
  have hbeta_nonneg : 0 ≤ betaSpread q lam m κ := by
    unfold betaSpread
    have h1m : 0 ≤ 1 - lam⁻¹ := by
      have := inv_lt_one_of_one_lt₀ hlam
      linarith
    positivity
  have hle : betaSpread q lam m κ ≤
      (1 - ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)))⁻¹ *
        (lam ^ (dq q * (q ^ m - 1) + 0))⁻¹ * (q : ℝ) * (1 - lam⁻¹) * κ := by
    unfold betaSpread
    simp only [Nat.add_zero]
    calc (lam ^ (dq q * (q ^ m - 1)))⁻¹ * (q : ℝ) * (1 - lam⁻¹) * κ
        = 1 * ((lam ^ (dq q * (q ^ m - 1)))⁻¹ * (q : ℝ) * (1 - lam⁻¹) * κ) := (one_mul _).symm
      _ ≤ (1 - ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)))⁻¹ *
            ((lam ^ (dq q * (q ^ m - 1)))⁻¹ * (q : ℝ) * (1 - lam⁻¹) * κ) :=
          mul_le_mul_of_nonneg_right hinv_ge1 hbeta_nonneg
      _ = _ := by ring
  exact le_trans hle hmain

/-- Persistent positive cylinder predicate at scale `m ≥ 1` on the base coset of `[q^m]`. -/
def IsPersistentCylinder (q : Nat) (hq : 3 ≤ q) (lam : ℝ) (m : Nat) (hm : 1 ≤ m)
    (u0 : Fin (q ^ (m - 1))) (κ : ℝ) : Prop :=
  0 < κ ∧
    ∀ (l : Nat) (hl : m ≤ l) (y : Fin (q ^ (l - 1))),
      projToQ q l m hq y = u0 →
        κ ≤ tiltedDensity_q q l l hq (by omega) lam y

/-- **Theorem S2 (`spine_spreading_persistent`):**
A persistent positive cylinder `(m, u0, κ)` on the base coset spreads to the uniform positive lower
bound `betaSpread q lam m κ` across **all** levels `k ≥ 1` (covering `1 ≤ k ≤ m` via marginal
pullback from level `m + 1`). -/
theorem spine_spreading_persistent {q m : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam κ : ℝ} (hlam : 1 < lam)
    (hm : 1 ≤ m) (u0 : Fin (q ^ (m - 1)))
    (hpers : IsPersistentCylinder q (by omega) lam m hm u0 κ) :
    ∀ (k : Nat) (hk : 1 ≤ k) (i : Fin (q ^ (k - 1))),
      betaSpread q lam m κ ≤ tiltedDensity_q q k k (by omega) hk lam i := by
  have hlarge : ∀ (k : Nat) (_hk : m + 1 ≤ k) (i : Fin (q ^ (k - 1))),
      betaSpread q lam m κ ≤ tiltedDensity_q q k k (by omega) (by omega) lam i := by
    intro k hk i
    exact spine_spreading_single_level hq hq5 hW hm hk hlam (le_of_lt hpers.1) u0
      (fun y hy => hpers.2 (k - 1) (by omega) y hy) i
  intro k hk i
  by_cases hbig : m + 1 ≤ k
  · exact hlarge k hbig i
  · exact tiltedDensity_q_pullback_ge hq hq5 hW hlam hk (by omega : k ≤ m + 1) i
      (fun z _ => hlarge (m + 1) (le_refl (m + 1)) z)

/-! ## Pillar 1B — Monotone Minimum Dichotomy & Fekete–`C1_q` Obstruction (`M1`–`M2`) -/

/-- Exact level-`k` minimum rescaled base-coset density `m_k(q, λ) = min_i f_k^(λ)(i)`. -/
def minTiltedDensity_q (q k : Nat) (hq : 3 ≤ q) (hk : 1 ≤ k) (lam : ℝ) : ℝ :=
  Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pow_pos (by omega)⟩⟩)
    (fun i : Fin (q ^ (k - 1)) => tiltedDensity_q q k k hq hk lam i)

lemma minTiltedDensity_q_le {q k : Nat} (hq : 3 ≤ q) (hk : 1 ≤ k) (lam : ℝ)
    (i : Fin (q ^ (k - 1))) :
    minTiltedDensity_q q k hq hk lam ≤ tiltedDensity_q q k k hq hk lam i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma le_minTiltedDensity_q {q k : Nat} (hq : 3 ≤ q) (hk : 1 ≤ k) {lam b : ℝ}
    (hb : ∀ i : Fin (q ^ (k - 1)), b ≤ tiltedDensity_q q k k hq hk lam i) :
    b ≤ minTiltedDensity_q q k hq hk lam :=
  (Finset.le_inf'_iff _ _).mpr fun i _ => hb i

lemma minTiltedDensity_q_pos {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 1 ≤ k) {lam : ℝ} (hlam : 1 < lam) :
    0 < minTiltedDensity_q q k (by omega) hk lam := by
  unfold minTiltedDensity_q
  rw [Finset.lt_inf'_iff]
  intro i _
  exact tiltedDensity_q_pos hq hq5 hW hk hlam i

lemma minTiltedDensity_q_one_eq_C1 (q : Nat) (hq : 3 ≤ q) (lam : ℝ) :
    minTiltedDensity_q q 1 hq (le_refl 1) lam = C1_q q lam := by
  apply le_antisymm
  · have h := minTiltedDensity_q_le hq (le_refl 1) lam ⟨0, by simp⟩
    rwa [tiltedDensity_q_one_eq_C1] at h
  · refine le_minTiltedDensity_q hq (le_refl 1) fun i => ?_
    rw [tiltedDensity_q_one_eq_C1]

/-- **Theorem M1a (`minTiltedDensity_q_antitone`):**
By marginal consistency, `m_k(q, λ)` is antitone in `k ≥ 1` and bounded above by `C1_q q lam`. -/
theorem minTiltedDensity_q_antitone {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    {m k : Nat} (hm : 1 ≤ m) (hmk : m ≤ k) :
    minTiltedDensity_q q k (by omega) (by omega) lam ≤
      minTiltedDensity_q q m (by omega) hm lam := by
  refine le_minTiltedDensity_q (by omega) hm fun r => ?_
  exact tiltedDensity_q_pullback_ge hq hq5 hW hlam hm hmk r
    (fun z _ => minTiltedDensity_q_le (by omega) (by omega) lam z)

lemma minTiltedDensity_q_le_C1 {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 1 ≤ k) {lam : ℝ} (hlam : 1 < lam) :
    minTiltedDensity_q q k (by omega) hk lam ≤ C1_q q lam := by
  have h := minTiltedDensity_q_antitone hq hq5 hW hlam (le_refl 1) hk
  rwa [minTiltedDensity_q_one_eq_C1] at h

/-- **Theorem M1b (`exists_minTiltedDensity_q_limit`):**
The monotone limit `ℓ(q, λ) = lim_{k → ∞} min_i f_k^(λ)(i)` exists unconditionally in `[0, C1_q]`. -/
theorem exists_minTiltedDensity_q_limit {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    ∃ ell : ℝ, 0 ≤ ell ∧ ell ≤ C1_q q lam ∧
      (∀ (k : Nat) (hk : 1 ≤ k), ell ≤ minTiltedDensity_q q k (by omega) hk lam) ∧
      Filter.Tendsto
        (fun k : Nat => minTiltedDensity_q q (k + 1) (by omega) (Nat.succ_pos k) lam)
        Filter.atTop (nhds ell) := by
  let seq : Nat → ℝ := fun k => minTiltedDensity_q q (k + 1) (by omega) (Nat.succ_pos k) lam
  have hanti : Antitone seq := by
    intro a b hab
    exact minTiltedDensity_q_antitone hq hq5 hW hlam (Nat.succ_pos a) (Nat.succ_le_succ hab)
  have hbdd : BddBelow (Set.range seq) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact le_of_lt (minTiltedDensity_q_pos hq hq5 hW (Nat.succ_pos k) hlam)
  have htend := tendsto_atTop_ciInf hanti hbdd
  set ell : ℝ := ⨅ k, seq k
  refine ⟨ell, ?_, ?_, ?_, htend⟩
  · exact le_ciInf fun k => le_of_lt (minTiltedDensity_q_pos hq hq5 hW (Nat.succ_pos k) hlam)
  · calc ell ≤ seq 0 := ciInf_le hbdd 0
      _ = C1_q q lam := minTiltedDensity_q_one_eq_C1 q (by omega) lam
  · intro k hk
    have hseq : seq (k - 1) = minTiltedDensity_q q k (by omega) hk lam := by
      dsimp only [seq]
      congr 1
      omega
    rw [← hseq]
    exact ciInf_le hbdd (k - 1)

/-- **Theorem M1c (`uniform_floor_iff_persistent_cylinder`):**
A uniform positive atom floor across all levels holds if and only if there exists a persistent
positive cylinder on the base coset. -/
theorem uniform_floor_iff_persistent_cylinder {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    (∃ c : ℝ, 0 < c ∧ ∀ (k : Nat) (hk : 1 ≤ k) (i : Fin (q ^ (k - 1))),
      c ≤ tiltedDensity_q q k k (by omega) hk lam i) ↔
    (∃ (m : Nat) (hm : 1 ≤ m) (u0 : Fin (q ^ (m - 1))) (κ : ℝ),
      IsPersistentCylinder q (by omega) lam m hm u0 κ) := by
  constructor
  · rintro ⟨c, hc, hfloor⟩
    exact ⟨1, le_refl 1, ⟨0, by simp⟩, c, hc, fun l hl y _ => hfloor l hl y⟩
  · rintro ⟨m, hm, u0, κ, hpers⟩
    exact ⟨betaSpread q lam m κ, betaSpread_pos hq hq5 hlam hpers.1,
      spine_spreading_persistent hq hq5 hW hlam hm u0 hpers⟩

/-- For every odd prime `q ≥ 5`, the multiplicative order `d_q = ord_q(2)` satisfies `2 ≤ d_q`. -/
lemma two_le_dq_of_prime_five {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q) : 2 ≤ dq q := by
  have hdq_pos : 1 ≤ dq q := dq_pos hq (by omega)
  by_contra hlt
  have hdq1 : dq q = 1 := by omega
  have h2pow : (2 : ZMod q) ^ dq q = 1 := pow_orderOf_eq_one (2 : ZMod q)
  rw [hdq1, pow_one] at h2pow
  have hval := congrArg ZMod.val h2pow
  have : Fact (1 < q) := ⟨by omega⟩
  rw [ZMod.val_ofNat, ZMod.val_one] at hval
  have hmod : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
  omega

/-- **Theorem M2a (`C1_q_lt_one_of_prime_five`):**
For every odd prime `q ≥ 5` and every `1 < lam`, `C1_q q lam < 1` strictly. -/
theorem C1_q_lt_one_of_prime_five {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    {lam : ℝ} (hlam : 1 < lam) :
    C1_q q lam < 1 := by
  unfold C1_q
  have hdq2 : 2 ≤ dq q := two_le_dq_of_prime_five hq hq5
  have hlam_pos : 0 < lam := by linarith
  have hpow_gt : lam < lam ^ dq q := by
    calc lam = lam ^ 1 := (pow_one lam).symm
      _ < lam ^ dq q := pow_lt_pow_right₀ hlam (by omega)
  have hinv_lt : (lam ^ dq q)⁻¹ < lam⁻¹ := inv_strictAnti₀ hlam_pos hpow_gt
  have hpow_gt1 : 1 < lam ^ dq q := lt_trans hlam hpow_gt
  have hden_pos : 0 < 1 - (lam ^ dq q)⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hpow_gt1]
  rw [div_lt_one hden_pos]
  linarith

/-- **Theorem M2b (`fekete_supermult_obstruction`):**
Because `minTiltedDensity_q q k lam ≤ C1_q q lam < 1`, there exists `δ0 = -log(C1_q q lam) > 0`
such that any pure Fekete supermultiplicative bound `a1 ^ k` with `0 < a1 ≤ C1_q q lam` violates
the `G3A` sub-exponential floor `exp (-δ * k)` for every `δ ∈ (0, δ0)` and every `k ≥ 1`. -/
theorem fekete_supermult_obstruction {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    {lam : ℝ} (hlam : 1 < lam) :
    ∃ δ0 : ℝ, 0 < δ0 ∧
      ∀ {a1 : ℝ}, 0 < a1 → a1 ≤ C1_q q lam →
        ∀ {δ : ℝ}, δ < δ0 → ∀ {k : Nat}, 1 ≤ k →
          a1 ^ k < Real.exp (-δ * (k : ℝ)) := by
  have hc1_pos : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  have hc1_lt1 : C1_q q lam < 1 := C1_q_lt_one_of_prime_five hq hq5 hlam
  refine ⟨-Real.log (C1_q q lam), neg_pos.mpr (Real.log_neg hc1_pos hc1_lt1), ?_⟩
  intro a1 ha1_pos ha1_le δ hδ k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_le : Real.log a1 ≤ Real.log (C1_q q lam) := Real.log_le_log ha1_pos ha1_le
  have ha1_lt : a1 < Real.exp (-δ) := by
    rw [← Real.exp_log ha1_pos]
    exact Real.exp_lt_exp.mpr (by linarith)
  calc a1 ^ k < (Real.exp (-δ)) ^ k := pow_lt_pow_left₀ ha1_lt (le_of_lt ha1_pos) (by omega)
    _ = Real.exp (-δ * (k : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-! ## Pillar 1C — Quantifier-Exact Bridges into `H016` Golden Bridge (`B_G3A` & `B_G3B`) -/

/-- **Theorem B_G3A (`tendsto_lambdaK_q_of_dynamic_cylinder`):**
With **no** uniformity in `lam`, if for each fixed `lam ∈ (1, lamCrit q)` there exist cylinder
depths `m_k ≥ 1` with `q ^ (m (k - 1)) / k → 0` (covering `m_k ≤ log_q k - ω(1)` and any fixed
depth `m`) and sub-exponential cylinder floors `κ_k` (`∀ δ > 0`, eventually `exp (-δ k) ≤ κ_k`),
then `H016` Corollary `G3A` yields `lambdaK_q q k → lamCrit q`. -/
theorem tendsto_lambdaK_q_of_dynamic_cylinder {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (hdyn : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      ∃ (m : Nat → Nat) (_ : ∀ k, 1 ≤ m k) (κ : Nat → ℝ),
        (∀ᶠ k : Nat in Filter.atTop, m (k - 1) + 1 ≤ k) ∧
        Filter.Tendsto (fun k : Nat => ((q ^ (m (k - 1)) : Nat) : ℝ) / (k : ℝ))
          Filter.atTop (nhds 0) ∧
        (∀ δ : ℝ, 0 < δ → ∀ᶠ k : Nat in Filter.atTop, Real.exp (-δ * (k : ℝ)) ≤ κ (k - 1)) ∧
        (∃ K : Nat, ∀ (k : Nat), K ≤ k → (_hk2 : 2 ≤ k) →
          ∃ u : Fin (q ^ (m (k - 1) - 1)),
            ∀ y : Fin (q ^ (k - 2)),
              projToQ q (k - 1) (m (k - 1)) (by omega) y = u →
                κ (k - 1) ≤ tiltedDensity_q q (k - 1) (k - 1) (by omega) (by omega) lam y)) :
    Filter.Tendsto
      (fun k : Nat => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      Filter.atTop (nhds (lamCrit (q : ℝ))) := by
  refine tendsto_lambdaK_q_of_subexp_atom_floor hq hq5 hW ?_
  intro lam hlam δ hδ
  rcases hdyn lam hlam with ⟨m, hm, κ, hm_le, hq_o, hκ_sub, ⟨K_cyl, hcyl⟩⟩
  have hlam1 : 1 < lam := hlam.1
  have hlog_lam_pos : 0 < Real.log lam := Real.log_pos hlam1
  have hdq_pos : (0 : ℝ) < (dq q : ℝ) := by exact_mod_cast dq_pos hq (by omega)
  set C : ℝ := (dq q : ℝ) * Real.log lam
  have hC_pos : 0 < C := mul_pos hdq_pos hlog_lam_pos
  have hqrho_pos : 0 < (q : ℝ) * (1 - lam⁻¹) := by
    have : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam1
    positivity
  -- Split the `δ` budget into `δ/3` (spine shift) + `δ/3` (constant `q*(1 - λ⁻¹)`) + `δ/3` (`κ`).
  have h1 : ∀ᶠ k : Nat in Filter.atTop,
      ((q ^ (m (k - 1)) : Nat) : ℝ) / (k : ℝ) < (δ / 3) / C := by
    have hball := (Metric.tendsto_atTop.mp hq_o) ((δ / 3) / C) (by positivity)
    rw [Filter.eventually_atTop]
    rcases hball with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have hdk := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdk
    exact hdk
  have h2 : ∀ᶠ k : Nat in Filter.atTop,
      Real.exp (-(δ / 3) * (k : ℝ)) ≤ (q : ℝ) * (1 - lam⁻¹) := by
    have htend0 : Filter.Tendsto (fun k : Nat => Real.exp (-(δ / 3) * (k : ℝ)))
        Filter.atTop (nhds 0) := by
      have hneg : Filter.Tendsto (fun k : Nat => -(δ / 3) * (k : ℝ))
          Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -(δ / 3) < 0)
          tendsto_natCast_atTop_atTop
      exact Real.tendsto_exp_atBot.comp hneg
    rcases (Metric.tendsto_atTop.mp htend0) ((q : ℝ) * (1 - lam⁻¹)) hqrho_pos with ⟨N, hN⟩
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk => ?_⟩
    have hdk := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hdk
    exact le_of_lt hdk
  have h3 := hκ_sub (δ / 3) (by linarith)
  have hall := hm_le.and (h1.and (h2.and (h3.and (Filter.eventually_ge_atTop (max K_cyl 2)))))
  rcases Filter.eventually_atTop.mp hall with ⟨K, hK⟩
  refine ⟨K, fun k hk hk2 i => ?_⟩
  rcases hK k hk with ⟨hmk_le, hq_lt, hqrho_ge, hκ_ge, hk_cyl⟩
  rcases hcyl k (le_trans (le_max_left K_cyl 2) hk_cyl) hk2 with ⟨u, hu⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hκ_nonneg : 0 ≤ κ (k - 1) := le_trans (le_of_lt (Real.exp_pos _)) hκ_ge
  have hsp := spine_spreading_single_level hq hq5 hW (hm (k - 1)) hmk_le hlam1 hκ_nonneg u hu i
  -- Bound `(lam ^ (dq q * (q ^ m - 1)))⁻¹ ≥ exp (-(δ / 3) * k)`
  have hpow_le : ((dq q * (q ^ (m (k - 1)) - 1) : Nat) : ℝ) * Real.log lam ≤ (δ / 3) * (k : ℝ) := by
    have hqm_cast : ((q ^ (m (k - 1)) - 1 : Nat) : ℝ) ≤ ((q ^ (m (k - 1)) : Nat) : ℝ) := by
      exact_mod_cast Nat.sub_le _ 1
    have hlt' : ((q ^ (m (k - 1)) : Nat) : ℝ) * C < (δ / 3) * (k : ℝ) := by
      have hdiv := (div_lt_iff₀ hk_pos).mp hq_lt
      have hmul := mul_lt_mul_of_pos_right hdiv hC_pos
      calc ((q ^ (m (k - 1)) : Nat) : ℝ) * C
          < ((δ / 3) / C * (k : ℝ)) * C := hmul
        _ = (δ / 3) * (k : ℝ) := by field_simp [ne_of_gt hC_pos]
    calc ((dq q * (q ^ (m (k - 1)) - 1) : Nat) : ℝ) * Real.log lam
        = ((q ^ (m (k - 1)) - 1 : Nat) : ℝ) * C := by
            rw [Nat.cast_mul]
            dsimp only [C]; ring
      _ ≤ ((q ^ (m (k - 1)) : Nat) : ℝ) * C :=
            mul_le_mul_of_nonneg_right hqm_cast (le_of_lt hC_pos)
      _ ≤ (δ / 3) * (k : ℝ) := le_of_lt hlt'
  have hshift_ge : Real.exp (-(δ / 3) * (k : ℝ)) ≤
      (lam ^ (dq q * (q ^ (m (k - 1)) - 1)))⁻¹ := by
    have hpow_pos : 0 < lam ^ (dq q * (q ^ (m (k - 1)) - 1)) := pow_pos (by linarith) _
    rw [← Real.exp_log (inv_pos.mpr hpow_pos), Real.log_inv, Real.log_pow]
    apply Real.exp_le_exp.mpr
    linarith
  have hexp_split : Real.exp (-δ * (k : ℝ)) =
      Real.exp (-(δ / 3) * (k : ℝ)) * Real.exp (-(δ / 3) * (k : ℝ)) *
        Real.exp (-(δ / 3) * (k : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hbeta_ge : Real.exp (-δ * (k : ℝ)) ≤ betaSpread q lam (m (k - 1)) (κ (k - 1)) := by
    unfold betaSpread
    rw [hexp_split]
    have hstep1 : Real.exp (-(δ / 3) * (k : ℝ)) * Real.exp (-(δ / 3) * (k : ℝ)) ≤
        (lam ^ (dq q * (q ^ (m (k - 1)) - 1)))⁻¹ * ((q : ℝ) * (1 - lam⁻¹)) :=
      mul_le_mul hshift_ge hqrho_ge (le_of_lt (Real.exp_pos _))
        (inv_nonneg.mpr (pow_nonneg (by linarith) _))
    calc Real.exp (-(δ / 3) * (k : ℝ)) * Real.exp (-(δ / 3) * (k : ℝ)) *
            Real.exp (-(δ / 3) * (k : ℝ))
        ≤ ((lam ^ (dq q * (q ^ (m (k - 1)) - 1)))⁻¹ * ((q : ℝ) * (1 - lam⁻¹))) *
            κ (k - 1) :=
          mul_le_mul hstep1 hκ_ge (le_of_lt (Real.exp_pos _))
            (mul_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) _)) (le_of_lt hqrho_pos))
      _ = (lam ^ (dq q * (q ^ (m (k - 1)) - 1)))⁻¹ * (q : ℝ) * (1 - lam⁻¹) * κ (k - 1) := by ring
  exact le_trans hbeta_ge hsp

/-- Immediate specialization of `tendsto_lambdaK_q_of_dynamic_cylinder` to a fixed (pointwise-in-`λ`)
persistent positive cylinder. -/
theorem tendsto_lambdaK_q_of_persistent_cylinder {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (hpers : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      ∃ (m : Nat) (hm : 1 ≤ m) (u0 : Fin (q ^ (m - 1))) (κ : ℝ),
        IsPersistentCylinder q (by omega) lam m hm u0 κ) :
    Filter.Tendsto
      (fun k : Nat => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      Filter.atTop (nhds (lamCrit (q : ℝ))) := by
  refine tendsto_lambdaK_q_of_dynamic_cylinder hq hq5 hW ?_
  intro lam hlam
  rcases hpers lam hlam with ⟨m, hm, u0, κ, hκ_pos, hcyl⟩
  refine ⟨fun _ => m, fun _ => hm, fun _ => κ, ?_, ?_, ?_, ?_⟩
  · exact Filter.eventually_ge_atTop (m + 1)
  · have hconst : Filter.Tendsto (fun k : Nat => ((q ^ m : Nat) : ℝ) * ((k : ℝ)⁻¹))
        Filter.atTop (nhds (((q ^ m : Nat) : ℝ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hconst
  · intro δ hδ
    have htend0 : Filter.Tendsto (fun k : Nat => Real.exp (-δ * (k : ℝ)))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)
    rcases (Metric.tendsto_atTop.mp htend0) κ hκ_pos with ⟨N, hN⟩
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk => ?_⟩
    have hdk := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hdk
    exact le_of_lt hdk
  · exact ⟨m + 1, fun k hk _ => ⟨u0, fun y hy => hcyl (k - 1) (by omega) y hy⟩⟩

/-- **Theorem B_G3B (`lambdaCrit_sub_lambdaK_q_le_inv_k_of_uniform_cylinder`):**
If there exists a persistent positive cylinder with depth `m` and floor `κ > 0` uniform on
`[lam0, lamCrit q)`, then Theorem S2 provides a uniform floor across **all** `k ≥ 1`, immediately
discharging `H016` Corollary `G3B` to yield `lamCrit q - lambdaK_q q k ≤ M_q / k`. -/
theorem lambdaCrit_sub_lambdaK_q_le_inv_k_of_uniform_cylinder {q : Nat} (hq : Nat.Prime q)
    (hq5 : 5 ≤ q) (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (hunif : ∃ lam0 ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      ∃ (m : Nat) (hm : 1 ≤ m) (κ : ℝ), 0 < κ ∧
        ∀ lam ∈ Set.Ico lam0 (lamCrit (q : ℝ)),
          ∃ u0 : Fin (q ^ (m - 1)), IsPersistentCylinder q (by omega) lam m hm u0 κ) :
    ∃ M_q : ℝ, 0 < M_q ∧ ∀ (k : Nat) (hk : 2 ≤ k),
      lamCrit (q : ℝ) - lambdaK_q q k (by omega) hk ≤ M_q / (k : ℝ) := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  rcases hunif with ⟨lam0, hlam0, m, hm, κ, hκ_pos, hcyl⟩
  set L : ℝ := lamCrit (q : ℝ)
  have hL_gt1 : 1 < L := (lamCrit_mem_Ioo hq4).1
  set β0 : ℝ := (L ^ (dq q * (q ^ m - 1)))⁻¹ * (q : ℝ) * (1 - lam0⁻¹) * κ
  have hβ0_pos : 0 < β0 := by
    have h1 : 0 < (L ^ (dq q * (q ^ m - 1)))⁻¹ := inv_pos.mpr (pow_pos (by linarith) _)
    have h2 : 0 < (q : ℝ) := by positivity
    have h3 : 0 < 1 - lam0⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hlam0.1]
    positivity
  refine lambdaCrit_sub_lambdaK_q_le_inv_k hq hq5 hW ⟨lam0, hlam0, β0, hβ0_pos, ?_⟩
  intro lam hlam k hk i
  have hlam1 : 1 < lam := lt_of_lt_of_le hlam0.1 hlam.1
  rcases hcyl lam hlam with ⟨u0, hpers⟩
  have hsp_all := spine_spreading_persistent hq hq5 hW hlam1 hm u0 hpers
  -- Bound `β0 ≤ betaSpread q lam m κ` uniformly on `[lam0, L)`.
  have hβ_le : β0 ≤ betaSpread q lam m κ := by
    unfold betaSpread
    have hpow_le : lam ^ (dq q * (q ^ m - 1)) ≤ L ^ (dq q * (q ^ m - 1)) :=
      pow_le_pow_left₀ (by linarith) (le_of_lt hlam.2) _
    have hinv_le : (L ^ (dq q * (q ^ m - 1)))⁻¹ ≤ (lam ^ (dq q * (q ^ m - 1)))⁻¹ :=
      inv_anti₀ (pow_pos (by linarith) _) hpow_le
    have h1m_le : 1 - lam0⁻¹ ≤ 1 - lam⁻¹ := by
      have := inv_anti₀ (by linarith [hlam0.1]) hlam.1
      linarith
    have h1m0_pos : 0 < 1 - lam0⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hlam0.1]
    have hstep : (L ^ (dq q * (q ^ m - 1)))⁻¹ * ((q : ℝ) * (1 - lam0⁻¹)) ≤
        (lam ^ (dq q * (q ^ m - 1)))⁻¹ * ((q : ℝ) * (1 - lam⁻¹)) :=
      mul_le_mul hinv_le (mul_le_mul_of_nonneg_left h1m_le (by positivity))
        (mul_nonneg (by positivity) (le_of_lt h1m0_pos))
        (inv_nonneg.mpr (pow_nonneg (by linarith) _))
    calc β0 = ((L ^ (dq q * (q ^ m - 1)))⁻¹ * ((q : ℝ) * (1 - lam0⁻¹))) * κ := by
            dsimp only [β0]; ring
      _ ≤ ((lam ^ (dq q * (q ^ m - 1)))⁻¹ * ((q : ℝ) * (1 - lam⁻¹))) * κ :=
            mul_le_mul_of_nonneg_right hstep (le_of_lt hκ_pos)
      _ = _ := by ring
  -- Average over `j ∈ Fin (k - 1)` where every term `f_{j+2}(proj i) ≥ β0`.
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsum : ((k : ℝ) - 1) * β0 ≤
      ∑ j : Fin (k - 1), tiltedDensity_q q k (j.val + 2) (by omega) (by omega) lam i := by
    have hcast : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    calc ((k : ℝ) - 1) * β0
        = ∑ _j : Fin (k - 1), β0 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
      _ ≤ ∑ j : Fin (k - 1), tiltedDensity_q q k (j.val + 2) (by omega) (by omega) lam i := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hterm := hsp_all (j.val + 2) (by omega) (projToQ q k (j.val + 2) (by omega) i)
            have heq : tiltedDensity_q q (j.val + 2) (j.val + 2) (by omega) (by omega) lam
                (projToQ q k (j.val + 2) (by omega) i) =
              tiltedDensity_q q k (j.val + 2) (by omega) (by omega) lam i := by
              unfold tiltedDensity_q
              rw [projToQ_self]
            rw [heq] at hterm
            exact le_trans hβ_le hterm
  calc β0 = (1 / ((k : ℝ) - 1)) * (((k : ℝ) - 1) * β0) := by
          field_simp [ne_of_gt hkm1_pos]
    _ ≤ (1 / ((k : ℝ) - 1)) *
          ∑ j : Fin (k - 1), tiltedDensity_q q k (j.val + 2) (by omega) (by omega) lam i :=
          mul_le_mul_of_nonneg_left hsum (by positivity)

/-! ## Pillar 1D — Constructive Cylinder-Extraction Criteria (`E1` & `E2`) -/

/-- Exact one-step `L^∞` fiber oscillation at level `k ≥ 1`:
`TV_1^(∞)(q, λ, k) = max_{i : Fin (q^k)} |f_{k+1}^(λ)(i) - f_k^(λ)(proj i)|`. -/
def tvInf_q (q : Nat) (hq : 3 ≤ q) (lam : ℝ) (k : Nat) : ℝ :=
  if hk : 1 ≤ k then
    Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pow_pos (by omega)⟩⟩)
      (fun i : Fin (q ^ k) =>
        |tiltedDensity_q q (k + 1) (k + 1) hq (by omega) lam i -
          tiltedDensity_q q k k hq hk lam (projToQ q (k + 1) k hq i)|)
  else 0

lemma tvInf_q_nonneg {q : Nat} (hq : 3 ≤ q) (lam : ℝ) (k : Nat) :
    0 ≤ tvInf_q q hq lam k := by
  unfold tvInf_q
  split_ifs with hk
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun i : Fin (q ^ k) =>
        |tiltedDensity_q q (k + 1) (k + 1) hq (by omega) lam i -
          tiltedDensity_q q k k hq hk lam (projToQ q (k + 1) k hq i)|)
        (Finset.mem_univ ⟨0, Nat.pow_pos (by omega)⟩))
  · exact le_refl 0

lemma abs_sub_tiltedDensity_q_le_tvInf {q k : Nat} (hq : 3 ≤ q) (hk : 1 ≤ k) (lam : ℝ)
    (i : Fin (q ^ k)) :
    |tiltedDensity_q q (k + 1) (k + 1) hq (by omega) lam i -
      tiltedDensity_q q k k hq hk lam (projToQ q (k + 1) k hq i)| ≤
      tvInf_q q hq lam k := by
  unfold tvInf_q
  simp only [hk, ↓reduceDIte]
  exact Finset.le_sup' (f := fun j : Fin (q ^ k) =>
    |tiltedDensity_q q (k + 1) (k + 1) hq (by omega) lam j -
      tiltedDensity_q q k k hq hk lam (projToQ q (k + 1) k hq j)|) (Finset.mem_univ i)

lemma abs_sub_tiltedDensity_q_telescope {q : Nat} (hq : 3 ≤ q) (lam : ℝ)
    {m k : Nat} (hm : 1 ≤ m) (hmk : m ≤ k) :
    ∀ (z : Fin (q ^ (k - 1))),
      |tiltedDensity_q q k k hq (by omega) lam z -
        tiltedDensity_q q m m hq hm lam (projToQ q k m hq z)| ≤
        ∑ j ∈ Finset.range (k - m), tvInf_q q hq lam (m + j) := by
  induction k, hmk using Nat.le_induction with
  | base =>
    intro z
    simp [projToQ_self]
  | succ k hmk ih =>
    intro z
    set z' : Fin (q ^ (k - 1)) := projToQ q (k + 1) k hq z
    have hstep := abs_sub_tiltedDensity_q_le_tvInf hq (k := k) (by omega) lam z
    have hih := ih z'
    have hproj : projToQ q k m hq z' = projToQ q (k + 1) m hq z :=
      projToQ_projToQ (q := q) (k := k + 1) (l := k) (m := m) hq hmk z
    rw [hproj] at hih
    have htri := abs_sub_le
      (tiltedDensity_q q (k + 1) (k + 1) hq (by omega) lam z)
      (tiltedDensity_q q k k hq (by omega) lam z')
      (tiltedDensity_q q m m hq hm lam (projToQ q (k + 1) m hq z))
    have hsub : k + 1 - m = (k - m) + 1 := by omega
    have hadd : m + (k - m) = k := by omega
    rw [hsub, Finset.sum_range_succ, hadd]
    linarith

lemma exists_ge_of_mean_ge {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ)
    (hmean : (Fintype.card α : ℝ) * c ≤ ∑ a : α, f a) :
    ∃ a : α, c ≤ f a := by
  by_contra hnot
  push Not at hnot
  have hlt : ∑ a : α, f a < ∑ _a : α, c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => hnot a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  linarith

/-- **Theorem E1a (`persistent_cylinder_of_summable_linf_tv` — Exact `L^∞` Shortcut):**
If `∑_{k=1}^∞ TV_1^(∞)(q, λ, k) < ∞`, there exists an explicit depth `K0 ≥ 1` and residue `u0`
forming a persistent positive cylinder with floor `κ = C1_q q lam / 2`. -/
theorem persistent_cylinder_of_summable_linf_tv {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (hsumm : Summable (tvInf_q q (by omega) lam)) :
    ∃ (K0 : Nat) (hK0 : 1 ≤ K0) (u0 : Fin (q ^ (K0 - 1))),
      IsPersistentCylinder q (by omega) lam K0 hK0 u0 (C1_q q lam / 2) := by
  have hc1_pos : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  have htail : Filter.Tendsto (fun N : Nat => ∑' j : Nat, tvInf_q q (by omega) lam (N + j))
      Filter.atTop (nhds 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add (tvInf_q q (by omega) lam)
  rcases (Metric.tendsto_atTop.mp htail) (C1_q q lam / 2) (by linarith) with ⟨N, hN⟩
  set K0 : Nat := max N 1
  have hK0 : 1 ≤ K0 := le_max_right N 1
  have htail_lt : ∑' j : Nat, tvInf_q q (by omega) lam (K0 + j) < C1_q q lam / 2 := by
    have hdk := hN K0 (le_max_left N 1)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun j => tvInf_q_nonneg (by omega) lam (K0 + j))] at hdk
    exact hdk
  -- Pick `u0` at depth `K0` with `f_{K0}(u0) ≥ C1_q q lam` (mean of `f_{K0}` equals `C1_q`).
  have : Nonempty (Fin (q ^ (K0 - 1))) := ⟨⟨0, Nat.pow_pos hq.pos⟩⟩
  have hmean : (Fintype.card (Fin (q ^ (K0 - 1))) : ℝ) * C1_q q lam ≤
      ∑ i : Fin (q ^ (K0 - 1)), tiltedDensity_q q K0 K0 (by omega) hK0 lam i := by
    rw [tiltedDensity_q_sum hq hq5 hW hK0 hlam, Fintype.card_fin]
    push_cast
    exact le_refl _
  rcases exists_ge_of_mean_ge _ (C1_q q lam) hmean with ⟨u0, hu0⟩
  refine ⟨K0, hK0, u0, by linarith, ?_⟩
  intro l hl y hy
  have htel := abs_sub_tiltedDensity_q_telescope (by omega) lam hK0 hl y
  rw [hy] at htel
  have hshift_summ : Summable (fun j => tvInf_q q (by omega) lam (K0 + j)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff K0).mpr hsumm
  have hsum_le : ∑ j ∈ Finset.range (l - K0), tvInf_q q (by omega) lam (K0 + j) ≤
      ∑' j : Nat, tvInf_q q (by omega) lam (K0 + j) :=
    hshift_summ.sum_le_tsum (Finset.range (l - K0))
      (fun j _ => tvInf_q_nonneg (by omega) lam (K0 + j))
  have hlow := (abs_le.mp htel).1
  linarith

/-- **Theorem E1b (`tendsto_lambdaK_q_of_summable_linf_tv`):**
If `∑_k TV_1^(∞)(q, λ, k) < ∞` for each `λ ∈ (1, λ_crit(q))`, then `λ_k(q) → λ_crit(q)`. -/
theorem tendsto_lambdaK_q_of_summable_linf_tv {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (hsumm : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      Summable (tvInf_q q (by omega) lam)) :
    Filter.Tendsto
      (fun k : Nat => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      Filter.atTop (nhds (lamCrit (q : ℝ))) := by
  refine tendsto_lambdaK_q_of_persistent_cylinder hq hq5 hW ?_
  intro lam hlam
  rcases persistent_cylinder_of_summable_linf_tv hq hq5 hW hlam.1 (hsumm lam hlam) with
    ⟨K0, hK0, u0, hpers⟩
  exact ⟨K0, hK0, u0, C1_q q lam / 2, hpers⟩

/-- **Structure `CoreWitnessQ`:**
Generalized `q ≥ 5` tilted analogue of El Jaouhari's `CoreWitness`: a monotone schedule of depths
`depth N → ∞`, lower approximants `approx N ≤ tiltedDensity_q ... (depth N)`, positive mean mark
`mark > 0`, and summable pointwise increments `stepBound N`. -/
structure CoreWitnessQ (q : Nat) (hq : 3 ≤ q) (lam : ℝ) where
  depth : Nat → Nat
  depth_pos : ∀ N, 1 ≤ depth N
  depth_mono : Monotone depth
  depth_tendsto : Filter.Tendsto depth Filter.atTop Filter.atTop
  approx : ∀ N, Fin (q ^ (depth N - 1)) → ℝ
  approx_le_density : ∀ N (i : Fin (q ^ (depth N - 1))),
    approx N i ≤ tiltedDensity_q q (depth N) (depth N) hq (depth_pos N) lam i
  mark : ℝ
  mark_pos : 0 < mark
  mean_ge_mark : ∀ N,
    (q : ℝ) ^ (depth N - 1) * mark ≤ ∑ i : Fin (q ^ (depth N - 1)), approx N i
  stepBound : Nat → ℝ
  stepBound_nonneg : ∀ N, 0 ≤ stepBound N
  stepBound_summable : Summable stepBound
  step_lip : ∀ N (z : Fin (q ^ (depth (N + 1) - 1))),
    |approx (N + 1) z - approx N (projToQ q (depth (N + 1)) (depth N) hq z)| ≤ stepBound N

lemma CoreWitnessQ.telescope {q : Nat} {hq : 3 ≤ q} {lam : ℝ} (W : CoreWitnessQ q hq lam) :
    ∀ (N m : Nat) (z : Fin (q ^ (W.depth (N + m) - 1))),
      |W.approx (N + m) z -
        W.approx N (projToQ q (W.depth (N + m)) (W.depth N) hq z)| ≤
        ∑ j ∈ Finset.range m, W.stepBound (N + j)
  | N, 0, z => by
    simp [projToQ_self]
  | N, m + 1, z => by
    change |W.approx (N + m + 1) z -
        W.approx N (projToQ q (W.depth (N + m + 1)) (W.depth N) hq z)| ≤
      ∑ j ∈ Finset.range (m + 1), W.stepBound (N + j)
    set z' : Fin (q ^ (W.depth (N + m) - 1)) :=
      projToQ q (W.depth (N + m + 1)) (W.depth (N + m)) hq z
    have hstep := W.step_lip (N + m) z
    have hih := W.telescope N m z'
    have hproj : projToQ q (W.depth (N + m)) (W.depth N) hq z' =
        projToQ q (W.depth (N + m + 1)) (W.depth N) hq z :=
      projToQ_projToQ (q := q) (k := W.depth (N + m + 1)) (l := W.depth (N + m))
        (m := W.depth N) hq (W.depth_mono (Nat.le_add_right N m)) z
    rw [hproj] at hih
    have htri := abs_sub_le
      (W.approx (N + m + 1) z)
      (W.approx (N + m) z')
      (W.approx N (projToQ q (W.depth (N + m + 1)) (W.depth N) hq z))
    rw [Finset.sum_range_succ]
    linarith

/-- **Theorem E2a (`persistent_cylinder_of_coreWitnessQ`):**
Any `CoreWitnessQ` produces a persistent positive cylinder at depth `W.depth N0` with explicit
floor `W.mark / 2` across **all** levels `l ≥ W.depth N0` (bridging intermediate levels
`W.depth N0 ≤ l < W.depth N` via marginal pullback `tiltedDensity_q_pullback_ge`). -/
theorem persistent_cylinder_of_coreWitnessQ {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (W : CoreWitnessQ q (by omega) lam) :
    ∃ (N0 : Nat) (u0 : Fin (q ^ (W.depth N0 - 1))),
      IsPersistentCylinder q (by omega) lam (W.depth N0) (W.depth_pos N0) u0 (W.mark / 2) := by
  have htail : Filter.Tendsto (fun N : Nat => ∑' j : Nat, W.stepBound (N + j))
      Filter.atTop (nhds 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add W.stepBound
  rcases (Metric.tendsto_atTop.mp htail) (W.mark / 2) (by linarith [W.mark_pos]) with ⟨N0, hN0⟩
  have htail_lt : ∑' j : Nat, W.stepBound (N0 + j) < W.mark / 2 := by
    have hdk := hN0 N0 (le_refl N0)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun j => W.stepBound_nonneg (N0 + j))] at hdk
    exact hdk
  have : Nonempty (Fin (q ^ (W.depth N0 - 1))) := ⟨⟨0, Nat.pow_pos hq.pos⟩⟩
  have hmean : (Fintype.card (Fin (q ^ (W.depth N0 - 1))) : ℝ) * W.mark ≤
      ∑ i : Fin (q ^ (W.depth N0 - 1)), W.approx N0 i := by
    rw [Fintype.card_fin]
    push_cast
    exact W.mean_ge_mark N0
  rcases exists_ge_of_mean_ge _ W.mark hmean with ⟨u0, hu0⟩
  refine ⟨N0, u0, by linarith [W.mark_pos], ?_⟩
  -- First establish `f_{W.depth N}(z) ≥ W.mark / 2` along the schedule `N ≥ N0`.
  have hsched : ∀ (N : Nat), N0 ≤ N → ∀ (z : Fin (q ^ (W.depth N - 1))),
      projToQ q (W.depth N) (W.depth N0) (by omega) z = u0 →
      W.mark / 2 ≤ tiltedDensity_q q (W.depth N) (W.depth N) (by omega) (W.depth_pos N) lam z := by
    intro N hN z hz
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    have htel := W.telescope N0 m z
    rw [hz] at htel
    have hshift_summ : Summable (fun j => W.stepBound (N0 + j)) := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff N0).mpr W.stepBound_summable
    have hsum_le : ∑ j ∈ Finset.range m, W.stepBound (N0 + j) ≤
        ∑' j : Nat, W.stepBound (N0 + j) :=
      hshift_summ.sum_le_tsum (Finset.range m) (fun j _ => W.stepBound_nonneg (N0 + j))
    have hlow := (abs_le.mp htel).1
    have happrox : W.mark / 2 ≤ W.approx (N0 + m) z := by linarith
    exact le_trans happrox (W.approx_le_density (N0 + m) z)
  -- Pull back to every intermediate level `l ≥ W.depth N0` using `depth_tendsto` and marginality.
  intro l hl y hy
  have hl1 : 1 ≤ l := le_trans (W.depth_pos N0) hl
  rcases Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp W.depth_tendsto) l) with ⟨N1, hN1⟩
  set N : Nat := max N0 N1
  have hN_ge0 : N0 ≤ N := le_max_left N0 N1
  have hdepth_ge : l ≤ W.depth N := hN1 N (le_max_right N0 N1)
  refine tiltedDensity_q_pullback_ge hq hq5 hW hlam hl1 hdepth_ge y fun z hz => ?_
  refine hsched N hN_ge0 z ?_
  rw [← projToQ_projToQ (q := q) (k := W.depth N) (l := l) (m := W.depth N0) (by omega) hl z, hz, hy]

/-- **Theorem E2b (`tendsto_lambdaK_q_of_coreWitnessQ`):**
If every `lam ∈ (1, lamCrit q)` admits a `CoreWitnessQ` (with no uniformity in `lam`), then
`lambdaK_q q k → lamCrit q` unconditionally via `H016` Corollary `G3A`. -/
theorem tendsto_lambdaK_q_of_coreWitnessQ {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (hwit : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      Nonempty (CoreWitnessQ q (by omega) lam)) :
    Filter.Tendsto
      (fun k : Nat => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      Filter.atTop (nhds (lamCrit (q : ℝ))) := by
  refine tendsto_lambdaK_q_of_persistent_cylinder hq hq5 hW ?_
  intro lam hlam
  rcases hwit lam hlam with ⟨W⟩
  rcases persistent_cylinder_of_coreWitnessQ hq hq5 hW hlam.1 W with ⟨N0, u0, hpers⟩
  exact ⟨W.depth N0, W.depth_pos N0, u0, W.mark / 2, hpers⟩

/-! ## Pillar 1E — Unconditional Exact `L^∞` Spike Blow-Up & No-Go Theorem above `q / (q - 1)` -/

/-- Exact `L^∞` spike threshold `λ_∞(q) = q / (q - 1)` lies strictly below `lamCrit q` for all
real `q > 4` (hence `q * (1 - λ⁻¹) > 1` holds on an open neighborhood of `lamCrit q`). -/
theorem q_div_pred_lt_lamCrit {q : ℝ} (hq : 4 < q) : q / (q - 1) < lamCrit q := by
  have hqm1_pos : 0 < q - 1 := by linarith
  have hlam_gt1 : 1 < q / (q - 1) := (one_lt_div hqm1_pos).mpr (by linarith)
  have hlam_lt2 : q / (q - 1) < 2 := (div_lt_iff₀ hqm1_pos).mpr (by linarith)
  have hphi_lt1 : phiBalance q (q / (q - 1)) < 1 := by
    unfold phiBalance
    have hsub : q / (q - 1) - 1 = 1 / (q - 1) := by field_simp [ne_of_gt hqm1_pos]; ring
    have hnum : q * (q / (q - 1) - 1) = q / (q - 1) := by
      rw [hsub]; field_simp [ne_of_gt hqm1_pos]
    rw [hnum]
    have halpha_gt1 : 1 < Real.log q / Real.log 2 := by
      rw [one_lt_div log_two_pos]
      exact Real.log_lt_log (by norm_num) (by linarith)
    have hpow_gt : (q / (q - 1)) ^ (1 : ℝ) < (q / (q - 1)) ^ (Real.log q / Real.log 2) :=
      Real.rpow_lt_rpow_of_exponent_lt hlam_gt1 halpha_gt1
    rw [Real.rpow_one] at hpow_gt
    exact (div_lt_one (Real.rpow_pos_of_pos (by linarith) _)).mpr hpow_gt
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · rw [← heq, phiBalance_lamCrit hq] at hphi_lt1
    linarith
  · have hgt := phiBalance_gt_one_of_mem_Ioo hq hlt hlam_lt2
    linarith

private lemma coprime_two_mul_sub_two {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q) :
    Nat.Coprime (2 * (q - 2)) q := by
  have h2 : Nat.Coprime 2 q := (hq.coprime_iff_not_dvd.mpr (by
    intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega)).symm
  have hq2 : Nat.Coprime (q - 2) q := (hq.coprime_iff_not_dvd.mpr (by
    intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega)).symm
  exact h2.mul_left hq2

/-- Projective `e = 0` fixed-point residue in `ZMod (q ^ (k - 1))`, solving
`2 * (q - 2) * x = 1 - q`. -/
def fixedSpikeZMod (q k : Nat) : ZMod (q ^ (k - 1)) :=
  ((2 * (q - 2) : Nat) : ZMod (q ^ (k - 1)))⁻¹ * (1 - (q : ZMod (q ^ (k - 1))))

/-- Projective `e = 0` fixed-point index `i_*(k) ∈ Fin (q ^ (k - 1))`. -/
def fixedSpike_q (q k : Nat) (hq : 3 ≤ q) : Fin (q ^ (k - 1)) :=
  ⟨(fixedSpikeZMod q k).val, by
    have : NeZero (q ^ (k - 1)) := ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩
    exact ZMod.val_lt _⟩

lemma mul_fixedSpikeZMod {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q) :
    ((2 * (q - 2) : Nat) : ZMod (q ^ (k - 1))) * fixedSpikeZMod q k =
      1 - (q : ZMod (q ^ (k - 1))) := by
  unfold fixedSpikeZMod
  rw [← mul_assoc, ZMod.coe_mul_inv_eq_one _ ((coprime_two_mul_sub_two hq hq5).pow_right (k - 1)),
    one_mul]

lemma projToQ_fixedSpike_q {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hk : 2 ≤ k) :
    projToQ q k (k - 1) (by omega) (fixedSpike_q q k (by omega)) =
      fixedSpike_q q (k - 1) (by omega) := by
  have hdvd : q ^ (k - 1 - 1) ∣ q ^ (k - 1) := Nat.pow_dvd_pow q (by omega)
  let φ : ZMod (q ^ (k - 1)) →+* ZMod (q ^ (k - 1 - 1)) := ZMod.castHom hdvd _
  have hcast_eq : φ (fixedSpikeZMod q k) = fixedSpikeZMod q (k - 1) := by
    have hmul : ((2 * (q - 2) : Nat) : ZMod (q ^ (k - 1 - 1))) * φ (fixedSpikeZMod q k) =
        1 - (q : ZMod (q ^ (k - 1 - 1))) := by
      have h := congrArg φ (mul_fixedSpikeZMod (k := k) hq hq5)
      simpa only [map_mul, map_sub, map_one, map_natCast] using h
    have hinv := congrArg (fun z => ((2 * (q - 2) : Nat) : ZMod (q ^ (k - 1 - 1)))⁻¹ * z) hmul
    have hcop := (coprime_two_mul_sub_two hq hq5).pow_right (k - 1 - 1)
    have hcancel :
        ((2 * (q - 2) : Nat) : ZMod (q ^ (k - 1 - 1)))⁻¹ *
          ((2 * (q - 2) : Nat) : ZMod (q ^ (k - 1 - 1))) = 1 := by
      rw [mul_comm, ZMod.coe_mul_inv_eq_one _ hcop]
    rw [← mul_assoc, hcancel, one_mul] at hinv
    exact hinv
  apply Fin.ext
  change (fixedSpikeZMod q k).val % q ^ (k - 1 - 1) = (fixedSpikeZMod q (k - 1)).val
  have : NeZero (q ^ (k - 1)) := ⟨Nat.ne_of_gt (Nat.pow_pos hq.pos)⟩
  have hval : (φ (fixedSpikeZMod q k)).val = (fixedSpikeZMod q k).val % q ^ (k - 1 - 1) := by
    have hnat : φ (fixedSpikeZMod q k) = ((fixedSpikeZMod q k).val : ZMod (q ^ (k - 1 - 1))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (fixedSpikeZMod q k)]
      rw [map_natCast]
    rw [hnat, ZMod.val_natCast]
  rw [← hval, hcast_eq]

lemma branchExpQ_fixedSpike_q {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hk : 2 ≤ k) :
    branchExpQ q (fixedSpike_q q k (by omega)).val = some ⟨0, dq_pos hq (by omega)⟩ := by
  have : NeZero (q ^ (k - 1)) := ⟨Nat.ne_of_gt (Nat.pow_pos hq.pos)⟩
  rw [branchExpQ_eq_some_iff hq (by omega)]
  have hdvd : q ∣ q ^ (k - 1) := by simpa using Nat.pow_dvd_pow q (by omega : 1 ≤ k - 1)
  let φ : ZMod (q ^ (k - 1)) →+* ZMod q := ZMod.castHom hdvd (ZMod q)
  have hmul : ((2 * (q - 2) : Nat) : ZMod q) * φ (fixedSpikeZMod q k) = 1 - (q : ZMod q) := by
    have h := congrArg φ (mul_fixedSpikeZMod (k := k) hq hq5)
    simpa only [map_mul, map_sub, map_one, map_natCast] using h
  have hx_cast : φ (fixedSpikeZMod q k) = ((fixedSpikeZMod q k).val : ZMod q) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (fixedSpikeZMod q k)]
    rw [map_natCast]
  rw [hx_cast] at hmul
  have hq0 : (q : ZMod q) = 0 := ZMod.natCast_self q
  have h2q2 : ((2 * (q - 2) : Nat) : ZMod q) = -(4 : ZMod q) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q), hq0]
    ring
  rw [h2q2, hq0, sub_zero] at hmul
  have hcheck : (2 : ZMod q) * (2 * ((fixedSpikeZMod q k).val : ZMod q) + 1) = 1 := by
    linear_combination -hmul
  have hval := congrArg ZMod.val hcheck
  have : Fact (1 < q) := ⟨by omega⟩
  have hcast :
      ((2 ^ (0 + 1) * (2 * (fixedSpikeZMod q k).val + 1) : Nat) : ZMod q) =
        (2 : ZMod q) * (2 * ((fixedSpikeZMod q k).val : ZMod q) + 1) := by
    push_cast; ring
  rw [← hcast, ZMod.val_natCast, ZMod.val_one] at hval
  exact hval

lemma tauQOfExp_fixedSpike_q {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hk : 2 ≤ k) :
    tauQOfExp q k (by omega) hk 0 (fixedSpike_q q k (by omega)) =
      fixedSpike_q q (k - 1) (by omega) := by
  have : NeZero (q ^ (k - 1)) := ⟨Nat.ne_of_gt (Nat.pow_pos hq.pos)⟩
  have hbr := branchExpQ_fixedSpike_q hq hq5 hk
  have hres_tau := resQ_tauQOfExp hq (by omega) hk hbr
  simp only [pow_zero, one_mul] at hres_tau
  -- Show `resQ q (k - 1) (fixedSpike_q q (k - 1)) = (2 * (fixedSpike_q q k).val + 1) % q ^ (k - 1)`.
  have hodd := prime_odd_of_three_le hq (by omega)
  have h2half : 2 * ((q + 1) / 2) = q + 1 := by rcases hodd with ⟨t, ht⟩; omega
  set xk := fixedSpikeZMod q k
  set xm := fixedSpikeZMod q (k - 1)
  have hproj : xk.val % q ^ (k - 1 - 1) = xm.val :=
    congrArg Fin.val (projToQ_fixedSpike_q hq hq5 hk)
  have hqmul : (q : ZMod (q ^ (k - 1))) * (xm.val : ZMod (q ^ (k - 1))) =
      (q : ZMod (q ^ (k - 1))) * xk := by
    have hdiv := Nat.div_add_mod xk.val (q ^ (k - 1 - 1))
    rw [hproj] at hdiv
    have hmul_nat : q * (q ^ (k - 1 - 1) * (xk.val / q ^ (k - 1 - 1))) + q * xm.val = q * xk.val := by
      have := congrArg (q * ·) hdiv
      linarith
    have hqpow : q * q ^ (k - 1 - 1) = q ^ (k - 1) := by
      have h1 : k - 1 = (k - 1 - 1) + 1 := by omega
      conv_rhs => rw [h1, pow_succ']
    have hcast := congrArg (fun n : Nat => (n : ZMod (q ^ (k - 1)))) hmul_nat
    simp only [Nat.cast_add, Nat.cast_mul, ← mul_assoc, hqpow, ZMod.natCast_self, zero_mul,
      zero_add, ZMod.natCast_zmod_val] at hcast
    exact hcast
  have h2mul_eq :
      (2 : ZMod (q ^ (k - 1))) * ((resQ q (k - 1) (fixedSpike_q q (k - 1) (by omega)) : Nat) :
        ZMod (q ^ (k - 1))) =
      (2 : ZMod (q ^ (k - 1))) * ((2 * xk.val + 1 : Nat) : ZMod (q ^ (k - 1))) := by
    have hres_cast :
        ((resQ q (k - 1) (fixedSpike_q q (k - 1) (by omega)) : Nat) : ZMod (q ^ (k - 1))) =
          (q : ZMod (q ^ (k - 1))) * (xm.val : ZMod (q ^ (k - 1))) + (((q + 1) / 2 : Nat) : ZMod (q ^ (k - 1))) := by
      unfold resQ fixedSpike_q; push_cast; rfl
    rw [hres_cast, hqmul]
    have h2h_cast : (2 : ZMod (q ^ (k - 1))) * (((q + 1) / 2 : Nat) : ZMod (q ^ (k - 1))) =
        (q : ZMod (q ^ (k - 1))) + 1 := by
      have := congrArg (fun n : Nat => (n : ZMod (q ^ (k - 1)))) h2half
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using this
    have hmul_x := mul_fixedSpikeZMod (k := k) hq hq5
    have h2q2 : ((2 * (q - 2) : Nat) : ZMod (q ^ (k - 1))) =
        2 * ((q : ZMod (q ^ (k - 1))) - 2) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q)]; push_cast; rfl
    rw [h2q2] at hmul_x
    have hx_val : ((2 * xk.val + 1 : Nat) : ZMod (q ^ (k - 1))) = 2 * xk + 1 := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hx_val]
    linear_combination h2h_cast + hmul_x
  have h2cop : Nat.Coprime 2 (q ^ (k - 1)) :=
    ((hq.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by omega) h; omega)).symm).pow_right _
  have hcancel : ((2 : Nat) : ZMod (q ^ (k - 1)))⁻¹ * (2 : ZMod (q ^ (k - 1))) = 1 := by
    rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one 2 h2cop
  have hz_eq :
      ((resQ q (k - 1) (fixedSpike_q q (k - 1) (by omega)) : Nat) : ZMod (q ^ (k - 1))) =
        ((2 * xk.val + 1 : Nat) : ZMod (q ^ (k - 1))) := by
    have h := congrArg (fun z => ((2 : Nat) : ZMod (q ^ (k - 1)))⁻¹ * z) h2mul_eq
    simpa only [← mul_assoc, hcancel, one_mul] using h
  have hval_eq := congrArg ZMod.val hz_eq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval_eq
  have hlt_res : resQ q (k - 1) (fixedSpike_q q (k - 1) (by omega)) < q ^ (k - 1) :=
    resQ_lt (by omega) (by omega) _
  rw [Nat.mod_eq_of_lt hlt_res] at hval_eq
  have hres_eq : resQ q (k - 1) (tauQOfExp q k (by omega) hk 0 (fixedSpike_q q k (by omega))) =
      resQ q (k - 1) (fixedSpike_q q (k - 1) (by omega)) := hres_tau.trans hval_eq.symm
  unfold resQ at hres_eq
  apply Fin.ext
  have hq_pos : 0 < q := hq.pos
  nlinarith

/-- **Theorem E1-NoGo (a) (`linf_spike_exponential_blowup`):**
At the projective `e = 0` fixed point `fixedSpike_q q k`, the tilted density grows at least as
`(q * (1 - λ⁻¹)) ^ (k - 1) * C1_q q lam` for every non-Wieferich odd prime `q ≥ 5`, every `1 < λ`,
and every `k ≥ 1`. -/
theorem linf_spike_exponential_blowup {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    ∀ (k : Nat) (hk : 1 ≤ k),
      ((q : ℝ) * (1 - lam⁻¹)) ^ (k - 1) * C1_q q lam ≤
        tiltedDensity_q q k k (by omega) hk lam (fixedSpike_q q k (by omega)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul, tiltedDensity_q_one_eq_C1]
    exact le_refl _
  | succ k hk ih =>
    have hk2 : 2 ≤ k + 1 := by omega
    have hlam_pos : 0 < lam := by linarith
    have hphi_pos : 0 < phiBalance (q : ℝ) lam := phiBalance_pos_of_one_lt (by positivity) hlam
    rcases inv_dq_mem_Ioo hq (by omega) hlam with ⟨hr0, hr1⟩
    set r : ℝ := (lam ^ dq q)⁻¹
    have hden_pos : 0 < 1 - r ^ (q ^ k) :=
      one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos)
    have hden_le1 : 1 - r ^ (q ^ k) ≤ 1 := by
      have : 0 ≤ r ^ (q ^ k) := pow_nonneg (le_of_lt hr0) _
      linarith
    have hinv_ge1 : 1 ≤ (1 - r ^ (q ^ k))⁻¹ := (one_le_inv₀ hden_pos).mpr hden_le1
    set iStar : Fin (q ^ k) := fixedSpike_q q (k + 1) (by omega)
    have hshift := F_KL_q_tilted_level_eq hq hq5 hW (k := k + 1) (m := k + 1)
      hk2 hk2 (le_refl (k + 1)) hlam iStar
    have hdens_eq :
        tiltedDensity_q q (k + 1) (k + 1) (by omega) (by omega) lam iStar =
          phiBalance (q : ℝ) lam *
            F_KL_q q (k + 1) (by omega) hk2 lam
              (tiltedDensity_q q (k + 1) k (by omega) hk lam) iStar := by
      change F_KL_q q (k + 1) (by omega) hk2 lam
          (tiltedDensity_q q (k + 1) k (by omega) hk lam) iStar =
        (phiBalance (q : ℝ) lam)⁻¹ *
          tiltedDensity_q q (k + 1) (k + 1) (by omega) (by omega) lam iStar at hshift
      rw [hshift, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hphi_pos), one_mul]
    rw [hdens_eq]
    unfold F_KL_q spineInv_q
    have hterm_nonneg : ∀ s ∈ (Finset.univ : Finset (Fin (q ^ k))),
        0 ≤ r ^ s.val *
          f_KL_q q (k + 1) (by omega) hk2 lam
            (tiltedDensity_q q (k + 1) k (by omega) hk lam)
            ((shiftQ q (k + 1) (by omega) hk2)^[s.val] iStar) := by
      intro s _
      refine mul_nonneg (pow_nonneg (le_of_lt hr0) _) ?_
      unfold f_KL_q
      cases branchExpQ q ((shiftQ q (k + 1) (by omega) hk2)^[s.val] iStar).val with
      | none => exact le_refl 0
      | some e' =>
        dsimp only
        refine mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hlam_pos _)) ?_
        rw [fiberMin_q_tiltedDensity_q (by omega) hk2 hk (le_refl k) lam]
        have hpos := tiltedDensity_q_pos hq hq5 hW (k := k) (m := k) hk hlam
          (tauQOfExp q (k + 1) (by omega) hk2 e'.val
            ((shiftQ q (k + 1) (by omega) hk2)^[s.val] iStar))
        unfold tiltedDensity_q at hpos
        simpa [projToQ_self] using le_of_lt hpos
    have hsingle :
        f_KL_q q (k + 1) (by omega) hk2 lam
            (tiltedDensity_q q (k + 1) k (by omega) hk lam) iStar ≤
          ∑ s : Fin (q ^ k),
            r ^ s.val *
              f_KL_q q (k + 1) (by omega) hk2 lam
                (tiltedDensity_q q (k + 1) k (by omega) hk lam)
                ((shiftQ q (k + 1) (by omega) hk2)^[s.val] iStar) := by
      have h0 := Finset.single_le_sum hterm_nonneg
        (Finset.mem_univ (⟨0, Nat.pow_pos hq.pos⟩ : Fin (q ^ k)))
      simpa only [pow_zero, one_mul, Function.iterate_zero, id_eq] using h0
    have hstep_val :
        phiBalance (q : ℝ) lam *
            f_KL_q q (k + 1) (by omega) hk2 lam
              (tiltedDensity_q q (k + 1) k (by omega) hk lam) iStar =
          ((q : ℝ) * (1 - lam⁻¹)) *
            tiltedDensity_q q k k (by omega) hk lam (fixedSpike_q q k (by omega)) := by
      unfold f_KL_q
      rw [branchExpQ_fixedSpike_q hq hq5 hk2]
      dsimp only
      rw [fiberMin_q_tiltedDensity_q (by omega) hk2 hk (le_refl k) lam]
      have htau : tauQOfExp q (k + 1) (by omega) hk2 0 iStar = fixedSpike_q q k (by omega) :=
        tauQOfExp_fixedSpike_q hq hq5 hk2
      rw [htau]
      have hproj_self : projToQ q (k + 1 - 1) k (by omega) (fixedSpike_q q k (by omega)) =
          fixedSpike_q q k (by omega) := projToQ_self (by omega) _
      rw [hproj_self]
      have hwt := phiBalance_mul_branch_weight_h017 (q := q) hlam 0
      simp only [Nat.cast_zero, pow_zero, mul_one] at hwt
      unfold tiltedDensity_q
      simp_rw [projToQ_self]
      calc phiBalance (q : ℝ) lam *
              (lam ^ (alphaQ q - ((0 : Nat) + 1)) *
                ((q : ℝ) ^ (k - 1) *
                  rhoTilted q (by omega) (1 - lam⁻¹) k hk (fixedSpike_q q k (by omega))))
          = (phiBalance (q : ℝ) lam * lam ^ (alphaQ q - ((0 : ℝ) + 1))) *
              ((q : ℝ) ^ (k - 1) *
                rhoTilted q (by omega) (1 - lam⁻¹) k hk (fixedSpike_q q k (by omega))) := by
              simp only [Nat.cast_zero]; ring
        _ = ((q : ℝ) * (1 - lam⁻¹)) *
              ((q : ℝ) ^ (k - 1) *
                rhoTilted q (by omega) (1 - lam⁻¹) k hk (fixedSpike_q q k (by omega))) := by
            rw [hwt]
    have hqrho_pos : 0 < (q : ℝ) * (1 - lam⁻¹) := by
      have : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
      positivity
    have hpow_step :
        ((q : ℝ) * (1 - lam⁻¹)) ^ (k + 1 - 1) * C1_q q lam =
          ((q : ℝ) * (1 - lam⁻¹)) * (((q : ℝ) * (1 - lam⁻¹)) ^ (k - 1) * C1_q q lam) := by
      have hk_eq : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hk_eq, pow_succ']
      ring
    have hge_step :
        ((q : ℝ) * (1 - lam⁻¹)) ^ (k + 1 - 1) * C1_q q lam ≤
          phiBalance (q : ℝ) lam *
            f_KL_q q (k + 1) (by omega) hk2 lam
              (tiltedDensity_q q (k + 1) k (by omega) hk lam) iStar := by
      rw [hpow_step, hstep_val]
      exact mul_le_mul_of_nonneg_left ih (le_of_lt hqrho_pos)
    have hge_nonneg : 0 ≤ ((q : ℝ) * (1 - lam⁻¹)) ^ (k + 1 - 1) * C1_q q lam :=
      mul_nonneg (pow_nonneg (le_of_lt hqrho_pos) _) (le_of_lt (C1_q_pos hq (by omega) hlam))
    calc ((q : ℝ) * (1 - lam⁻¹)) ^ (k + 1 - 1) * C1_q q lam
        = 1 * (((q : ℝ) * (1 - lam⁻¹)) ^ (k + 1 - 1) * C1_q q lam) := (one_mul _).symm
      _ ≤ (1 - r ^ (q ^ k))⁻¹ *
            (((q : ℝ) * (1 - lam⁻¹)) ^ (k + 1 - 1) * C1_q q lam) :=
          mul_le_mul_of_nonneg_right hinv_ge1 hge_nonneg
      _ ≤ (1 - r ^ (q ^ k))⁻¹ *
            (phiBalance (q : ℝ) lam *
              f_KL_q q (k + 1) (by omega) hk2 lam
                (tiltedDensity_q q (k + 1) k (by omega) hk lam) iStar) :=
          mul_le_mul_of_nonneg_left hge_step (inv_nonneg.mpr (le_of_lt hden_pos))
      _ ≤ (1 - r ^ (q ^ k))⁻¹ *
            (phiBalance (q : ℝ) lam *
              ∑ s : Fin (q ^ k),
                r ^ s.val *
                  f_KL_q q (k + 1) (by omega) hk2 lam
                    (tiltedDensity_q q (k + 1) k (by omega) hk lam)
                    ((shiftQ q (k + 1) (by omega) hk2)^[s.val] iStar)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsingle (le_of_lt hphi_pos))
            (inv_nonneg.mpr (le_of_lt hden_pos))
      _ = phiBalance (q : ℝ) lam *
            ((1 - r ^ (q ^ k))⁻¹ *
              ∑ s : Fin (q ^ k),
                r ^ s.val *
                  f_KL_q q (k + 1) (by omega) hk2 lam
                    (tiltedDensity_q q (k + 1) k (by omega) hk lam)
                    ((shiftQ q (k + 1) (by omega) hk2)^[s.val] iStar)) := by ring

/-- **Theorem E1-NoGo (b) (`not_summable_tvInf_of_gt_q_div_pred`):**
Whenever `λ > q / (q - 1)` (equivalently `q * (1 - λ⁻¹) > 1`, which includes an entire open
neighborhood of `lamCrit q` by `q_div_pred_lt_lamCrit`), `tvInf_q q lam` is unconditionally
**not summable** — proving that the direct `L^∞` shortcut (`E1`) can never reach `lamCrit q`
and that `CoreWitnessQ` smoothing (`E2`) is structurally unavoidable for every `q ≥ 5`. -/
theorem not_summable_tvInf_of_gt_q_div_pred {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ}
    (hgt : (q : ℝ) / ((q : ℝ) - 1) < lam) :
    ¬ Summable (tvInf_q q (by omega) lam) := by
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hlam1 : 1 < lam := lt_trans ((one_lt_div hqm1_pos).mpr (by linarith)) hgt
  have hlam_pos : 0 < lam := by linarith
  have hR_gt1 : 1 < (q : ℝ) * (1 - lam⁻¹) := by
    have hmul := (div_lt_iff₀ hqm1_pos).mp hgt
    have hinv_eq : (q : ℝ) * (1 - lam⁻¹) = (q : ℝ) * (lam - 1) / lam := by
      field_simp [ne_of_gt hlam_pos]
    rw [hinv_eq, one_lt_div hlam_pos]
    linarith
  have hc1_pos : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam1
  intro hsumm
  set S : ℝ := ∑' j : Nat, tvInf_q q (by omega) lam (1 + j)
  have hshift_summ : Summable (fun j : Nat => tvInf_q q (by omega) lam (1 + j)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff 1).mpr hsumm
  have hbound : ∀ n : Nat, ((q : ℝ) * (1 - lam⁻¹)) ^ n * C1_q q lam ≤ C1_q q lam + S := by
    intro n
    have hblow := linf_spike_exponential_blowup hq hq5 hW hlam1 (n + 1) (Nat.succ_pos n)
    have htel := abs_sub_tiltedDensity_q_telescope (q := q) (by omega) lam (m := 1) (k := n + 1)
      (le_refl 1) (Nat.succ_pos n) (fixedSpike_q q (n + 1) (by omega))
    rw [tiltedDensity_q_one_eq_C1] at htel
    have hsum_le : ∑ j ∈ Finset.range (n + 1 - 1), tvInf_q q (by omega) lam (1 + j) ≤ S :=
      hshift_summ.sum_le_tsum (Finset.range (n + 1 - 1))
        (fun j _ => tvInf_q_nonneg (by omega) lam (1 + j))
    have hup := (abs_le.mp htel).2
    simp only [Nat.add_sub_cancel] at hblow hsum_le hup
    linarith
  have htend : Filter.Tendsto (fun n : Nat => ((q : ℝ) * (1 - lam⁻¹)) ^ n)
      Filter.atTop Filter.atTop := tendsto_pow_atTop_atTop_of_one_lt hR_gt1
  rcases Filter.eventually_atTop.mp
      ((Filter.tendsto_atTop.mp htend) ((C1_q q lam + S) / C1_q q lam + 1)) with ⟨N, hN⟩
  have h1 := hN N (le_refl N)
  have h2 := hbound N
  have h3 : C1_q q lam + S + C1_q q lam ≤ ((q : ℝ) * (1 - lam⁻¹)) ^ N * C1_q q lam := by
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hc1_pos)
    have hsimp : ((C1_q q lam + S) / C1_q q lam + 1) * C1_q q lam =
        C1_q q lam + S + C1_q q lam := by
      field_simp [ne_of_gt hc1_pos]
    linarith
  linarith

/-- Immediate corollary at `λ = lamCrit q`: `tvInf_q` is never summable at criticality for any
non-Wieferich odd prime `q ≥ 5`. -/
theorem not_summable_tvInf_at_lamCrit {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) :
    ¬ Summable (tvInf_q q (by omega) (lamCrit (q : ℝ))) :=
  not_summable_tvInf_of_gt_q_div_pred hq hq5 hW
    (q_div_pred_lt_lamCrit (by exact_mod_cast (by omega : 4 < q)))

end CollatzAnalytic
