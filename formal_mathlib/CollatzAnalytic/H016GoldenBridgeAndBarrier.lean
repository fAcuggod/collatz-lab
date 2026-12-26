module

public import CollatzAnalytic.H015PrimeKLHierarchy
public import CollatzAnalytic.H014FourierShells
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Nat.Totient

@[expose] public section

noncomputable section

open Finset Filter Topology Set

namespace CollatzAnalytic

open ZAdic

/-!
# H016: Multiscale Golden Bridge, Universal 1-Step Operator Barrier, and 2-Step Non-Wieferich Orthogonality

This module formalizes Track 1 of H016 in two pillars:

## Pillar 1 — The Multiscale Golden Bridge (`q ≥ 5` odd non-Wieferich prime)
* **`exists_isFeasible_of_le_F_KL_q`**: any strictly positive superfixed point `c ≤ F_KL_q lam c`
  certifies `lam ≤ lambdaK_q q k`.
* **`tiltedDensity_q`**, **`C1_q`**, **`tiltedDensity_q_pos`**, **`tiltedDensity_q_one_eq_C1`**,
  **`F_KL_q_tilted_level_eq`**: exact level-shift identity
  `F_KL_q q k lam (tiltedDensity_q q k (m - 1) lam) = (phiBalance q lam)⁻¹ * tiltedDensity_q q k m lam`
  for `2 ≤ m ≤ k` and `1 < lam`.
* **`golden_bridge_weighted_bound`**, **`lambdaK_q_ge_of_golden_bridge`**: exact multiscale
  weighted lower bound for `F_KL_q c_k - c_k` and resulting lower bound `lam ≤ lambdaK_q q k`.
* **`phiBalance_concaveOn_Icc`**, **`deriv_phiBalance_lamCrit_pos`**, **`one_sub_phiBalance_ge_mul_sub`**:
  concavity of `phiBalance q` on `[1, lamCrit q]` and linear spectral gap
  `c_q * (lamCrit q - lam) ≤ 1 - phiBalance q lam`.
* **Three Closing Corollaries**:
  * **`tendsto_lambdaK_q_of_subexp_atom_floor`** (Cor G3A, non-uniform sub-exponential atom floor),
  * **`lambdaCrit_sub_lambdaK_q_le_inv_k`** (Cor G3B, `O_q(1 / k)` convergence rate from Cesàro floor),
  * **`lambdaCrit_sub_lambdaK_q_le_log_div_k`** (Cor G3C, `O_q(log k / k)` convergence rate from polynomial floor).

## Pillar 2 — Universal 1-Step Operator Barrier & 2-Step Non-Wieferich Fermat-Quotient Orthogonality
* **`one_step_triangle_barrier_all_rho`**: for every odd `q ≥ 3` (`d = ord_q(2)`) and every
  `ρ ∈ (0, 1)`, `1 < q / d < α_2(q, ρ) * (1 + (1 - ρ)^d) / (1 - (1 - ρ)^d)`.
* **`phiTiltedF`**, **`hShellTilted`**, **`shellIPTilted`**, **`phiTiltedF_functional_eq`**,
  **`phiTiltedF_hasSum`**, **`phiTiltedF_neumann_eq`**, **`phiTiltedF_eq_fourier_piTilted`**:
  finite-level tilted Fourier transform, exact functional equation, Neumann `HasSum` expansion,
  and exact bridge to `H015PrimeKLHierarchy.piTilted`.
* **`pairTerm`**, **`pairTerm_factor_top_digit`**, **`two_step_fermat_quotient_orthogonality`**,
  **`shellIPTilted_eq_tsum_pairTerm`**, **`fermatQuotient_mul_ord_mod`**,
  **`two_step_diag_vanishes_of_non_wieferich`**: exact 2-step Fermat-quotient orthogonality
  over `S_{r-1}` (with exact sign `-(2 : ZMod q) * w_k + (2 : ZMod q)⁻¹ ^ n1 - (2 : ZMod q)⁻¹ ^ n2`)
  and universal diagonal vanishing for non-Wieferich odd primes `q ≥ 5` whenever `¬ q ∣ m`.
-/

/-! ## Pillar 1 — Section 1: Superfixed-point feasibility criterion -/

/-- Any strictly positive vector `c` satisfying `c ≤ F_KL_q q k lam c` (with `1 < lam ≤ 2`)
produces a feasible witness for `G_KL_q` and therefore certifies `lam ≤ lambdaK_q q k`. -/
theorem exists_isFeasible_of_le_F_KL_q {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam2 : lam ≤ 2)
    {c : Fin (q ^ (k - 1)) → ℝ} (hc_pos : ∀ i, 0 < c i)
    (hle : ∀ i, c i ≤ F_KL_q q k (by omega) hk lam c i) :
    lam ≤ lambdaK_q q k (by omega) hk := by
  set ctilde : Fin (q ^ (k - 1)) → ℝ := F_KL_q q k (by omega) hk lam c
  have hctilde_pos : ∀ i, 0 < ctilde i := fun i => lt_of_lt_of_le (hc_pos i) (hle i)
  rcases inv_dq_mem_Ioo hq (by omega) hlam1 with ⟨hr0, hr1⟩
  have hden : 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos))
  have hctilde_le_G : ∀ i, ctilde i ≤ G_KL_q q k (by omega) hk lam ctilde i := by
    intro i
    have hid := spineInv_q_shift_identity hq hq5 hW hk hden (f_KL_q q k (by omega) hk lam c) i
    have hmono := f_KL_q_mono (lam := lam) (by omega) hk (by linarith) hle i
    unfold G_KL_q
    change ctilde i ≤ (lam ^ dq q)⁻¹ * ctilde (shiftQ q k (by omega) hk i) +
      f_KL_q q k (by omega) hk lam ctilde i
    change ctilde i - (lam ^ dq q)⁻¹ * ctilde (shiftQ q k (by omega) hk i) =
      f_KL_q q k (by omega) hk lam c i at hid
    linarith
  have huniv_ne : (Finset.univ : Finset (Fin (q ^ (k - 1)))).Nonempty :=
    ⟨⟨0, Nat.pow_pos hq.pos⟩, Finset.mem_univ _⟩
  set m : ℝ := Finset.univ.inf' huniv_ne ctilde
  rcases Finset.exists_mem_eq_inf' huniv_ne ctilde with ⟨i0, _, hi0⟩
  have hm_pos : 0 < m := by
    change 0 < Finset.univ.inf' huniv_ne ctilde
    rw [hi0]
    exact hctilde_pos i0
  have hminv_pos : 0 < m⁻¹ := inv_pos.mpr hm_pos
  let d : Fin (q ^ (k - 1)) → ℝ := fun i => m⁻¹ * ctilde i
  have hd_feas : IsFeasible_q q k (by omega) hk lam d := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hm_le : m ≤ ctilde i := Finset.inf'_le ctilde (Finset.mem_univ i)
      dsimp only [d]
      calc (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ (ne_of_gt hm_pos)).symm
        _ ≤ m⁻¹ * ctilde i := mul_le_mul_of_nonneg_left hm_le (le_of_lt hminv_pos)
    · dsimp only [d]
      rw [G_KL_q_smul_nonneg (by omega) hk lam (le_of_lt hminv_pos)]
      exact mul_le_mul_of_nonneg_left (hctilde_le_G i) (le_of_lt hminv_pos)
  have hmem : lam ∈ feasibleSet_q q k (by omega) hk :=
    ⟨le_of_lt hlam1, hlam2, d, hd_feas⟩
  exact le_csSup (feasibleSet_q_bddAbove (by omega) hk) hmem

/-! ## Pillar 1 — Section 2: Lifted rescaled tilted density and Multiscale Golden Bridge -/

/-- Multi-step modular projection from `[q^k]` (`Fin (q^(k-1))`) to `[q^m]` (`Fin (q^(m-1))`). -/
def projToQ (q k m : Nat) (hq : 3 ≤ q) (i : Fin (q ^ (k - 1))) : Fin (q ^ (m - 1)) :=
  ⟨i.val % q ^ (m - 1), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩

lemma projToQ_self {q k : Nat} (hq : 3 ≤ q) (i : Fin (q ^ (k - 1))) :
    projToQ q k k hq i = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

lemma projToQ_liftQ_of_le {q k m : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (hmk : m ≤ k - 1)
    (r : Fin (q ^ (k - 2))) (j : Fin q) :
    projToQ q k m hq (liftQ q k hq hk r j) = projToQ q (k - 1) m hq r := by
  apply Fin.ext
  simp only [projToQ, liftQ]
  generalize r.val = rv
  have hdvd : q ^ (m - 1) ∣ q ^ (k - 2) := Nat.pow_dvd_pow q (by omega)
  rcases hdvd with ⟨t, ht⟩
  rw [ht, show j.val * (q ^ (m - 1) * t) = (j.val * t) * q ^ (m - 1) by ring,
    Nat.add_mul_mod_self_right]

lemma projToQ_shiftQ {q k m : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (hm : 2 ≤ m) (hmk : m ≤ k)
    (i : Fin (q ^ (k - 1))) :
    projToQ q k m hq (shiftQ q k hq hk i) = shiftQ q m hq hm (projToQ q k m hq i) := by
  apply Fin.ext
  simp only [projToQ, shiftQ]
  have hdvd : q ^ (m - 1) ∣ q ^ (k - 1) := Nat.pow_dvd_pow q (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  rw [Nat.add_mod, Nat.mul_mod (2 ^ dq q) i.val,
    Nat.add_mod (2 ^ dq q * (i.val % q ^ (m - 1))),
    Nat.mul_mod (2 ^ dq q) (i.val % q ^ (m - 1)), Nat.mod_mod]

lemma branchExpQ_projToQ {q k m : Nat} (hq : 3 ≤ q) (hm : 2 ≤ m) (i : Fin (q ^ (k - 1))) :
    branchExpQ q (projToQ q k m hq i).val = branchExpQ q i.val := by
  have hdvd : q ∣ q ^ (m - 1) := by simpa using Nat.pow_dvd_pow q (by omega : 1 ≤ m - 1)
  rw [← branchExpQ_mod q (projToQ q k m hq i).val, ← branchExpQ_mod q i.val]
  simp only [projToQ]
  rw [Nat.mod_mod_of_dvd _ hdvd]

private lemma nat_div_mod_eq_mod_mul_div (n a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (n / a) % b = (n % (a * b)) / a := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hdm := Nat.div_add_mod n (a * b)
  have hrem_lt : n % (a * b) < a * b := Nat.mod_lt n hab
  have hdiv_eq : n / a = b * (n / (a * b)) + (n % (a * b)) / a := by
    have h1 : n = a * (b * (n / (a * b))) + n % (a * b) := by
      have : a * b * (n / (a * b)) = a * (b * (n / (a * b))) := by ring
      linarith
    conv_lhs => rw [h1]
    rw [Nat.mul_add_div ha]
  rw [hdiv_eq, Nat.mul_add_mod_self_left]
  have hrem_lt' : n % (a * b) < b * a := by rw [Nat.mul_comm b a]; exact hrem_lt
  exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul ha).mpr hrem_lt')

lemma projToQ_tauQOfExp {q k m : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (hm : 2 ≤ m) (hmk : m ≤ k)
    (e : Nat) (i : Fin (q ^ (k - 1))) :
    projToQ q (k - 1) (m - 1) hq (tauQOfExp q k hq hk e i) =
      tauQOfExp q m hq hm e (projToQ q k m hq i) := by
  apply Fin.ext
  simp only [projToQ, tauQOfExp]
  have hmul : q * q ^ (m - 2) = q ^ (m - 1) := q_pow_sub_two_mul_q hm
  have hmod1 : (((2 ^ e * (2 * i.val + 1)) % q ^ (k - 1)) / q) % q ^ (m - 2) =
      (((2 ^ e * (2 * i.val + 1)) % q ^ (k - 1)) % q ^ (m - 1)) / q := by
    rw [nat_div_mod_eq_mod_mul_div _ q (q ^ (m - 2)) (by omega) (Nat.pow_pos (by omega)), hmul]
  have hdvd : q ^ (m - 1) ∣ q ^ (k - 1) := Nat.pow_dvd_pow q (by omega)
  rw [show m - 1 - 1 = m - 2 by omega, hmod1, Nat.mod_mod_of_dvd _ hdvd]
  congr 1
  rw [Nat.mul_mod (2 ^ e), Nat.add_mod (2 * i.val), Nat.mul_mod 2 i.val,
    Nat.mul_mod (2 ^ e) (2 * (i.val % q ^ (m - 1)) + 1),
    Nat.add_mod (2 * (i.val % q ^ (m - 1))), Nat.mul_mod 2 (i.val % q ^ (m - 1)),
    Nat.mod_mod]

/-- Lifted rescaled tilted density at scale `m` (`1 ≤ m ≤ k`) evaluated on `[q^k]`,
with tilt parameter `ρ = 1 - λ⁻¹`. -/
def tiltedDensity_q (q k m : Nat) (hq : 3 ≤ q) (hm : 1 ≤ m) (lam : ℝ)
    (i : Fin (q ^ (k - 1))) : ℝ :=
  (q : ℝ) ^ (m - 1) * rhoTilted q hq (1 - lam⁻¹) m hm (projToQ q k m hq i)

/-- Level-1 normalization constant `C_1(q, λ) = (1 - λ⁻¹) / (1 - λ^{-d_q})`. -/
def C1_q (q : Nat) (lam : ℝ) : ℝ :=
  (1 - lam⁻¹) / (1 - (lam ^ dq q)⁻¹)

lemma C1_q_pos {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) {lam : ℝ} (hlam : 1 < lam) :
    0 < C1_q q lam := by
  unfold C1_q
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hpow_gt : 1 < lam ^ dq q := one_lt_pow₀ hlam (ne_of_gt (dq_pos hq hq3))
  have hpow_inv_lt : (lam ^ dq q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt
  exact div_pos (by linarith) (by linarith)

lemma C1_q_le_one {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) {lam : ℝ} (hlam : 1 < lam) :
    C1_q q lam ≤ 1 := by
  unfold C1_q
  have hdq : 1 ≤ dq q := dq_pos hq hq3
  have hpow_ge : lam ≤ lam ^ dq q := by
    calc lam = lam ^ 1 := (pow_one lam).symm
      _ ≤ lam ^ dq q := pow_le_pow_right₀ (le_of_lt hlam) hdq
  have hinv_le : (lam ^ dq q)⁻¹ ≤ lam⁻¹ := inv_anti₀ (by linarith) hpow_ge
  have hpow_gt : 1 < lam ^ dq q := one_lt_pow₀ hlam (ne_of_gt (dq_pos hq hq3))
  have hden_pos : 0 < 1 - (lam ^ dq q)⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hpow_gt]
  rw [div_le_one hden_pos]
  linarith

theorem tiltedDensity_q_pos {q k m : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hm : 1 ≤ m)
    {lam : ℝ} (hlam : 1 < lam) (i : Fin (q ^ (k - 1))) :
    0 < tiltedDensity_q q k m (by omega) hm lam i := by
  unfold tiltedDensity_q
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  exact mul_pos (by positivity)
    (rhoTilted_pos hq hq5 hW hm (by linarith) (by linarith) _)

theorem tiltedDensity_q_one_eq_C1 (q k : Nat) (hq : 3 ≤ q) (lam : ℝ) (i : Fin (q ^ (k - 1))) :
    tiltedDensity_q q k 1 hq (le_refl 1) lam i = C1_q q lam := by
  change (q : ℝ) ^ 0 * ((1 - lam⁻¹) / (1 - (1 - (1 - lam⁻¹)) ^ dq q)) =
    (1 - lam⁻¹) / (1 - (lam ^ dq q)⁻¹)
  simp [inv_pow]

lemma fiberMin_q_tiltedDensity_q {q k m : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hmk : m ≤ k - 1) (lam : ℝ) (r : Fin (q ^ (k - 2))) :
    fiberMin_q q k hq hk (tiltedDensity_q q k m hq hm lam) r =
      (q : ℝ) ^ (m - 1) * rhoTilted q hq (1 - lam⁻¹) m hm (projToQ q (k - 1) m hq r) := by
  have hconst : ∀ j : Fin q,
      tiltedDensity_q q k m hq hm lam (liftQ q k hq hk r j) =
        (q : ℝ) ^ (m - 1) * rhoTilted q hq (1 - lam⁻¹) m hm (projToQ q (k - 1) m hq r) := by
    intro j
    unfold tiltedDensity_q
    rw [projToQ_liftQ_of_le hq hk hmk r j]
  apply le_antisymm
  · have h := fiberMin_q_le hq hk (tiltedDensity_q q k m hq hm lam) r ⟨0, by omega⟩
    rwa [hconst] at h
  · refine le_fiberMin_q hq hk (tiltedDensity_q q k m hq hm lam) r fun j => ?_
    rw [hconst j]

private lemma phiBalance_mul_branch_weight {q : Nat} (hq3 : 3 ≤ q) {lam : ℝ} (hlam : 1 < lam)
    (e : Nat) :
    phiBalance (q : ℝ) lam * lam ^ (alphaQ q - ((e : ℝ) + 1)) =
      (q : ℝ) * (1 - lam⁻¹) * (lam⁻¹) ^ e := by
  have hlam_pos : 0 < lam := by linarith
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hrpow_ne : lam ^ alphaQ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlam_pos _)
  unfold phiBalance
  change ((q : ℝ) * (lam - 1) / lam ^ alphaQ q) * lam ^ (alphaQ q - ((e : ℝ) + 1)) =
    (q : ℝ) * (1 - lam⁻¹) * (lam⁻¹) ^ e
  rw [Real.rpow_sub hlam_pos, Real.rpow_add hlam_pos, Real.rpow_natCast, Real.rpow_one, inv_pow]
  field_simp [hlam_ne, hrpow_ne]

lemma phiBalance_pos_of_one_lt {q : ℝ} (hq : 0 < q) {lam : ℝ} (hlam : 1 < lam) :
    0 < phiBalance q lam := by
  unfold phiBalance
  exact div_pos (mul_pos hq (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)

/-- Exact `(I - λ^{-d_q} S)` level-shift identity for `tiltedDensity_q`. -/
theorem tiltedDensity_q_shift_sub_eq {q k m : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    (hm2 : 2 ≤ m) (hmk : m ≤ k) {lam : ℝ} (hlam : 1 < lam) (i : Fin (q ^ (k - 1))) :
    tiltedDensity_q q k m (by omega) (by omega) lam i -
        (lam ^ dq q)⁻¹ * tiltedDensity_q q k m (by omega) (by omega) lam
          (shiftQ q k (by omega) hk i) =
      phiBalance (q : ℝ) lam *
        f_KL_q q k (by omega) hk lam
          (tiltedDensity_q q k (m - 1) (by omega) (by omega) lam) i := by
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  set ρ : ℝ := 1 - lam⁻¹
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have h1mρ : 1 - ρ = lam⁻¹ := by dsimp only [ρ]; ring
  set u : Fin (q ^ (m - 1)) := projToQ q k m (by omega) i
  have hlhs :
      tiltedDensity_q q k m (by omega) (by omega) lam i -
        (lam ^ dq q)⁻¹ * tiltedDensity_q q k m (by omega) (by omega) lam
          (shiftQ q k (by omega) hk i) =
      (q : ℝ) ^ (m - 1) *
        (rhoTilted q (by omega) ρ m (by omega) u -
          (1 - ρ) ^ dq q * rhoTilted q (by omega) ρ m (by omega)
            (shiftQ q m (by omega) hm2 u)) := by
    unfold tiltedDensity_q
    rw [projToQ_shiftQ (by omega) hk hm2 hmk i, h1mρ, inv_pow]
    ring
  rw [hlhs]
  have hstep :
      rhoTilted q (by omega) ρ m (by omega) u -
        (1 - ρ) ^ dq q * rhoTilted q (by omega) ρ m (by omega)
          (shiftQ q m (by omega) hm2 u) =
      match branchExpQ q u.val with
      | some e => ρ * (1 - ρ) ^ e.val *
          rhoTilted q (by omega) ρ (m - 1) (by omega) (tauQOfExp q m (by omega) hm2 e.val u)
      | none => 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    exact rhoTiltedAux_step hq hq5 hW hρ0 hρ1 n u
  rw [hstep, branchExpQ_projToQ (by omega) hm2 i]
  unfold f_KL_q
  cases hbr : branchExpQ q i.val with
  | none =>
    dsimp only
    ring
  | some e =>
    dsimp only
    rw [fiberMin_q_tiltedDensity_q (by omega) hk (by omega) (by omega) lam,
      projToQ_tauQOfExp (by omega) hk hm2 hmk e.val i]
    have hqpow : (q : ℝ) ^ (m - 1) = (q : ℝ) * (q : ℝ) ^ (m - 1 - 1) := by
      have h1 : m - 1 = (m - 1 - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ']
    rw [hqpow, h1mρ]
    have hwt := phiBalance_mul_branch_weight (q := q) (by omega) hlam e.val
    change (q : ℝ) * (q : ℝ) ^ (m - 1 - 1) *
        ((1 - lam⁻¹) * (lam⁻¹) ^ e.val *
          rhoTilted q (by omega) (1 - lam⁻¹) (m - 1) (by omega)
            (tauQOfExp q m (by omega) hm2 e.val u)) =
      phiBalance (q : ℝ) lam *
        (lam ^ (alphaQ q - ((e.val : ℝ) + 1)) *
          ((q : ℝ) ^ (m - 1 - 1) *
            rhoTilted q (by omega) (1 - lam⁻¹) (m - 1) (by omega)
              (tauQOfExp q m (by omega) hm2 e.val u)))
    calc
      (q : ℝ) * (q : ℝ) ^ (m - 1 - 1) *
          ((1 - lam⁻¹) * (lam⁻¹) ^ e.val *
            rhoTilted q (by omega) (1 - lam⁻¹) (m - 1) (by omega)
              (tauQOfExp q m (by omega) hm2 e.val u))
        = ((q : ℝ) * (1 - lam⁻¹) * (lam⁻¹) ^ e.val) *
            ((q : ℝ) ^ (m - 1 - 1) *
              rhoTilted q (by omega) (1 - lam⁻¹) (m - 1) (by omega)
                (tauQOfExp q m (by omega) hm2 e.val u)) := by ring
      _ = (phiBalance (q : ℝ) lam * lam ^ (alphaQ q - ((e.val : ℝ) + 1))) *
            ((q : ℝ) ^ (m - 1 - 1) *
              rhoTilted q (by omega) (1 - lam⁻¹) (m - 1) (by omega)
                (tauQOfExp q m (by omega) hm2 e.val u)) := by rw [← hwt]
      _ = _ := by ring

lemma spineInv_q_smul {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (r a : ℝ)
    (v : Fin (q ^ (k - 1)) → ℝ) (i : Fin (q ^ (k - 1))) :
    spineInv_q q k hq hk r (fun j => a * v j) i = a * spineInv_q q k hq hk r v i := by
  unfold spineInv_q
  have h : (∑ t : Fin (q ^ (k - 1)), r ^ t.val * (a * v ((shiftQ q k hq hk)^[t.val] i))) =
      a * ∑ t : Fin (q ^ (k - 1)), r ^ t.val * v ((shiftQ q k hq hk)^[t.val] i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  ring

lemma spineInv_q_finset_sum {ι : Type*} {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (r : ℝ)
    (s : Finset ι) (v : ι → Fin (q ^ (k - 1)) → ℝ) (i : Fin (q ^ (k - 1))) :
    spineInv_q q k hq hk r (fun j => ∑ x ∈ s, v x j) i =
      ∑ x ∈ s, spineInv_q q k hq hk r (v x) i := by
  unfold spineInv_q
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- **Exact Multiscale Tilted Level Shift (`F_KL_q_tilted_level_eq`)**:
for every non-Wieferich odd prime `q ≥ 5`, `2 ≤ m ≤ k`, and `1 < lam`,
`F_KL_q q k lam (tiltedDensity_q q k (m - 1) lam) i = (phiBalance q lam)⁻¹ * tiltedDensity_q q k m lam i`. -/
theorem F_KL_q_tilted_level_eq {q k m : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    (hm2 : 2 ≤ m) (hmk : m ≤ k) {lam : ℝ} (hlam : 1 < lam) (i : Fin (q ^ (k - 1))) :
    F_KL_q q k (by omega) hk lam
        (tiltedDensity_q q k (m - 1) (by omega) (by omega) lam) i =
      (phiBalance (q : ℝ) lam)⁻¹ *
        tiltedDensity_q q k m (by omega) (by omega) lam i := by
  rcases inv_dq_mem_Ioo hq (by omega) hlam with ⟨hr0, hr1⟩
  have hden : 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos))
  have hphi_pos : 0 < phiBalance (q : ℝ) lam := phiBalance_pos_of_one_lt (by positivity) hlam
  have hinv := spineInv_q_self_sub_shift hq hq5 hW hk hden
    (tiltedDensity_q q k m (by omega) (by omega) lam) i
  have hfun :
      (fun j => tiltedDensity_q q k m (by omega) (by omega) lam j -
          (lam ^ dq q)⁻¹ * tiltedDensity_q q k m (by omega) (by omega) lam
            (shiftQ q k (by omega) hk j)) =
      (fun j => phiBalance (q : ℝ) lam *
          f_KL_q q k (by omega) hk lam
            (tiltedDensity_q q k (m - 1) (by omega) (by omega) lam) j) :=
    funext fun j => tiltedDensity_q_shift_sub_eq hq hq5 hW hk hm2 hmk hlam j
  rw [hfun, spineInv_q_smul] at hinv
  change phiBalance (q : ℝ) lam *
      F_KL_q q k (by omega) hk lam
        (tiltedDensity_q q k (m - 1) (by omega) (by omega) lam) i =
    tiltedDensity_q q k m (by omega) (by omega) lam i at hinv
  have hmul := congrArg (fun x => (phiBalance (q : ℝ) lam)⁻¹ * x) hinv
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hphi_pos), one_mul] at hmul

/-- **Multiscale Golden Bridge Weighted Lower Bound (`golden_bridge_weighted_bound`)**:
for any positive weights `w : Fin k → ℝ` and `c_k = ∑_{m=0}^{k-1} w_m f_{m+1}`,
`F_KL_q c_k - c_k ≥ ∑_{m=0}^{k-2} (w_m / Φ_q(λ) - w_{m+1}) f_{m+2} - w_0 C_1(q, λ)`. -/
theorem golden_bridge_weighted_bound {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    {lam : ℝ} (hlam : 1 < lam)
    (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) (i : Fin (q ^ (k - 1))) :
    let c_k : Fin (q ^ (k - 1)) → ℝ :=
      fun u => ∑ m : Fin k, w m * tiltedDensity_q q k (m.val + 1) (by omega) (by omega) lam u
    (∑ m : Fin (k - 1),
        (w ⟨m.val, by omega⟩ / phiBalance (q : ℝ) lam - w ⟨m.val + 1, by omega⟩) *
          tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i) -
      w ⟨0, by omega⟩ * C1_q q lam ≤
      F_KL_q q k (by omega) hk lam c_k i - c_k i := by
  intro c_k
  rcases inv_dq_mem_Ioo hq (by omega) hlam with ⟨hr0, hr1⟩
  -- Step 1: Superadditivity of fiberMin_q, dropping the nonnegative top-level term `m = k - 1`.
  have hfiber_ge : ∀ r : Fin (q ^ (k - 2)),
      ∑ m : Fin (k - 1),
          w ⟨m.val, by omega⟩ *
            fiberMin_q q k (by omega) hk
              (tiltedDensity_q q k (m.val + 1) (by omega) (by omega) lam) r ≤
        fiberMin_q q k (by omega) hk c_k r := by
    intro r
    refine le_fiberMin_q (by omega) hk c_k r fun j => ?_
    dsimp only [c_k]
    have hsplit :
        ∑ m : Fin k, w m * tiltedDensity_q q k (m.val + 1) (by omega) (by omega) lam
            (liftQ q k (by omega) hk r j) =
          (∑ m : Fin (k - 1), w ⟨m.val, by omega⟩ *
              tiltedDensity_q q k (m.val + 1) (by omega) (by omega) lam
                (liftQ q k (by omega) hk r j)) +
            w ⟨k - 1, by omega⟩ *
              tiltedDensity_q q k k (by omega) (by omega) lam
                (liftQ q k (by omega) hk r j) := by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsplit]
    have htop_nonneg : 0 ≤ w ⟨k - 1, by omega⟩ *
        tiltedDensity_q q k k (by omega) (by omega) lam (liftQ q k (by omega) hk r j) :=
      mul_nonneg (le_of_lt (hw _))
        (le_of_lt (tiltedDensity_q_pos hq hq5 hW (by omega) hlam _))
    have hsum_le :
        ∑ m : Fin (k - 1), w ⟨m.val, by omega⟩ *
            fiberMin_q q k (by omega) hk
              (tiltedDensity_q q k (m.val + 1) (by omega) (by omega) lam) r ≤
        ∑ m : Fin (k - 1), w ⟨m.val, by omega⟩ *
            tiltedDensity_q q k (m.val + 1) (by omega) (by omega) lam
              (liftQ q k (by omega) hk r j) := by
      refine Finset.sum_le_sum fun m _ => ?_
      exact mul_le_mul_of_nonneg_left (fiberMin_q_le (by omega) hk _ r j) (le_of_lt (hw _))
    linarith
  -- Step 2: Pointwise lower bound on `f_KL_q`.
  have hf_ge : ∀ u : Fin (q ^ (k - 1)),
      ∑ m : Fin (k - 1),
          w ⟨m.val, by omega⟩ *
            f_KL_q q k (by omega) hk lam
              (tiltedDensity_q q k (m.val + 1) (by omega) (by omega) lam) u ≤
        f_KL_q q k (by omega) hk lam c_k u := by
    intro u
    unfold f_KL_q
    cases branchExpQ q u.val with
    | none => simp
    | some e =>
      dsimp only
      have hfac :
          ∑ m : Fin (k - 1),
              w ⟨m.val, by omega⟩ *
                (lam ^ (alphaQ q - ((e.val : ℝ) + 1)) *
                  fiberMin_q q k (by omega) hk
                    (tiltedDensity_q q k (m.val + 1) (by omega) (by omega) lam)
                    (tauQOfExp q k (by omega) hk e.val u)) =
            lam ^ (alphaQ q - ((e.val : ℝ) + 1)) *
              ∑ m : Fin (k - 1),
                w ⟨m.val, by omega⟩ *
                  fiberMin_q q k (by omega) hk
                    (tiltedDensity_q q k (m.val + 1) (by omega) (by omega) lam)
                    (tauQOfExp q k (by omega) hk e.val u) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left (hfiber_ge _) (Real.rpow_nonneg (by linarith) _)
  -- Step 3: Apply monotone linear operator `spineInv_q` and substitute `F_KL_q_tilted_level_eq`.
  have hF_ge :
      ∑ m : Fin (k - 1),
          (w ⟨m.val, by omega⟩ / phiBalance (q : ℝ) lam) *
            tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i ≤
        F_KL_q q k (by omega) hk lam c_k i := by
    have hmono := spineInv_q_mono (by omega) hk (le_of_lt hr0) hr1 hf_ge i
    rw [spineInv_q_finset_sum] at hmono
    have hcongr :
        ∑ m : Fin (k - 1),
            spineInv_q q k (by omega) hk (lam ^ dq q)⁻¹
              (fun u => w ⟨m.val, by omega⟩ *
                f_KL_q q k (by omega) hk lam
                  (tiltedDensity_q q k (m.val + 1) (by omega) (by omega) lam) u) i =
        ∑ m : Fin (k - 1),
            (w ⟨m.val, by omega⟩ / phiBalance (q : ℝ) lam) *
              tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [spineInv_q_smul]
      change w ⟨m.val, by omega⟩ *
          F_KL_q q k (by omega) hk lam
            (tiltedDensity_q q k (m.val + 2 - 1) (by omega) (by omega) lam) i = _
      rw [F_KL_q_tilted_level_eq hq hq5 hW hk (m := m.val + 2) (by omega) (by omega) hlam i,
        div_eq_mul_inv]
      ring
    rwa [hcongr] at hmono
  -- Step 4: Split `c_k i` at `m = 0` (`Fin.sum_univ_succ`) and subtract.
  have hck_split :
      c_k i =
        w ⟨0, by omega⟩ * C1_q q lam +
          ∑ m : Fin (k - 1),
            w ⟨m.val + 1, by omega⟩ *
              tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i := by
    dsimp only [c_k]
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [Fin.sum_univ_succ]
    congr 1
    change w ⟨0, by omega⟩ * tiltedDensity_q q (n + 1) 1 (by omega) (le_refl 1) lam i = _
    rw [tiltedDensity_q_one_eq_C1]
  have hdiff :
      (∑ m : Fin (k - 1),
          (w ⟨m.val, by omega⟩ / phiBalance (q : ℝ) lam) *
            tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i) - c_k i =
      (∑ m : Fin (k - 1),
          (w ⟨m.val, by omega⟩ / phiBalance (q : ℝ) lam - w ⟨m.val + 1, by omega⟩) *
            tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i) -
        w ⟨0, by omega⟩ * C1_q q lam := by
    rw [hck_split]
    have hsub :
        (∑ m : Fin (k - 1),
            (w ⟨m.val, by omega⟩ / phiBalance (q : ℝ) lam) *
              tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i) -
        (∑ m : Fin (k - 1),
            w ⟨m.val + 1, by omega⟩ *
              tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i) =
        ∑ m : Fin (k - 1),
            (w ⟨m.val, by omega⟩ / phiBalance (q : ℝ) lam - w ⟨m.val + 1, by omega⟩) *
              tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    linarith
  linarith

/-- Whenever the Golden Bridge RHS is everywhere nonnegative at `λ ∈ (1, λ_crit(q))`,
we obtain the explicit lower bound `λ ≤ λ_k(q)`. -/
theorem lambdaK_q_ge_of_golden_bridge {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_crit : lam < lamCrit (q : ℝ))
    (w : Fin k → ℝ) (hw : ∀ j, 0 < w j)
    (hbridge : ∀ i : Fin (q ^ (k - 1)),
      0 ≤ (∑ m : Fin (k - 1),
          (w ⟨m.val, by omega⟩ / phiBalance (q : ℝ) lam - w ⟨m.val + 1, by omega⟩) *
            tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i) -
        w ⟨0, by omega⟩ * C1_q q lam) :
    lam ≤ lambdaK_q q k (by omega) hk := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have hlam2 : lam ≤ 2 := le_of_lt (hlam_crit.trans (lamCrit_mem_Ioo hq4).2)
  let c_k : Fin (q ^ (k - 1)) → ℝ :=
    fun u => ∑ m : Fin k, w m * tiltedDensity_q q k (m.val + 1) (by omega) (by omega) lam u
  have hc_pos : ∀ i, 0 < c_k i := fun i =>
    Finset.sum_pos
      (fun m _ => mul_pos (hw m) (tiltedDensity_q_pos hq hq5 hW (by omega) hlam1 i))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hle : ∀ i, c_k i ≤ F_KL_q q k (by omega) hk lam c_k i := fun i => by
    have hgb := golden_bridge_weighted_bound hq hq5 hW hk hlam1 w hw i
    have h0 := hbridge i
    dsimp only [c_k] at hgb ⊢
    linarith
  exact exists_isFeasible_of_le_F_KL_q hq hq5 hW hk hlam1 hlam2 hc_pos hle

/-! ## Pillar 1 — Section 3: Concavity of `phiBalance` and Closing Corollaries (G3A, G3B, G3C) -/

private lemma hasDerivAt_phiBalance {q x : ℝ} (hx : 0 < x) :
    HasDerivAt (phiBalance q)
      (q * x ^ (-(Real.log q / Real.log 2) - 1) *
        (Real.log q / Real.log 2 - (Real.log q / Real.log 2 - 1) * x)) x := by
  set α : ℝ := Real.log q / Real.log 2
  have h1 : HasDerivAt (fun t : ℝ => t ^ (1 - α)) ((1 - α) * x ^ ((1 - α) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have h2 : HasDerivAt (fun t : ℝ => t ^ (-α)) ((-α) * x ^ (-α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have hdiff := (h1.fun_sub h2).const_mul q
  have hfun : (fun t : ℝ => q * (t ^ (1 - α) - t ^ (-α))) =ᶠ[𝓝 x] phiBalance q := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    unfold phiBalance
    change q * (t ^ (1 - α) - t ^ (-α)) = q * (t - 1) / t ^ α
    rw [Real.rpow_sub ht, Real.rpow_one, Real.rpow_neg (le_of_lt ht)]
    have hne : t ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht _)
    field_simp [hne]
  refine hdiff.congr_of_eventuallyEq hfun.symm |>.congr_deriv ?_
  have hxpow : x ^ ((1 - α) - 1) = x ^ (-α - 1) * x := by
    rw [show (1 - α) - 1 = (-α - 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
  rw [hxpow]
  ring

private lemma hasDerivAt_phiBalance_deriv {q x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun t : ℝ => q * t ^ (-(Real.log q / Real.log 2) - 1) *
        (Real.log q / Real.log 2 - (Real.log q / Real.log 2 - 1) * t))
      (q * (Real.log q / Real.log 2) * x ^ (-(Real.log q / Real.log 2) - 2) *
        ((Real.log q / Real.log 2 - 1) * x - (Real.log q / Real.log 2 + 1))) x := by
  set α : ℝ := Real.log q / Real.log 2
  have h1 : HasDerivAt (fun t : ℝ => t ^ (-α)) ((-α) * x ^ (-α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have h2 : HasDerivAt (fun t : ℝ => t ^ (-α - 1)) ((-α - 1) * x ^ ((-α - 1) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have hcomb := ((h1.const_mul (1 - α)).fun_add (h2.const_mul α)).const_mul q
  have hfun :
      (fun t : ℝ => q * ((1 - α) * t ^ (-α) + α * t ^ (-α - 1))) =ᶠ[𝓝 x]
      (fun t : ℝ => q * t ^ (-α - 1) * (α - (α - 1) * t)) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    have htpow : t ^ (-α) = t ^ (-α - 1) * t := by
      conv_lhs => rw [show (-α : ℝ) = (-α - 1) + 1 by ring]
      rw [Real.rpow_add ht, Real.rpow_one]
    rw [htpow]
    ring
  refine hcomb.congr_of_eventuallyEq hfun.symm |>.congr_deriv ?_
  have hxpow1 : x ^ (-α - 1) = x ^ (-α - 2) * x := by
    rw [show (-α - 1 : ℝ) = (-α - 2) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
  have hxpow2 : x ^ ((-α - 1) - 1) = x ^ (-α - 2) := by congr 1; ring
  rw [hxpow1, hxpow2]
  ring

private lemma alpha_gt_two_of_four_lt {q : ℝ} (hq : 4 < q) :
    2 < Real.log q / Real.log 2 := by
  rw [lt_div_iff₀ log_two_pos]
  have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  rw [h4]
  exact Real.log_lt_log (by norm_num) hq

private lemma phiBalance_two {q : ℝ} (hq : 0 < q) : phiBalance q 2 = 1 := by
  unfold phiBalance
  have h2 : (2 : ℝ) ^ (Real.log q / Real.log 2) = q := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt log_two_pos), Real.exp_log hq]
  rw [h2]
  have hqne : q ≠ 0 := ne_of_gt hq
  field_simp [hqne]
  ring

lemma lamCrit_lt_alpha_div_sub_one {q : ℝ} (hq : 4 < q) :
    lamCrit q < (Real.log q / Real.log 2) / (Real.log q / Real.log 2 - 1) := by
  set α : ℝ := Real.log q / Real.log 2
  have hα : 2 < α := alpha_gt_two_of_four_lt hq
  have hu := lamCrit_mem_Ioo hq
  by_contra hge
  push Not at hge
  have hcont : ContinuousOn (phiBalance q) (Set.Icc (lamCrit q) 2) := fun x hx =>
    (hasDerivAt_phiBalance (by linarith [hu.1, hx.1])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (phiBalance q) (Set.Ioo (lamCrit q) 2) := fun x hx =>
    (hasDerivAt_phiBalance (by linarith [hu.1, hx.1])).differentiableAt.differentiableWithinAt
  rcases exists_deriv_eq_slope (phiBalance q) hu.2 hcont hdiff with ⟨c, hc_mem, hc_eq⟩
  rw [phiBalance_two (by linarith), phiBalance_lamCrit hq, sub_self, zero_div] at hc_eq
  have hc_pos : 0 < c := by linarith [hu.1, hc_mem.1]
  rw [(hasDerivAt_phiBalance hc_pos).deriv] at hc_eq
  have hc_gt : α / (α - 1) < c := lt_of_le_of_lt hge hc_mem.1
  have hbr_neg : α - (α - 1) * c < 0 := by
    have hmul := (div_lt_iff₀ (by linarith : 0 < α - 1)).mp hc_gt
    linarith
  have hpref_pos : 0 < q * c ^ (-α - 1) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos hc_pos _)
  have hneg : q * c ^ (-α - 1) * (α - (α - 1) * c) < 0 :=
    mul_neg_of_pos_of_neg hpref_pos hbr_neg
  linarith

/-- Strict positivity of `deriv (phiBalance q) (lamCrit q)` for all real `q > 4`. -/
theorem deriv_phiBalance_lamCrit_pos {q : ℝ} (hq : 4 < q) :
    0 < deriv (phiBalance q) (lamCrit q) := by
  set α : ℝ := Real.log q / Real.log 2
  have hα : 2 < α := alpha_gt_two_of_four_lt hq
  have hu := lamCrit_mem_Ioo hq
  have hu_pos : 0 < lamCrit q := by linarith [hu.1]
  rw [(hasDerivAt_phiBalance hu_pos).deriv]
  have hlt := lamCrit_lt_alpha_div_sub_one hq
  have hbr_pos : 0 < α - (α - 1) * lamCrit q := by
    have hmul := (lt_div_iff₀ (by linarith : 0 < α - 1)).mp hlt
    linarith
  exact mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hu_pos _)) hbr_pos

/-- Concavity of `phiBalance q` on `[1, lamCrit q]` for every real `q > 4`. -/
theorem phiBalance_concaveOn_Icc {q : ℝ} (hq : 4 < q) :
    ConcaveOn ℝ (Set.Icc (1 : ℝ) (lamCrit q)) (phiBalance q) := by
  set α : ℝ := Real.log q / Real.log 2
  have hα : 2 < α := alpha_gt_two_of_four_lt hq
  have hlt := lamCrit_lt_alpha_div_sub_one hq
  let g' : ℝ → ℝ := fun t => q * t ^ (-α - 1) * (α - (α - 1) * t)
  have hanti : StrictAntiOn g' (Set.Icc (1 : ℝ) (lamCrit q)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 1 (lamCrit q)) ?_ ?_
    · exact fun x hx =>
        (hasDerivAt_phiBalance_deriv (by linarith [hx.1])).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      rw [(hasDerivAt_phiBalance_deriv hx_pos).deriv]
      have hx_lt : x < (α + 1) / (α - 1) := by
        calc x < lamCrit q := hx.2
          _ < α / (α - 1) := hlt
          _ < (α + 1) / (α - 1) := div_lt_div_of_pos_right (by linarith) (by linarith)
      have hbr_neg : (α - 1) * x - (α + 1) < 0 := by
        have hmul := (lt_div_iff₀ (by linarith : 0 < α - 1)).mp hx_lt
        linarith
      exact mul_neg_of_pos_of_neg
        (mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hx_pos _))
        hbr_neg
  refine (StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 1 (lamCrit q)) ?_ ?_).concaveOn
  · exact fun x hx =>
      (hasDerivAt_phiBalance (by linarith [hx.1])).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    have hx_pos : 0 < x := by linarith [hx.1]
    have hy_pos : 0 < y := by linarith [hy.1]
    rw [(hasDerivAt_phiBalance hx_pos).deriv, (hasDerivAt_phiBalance hy_pos).deriv]
    exact hanti ⟨le_of_lt hx.1, le_of_lt hx.2⟩ ⟨le_of_lt hy.1, le_of_lt hy.2⟩ hxy

/-- Linear spectral gap below `lamCrit q`: there exists `c_q > 0` such that
`c_q * (lamCrit q - lam) ≤ 1 - phiBalance q lam` for all `lam ∈ [1, lamCrit q]`. -/
theorem one_sub_phiBalance_ge_mul_sub {q : ℝ} (hq : 4 < q) :
    ∃ c_q : ℝ, 0 < c_q ∧ ∀ lam ∈ Set.Icc (1 : ℝ) (lamCrit q),
      c_q * (lamCrit q - lam) ≤ 1 - phiBalance q lam := by
  set α : ℝ := Real.log q / Real.log 2
  have hα : 2 < α := alpha_gt_two_of_four_lt hq
  have hlt := lamCrit_lt_alpha_div_sub_one hq
  let g' : ℝ → ℝ := fun t => q * t ^ (-α - 1) * (α - (α - 1) * t)
  have hanti : StrictAntiOn g' (Set.Icc (1 : ℝ) (lamCrit q)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 1 (lamCrit q)) ?_ ?_
    · exact fun x hx =>
        (hasDerivAt_phiBalance_deriv (by linarith [hx.1])).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      rw [(hasDerivAt_phiBalance_deriv hx_pos).deriv]
      have hx_lt : x < (α + 1) / (α - 1) := by
        calc x < lamCrit q := hx.2
          _ < α / (α - 1) := hlt
          _ < (α + 1) / (α - 1) := div_lt_div_of_pos_right (by linarith) (by linarith)
      have hbr_neg : (α - 1) * x - (α + 1) < 0 := by
        have hmul := (lt_div_iff₀ (by linarith : 0 < α - 1)).mp hx_lt
        linarith
      exact mul_neg_of_pos_of_neg
        (mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hx_pos _))
        hbr_neg
  refine ⟨deriv (phiBalance q) (lamCrit q), deriv_phiBalance_lamCrit_pos hq, fun lam hlam => ?_⟩
  rcases eq_or_lt_of_le hlam.2 with rfl | hlam_lt
  · rw [phiBalance_lamCrit hq, sub_self, sub_self, mul_zero]
  · have hcont : ContinuousOn (phiBalance q) (Set.Icc lam (lamCrit q)) := fun x hx =>
      (hasDerivAt_phiBalance (by linarith [hlam.1, hx.1])).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (phiBalance q) (Set.Ioo lam (lamCrit q)) := fun x hx =>
      (hasDerivAt_phiBalance (by linarith [hlam.1, hx.1])).differentiableAt.differentiableWithinAt
    rcases exists_deriv_eq_slope (phiBalance q) hlam_lt hcont hdiff with ⟨ξ, hξ_mem, hξ_eq⟩
    rw [phiBalance_lamCrit hq] at hξ_eq
    have hξ_pos : 0 < ξ := by linarith [hlam.1, hξ_mem.1]
    have hu_pos : 0 < lamCrit q := by linarith [(lamCrit_mem_Ioo hq).1]
    have hd_lt : deriv (phiBalance q) (lamCrit q) < deriv (phiBalance q) ξ := by
      rw [(hasDerivAt_phiBalance hu_pos).deriv, (hasDerivAt_phiBalance hξ_pos).deriv]
      exact hanti ⟨by linarith [hlam.1, hξ_mem.1], le_of_lt hξ_mem.2⟩
        ⟨le_of_lt (lamCrit_mem_Ioo hq).1, le_rfl⟩ hξ_mem.2
    have hmul : deriv (phiBalance q) (lamCrit q) * (lamCrit q - lam) <
        deriv (phiBalance q) ξ * (lamCrit q - lam) :=
      mul_lt_mul_of_pos_right hd_lt (by linarith)
    rw [hξ_eq, div_mul_cancel₀ _ (by linarith)] at hmul
    exact le_of_lt hmul

/-- Helper reducing geometric-weight Golden Bridge to the single top-level density `m = k`. -/
private lemma golden_bridge_geom_top_term {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_crit : lam < lamCrit (q : ℝ))
    (htop : ∀ i : Fin (q ^ (k - 1)),
      C1_q q lam ≤
        ((Real.sqrt (phiBalance (q : ℝ) lam))⁻¹) ^ (k - 1) *
          ((Real.sqrt (phiBalance (q : ℝ) lam))⁻¹ - 1) *
          tiltedDensity_q q k k (by omega) (by omega) lam i) :
    lam ≤ lambdaK_q q k (by omega) hk := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  set Φ : ℝ := phiBalance (q : ℝ) lam
  have hΦ_pos : 0 < Φ := phiBalance_pos_of_one_lt (by positivity) hlam1
  have hΦ_lt1 : Φ < 1 := phiBalance_lt_one_of_mem_Ioo hq4 hlam1 hlam_crit
  set s : ℝ := Real.sqrt Φ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΦ_pos
  have hs_lt1 : s < 1 := by
    have h := Real.sqrt_lt_sqrt (le_of_lt hΦ_pos) hΦ_lt1
    simpa using h
  have hs_sq : s ^ 2 = Φ := Real.sq_sqrt (le_of_lt hΦ_pos)
  have hsinv_gt1 : 1 < s⁻¹ := one_lt_inv₀ hs_pos |>.mpr hs_lt1
  let w : Fin k → ℝ := fun j => (s⁻¹) ^ j.val
  have hw_pos : ∀ j, 0 < w j := fun j => pow_pos (inv_pos.mpr hs_pos) j.val
  refine lambdaK_q_ge_of_golden_bridge hq hq5 hW hk hlam1 hlam_crit w hw_pos fun i => ?_
  have hw0 : w ⟨0, by omega⟩ = 1 := by simp [w]
  have hterm_eq : ∀ m : Fin (k - 1),
      (w ⟨m.val, by omega⟩ / Φ - w ⟨m.val + 1, by omega⟩) =
        (s⁻¹) ^ (m.val + 1) * (s⁻¹ - 1) := by
    intro m
    dsimp only [w]
    rw [← hs_sq, div_eq_mul_inv, inv_pow, pow_succ]
    ring
  have hterm_nonneg : ∀ m ∈ (Finset.univ : Finset (Fin (k - 1))),
      0 ≤ (w ⟨m.val, by omega⟩ / Φ - w ⟨m.val + 1, by omega⟩) *
        tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i := by
    intro m _
    rw [hterm_eq m]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (by linarith))
      (le_of_lt (tiltedDensity_q_pos hq hq5 hW (by omega) hlam1 i))
  let mLast : Fin (k - 1) := ⟨k - 2, by omega⟩
  have hsingle := Finset.single_le_sum hterm_nonneg (Finset.mem_univ mLast)
  have hlast_eq :
      (w ⟨mLast.val, by omega⟩ / Φ - w ⟨mLast.val + 1, by omega⟩) *
          tiltedDensity_q q k (mLast.val + 2) (by omega) (by omega) lam i =
        (s⁻¹) ^ (k - 1) * (s⁻¹ - 1) *
          tiltedDensity_q q k k (by omega) (by omega) lam i := by
    rw [hterm_eq mLast]
    have h1 : mLast.val + 1 = k - 1 := by dsimp only [mLast]; omega
    have h2 : mLast.val + 2 = k := by dsimp only [mLast]; omega
    rw [h1]
    congr 1
    simp only [h2]
  rw [hlast_eq] at hsingle
  have htop_i := htop i
  rw [hw0, one_mul]
  linarith

/-- **Corollary G3A (`tendsto_lambdaK_q_of_subexp_atom_floor`)**:
If for every `λ ∈ (1, λ_crit(q))` the top-level tilted density has no exponential collapse
(with NO uniformity in `λ` required), then `λ_k(q) → λ_crit(q)` as `k → ∞`. -/
theorem tendsto_lambdaK_q_of_subexp_atom_floor {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (hfloor : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      ∀ δ : ℝ, 0 < δ → ∃ K : Nat, ∀ k : Nat, K ≤ k → (hk : 2 ≤ k) →
        ∀ i : Fin (q ^ (k - 1)),
          Real.exp (-δ * (k : ℝ)) ≤ tiltedDensity_q q k k (by omega) (by omega) lam i) :
    Filter.Tendsto
      (fun k : Nat => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      Filter.atTop (nhds (lamCrit (q : ℝ))) := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  set L : ℝ := lamCrit (q : ℝ)
  have hL1 : 1 < L := (lamCrit_mem_Ioo hq4).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  set lam : ℝ := max ((1 + L) / 2) (L - ε / 2)
  have hlam1 : 1 < lam := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlam_lt : lam < L := max_lt (by linarith) (by linarith)
  have hlam_eps : L - ε < lam := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set Φ : ℝ := phiBalance (q : ℝ) lam
  have hΦ_pos : 0 < Φ := phiBalance_pos_of_one_lt (by positivity) hlam1
  have hΦ_lt1 : Φ < 1 := phiBalance_lt_one_of_mem_Ioo hq4 hlam1 hlam_lt
  set s : ℝ := Real.sqrt Φ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΦ_pos
  have hs_lt1 : s < 1 := by
    have h := Real.sqrt_lt_sqrt (le_of_lt hΦ_pos) hΦ_lt1
    simpa using h
  have hsinv_gt1 : 1 < s⁻¹ := (one_lt_inv₀ hs_pos).mpr hs_lt1
  set γ0 : ℝ := Real.log (s⁻¹)
  have hγ0_pos : 0 < γ0 := Real.log_pos hsinv_gt1
  rcases hfloor lam ⟨hlam1, hlam_lt⟩ (γ0 / 2) (by linarith) with ⟨K1, hK1⟩
  have hcoef_pos : 0 < (s⁻¹ - 1) * Real.exp (-γ0) :=
    mul_pos (by linarith) (Real.exp_pos _)
  have htend_inf : Tendsto (fun k : Nat => Real.exp ((γ0 / 2) * (k : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((Tendsto.const_mul_atTop (by linarith : 0 < γ0 / 2) tendsto_natCast_atTop_atTop))
  rcases Filter.eventually_atTop.mp ((tendsto_atTop.mp htend_inf) (((s⁻¹ - 1) * Real.exp (-γ0))⁻¹)) with ⟨K2, hK2⟩
  refine ⟨max (max K1 K2) 2, fun k hk => ?_⟩
  have hk1 : K1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : K2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_ge2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hlam_le : lam ≤ lambdaK_q q k (by omega) hk_ge2 := by
    refine golden_bridge_geom_top_term hq hq5 hW hk_ge2 hlam1 hlam_lt fun i => ?_
    have hfl := hK1 k hk1 hk_ge2 i
    have hpow_exp : (s⁻¹) ^ (k - 1) = Real.exp (γ0 * ((k : ℝ) - 1)) := by
      have hcast : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [← Real.exp_log (pow_pos (inv_pos.mpr hs_pos) (k - 1)), Real.log_pow, hcast]
      congr 1
      dsimp only [γ0]
      ring
    have hexp_prod : Real.exp (γ0 * ((k : ℝ) - 1)) * Real.exp (-(γ0 / 2) * (k : ℝ)) =
        Real.exp (-γ0) * Real.exp ((γ0 / 2) * (k : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hge1 : 1 ≤ ((s⁻¹ - 1) * Real.exp (-γ0)) * Real.exp ((γ0 / 2) * (k : ℝ)) := by
      have h2 := hK2 k hk2
      calc (1 : ℝ) = ((s⁻¹ - 1) * Real.exp (-γ0)) * (((s⁻¹ - 1) * Real.exp (-γ0))⁻¹) :=
            (mul_inv_cancel₀ (ne_of_gt hcoef_pos)).symm
        _ ≤ ((s⁻¹ - 1) * Real.exp (-γ0)) * Real.exp ((γ0 / 2) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt hcoef_pos)
    calc C1_q q lam ≤ 1 := C1_q_le_one hq (by omega) hlam1
      _ ≤ ((s⁻¹ - 1) * Real.exp (-γ0)) * Real.exp ((γ0 / 2) * (k : ℝ)) := hge1
      _ = (s⁻¹) ^ (k - 1) * (s⁻¹ - 1) * Real.exp (-(γ0 / 2) * (k : ℝ)) := by
          rw [hpow_exp]
          calc ((s⁻¹ - 1) * Real.exp (-γ0)) * Real.exp ((γ0 / 2) * (k : ℝ))
              = (s⁻¹ - 1) * (Real.exp (-γ0) * Real.exp ((γ0 / 2) * (k : ℝ))) := by ring
            _ = (s⁻¹ - 1) * (Real.exp (γ0 * ((k : ℝ) - 1)) * Real.exp (-(γ0 / 2) * (k : ℝ))) := by
                rw [← hexp_prod]
            _ = Real.exp (γ0 * ((k : ℝ) - 1)) * (s⁻¹ - 1) * Real.exp (-(γ0 / 2) * (k : ℝ)) := by
                ring
      _ ≤ (s⁻¹) ^ (k - 1) * (s⁻¹ - 1) *
            tiltedDensity_q q k k (by omega) (by omega) lam i :=
          mul_le_mul_of_nonneg_left hfl
            (mul_nonneg (pow_nonneg (by linarith) _) (by linarith))
  have hlt_L : lambdaK_q q k (by omega) hk_ge2 < L := lambdaK_q_lt_lamCrit hq hq5 hW hk_ge2
  simp only [hk_ge2, ↓reduceDIte]
  rw [Real.dist_eq, abs_of_neg (by linarith)]
  linarith

/-- **Corollary G3B (`lambdaCrit_sub_lambdaK_q_le_inv_k`)**:
If the Cesàro average of `tiltedDensity_q` across scales `2 ≤ m ≤ k` has a uniform lower bound
`β > 0` near `lamCrit q`, then `lamCrit q - lambdaK_q q k ≤ M_q / k` for all `k ≥ 2`. -/
theorem lambdaCrit_sub_lambdaK_q_le_inv_k {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (hcesaro : ∃ lam0 ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)), ∃ β : ℝ, 0 < β ∧
      ∀ lam ∈ Set.Ico lam0 (lamCrit (q : ℝ)), ∀ (k : Nat), 2 ≤ k →
        ∀ i : Fin (q ^ (k - 1)),
          β ≤ (1 / ((k : ℝ) - 1)) *
            ∑ m : Fin (k - 1),
              tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i) :
    ∃ M_q : ℝ, 0 < M_q ∧ ∀ (k : Nat) (hk : 2 ≤ k),
      lamCrit (q : ℝ) - lambdaK_q q k (by omega) hk ≤ M_q / (k : ℝ) := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  set L : ℝ := lamCrit (q : ℝ)
  rcases hcesaro with ⟨lam0, hlam0, β, hβ_pos, hces⟩
  rcases one_sub_phiBalance_ge_mul_sub hq4 with ⟨c_q, hc_pos, hgap⟩
  set A1 : ℝ := 2 / (c_q * β)
  have hA1_pos : 0 < A1 := by positivity
  have hL_sub_pos : 0 < L - lam0 := by linarith [hlam0.2]
  have hL_sub1_pos : 0 < L - 1 := by linarith [hlam0.1, hlam0.2]
  have hratio_gt1 : 1 < (L - 1) / (L - lam0) := by
    rw [one_lt_div hL_sub_pos]
    linarith [hlam0.1]
  set M_q : ℝ := A1 * ((L - 1) / (L - lam0))
  have hMq_pos : 0 < M_q := mul_pos hA1_pos (by linarith)
  have hA1_le_Mq : A1 ≤ M_q := by
    calc A1 = A1 * 1 := (mul_one A1).symm
      _ ≤ A1 * ((L - 1) / (L - lam0)) := mul_le_mul_of_nonneg_left (le_of_lt hratio_gt1) (le_of_lt hA1_pos)
  refine ⟨M_q, hMq_pos, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases hcase : A1 / (k : ℝ) ≤ L - lam0
  · set lam : ℝ := L - A1 / (k : ℝ)
    have hlam_ge : lam0 ≤ lam := by dsimp only [lam]; linarith
    have hlam1 : 1 < lam := lt_of_lt_of_le hlam0.1 hlam_ge
    have hlam_lt : lam < L := by
      have : 0 < A1 / (k : ℝ) := div_pos hA1_pos hk_pos
      dsimp only [lam]; linarith
    have hlam_le : lam ≤ lambdaK_q q k (by omega) hk := by
      refine lambdaK_q_ge_of_golden_bridge hq hq5 hW hk hlam1 hlam_lt
        (fun _ => (1 : ℝ)) (fun _ => by norm_num) fun i => ?_
      set Φ : ℝ := phiBalance (q : ℝ) lam
      have hΦ_pos : 0 < Φ := phiBalance_pos_of_one_lt (by positivity) hlam1
      have hΦ_lt1 : Φ < 1 := phiBalance_lt_one_of_mem_Ioo hq4 hlam1 hlam_lt
      have hsum_eq :
          ∑ m : Fin (k - 1),
              ((1 : ℝ) / Φ - 1) *
                tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i =
            ((1 : ℝ) / Φ - 1) *
              ∑ m : Fin (k - 1),
                tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i := by
        rw [Finset.mul_sum]
      rw [hsum_eq, one_mul]
      have hcoef_ge : 1 - Φ ≤ (1 : ℝ) / Φ - 1 := by
        have h1 : (1 : ℝ) / Φ - 1 = (1 - Φ) / Φ := by field_simp [ne_of_gt hΦ_pos]
        rw [h1, le_div_iff₀ hΦ_pos]
        nlinarith
      have hgap_lam : c_q * (A1 / (k : ℝ)) ≤ 1 - Φ := by
        have hg := hgap lam ⟨le_of_lt hlam1, le_of_lt hlam_lt⟩
        have hsub : L - lam = A1 / (k : ℝ) := by dsimp only [lam]; ring
        rwa [hsub] at hg
      have hces_i : ((k : ℝ) - 1) * β ≤
          ∑ m : Fin (k - 1),
            tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i := by
        have hc := hces lam ⟨hlam_ge, hlam_lt⟩ k hk i
        have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hk1_pos] at hc
        linarith
      have hprod_ge : 1 ≤ ((1 : ℝ) / Φ - 1) *
          ∑ m : Fin (k - 1),
            tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i := by
        have hk_half : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
        have h1 : 1 ≤ c_q * (A1 / (k : ℝ)) * (((k : ℝ) - 1) * β) := by
          have hcalc : c_q * (A1 / (k : ℝ)) * (((k : ℝ) / 2) * β) = 1 := by
            dsimp only [A1]
            field_simp [ne_of_gt hc_pos, ne_of_gt hβ_pos, ne_of_gt hk_pos]
          calc (1 : ℝ) = c_q * (A1 / (k : ℝ)) * (((k : ℝ) / 2) * β) := hcalc.symm
            _ ≤ c_q * (A1 / (k : ℝ)) * (((k : ℝ) - 1) * β) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_half (le_of_lt hβ_pos))
                  (by positivity)
        have h2 : c_q * (A1 / (k : ℝ)) * (((k : ℝ) - 1) * β) ≤
            ((1 : ℝ) / Φ - 1) *
              ∑ m : Fin (k - 1),
                tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i :=
          mul_le_mul (hgap_lam.trans hcoef_ge) hces_i (mul_nonneg (by linarith) (le_of_lt hβ_pos))
            (by linarith [hgap_lam, show (0 : ℝ) < c_q * (A1 / (k : ℝ)) by positivity])
        exact h1.trans h2
      linarith [C1_q_le_one hq (by omega) hlam1]
    have hdiff : L - lambdaK_q q k (by omega) hk ≤ A1 / (k : ℝ) := by
      dsimp only [lam] at hlam_le; linarith
    exact hdiff.trans (div_le_div_of_nonneg_right hA1_le_Mq (le_of_lt hk_pos))
  · push Not at hcase
    have hgt1 : 1 < lambdaK_q q k (by omega) hk := one_lt_lambdaK_q hq hq5 hW hk
    have h1 : L - lambdaK_q q k (by omega) hk < L - 1 := by linarith
    have h2 : L - 1 = (L - lam0) * ((L - 1) / (L - lam0)) := by
      field_simp [ne_of_gt hL_sub_pos]
    have h3 : (L - lam0) * ((L - 1) / (L - lam0)) <
        (A1 / (k : ℝ)) * ((L - 1) / (L - lam0)) :=
      mul_lt_mul_of_pos_right hcase (by positivity)
    have h4 : (A1 / (k : ℝ)) * ((L - 1) / (L - lam0)) = M_q / (k : ℝ) := by
      dsimp only [M_q]; ring
    linarith

/-- **Corollary G3C (`lambdaCrit_sub_lambdaK_q_le_log_div_k`)**:
If the top-level tilted density satisfies a uniform polynomial lower bound `c * k^(-A)` near
`lamCrit q`, then `lamCrit q - lambdaK_q q k ≤ M_q * log k / k` for all `k ≥ 2`. -/
theorem lambdaCrit_sub_lambdaK_q_le_log_div_k {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (hpoly : ∃ lam0 ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, 0 ≤ A ∧
        ∀ lam ∈ Set.Ico lam0 (lamCrit (q : ℝ)), ∀ (k : Nat) (hk : 2 ≤ k),
          ∀ i : Fin (q ^ (k - 1)),
            c * (k : ℝ) ^ (-A) ≤ tiltedDensity_q q k k (by omega) (by omega) lam i) :
    ∃ M_q : ℝ, 0 < M_q ∧ ∀ (k : Nat) (hk : 2 ≤ k),
      lamCrit (q : ℝ) - lambdaK_q q k (by omega) hk ≤ M_q * Real.log (k : ℝ) / (k : ℝ) := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  set L : ℝ := lamCrit (q : ℝ)
  rcases hpoly with ⟨lam0, hlam0, c, hc_pos, A, hA_nonneg, hpol⟩
  rcases one_sub_phiBalance_ge_mul_sub hq4 with ⟨c_q, hcq_pos, hgap⟩
  set B : ℝ := max (4 * (A + 1) / c_q) (2 / (c * c_q * Real.log 2))
  have hB1 : 4 * (A + 1) / c_q ≤ B := le_max_left _ _
  have hB2 : 2 / (c * c_q * Real.log 2) ≤ B := le_max_right _ _
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB1
  have hL_sub_pos : 0 < L - lam0 := by linarith [hlam0.2]
  have hL_sub1_pos : 0 < L - 1 := by linarith [hlam0.1, hlam0.2]
  have hratio_gt1 : 1 < (L - 1) / (L - lam0) := by
    rw [one_lt_div hL_sub_pos]
    linarith [hlam0.1]
  set M_q : ℝ := B * ((L - 1) / (L - lam0))
  have hMq_pos : 0 < M_q := mul_pos hB_pos (by linarith)
  have hB_le_Mq : B ≤ M_q := by
    calc B = B * 1 := (mul_one B).symm
      _ ≤ B * ((L - 1) / (L - lam0)) := mul_le_mul_of_nonneg_left (le_of_lt hratio_gt1) (le_of_lt hB_pos)
  refine ⟨M_q, hMq_pos, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by norm_num) hk2_real
  have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le log_two_pos hlogk_ge
  set Δ : ℝ := B * Real.log (k : ℝ) / (k : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  by_cases hcase : Δ ≤ L - lam0
  · set lam : ℝ := L - Δ
    have hlam_ge : lam0 ≤ lam := by dsimp only [lam]; linarith
    have hlam1 : 1 < lam := lt_of_lt_of_le hlam0.1 hlam_ge
    have hlam_lt : lam < L := by dsimp only [lam]; linarith
    have hlam_le : lam ≤ lambdaK_q q k (by omega) hk := by
      refine golden_bridge_geom_top_term hq hq5 hW hk hlam1 hlam_lt fun i => ?_
      set Φ : ℝ := phiBalance (q : ℝ) lam
      have hΦ_pos : 0 < Φ := phiBalance_pos_of_one_lt (by positivity) hlam1
      have hΦ_lt1 : Φ < 1 := phiBalance_lt_one_of_mem_Ioo hq4 hlam1 hlam_lt
      set s : ℝ := Real.sqrt Φ
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hΦ_pos
      have hs_lt1 : s < 1 := by
        have h := Real.sqrt_lt_sqrt (le_of_lt hΦ_pos) hΦ_lt1
        simpa using h
      have hs_sq : s ^ 2 = Φ := Real.sq_sqrt (le_of_lt hΦ_pos)
      have hgap_lam : c_q * Δ ≤ 1 - Φ := by
        have hg := hgap lam ⟨le_of_lt hlam1, le_of_lt hlam_lt⟩
        have hsub : L - lam = Δ := by dsimp only [lam]; ring
        rwa [hsub] at hg
      -- Lower bound 1: `s⁻¹ - 1 ≥ (c_q * B * log 2 / 2) * k ^ (-1 : ℝ)`.
      have hsinv_sub_ge : (c_q * B * Real.log 2 / 2) * (k : ℝ) ^ (-1 : ℝ) ≤ s⁻¹ - 1 := by
        have h1 : 1 - s ≤ s⁻¹ - 1 := by
          have : s⁻¹ - 1 = (1 - s) / s := by field_simp [ne_of_gt hs_pos]
          rw [this, le_div_iff₀ hs_pos]
          nlinarith
        have h2 : (1 - Φ) / 2 ≤ 1 - s := by
          have : 1 - Φ = (1 - s) * (1 + s) := by rw [← hs_sq]; ring
          nlinarith
        have h3 : (c_q / 2) * Δ ≤ 1 - s := by linarith
        have h4 : (c_q * B * Real.log 2 / 2) * (k : ℝ) ^ (-1 : ℝ) ≤ (c_q / 2) * Δ := by
          rw [Real.rpow_neg_one]
          dsimp only [Δ]
          have hmul : (c_q * B / (2 * (k : ℝ))) * Real.log 2 ≤
              (c_q * B / (2 * (k : ℝ))) * Real.log (k : ℝ) :=
            mul_le_mul_of_nonneg_left hlogk_ge (by positivity)
          have hl : (c_q * B * Real.log 2 / 2) * (k : ℝ)⁻¹ =
              (c_q * B / (2 * (k : ℝ))) * Real.log 2 := by ring
          have hr : (c_q / 2) * (B * Real.log (k : ℝ) / (k : ℝ)) =
              (c_q * B / (2 * (k : ℝ))) * Real.log (k : ℝ) := by ring
          linarith
        exact h4.trans (h3.trans h1)
      -- Lower bound 2: `(s⁻¹) ^ (k - 1) ≥ (k : ℝ) ^ (c_q * B / 4)`.
      have hpow_ge : (k : ℝ) ^ (c_q * B / 4) ≤ (s⁻¹) ^ (k - 1) := by
        have hneg_log_ge : 1 - Φ ≤ -Real.log Φ := by
          linarith [Real.log_le_sub_one_of_pos hΦ_pos]
        have hlog_s : 2 * Real.log s = Real.log Φ := by
          rw [← hs_sq, Real.log_pow]
          norm_num
        have hlog_pow : Real.log ((s⁻¹) ^ (k - 1)) = ((k : ℝ) - 1) / 2 * (-Real.log Φ) := by
          have hcast : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          rw [Real.log_pow, hcast, Real.log_inv, ← hlog_s]
          ring
        have hexp_eq : (s⁻¹) ^ (k - 1) = Real.exp (((k : ℝ) - 1) / 2 * (-Real.log Φ)) := by
          rw [← hlog_pow, Real.exp_log (pow_pos (inv_pos.mpr hs_pos) (k - 1))]
        have hexp_ge : Real.log (k : ℝ) * (c_q * B / 4) ≤ ((k : ℝ) - 1) / 2 * (-Real.log Φ) := by
          have hk_half : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
          have h1 : (c_q * B / 4) * Real.log (k : ℝ) = ((k : ℝ) / 2) / 2 * (c_q * Δ) := by
            dsimp only [Δ]
            field_simp [ne_of_gt hk_pos]
            ring
          have h2 : ((k : ℝ) / 2) / 2 * (c_q * Δ) ≤ ((k : ℝ) - 1) / 2 * (1 - Φ) :=
            mul_le_mul (by linarith) hgap_lam (by positivity) (by linarith)
          have h3 : ((k : ℝ) - 1) / 2 * (1 - Φ) ≤ ((k : ℝ) - 1) / 2 * (-Real.log Φ) :=
            mul_le_mul_of_nonneg_left hneg_log_ge (by linarith)
          linarith
        rw [Real.rpow_def_of_pos hk_pos, hexp_eq]
        exact Real.exp_le_exp.mpr hexp_ge
      -- Combine all three factors.
      have hpol_i := hpol lam ⟨hlam_ge, hlam_lt⟩ k hk i
      have hcoef_ge1 : 1 ≤ c * c_q * B * Real.log 2 / 2 := by
        have hmul := (div_le_iff₀ (by positivity : 0 < c * c_q * Real.log 2)).mp hB2
        linarith
      have hexp_nonneg : 0 ≤ c_q * B / 4 - 1 - A := by
        have hmul := (div_le_iff₀ hcq_pos).mp hB1
        linarith
      have hrpow_ge1 : 1 ≤ (k : ℝ) ^ (c_q * B / 4 - 1 - A) :=
        Real.one_le_rpow (by linarith) hexp_nonneg
      have hprod_eq :
          (k : ℝ) ^ (c_q * B / 4) * ((c_q * B * Real.log 2 / 2) * (k : ℝ) ^ (-1 : ℝ)) *
              (c * (k : ℝ) ^ (-A)) =
            (c * c_q * B * Real.log 2 / 2) * (k : ℝ) ^ (c_q * B / 4 - 1 - A) := by
        have hr1 : (k : ℝ) ^ (c_q * B / 4) * (k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ (-A) =
            (k : ℝ) ^ (c_q * B / 4 - 1 - A) := by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
          congr 1
        calc (k : ℝ) ^ (c_q * B / 4) * ((c_q * B * Real.log 2 / 2) * (k : ℝ) ^ (-1 : ℝ)) *
                (c * (k : ℝ) ^ (-A))
            = (c * c_q * B * Real.log 2 / 2) *
                ((k : ℝ) ^ (c_q * B / 4) * (k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ (-A)) := by ring
          _ = (c * c_q * B * Real.log 2 / 2) * (k : ℝ) ^ (c_q * B / 4 - 1 - A) := by rw [hr1]
      have h1_le_prod :
          1 ≤ (k : ℝ) ^ (c_q * B / 4) * ((c_q * B * Real.log 2 / 2) * (k : ℝ) ^ (-1 : ℝ)) *
            (c * (k : ℝ) ^ (-A)) := by
        rw [hprod_eq]
        nlinarith
      have hmono1 :
          (k : ℝ) ^ (c_q * B / 4) * ((c_q * B * Real.log 2 / 2) * (k : ℝ) ^ (-1 : ℝ)) ≤
            (s⁻¹) ^ (k - 1) * (s⁻¹ - 1) :=
        mul_le_mul hpow_ge hsinv_sub_ge (by positivity) (pow_nonneg (by linarith [inv_pos.mpr hs_pos]) _)
      have hmono2 :
          (k : ℝ) ^ (c_q * B / 4) * ((c_q * B * Real.log 2 / 2) * (k : ℝ) ^ (-1 : ℝ)) *
              (c * (k : ℝ) ^ (-A)) ≤
            (s⁻¹) ^ (k - 1) * (s⁻¹ - 1) *
              tiltedDensity_q q k k (by omega) (by omega) lam i :=
        mul_le_mul hmono1 hpol_i (by positivity)
          (mul_nonneg (pow_nonneg (by linarith [inv_pos.mpr hs_pos]) _)
            (by linarith [(one_lt_inv₀ hs_pos).mpr hs_lt1]))
      exact (C1_q_le_one hq (by omega) hlam1).trans (h1_le_prod.trans hmono2)
    have hdiff : L - lambdaK_q q k (by omega) hk ≤ B * Real.log (k : ℝ) / (k : ℝ) := by
      dsimp only [lam, Δ] at hlam_le; linarith
    have hbound : B * Real.log (k : ℝ) / (k : ℝ) ≤ M_q * Real.log (k : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB_le_Mq (le_of_lt hlogk_pos)) (le_of_lt hk_pos)
    exact hdiff.trans hbound
  · push Not at hcase
    have hgt1 : 1 < lambdaK_q q k (by omega) hk := one_lt_lambdaK_q hq hq5 hW hk
    have h1 : L - lambdaK_q q k (by omega) hk < L - 1 := by linarith
    have h2 : L - 1 = (L - lam0) * ((L - 1) / (L - lam0)) := by
      field_simp [ne_of_gt hL_sub_pos]
    have h3 : (L - lam0) * ((L - 1) / (L - lam0)) < Δ * ((L - 1) / (L - lam0)) :=
      mul_lt_mul_of_pos_right hcase (by positivity)
    have h4 : Δ * ((L - 1) / (L - lam0)) = M_q * Real.log (k : ℝ) / (k : ℝ) := by
      dsimp only [Δ, M_q]; ring
    linarith

/-! ## Pillar 2 — Section 1: Universal 1-Step Triangle Operator Barrier -/

lemma orderOf_two_lt_of_odd {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    orderOf (2 : ZMod q) < q := by
  have : NeZero q := neZero_of_one_le (by omega)
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu_val : (u : ZMod q) = 2 := by simp [u]
  have hord_eq : orderOf (2 : ZMod q) = orderOf u := by
    rw [← hu_val, orderOf_units]
  have hdvd : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
  have hcard : Fintype.card (ZMod q)ˣ = Nat.totient q := ZMod.card_units_eq_totient q
  rw [hcard] at hdvd
  have hle : orderOf u ≤ Nat.totient q := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd
  have hlt : Nat.totient q < q := Nat.totient_lt q (by omega)
  omega

/-- Pure algebraic identity underlying the universal 1-step triangle barrier:
for every `d ≥ 2` and `t ∈ (0, 1)`, `(1 + t) * (1 - t^d) < d * (1 - t) * (1 + t^d)`. -/
private lemma one_step_poly_ineq {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 + t) * (1 - t ^ d) < (d : ℝ) * (1 - t) * (1 + t ^ d) := by
  have hgeom : (1 - t) * ∑ j ∈ Finset.range d, t ^ j = 1 - t ^ d := by
    have h := geom_sum_mul_neg t d
    linarith
  have hreflect : ∑ j ∈ Finset.range d, t ^ (j + 1) = ∑ j ∈ Finset.range d, t ^ (d - j) := by
    refine Finset.sum_bij' (fun j _ => d - 1 - j) (fun j _ => d - 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro j hj; rw [Finset.mem_range] at hj; omega
    · intro j hj; rw [Finset.mem_range] at hj; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      congr 1
      omega
  have hdiff :
      (d : ℝ) * (1 + t ^ d) - (1 + t) * ∑ j ∈ Finset.range d, t ^ j =
        ∑ j ∈ Finset.range d, (1 - t ^ j) * (1 - t ^ (d - j)) := by
    have h1 : (1 + t) * ∑ j ∈ Finset.range d, t ^ j =
        (∑ j ∈ Finset.range d, t ^ j) + ∑ j ∈ Finset.range d, t ^ (j + 1) := by
      rw [add_mul, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    have h2 : (d : ℝ) * (1 + t ^ d) = ∑ _j ∈ Finset.range d, (1 + t ^ d) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, hreflect, h2]
    have h3 : (∑ _j ∈ Finset.range d, (1 + t ^ d)) -
        ((∑ j ∈ Finset.range d, t ^ j) + ∑ j ∈ Finset.range d, t ^ (d - j)) =
        ∑ j ∈ Finset.range d, (1 + t ^ d - t ^ j - t ^ (d - j)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h3]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < d := Finset.mem_range.mp hj
    have hpow : t ^ j * t ^ (d - j) = t ^ d := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjlt)]
    linarith [show (1 - t ^ j) * (1 - t ^ (d - j)) = 1 - t ^ j - t ^ (d - j) + t ^ j * t ^ (d - j) by ring]
  have hsum_pos : 0 < ∑ j ∈ Finset.range d, (1 - t ^ j) * (1 - t ^ (d - j)) := by
    have hnonneg : ∀ j ∈ Finset.range d, 0 ≤ (1 - t ^ j) * (1 - t ^ (d - j)) := fun j _ =>
      mul_nonneg (by linarith [pow_le_one₀ (le_of_lt ht0) (le_of_lt ht1) (n := j)])
        (by linarith [pow_le_one₀ (le_of_lt ht0) (le_of_lt ht1) (n := d - j)])
    have hmem1 : 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    have hterm1 : 0 < (1 - t ^ 1) * (1 - t ^ (d - 1)) := by
      have hp1 : t ^ (d - 1) < 1 := pow_lt_one₀ (le_of_lt ht0) ht1 (by omega)
      rw [pow_one]
      exact mul_pos (by linarith) (by linarith)
    exact lt_of_lt_of_le hterm1 (Finset.single_le_sum hnonneg hmem1)
  have hstrict : (1 + t) * ∑ j ∈ Finset.range d, t ^ j < (d : ℝ) * (1 + t ^ d) := by linarith
  have hmul := mul_lt_mul_of_pos_left hstrict (by linarith : 0 < 1 - t)
  calc (1 + t) * (1 - t ^ d)
      = (1 - t) * ((1 + t) * ∑ j ∈ Finset.range d, t ^ j) := by rw [← hgeom]; ring
    _ < (1 - t) * ((d : ℝ) * (1 + t ^ d)) := hmul
    _ = (d : ℝ) * (1 - t) * (1 + t ^ d) := by ring

/-- **Universal 1-Step Operator Barrier (`one_step_triangle_barrier_all_rho`)**:
For every odd `q ≥ 3` (prime or composite, with `d = ord_q(2)`) and every tilt `ρ ∈ (0, 1)`,
`1 < q / d < α_2(q, ρ) * (1 + (1 - ρ)^d) / (1 - (1 - ρ)^d)`.
Hence the 1-step `d_q`-orthogonality triangle bound can NEVER drop below `1` for any odd `q ≥ 3`
and any tilt `ρ ∈ (0, 1)`. -/
theorem one_step_triangle_barrier_all_rho {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    1 < (q : ℝ) / (orderOf (2 : ZMod q) : ℝ) ∧
      (q : ℝ) / (orderOf (2 : ZMod q) : ℝ) <
        alpha2 (q : ℝ) ρ *
          ((1 + (1 - ρ) ^ orderOf (2 : ZMod q)) / (1 - (1 - ρ) ^ orderOf (2 : ZMod q))) := by
  set d : ℕ := orderOf (2 : ZMod q)
  have hd2 : 2 ≤ d := two_le_orderOf_two hq hq3
  have hd_lt_q : d < q := orderOf_two_lt_of_odd hq hq3
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  constructor
  · rw [one_lt_div hd_pos]
    exact_mod_cast hd_lt_q
  · set t : ℝ := 1 - ρ
    have ht0 : 0 < t := by dsimp only [t]; linarith [hρ.2]
    have ht1 : t < 1 := by dsimp only [t]; linarith [hρ.1]
    have htd_lt1 : t ^ d < 1 := pow_lt_one₀ (le_of_lt ht0) ht1 (by omega)
    have hpoly := one_step_poly_ineq hd2 ht0 ht1
    unfold alpha2
    have hρ_eq : ρ = 1 - t := by dsimp only [t]; ring
    have h2mρ : 2 - ρ = 1 + t := by dsimp only [t]; ring
    rw [h2mρ, hρ_eq]
    change (q : ℝ) / (d : ℝ) <
      (q : ℝ) * (1 - t) / (1 + t) * ((1 + t ^ d) / (1 - t ^ d))
    have hden1 : 0 < 1 + t := by linarith
    have hden2 : 0 < 1 - t ^ d := by linarith
    have hrhs_eq : (q : ℝ) * (1 - t) / (1 + t) * ((1 + t ^ d) / (1 - t ^ d)) =
        (q : ℝ) * ((1 - t) * (1 + t ^ d)) / ((1 + t) * (1 - t ^ d)) := by
      rw [div_mul_div_comm]; ring
    rw [hrhs_eq, div_lt_div_iff₀ hd_pos (mul_pos hden1 hden2)]
    have hmul := mul_lt_mul_of_pos_left hpoly hq_pos
    linarith

/-! ## Pillar 2 — Section 2: Tilted Fourier Transform, Functional Equation, and 2-Step Orthogonality -/

/-- Finite-level tilted Fourier transform `φ_r^{(q, ρ)}(a)` on `ZMod (q^r)`, defined recursively
via its exact Neumann series (matching the Fourier transform of the tilted Syracuse stationary
law for every odd `q ≥ 3` and `ρ ∈ (0, 1)`). -/
def phiTiltedF (q : ℕ) (ρ : ℝ) : (r : ℕ) → ZMod (q ^ r) → ℂ
  | 0, _ => 1
  | m + 1, a =>
    (ρ : ℂ) * ∑' n : ℕ, ((1 - ρ : ℂ) ^ n) *
      (eChar (q ^ (m + 1)) (inv2Mod q (m + 1) * ((inv2Mod q (m + 1)) ^ n * a)) *
        phiTiltedF q ρ m
          (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m))
            (inv2Mod q (m + 1) * ((inv2Mod q (m + 1)) ^ n * a))))

/-- Tilted shell forcing function `h_r^{(q, ρ)}(a) = eChar(a/2) * φ_{r-1}^{(q, ρ)}(proj(a/2))`. -/
def hShellTilted (q : ℕ) (ρ : ℝ) : (r : ℕ) → ZMod (q ^ r) → ℂ
  | 0, _ => 0
  | m + 1, a =>
    eChar (q ^ (m + 1)) (inv2Mod q (m + 1) * a) *
      phiTiltedF q ρ m
        (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m))
          (inv2Mod q (m + 1) * a))

/-- Shifted tilted shell inner product `⟨U^k h_r^{(q, ρ)}, h_r^{(q, ρ)}⟩_{S_r}`. -/
def shellIPTilted (q : ℕ) (ρ : ℝ) (r k : ℕ) : ℂ :=
  ∑ a ∈ shell q r,
    hShellTilted q ρ r ((inv2Mod q r) ^ k * a) * starRingEnd ℂ (hShellTilted q ρ r a)

lemma phiTiltedF_zero (q : ℕ) (ρ : ℝ) (a : ZMod (q ^ 0)) :
    phiTiltedF q ρ 0 a = 1 := rfl

lemma phiTiltedF_succ_eq (q : ℕ) (ρ : ℝ) (m : ℕ) (a : ZMod (q ^ (m + 1))) :
    phiTiltedF q ρ (m + 1) a =
      (ρ : ℂ) * ∑' n : ℕ, ((1 - ρ : ℂ) ^ n) *
        hShellTilted q ρ (m + 1) ((inv2Mod q (m + 1)) ^ n * a) := rfl

lemma hShellTilted_succ (q : ℕ) (ρ : ℝ) (m : ℕ) (a : ZMod (q ^ (m + 1))) :
    hShellTilted q ρ (m + 1) a =
      eChar (q ^ (m + 1)) (inv2Mod q (m + 1) * a) *
        phiTiltedF q ρ m
          (ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m))
            (inv2Mod q (m + 1) * a)) := rfl

lemma norm_phiTiltedF_le_one (q : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ (r : ℕ) (a : ZMod (q ^ r)), ‖phiTiltedF q ρ r a‖ ≤ 1
  | 0, _ => by simp [phiTiltedF]
  | m + 1, a => by
    have ih := norm_phiTiltedF_le_one q hρ m
    have hh : ∀ b : ZMod (q ^ (m + 1)), ‖hShellTilted q ρ (m + 1) b‖ ≤ 1 := fun b => by
      unfold hShellTilted
      rw [norm_mul, norm_eChar, one_mul]
      exact ih _
    have h1mρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
    have h1mρ_lt1 : 1 - ρ < 1 := by linarith [hρ.1]
    have hnorm_1mρ : ‖(1 - ρ : ℂ)‖ = 1 - ρ := by
      have : (1 - ρ : ℂ) = ((1 - ρ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1mρ_pos]
    have hterm_le : ∀ n : ℕ,
        ‖((1 - ρ : ℂ) ^ n) * hShellTilted q ρ (m + 1) ((inv2Mod q (m + 1)) ^ n * a)‖ ≤
          (1 - ρ) ^ n := fun n => by
      rw [norm_mul, norm_pow, hnorm_1mρ]
      calc (1 - ρ) ^ n * ‖hShellTilted q ρ (m + 1) ((inv2Mod q (m + 1)) ^ n * a)‖
          ≤ (1 - ρ) ^ n * 1 := mul_le_mul_of_nonneg_left (hh _) (pow_nonneg (le_of_lt h1mρ_pos) n)
        _ = (1 - ρ) ^ n := mul_one _
    have hgeom : Summable (fun n : ℕ => (1 - ρ) ^ n) :=
      summable_geometric_of_lt_one (le_of_lt h1mρ_pos) h1mρ_lt1
    have hsum_norm :
        Summable (fun n : ℕ =>
          ‖((1 - ρ : ℂ) ^ n) * hShellTilted q ρ (m + 1) ((inv2Mod q (m + 1)) ^ n * a)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom
    rw [phiTiltedF_succ_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1]
    have htsum_le :
        ‖∑' n : ℕ, ((1 - ρ : ℂ) ^ n) *
            hShellTilted q ρ (m + 1) ((inv2Mod q (m + 1)) ^ n * a)‖ ≤
          ∑' n : ℕ, (1 - ρ) ^ n :=
      (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_le hgeom)
    have hgeom_val : (∑' n : ℕ, (1 - ρ) ^ n) = ρ⁻¹ := by
      rw [tsum_geometric_of_lt_one (le_of_lt h1mρ_pos) h1mρ_lt1]
      congr 1; ring
    rw [hgeom_val] at htsum_le
    calc ρ * ‖∑' n : ℕ, ((1 - ρ : ℂ) ^ n) *
            hShellTilted q ρ (m + 1) ((inv2Mod q (m + 1)) ^ n * a)‖
        ≤ ρ * ρ⁻¹ := mul_le_mul_of_nonneg_left htsum_le (le_of_lt hρ.1)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hρ.1)

lemma norm_hShellTilted_le_one (q : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ (r : ℕ) (a : ZMod (q ^ r)), ‖hShellTilted q ρ r a‖ ≤ 1
  | 0, _ => by simp [hShellTilted]
  | m + 1, a => by
    unfold hShellTilted
    rw [norm_mul, norm_eChar, one_mul]
    exact norm_phiTiltedF_le_one q hρ m _

lemma summable_norm_neumann_hShellTilted (q : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (r : ℕ) (a : ZMod (q ^ r)) :
    Summable (fun n : ℕ =>
      ‖((1 - ρ : ℂ) ^ n) * hShellTilted q ρ r ((inv2Mod q r) ^ n * a)‖) := by
  have h1mρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
  have h1mρ_lt1 : 1 - ρ < 1 := by linarith [hρ.1]
  have hnorm_1mρ : ‖(1 - ρ : ℂ)‖ = 1 - ρ := by
    have : (1 - ρ : ℂ) = ((1 - ρ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1mρ_pos]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (le_of_lt h1mρ_pos) h1mρ_lt1)
  rw [norm_mul, norm_pow, hnorm_1mρ]
  calc (1 - ρ) ^ n * ‖hShellTilted q ρ r ((inv2Mod q r) ^ n * a)‖
      ≤ (1 - ρ) ^ n * 1 :=
        mul_le_mul_of_nonneg_left (norm_hShellTilted_le_one q hρ r _)
          (pow_nonneg (le_of_lt h1mρ_pos) n)
    _ = (1 - ρ) ^ n := mul_one _

/-- Exact tilted Neumann `HasSum` expansion of `phiTiltedF` for `r ≥ 1` and `ρ ∈ (0, 1)`. -/
theorem phiTiltedF_hasSum (q : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℕ} (hr : 1 ≤ r) (a : ZMod (q ^ r)) :
    HasSum
      (fun n : ℕ => (ρ : ℂ) * (((1 - ρ : ℂ) ^ n) *
        hShellTilted q ρ r ((inv2Mod q r) ^ n * a)))
      (phiTiltedF q ρ r a) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [phiTiltedF_succ_eq]
  exact ((summable_norm_neumann_hShellTilted q hρ (m + 1) a).of_norm).hasSum.mul_left (ρ : ℂ)

/-- Exact tilted Neumann `tsum` expansion of `phiTiltedF` for `r ≥ 1` and `ρ ∈ (0, 1)`. -/
theorem phiTiltedF_neumann_eq (q : ℕ) {ρ : ℝ} (_hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℕ} (hr : 1 ≤ r) (a : ZMod (q ^ r)) :
    phiTiltedF q ρ r a =
      (ρ : ℂ) * ∑' n : ℕ, ((1 - ρ : ℂ) ^ n) *
        hShellTilted q ρ r ((inv2Mod q r) ^ n * a) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rfl

/-- **Exact tilted Fourier functional equation**:
`φ_r^{(q, ρ)}(a) - (1 - ρ) φ_r^{(q, ρ)}(inv2 * a) = ρ * h_r^{(q, ρ)}(a)` for `r ≥ 1`, `ρ ∈ (0, 1)`. -/
theorem phiTiltedF_functional_eq (q : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℕ} (hr : 1 ≤ r) (a : ZMod (q ^ r)) :
    phiTiltedF q ρ r a - (1 - ρ : ℂ) * phiTiltedF q ρ r (inv2Mod q r * a) =
      (ρ : ℂ) * hShellTilted q ρ r a := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hs : Summable (fun n : ℕ =>
      ((1 - ρ : ℂ) ^ n) * hShellTilted q ρ (m + 1) ((inv2Mod q (m + 1)) ^ n * a)) :=
    (summable_norm_neumann_hShellTilted q hρ (m + 1) a).of_norm
  rw [phiTiltedF_succ_eq, phiTiltedF_succ_eq, hs.tsum_eq_zero_add]
  simp only [pow_zero, one_mul]
  have hshift :
      (∑' n : ℕ, ((1 - ρ : ℂ) ^ (n + 1)) *
          hShellTilted q ρ (m + 1) ((inv2Mod q (m + 1)) ^ (n + 1) * a)) =
        (1 - ρ : ℂ) * ∑' n : ℕ, ((1 - ρ : ℂ) ^ n) *
          hShellTilted q ρ (m + 1) ((inv2Mod q (m + 1)) ^ n * (inv2Mod q (m + 1) * a)) := by
    rw [← tsum_mul_left]
    congr 1
    funext n
    have h1 : (1 - ρ : ℂ) ^ (n + 1) = (1 - ρ : ℂ) * (1 - ρ : ℂ) ^ n := pow_succ' _ n
    have h2 : (inv2Mod q (m + 1)) ^ (n + 1) * a =
        (inv2Mod q (m + 1)) ^ n * (inv2Mod q (m + 1) * a) := by
      rw [pow_succ (inv2Mod q (m + 1)) n, mul_assoc]
    rw [h1, h2]
    ring
  rw [hshift]
  ring

/-! ### Exact consistency bridge between `phiTiltedF` and `H015PrimeKLHierarchy.piTilted` -/

private lemma functional_eq_unique {q r : ℕ} [NeZero (q ^ r)] {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {f1 f2 g : ZMod (q ^ r) → ℂ}
    (h1 : ∀ a, f1 a - (1 - ρ : ℂ) * f1 (inv2Mod q r * a) = g a)
    (h2 : ∀ a, f2 a - (1 - ρ : ℂ) * f2 (inv2Mod q r * a) = g a) :
    ∀ a, f1 a = f2 a := by
  let d : ZMod (q ^ r) → ℂ := fun a => f1 a - f2 a
  have hd : ∀ a, d a = (1 - ρ : ℂ) * d (inv2Mod q r * a) := fun a => by
    dsimp only [d]
    have ha1 := h1 a
    have ha2 := h2 a
    linear_combination ha1 - ha2
  have hiter : ∀ N a, d a = (1 - ρ : ℂ) ^ N * d ((inv2Mod q r) ^ N * a) := by
    intro N
    induction N with
    | zero => intro a; simp
    | succ N ih =>
      intro a
      rw [ih a, hd ((inv2Mod q r) ^ N * a)]
      have hp : inv2Mod q r * ((inv2Mod q r) ^ N * a) = (inv2Mod q r) ^ (N + 1) * a := by
        rw [pow_succ']; ring
      rw [hp, pow_succ]
      ring
  set M : ℝ := ∑ x : ZMod (q ^ r), ‖d x‖
  have hbd : ∀ x, ‖d x‖ ≤ M := fun x =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)
  have h1mρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
  have h1mρ_lt1 : 1 - ρ < 1 := by linarith [hρ.1]
  have hnorm_1mρ : ‖(1 - ρ : ℂ)‖ = 1 - ρ := by
    have : (1 - ρ : ℂ) = ((1 - ρ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1mρ_pos]
  intro a
  have hda0 : d a = 0 := by
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    have htend : Tendsto (fun N : ℕ => (1 - ρ) ^ N * M) atTop (𝓝 (0 * M)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt h1mρ_pos) h1mρ_lt1).mul_const M
    rw [zero_mul] at htend
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
    rw [hiter N a, norm_mul, norm_pow, hnorm_1mρ]
    exact mul_le_mul_of_nonneg_left (hbd _) (pow_nonneg (le_of_lt h1mρ_pos) N)
  exact sub_eq_zero.mp hda0

private lemma piTilted_transfer_eq_one {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (y : Fin (q ^ 1)) :
    piTilted q (by omega) ρ 1 (le_refl 1) y =
      (1 - ρ) * piTilted q (by omega) ρ 1 (le_refl 1)
          ⟨(2 * y.val) % q ^ 1, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ +
        if (2 * y.val) % q = 1 then ρ else 0 := by
  have hdq_pos : 0 < dq q := dq_pos hq (by omega)
  have hrho0 : ∀ i : Fin (q ^ (1 - 1)),
      rhoTilted q (by omega) ρ 1 (le_refl 1) i = ρ / (1 - (1 - ρ) ^ dq q) := fun _ => rfl
  rcases one_sub_rho_pow_dq_mem_Ioo hq (by omega) hρ0 hρ1 with ⟨_, hr1⟩
  have hden_ne : 1 - (1 - ρ) ^ dq q ≠ 0 := by linarith
  have hmod1 : (2 * y.val) % q ^ 1 = (2 * y.val) % q := by simp
  cases hcos : cosetExpQ q y.val with
  | none =>
    have hnot1 : (2 * y.val) % q ≠ 1 := by
      have hnone := (cosetExpQ_eq_none_iff q y.val).mp hcos
      simpa using hnone ⟨0, hdq_pos⟩
    have hcos2 : cosetExpQ q ((2 * y.val) % q ^ 1) = none := by
      rw [hmod1, cosetExpQ_mod, cosetExpQ_eq_none_iff]
      intro e he
      have hnone := (cosetExpQ_eq_none_iff q y.val).mp hcos
      by_cases hlt : e.val + 1 < dq q
      · apply hnone ⟨e.val + 1, hlt⟩
        have : 2 ^ (e.val + 1 + 1) * y.val = 2 ^ (e.val + 1) * (2 * y.val) := by
          rw [pow_succ]; ring
        rwa [this]
      · have heq : e.val + 1 = dq q := by omega
        apply hnone ⟨0, hdq_pos⟩
        have h1 : (2 ^ dq q * (2 * y.val)) % q = (2 * y.val) % q := by
          rw [Nat.mul_mod, two_pow_dq_mod hq (by omega), one_mul, Nat.mod_mod]
        rw [heq] at he
        simpa [h1] using he
    unfold piTilted
    dsimp only
    rw [hcos, hcos2]
    simp [hnot1]
  | some e =>
    by_cases he0 : e.val = 0
    · have h2y1 : (2 * y.val) % q = 1 := by
        have h := (cosetExpQ_eq_some_iff hq (by omega) y.val e).mp hcos
        simpa [he0] using h
      let eLast : Fin (dq q) := ⟨dq q - 1, by omega⟩
      have hcos2 : cosetExpQ q ((2 * y.val) % q ^ 1) = some eLast := by
        rw [hmod1, cosetExpQ_mod, cosetExpQ_eq_some_iff hq (by omega)]
        have hexp : eLast.val + 1 = dq q := by dsimp only [eLast]; omega
        rw [hexp, Nat.mul_mod, two_pow_dq_mod hq (by omega), one_mul, Nat.mod_mod]
        exact h2y1
      unfold piTilted
      dsimp only
      rw [hcos, hcos2]
      simp only [h2y1, ↓reduceIte, he0, pow_zero, one_mul, hrho0]
      dsimp only [eLast]
      have hpow_dq : (1 - ρ) * (1 - ρ) ^ (dq q - 1) = (1 - ρ) ^ dq q := by
        have h1 : dq q = (dq q - 1) + 1 := by omega
        conv_rhs => rw [h1, pow_succ']
      field_simp [hden_ne]
      linarith [hpow_dq]
    · have hnot1 : (2 * y.val) % q ≠ 1 := by
        intro h1
        have h0 : cosetExpQ q y.val = some ⟨0, hdq_pos⟩ :=
          (cosetExpQ_eq_some_iff hq (by omega) y.val ⟨0, hdq_pos⟩).mpr (by simpa using h1)
        rw [hcos] at h0
        exact he0 (congrArg Fin.val (Option.some.inj h0))
      let ePrev : Fin (dq q) := ⟨e.val - 1, by omega⟩
      have hcos2 : cosetExpQ q ((2 * y.val) % q ^ 1) = some ePrev := by
        rw [hmod1, cosetExpQ_mod, cosetExpQ_eq_some_iff hq (by omega)]
        have h := (cosetExpQ_eq_some_iff hq (by omega) y.val e).mp hcos
        have heq : 2 ^ (ePrev.val + 1) * (2 * y.val) = 2 ^ (e.val + 1) * y.val := by
          have h1 : ePrev.val + 1 = e.val := by dsimp only [ePrev]; omega
          rw [h1, pow_succ 2 e.val]
          ring
        rwa [heq]
      unfold piTilted
      dsimp only
      rw [hcos, hcos2]
      simp only [hnot1, ↓reduceIte, add_zero, hrho0]
      dsimp only [ePrev]
      have hpow_e : (1 - ρ) ^ e.val = (1 - ρ) * (1 - ρ) ^ (e.val - 1) := by
        have h1 : e.val = (e.val - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ']
      rw [hpow_e]
      ring

private def finEquivZMod (M : ℕ) [NeZero M] : Fin M ≃ ZMod M where
  toFun y := (y.val : ZMod M)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv y := Fin.ext (ZMod.val_natCast_of_lt y.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private lemma zmod_two_mul_val {M : ℕ} [NeZero M] (z : ZMod M) :
    ((2 : ZMod M) * z).val = (2 * z.val) % M := by
  have h : (2 : ZMod M) * z = ((2 * z.val : ℕ) : ZMod M) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast]

private lemma phiTiltedF_eq_fourier_piTilted_one {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (a : ZMod (q ^ 1)) :
    phiTiltedF q ρ 1 a =
      ∑ y : Fin (q ^ 1), (piTilted q (by omega) ρ 1 (le_refl 1) y : ℂ) *
        eChar (q ^ 1) (a * (y.val : ZMod (q ^ 1))) := by
  have hodd : Odd q := prime_odd_of_three_le hq (by omega)
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ 1) := neZero_pow_of_one_le (by omega) 1
  let P : Fin (q ^ 1) → ℝ := piTilted q (by omega) ρ 1 (le_refl 1)
  let F : ZMod (q ^ 1) → ℂ := fun b =>
    ∑ y : Fin (q ^ 1), (P y : ℂ) * eChar (q ^ 1) (b * (y.val : ZMod (q ^ 1)))
  change phiTiltedF q ρ 1 a = F a
  refine functional_eq_unique hρ
    (fun b => phiTiltedF_functional_eq q hρ (le_refl 1) b) (fun b => ?_) a
  let mul2 : ZMod (q ^ 1) ≃ ZMod (q ^ 1) :=
    { toFun := fun z => 2 * z
      invFun := fun z => inv2Mod q 1 * z
      left_inv := fun z => by dsimp only; rw [← mul_assoc, inv2Mod_mul_two hodd 1, one_mul]
      right_inv := fun z => by dsimp only; rw [← mul_assoc, two_mul_inv2Mod hodd 1, one_mul] }
  have hmul2 : ∀ z : ZMod (q ^ 1), mul2 z = 2 * z := fun _ => rfl
  have hF_reidx : ∀ c : ZMod (q ^ 1),
      F c = ∑ z : ZMod (q ^ 1), (P ⟨z.val, ZMod.val_lt z⟩ : ℂ) * eChar (q ^ 1) (c * z) := fun c => by
    dsimp only [F]
    refine Fintype.sum_equiv (finEquivZMod (q ^ 1)) _ _ fun y => ?_
    have hval : (finEquivZMod (q ^ 1) y).val = y.val := ZMod.val_natCast_of_lt y.isLt
    have hfin : (⟨(finEquivZMod (q ^ 1) y).val, ZMod.val_lt _⟩ : Fin (q ^ 1)) = y := Fin.ext hval
    rw [hfin]
    rfl
  set b_half : ZMod (q ^ 1) := inv2Mod q 1 * b
  have hbz : ∀ z : ZMod (q ^ 1), b * z = b_half * (2 * z) := fun z => by
    dsimp only [b_half]
    calc b * z = b * ((inv2Mod q 1 * 2) * z) := by rw [inv2Mod_mul_two hodd 1, one_mul]
      _ = inv2Mod q 1 * b * (2 * z) := by ring
  have hpart1 :
      ∑ z : ZMod (q ^ 1),
          (1 - ρ : ℂ) * ((P ⟨z.val, ZMod.val_lt z⟩ : ℂ) * eChar (q ^ 1) (b_half * z)) =
      ∑ z : ZMod (q ^ 1),
          (1 - ρ : ℂ) *
            ((P ⟨(2 * z.val) % q ^ 1, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ : ℂ) *
              eChar (q ^ 1) (b * z)) := by
    refine (Fintype.sum_equiv mul2
      (fun z => (1 - ρ : ℂ) *
        ((P ⟨(2 * z.val) % q ^ 1, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ : ℂ) * eChar (q ^ 1) (b * z)))
      (fun w => (1 - ρ : ℂ) * ((P ⟨w.val, ZMod.val_lt w⟩ : ℂ) * eChar (q ^ 1) (b_half * w)))
      fun z => ?_).symm
    have hfin :
        (⟨(2 * z.val) % q ^ 1, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ : Fin (q ^ 1)) =
        ⟨(2 * z).val, ZMod.val_lt (2 * z)⟩ := Fin.ext (zmod_two_mul_val z).symm
    simp only [hmul2]
    rw [hfin, hbz z]
  have hF_split :
      F b = (1 - ρ : ℂ) * F b_half +
        (ρ : ℂ) * ∑ z : ZMod (q ^ 1),
          (if (2 * z.val) % q = 1 then eChar (q ^ 1) (b * z) else 0) := by
    rw [hF_reidx b, hF_reidx b_half, Finset.mul_sum, Finset.mul_sum, hpart1,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have ht : P ⟨z.val, ZMod.val_lt z⟩ =
        (1 - ρ) * P ⟨(2 * z.val) % q ^ 1, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ +
          if (2 * z.val) % q = 1 then ρ else 0 :=
      piTilted_transfer_eq_one hq hq5 hρ.1 hρ.2 ⟨z.val, ZMod.val_lt z⟩
    rw [ht]
    by_cases hm : (2 * z.val) % q = 1
    · simp only [hm, ↓reduceIte]; push_cast; ring
    · simp only [hm, ↓reduceIte, add_zero, mul_zero]; push_cast; ring
  have hsum1 :
      ∑ z : ZMod (q ^ 1), (if (2 * z.val) % q = 1 then eChar (q ^ 1) (b * z) else 0) =
        eChar (q ^ 1) b_half := by
    have hreidx :
        ∑ z : ZMod (q ^ 1), (if (2 * z.val) % q = 1 then eChar (q ^ 1) (b * z) else 0) =
        ∑ w : ZMod (q ^ 1), (if w.val % q = 1 then eChar (q ^ 1) (b_half * w) else 0) := by
      refine Fintype.sum_equiv mul2
        (fun z => if (2 * z.val) % q = 1 then eChar (q ^ 1) (b * z) else 0)
        (fun w => if w.val % q = 1 then eChar (q ^ 1) (b_half * w) else 0) fun z => ?_
      simp only [hmul2]
      have hmod : (2 * z).val % q = (2 * z.val) % q := by
        rw [zmod_two_mul_val z, Nat.mod_mod_of_dvd _ (dvd_pow_of_pos q (le_refl 1))]
      rw [hmod, hbz z]
    rw [hreidx, Finset.sum_eq_single (1 : ZMod (q ^ 1))]
    · have h1v : (1 : ZMod (q ^ 1)).val % q = 1 := by
        rw [ZMod.val_one_eq_one_mod, pow_one, Nat.mod_eq_of_lt (by omega : 1 < q),
          Nat.mod_eq_of_lt (by omega : 1 < q)]
      simp [h1v]
    · intro w _ hw1
      have hne : w.val % q ≠ 1 := by
        intro h1
        have hwlt : w.val < q := by simpa [pow_one] using ZMod.val_lt w
        rw [Nat.mod_eq_of_lt hwlt] at h1
        apply hw1
        have : w = ((w.val : ℕ) : ZMod (q ^ 1)) := (ZMod.natCast_zmod_val w).symm
        rw [this, h1, Nat.cast_one]
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hF_split, hsum1, hShellTilted_succ, phiTiltedF_zero]
  dsimp only [b_half]
  ring

private lemma phiTiltedF_eq_fourier_piTilted_step {q k : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 1 ≤ k)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (ih : ∀ a : ZMod (q ^ k),
      phiTiltedF q ρ k a =
        ∑ y : Fin (q ^ k), (piTilted q (by omega) ρ k hk y : ℂ) *
          eChar (q ^ k) (a * (y.val : ZMod (q ^ k))))
    (a : ZMod (q ^ (k + 1))) :
    phiTiltedF q ρ (k + 1) a =
      ∑ y : Fin (q ^ (k + 1)), (piTilted q (by omega) ρ (k + 1) (by omega) y : ℂ) *
        eChar (q ^ (k + 1)) (a * (y.val : ZMod (q ^ (k + 1)))) := by
  have hodd : Odd q := prime_odd_of_three_le hq (by omega)
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ k) := neZero_pow_of_one_le (by omega) k
  have : NeZero (q ^ (k + 1)) := neZero_pow_of_one_le (by omega) (k + 1)
  let P : Fin (q ^ (k + 1)) → ℝ := piTilted q (by omega) ρ (k + 1) (by omega)
  let Pprev : Fin (q ^ k) → ℝ := piTilted q (by omega) ρ k hk
  let F : ZMod (q ^ (k + 1)) → ℂ := fun b =>
    ∑ y : Fin (q ^ (k + 1)), (P y : ℂ) * eChar (q ^ (k + 1)) (b * (y.val : ZMod (q ^ (k + 1))))
  change phiTiltedF q ρ (k + 1) a = F a
  refine functional_eq_unique hρ
    (fun b => phiTiltedF_functional_eq q hρ (by omega) b) (fun b => ?_) a
  let mul2 : ZMod (q ^ (k + 1)) ≃ ZMod (q ^ (k + 1)) :=
    { toFun := fun z => 2 * z
      invFun := fun z => inv2Mod q (k + 1) * z
      left_inv := fun z => by dsimp only; rw [← mul_assoc, inv2Mod_mul_two hodd (k + 1), one_mul]
      right_inv := fun z => by dsimp only; rw [← mul_assoc, two_mul_inv2Mod hodd (k + 1), one_mul] }
  have hmul2 : ∀ z : ZMod (q ^ (k + 1)), mul2 z = 2 * z := fun _ => rfl
  have hF_reidx : ∀ c : ZMod (q ^ (k + 1)),
      F c = ∑ z : ZMod (q ^ (k + 1)), (P ⟨z.val, ZMod.val_lt z⟩ : ℂ) * eChar (q ^ (k + 1)) (c * z) :=
    fun c => by
      dsimp only [F]
      refine Fintype.sum_equiv (finEquivZMod (q ^ (k + 1))) _ _ fun y => ?_
      have hval : (finEquivZMod (q ^ (k + 1)) y).val = y.val := ZMod.val_natCast_of_lt y.isLt
      have hfin : (⟨(finEquivZMod (q ^ (k + 1)) y).val, ZMod.val_lt _⟩ : Fin (q ^ (k + 1))) = y :=
        Fin.ext hval
      rw [hfin]
      rfl
  set b_half : ZMod (q ^ (k + 1)) := inv2Mod q (k + 1) * b
  have hbz : ∀ z : ZMod (q ^ (k + 1)), b * z = b_half * (2 * z) := fun z => by
    dsimp only [b_half]
    calc b * z = b * ((inv2Mod q (k + 1) * 2) * z) := by
          rw [inv2Mod_mul_two hodd (k + 1), one_mul]
      _ = inv2Mod q (k + 1) * b * (2 * z) := by ring
  have hpart1 :
      ∑ z : ZMod (q ^ (k + 1)),
          (1 - ρ : ℂ) * ((P ⟨z.val, ZMod.val_lt z⟩ : ℂ) * eChar (q ^ (k + 1)) (b_half * z)) =
      ∑ z : ZMod (q ^ (k + 1)),
          (1 - ρ : ℂ) *
            ((P ⟨(2 * z.val) % q ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ : ℂ) *
              eChar (q ^ (k + 1)) (b * z)) := by
    refine (Fintype.sum_equiv mul2
      (fun z => (1 - ρ : ℂ) *
        ((P ⟨(2 * z.val) % q ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ : ℂ) *
          eChar (q ^ (k + 1)) (b * z)))
      (fun w => (1 - ρ : ℂ) * ((P ⟨w.val, ZMod.val_lt w⟩ : ℂ) * eChar (q ^ (k + 1)) (b_half * w)))
      fun z => ?_).symm
    have hfin :
        (⟨(2 * z.val) % q ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ : Fin (q ^ (k + 1))) =
        ⟨(2 * z).val, ZMod.val_lt (2 * z)⟩ := Fin.ext (zmod_two_mul_val z).symm
    simp only [hmul2]
    rw [hfin, hbz z]
  have hF_split :
      F b = (1 - ρ : ℂ) * F b_half +
        (ρ : ℂ) * ∑ z : ZMod (q ^ (k + 1)),
          (if (2 * z.val) % q = 1 then
            (Pprev ⟨(((2 * z.val) % q ^ (k + 1)) - 1) / q,
                div_q_lt_pow_pred hq.pos (by omega)
                  (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.pow_pos hq.pos)))⟩ : ℂ) *
              eChar (q ^ (k + 1)) (b * z)
          else 0) := by
    rw [hF_reidx b, hF_reidx b_half, Finset.mul_sum, Finset.mul_sum, hpart1,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have ht : P ⟨z.val, ZMod.val_lt z⟩ =
        (1 - ρ) * P ⟨(2 * z.val) % q ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ +
          if (2 * z.val) % q = 1 then
            ρ * Pprev ⟨(((2 * z.val) % q ^ (k + 1)) - 1) / q,
              div_q_lt_pow_pred hq.pos (by omega)
                (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.pow_pos hq.pos)))⟩
          else 0 :=
      piTilted_transfer_eq hq hq5 hW (k := k + 1) (by omega) hρ.1 hρ.2 ⟨z.val, ZMod.val_lt z⟩
    rw [ht]
    by_cases hm : (2 * z.val) % q = 1
    · simp only [hm, ↓reduceIte]; push_cast; ring
    · simp only [hm, ↓reduceIte, add_zero, mul_zero]; push_cast; ring
  have hsum2 :
      ∑ z : ZMod (q ^ (k + 1)),
          (if (2 * z.val) % q = 1 then
            (Pprev ⟨(((2 * z.val) % q ^ (k + 1)) - 1) / q,
                div_q_lt_pow_pred hq.pos (by omega)
                  (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.pow_pos hq.pos)))⟩ : ℂ) *
              eChar (q ^ (k + 1)) (b * z)
          else 0) =
        hShellTilted q ρ (k + 1) b := by
    have hdvd : q ∣ q ^ (k + 1) := dvd_pow_of_pos q (by omega)
    have hreidx :
        ∑ z : ZMod (q ^ (k + 1)),
            (if (2 * z.val) % q = 1 then
              (Pprev ⟨(((2 * z.val) % q ^ (k + 1)) - 1) / q,
                  div_q_lt_pow_pred hq.pos (by omega)
                    (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.pow_pos hq.pos)))⟩ : ℂ) *
                eChar (q ^ (k + 1)) (b * z)
            else 0) =
        ∑ w : ZMod (q ^ (k + 1)),
            (if w.val % q = 1 then
              (Pprev ⟨(w.val - 1) / q,
                  div_q_lt_pow_pred hq.pos (by omega)
                    (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt w))⟩ : ℂ) *
                eChar (q ^ (k + 1)) (b_half * w)
            else 0) := by
      refine Fintype.sum_equiv mul2
        (fun z => if (2 * z.val) % q = 1 then
            (Pprev ⟨(((2 * z.val) % q ^ (k + 1)) - 1) / q,
                div_q_lt_pow_pred hq.pos (by omega)
                  (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.pow_pos hq.pos)))⟩ : ℂ) *
              eChar (q ^ (k + 1)) (b * z)
          else 0)
        (fun w => if w.val % q = 1 then
            (Pprev ⟨(w.val - 1) / q,
                div_q_lt_pow_pred hq.pos (by omega)
                  (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt w))⟩ : ℂ) *
              eChar (q ^ (k + 1)) (b_half * w)
          else 0) fun z => ?_
      simp only [hmul2]
      have h2z := zmod_two_mul_val z
      have hmod : (2 * z).val % q = (2 * z.val) % q := by
        rw [h2z, Nat.mod_mod_of_dvd _ hdvd]
      rw [hmod, hbz z]
      split_ifs with h
      · have hfin :
            (⟨(((2 * z.val) % q ^ (k + 1)) - 1) / q,
                div_q_lt_pow_pred hq.pos (by omega)
                  (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.pow_pos hq.pos)))⟩ :
              Fin (q ^ k)) =
            ⟨((2 * z).val - 1) / q,
                div_q_lt_pow_pred hq.pos (by omega)
                  (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt (2 * z)))⟩ :=
          Fin.ext (by dsimp only; rw [h2z])
        rw [hfin]
      · rfl
    have hq_mul_lt : ∀ y : Fin (q ^ k), q * y.val + 1 < q ^ (k + 1) := fun y => by
      have hpow : q ^ (k + 1) = q * q ^ k := by rw [pow_succ']
      have hle : q * (y.val + 1) ≤ q * q ^ k := Nat.mul_le_mul_left q y.isLt
      have hexp : q * (y.val + 1) = q * y.val + q := by ring
      omega
    rw [hShellTilted_succ, hreidx, ← Finset.sum_filter, ih, Finset.mul_sum]
    refine Finset.sum_bij'
      (fun w _ => (⟨(w.val - 1) / q,
        div_q_lt_pow_pred hq.pos (by omega) (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt w))⟩ :
          Fin (q ^ k)))
      (fun y _ => ((q * y.val + 1 : ℕ) : ZMod (q ^ (k + 1))))
      ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt (hq_mul_lt y), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · intro w hw
      have hmod : w.val % q = 1 := (Finset.mem_filter.mp hw).2
      have hdm := Nat.div_add_mod w.val q
      have hdiv : (w.val - 1) / q = w.val / q := by
        have hsub : w.val - 1 = q * (w.val / q) := by omega
        rw [hsub, Nat.mul_div_right _ hq.pos]
      have heq : q * ((w.val - 1) / q) + 1 = w.val := by rw [hdiv]; omega
      dsimp only
      rw [heq, ZMod.natCast_zmod_val]
    · intro y _
      apply Fin.ext
      dsimp only
      rw [ZMod.val_natCast_of_lt (hq_mul_lt y), Nat.add_sub_cancel,
        Nat.mul_div_right _ hq.pos]
    · intro w hw
      have hmod : w.val % q = 1 := (Finset.mem_filter.mp hw).2
      set y : Fin (q ^ k) := ⟨(w.val - 1) / q,
        div_q_lt_pow_pred hq.pos (by omega) (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt w))⟩
      have hw_eq : w = (q : ZMod (q ^ (k + 1))) * (y.val : ZMod (q ^ (k + 1))) + 1 := by
        have hdm := Nat.div_add_mod w.val q
        have hdiv : (w.val - 1) / q = w.val / q := by
          have hsub : w.val - 1 = q * (w.val / q) := by omega
          rw [hsub, Nat.mul_div_right _ hq.pos]
        have hnat : w.val = q * y.val + 1 := by dsimp only [y]; rw [hdiv]; omega
        conv_lhs => rw [← ZMod.natCast_zmod_val w, hnat]
        push_cast; rfl
      have hec : eChar (q ^ (k + 1)) (b_half * w) =
          eChar (q ^ (k + 1)) b_half *
            eChar (q ^ k)
              (ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q ^ k)) b_half *
                (y.val : ZMod (q ^ k))) := by
        have harg : b_half * w =
            b_half + (q : ZMod (q ^ (k + 1))) * (b_half * (y.val : ZMod (q ^ (k + 1)))) := by
          rw [hw_eq]; ring
        rw [harg, eChar_add, eChar_mul_q, map_mul, map_natCast]
      rw [hec]
      change (Pprev y : ℂ) * _ = _
      dsimp only [b_half]
      ring
  rw [hF_split, hsum2]
  ring

/-- Exact bridge theorem: for every non-Wieferich odd prime `q ≥ 5`, `r ≥ 1`, and `ρ ∈ (0, 1)`,
`phiTiltedF q ρ r` is the exact finite Fourier transform of `H015PrimeKLHierarchy.piTilted`. -/
theorem phiTiltedF_eq_fourier_piTilted {q r : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hr : 1 ≤ r)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (a : ZMod (q ^ r)) :
    phiTiltedF q ρ r a =
      ∑ y : Fin (q ^ r), (piTilted q (by omega) ρ r hr y : ℂ) *
        eChar (q ^ r) (a * (y.val : ZMod (q ^ r))) := by
  induction r, hr using Nat.le_induction with
  | base => exact phiTiltedF_eq_fourier_piTilted_one hq hq5 hρ a
  | succ k hk ih => exact phiTiltedF_eq_fourier_piTilted_step hq hq5 hW hk hρ ih a

/-! ### Step 1 & Step 2 Shell Inner Product Expansion and Fermat-Quotient Orthogonality -/

lemma two_mul_inv_two_zmod {q : ℕ} (hq : Odd q) : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := by
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
  have hu : IsUnit (2 : ZMod q) := by
    have h := (ZMod.isUnit_iff_coprime 2 q).mpr hcop
    simpa using h
  exact ZMod.mul_inv_of_unit 2 hu

lemma castHom_inv2Mod_eq_inv_two {q r : ℕ} (hq : Odd q) (hr : 1 ≤ r) :
    ZMod.castHom (dvd_pow_of_pos q hr) (ZMod q) (inv2Mod q r) = (2 : ZMod q)⁻¹ := by
  have h2 := congrArg (ZMod.castHom (dvd_pow_of_pos q hr) (ZMod q)) (two_mul_inv2Mod hq r)
  simp only [map_mul, map_ofNat, map_one] at h2
  have hinv := two_mul_inv_two_zmod hq
  calc ZMod.castHom (dvd_pow_of_pos q hr) (ZMod q) (inv2Mod q r)
      = ((2 : ZMod q)⁻¹ * (2 : ZMod q)) *
          ZMod.castHom (dvd_pow_of_pos q hr) (ZMod q) (inv2Mod q r) := by
        rw [mul_comm (2 : ZMod q)⁻¹, hinv, one_mul]
    _ = (2 : ZMod q)⁻¹ * ((2 : ZMod q) *
          ZMod.castHom (dvd_pow_of_pos q hr) (ZMod q) (inv2Mod q r)) := by ring
    _ = (2 : ZMod q)⁻¹ := by rw [h2, mul_one]

lemma castHom_inv2Mod_one_eq_inv_two {q : ℕ} (hq : Odd q) :
    ZMod.castHom (dvd_pow_of_pos q (le_refl 1)) (ZMod q) (inv2Mod q 1) = (2 : ZMod q)⁻¹ :=
  castHom_inv2Mod_eq_inv_two hq (le_refl 1)

private lemma inv_two_pow_eq_one_of_ord_dvd {q k : ℕ} (hq : Odd q)
    (hdvd : orderOf (2 : ZMod q) ∣ k) :
    ((2 : ZMod q)⁻¹) ^ k = 1 := by
  have h2k : (2 : ZMod q) ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
  have hprod : (2 : ZMod q) ^ k * ((2 : ZMod q)⁻¹) ^ k = 1 := by
    rw [← mul_pow, two_mul_inv_two_zmod hq, one_pow]
  rwa [h2k, one_mul] at hprod

/-- Generic top-digit splitting of a `shell q (m + 1)` sum into `shell q m × ZMod q`. -/
private lemma sum_shell_succ_split {q : ℕ} [NeZero q] (hq3 : 3 ≤ q) {m : ℕ} (hm : 1 ≤ m)
    (F : ZMod (q ^ (m + 1)) → ℂ) :
    ∑ b ∈ shell q (m + 1), F b =
      ∑ t ∈ shell q m, ∑ j : ZMod q,
        F ((t.val + j.val * q ^ m : ℕ) : ZMod (q ^ (m + 1))) := by
  have : NeZero (q ^ m) := neZero_pow_of_one_le (by omega) m
  have : NeZero (q ^ (m + 1)) := neZero_pow_of_one_le (by omega) (m + 1)
  let cast : ZMod (q ^ (m + 1)) →+* ZMod (q ^ m) :=
    ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m))
  rw [← Finset.sum_product (s := shell q m) (t := (Finset.univ : Finset (ZMod q)))
    (f := fun p : ZMod (q ^ m) × ZMod q =>
      F ((p.1.val + p.2.val * q ^ m : ℕ) : ZMod (q ^ (m + 1))))]
  refine Finset.sum_bij'
    (fun b _ => (cast b, ((b.val / q ^ m : ℕ) : ZMod q)))
    (fun p _ => ((p.1.val + p.2.val * q ^ m : ℕ) : ZMod (q ^ (m + 1))))
    ?_ ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    rw [mem_shell_iff (by omega)] at hb ⊢
    have hcast_val : (cast b).val = b.val % q ^ m := by
      have hc : cast b = (b.val : ZMod (q ^ m)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val b]
        rw [map_natCast]
      rw [hc, ZMod.val_natCast]
    rw [hcast_val]
    rwa [Nat.mod_mod_of_dvd _ (dvd_pow_of_pos q hm)]
  · intro p hp
    rw [Finset.mem_product] at hp
    have hs : p.1.val % q ≠ 0 := (mem_shell_iff (by omega) m p.1).mp hp.1
    rw [mem_shell_iff (by omega)]
    have hlt : p.1.val + p.2.val * q ^ m < q ^ (m + 1) := by
      have h1 := ZMod.val_lt p.1
      have h2 := ZMod.val_lt p.2
      have hpow : q ^ (m + 1) = q * q ^ m := by rw [pow_succ']
      have hle : (p.2.val + 1) * q ^ m ≤ q * q ^ m :=
        Nat.mul_le_mul_right (q ^ m) (Nat.succ_le_of_lt h2)
      nlinarith
    rw [ZMod.val_natCast_of_lt hlt]
    have hmod : (p.1.val + p.2.val * q ^ m) % q = p.1.val % q := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_of_pos q hm), mul_zero,
        Nat.zero_mod, add_zero, Nat.mod_mod]
    rwa [hmod]
  · intro b _
    have hcast_val : (cast b).val = b.val % q ^ m := by
      have hc : cast b = (b.val : ZMod (q ^ m)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val b]
        rw [map_natCast]
      rw [hc, ZMod.val_natCast]
    have hdiv_lt : b.val / q ^ m < q := by
      have hblt : b.val < q ^ m * q := by simpa [pow_succ] using ZMod.val_lt b
      exact Nat.div_lt_of_lt_mul hblt
    rw [hcast_val, ZMod.val_natCast_of_lt hdiv_lt]
    have hdm := Nat.div_add_mod b.val (q ^ m)
    have heq : b.val % q ^ m + b.val / q ^ m * q ^ m = b.val := by linarith
    rw [heq, ZMod.natCast_zmod_val]
  · intro p _
    have hlt : p.1.val + p.2.val * q ^ m < q ^ (m + 1) := by
      have h1 := ZMod.val_lt p.1
      have h2 := ZMod.val_lt p.2
      have hpow : q ^ (m + 1) = q * q ^ m := by rw [pow_succ']
      have hle : (p.2.val + 1) * q ^ m ≤ q * q ^ m :=
        Nat.mul_le_mul_right (q ^ m) (Nat.succ_le_of_lt h2)
      nlinarith
    ext
    · rw [map_natCast]
      push_cast
      have hqm : (q : ZMod (q ^ m)) ^ m = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hqm, mul_zero, add_zero, ZMod.natCast_zmod_val]
    · rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_right _ _ (NeZero.pos (q ^ m)),
        Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add, ZMod.natCast_zmod_val]
  · intro b _
    have hcast_val : (cast b).val = b.val % q ^ m := by
      have hc : cast b = (b.val : ZMod (q ^ m)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val b]
        rw [map_natCast]
      rw [hc, ZMod.val_natCast]
    have hdiv_lt : b.val / q ^ m < q := by
      have hblt : b.val < q ^ m * q := by simpa [pow_succ] using ZMod.val_lt b
      exact Nat.div_lt_of_lt_mul hblt
    have hb_rec : (((cast b).val + (((b.val / q ^ m : ℕ) : ZMod q)).val * q ^ m : ℕ) :
        ZMod (q ^ (m + 1))) = b := by
      rw [hcast_val, ZMod.val_natCast_of_lt hdiv_lt]
      have hdm := Nat.div_add_mod b.val (q ^ m)
      have heq : b.val % q ^ m + b.val / q ^ m * q ^ m = b.val := by linarith
      rw [heq, ZMod.natCast_zmod_val]
    rw [hb_rec]

/-- **Step-1 reduction of `shellIPTilted` when `d_q ∣ k`** (valid for all odd `q ≥ 3`, `r ≥ 2`). -/
theorem shellIPTilted_eq_prev_shell_of_dvd_ord {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (ρ : ℝ) {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (hdvd : orderOf (2 : ZMod q) ∣ k) :
    shellIPTilted q ρ r k =
      (q : ℂ) * ∑ s ∈ shell q (r - 1),
        eChar (q ^ (r - 1))
            (-((inv2Mod q (r - 1)) ^ k * (((2 ^ k - 1) / q : ℕ) : ZMod (q ^ (r - 1))) * s)) *
          phiTiltedF q ρ (r - 1) ((inv2Mod q (r - 1)) ^ k * s) *
          starRingEnd ℂ (phiTiltedF q ρ (r - 1) s) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ m) := neZero_pow_of_one_le (by omega) m
  have : NeZero (q ^ (m + 1)) := neZero_pow_of_one_le (by omega) (m + 1)
  change shellIPTilted q ρ (m + 1) k =
    (q : ℂ) * ∑ s ∈ shell q m,
      eChar (q ^ m) (-((inv2Mod q m) ^ k * (((2 ^ k - 1) / q : ℕ) : ZMod (q ^ m)) * s)) *
        phiTiltedF q ρ m ((inv2Mod q m) ^ k * s) *
        starRingEnd ℂ (phiTiltedF q ρ m s)
  let cast : ZMod (q ^ (m + 1)) →+* ZMod (q ^ m) :=
    ZMod.castHom (pow_dvd_pow q (Nat.le_succ m)) (ZMod (q ^ m))
  let u : ZMod (q ^ (m + 1)) := inv2Mod q (m + 1)
  let um : ZMod (q ^ m) := inv2Mod q m
  have hcast_u : cast u = um := inv2Mod_compat hq m
  have hterm : ∀ a : ZMod (q ^ (m + 1)),
      hShellTilted q ρ (m + 1) (u ^ k * a) * starRingEnd ℂ (hShellTilted q ρ (m + 1) a) =
        eChar (q ^ (m + 1)) ((u ^ k - 1) * (u * a)) *
          phiTiltedF q ρ m (um ^ k * cast (u * a)) *
          starRingEnd ℂ (phiTiltedF q ρ m (cast (u * a))) := fun a => by
    rw [hShellTilted_succ, hShellTilted_succ, map_mul (starRingEnd ℂ), star_eChar]
    change eChar (q ^ (m + 1)) (u * (u ^ k * a)) * phiTiltedF q ρ m (cast (u * (u ^ k * a))) *
        (eChar (q ^ (m + 1)) (-(u * a)) * starRingEnd ℂ (phiTiltedF q ρ m (cast (u * a)))) = _
    have harg1 : u * (u ^ k * a) = u ^ k * (u * a) := by ring
    have hec : eChar (q ^ (m + 1)) (u * (u ^ k * a)) * eChar (q ^ (m + 1)) (-(u * a)) =
        eChar (q ^ (m + 1)) ((u ^ k - 1) * (u * a)) := by
      rw [← eChar_add]; congr 1; ring
    have hcast1 : cast (u * (u ^ k * a)) = um ^ k * cast (u * a) := by
      rw [harg1, map_mul, map_pow, hcast_u]
    rw [hcast1]
    calc eChar (q ^ (m + 1)) (u * (u ^ k * a)) * phiTiltedF q ρ m (um ^ k * cast (u * a)) *
          (eChar (q ^ (m + 1)) (-(u * a)) * starRingEnd ℂ (phiTiltedF q ρ m (cast (u * a))))
        = (eChar (q ^ (m + 1)) (u * (u ^ k * a)) * eChar (q ^ (m + 1)) (-(u * a))) *
            phiTiltedF q ρ m (um ^ k * cast (u * a)) *
            starRingEnd ℂ (phiTiltedF q ρ m (cast (u * a))) := by ring
      _ = _ := by rw [hec]
  unfold shellIPTilted
  change ∑ a ∈ shell q (m + 1),
      hShellTilted q ρ (m + 1) (u ^ k * a) * starRingEnd ℂ (hShellTilted q ρ (m + 1) a) = _
  simp_rw [hterm]
  have hreidx : ∑ a ∈ shell q (m + 1),
      eChar (q ^ (m + 1)) ((u ^ k - 1) * (u * a)) *
        phiTiltedF q ρ m (um ^ k * cast (u * a)) *
        starRingEnd ℂ (phiTiltedF q ρ m (cast (u * a))) =
      ∑ b ∈ shell q (m + 1),
        eChar (q ^ (m + 1)) ((u ^ k - 1) * b) *
          phiTiltedF q ρ m (um ^ k * cast b) *
          starRingEnd ℂ (phiTiltedF q ρ m (cast b)) := by
    have := sum_shell_mul_inv2Mod_pow hq hq3 (r := m + 1) (by omega) 1
      (fun b => eChar (q ^ (m + 1)) ((u ^ k - 1) * b) *
        phiTiltedF q ρ m (um ^ k * cast b) *
        starRingEnd ℂ (phiTiltedF q ρ m (cast b)))
    simpa [pow_one, u] using this
  rw [hreidx, sum_shell_succ_split hq3 hm]
  set bk : ℕ := (2 ^ k - 1) / q
  have hq_dvd : q ∣ 2 ^ k - 1 := dvd_two_pow_sub_one_of_ord_dvd hq3 hdvd
  have hqb : q * bk = 2 ^ k - 1 := Nat.mul_div_cancel' hq_dvd
  have h2pow : (q * bk : ℕ) + 1 = 2 ^ k := by
    have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hsub_eq : u ^ k - 1 = (q : ZMod (q ^ (m + 1))) * (-(u ^ k * (bk : ZMod (q ^ (m + 1))))) := by
    have h1 : (1 : ZMod (q ^ (m + 1))) - (2 : ZMod (q ^ (m + 1))) ^ k =
        -((q : ZMod (q ^ (m + 1))) * (bk : ZMod (q ^ (m + 1)))) := by
      have hcast : ((q * bk : ℕ) : ZMod (q ^ (m + 1))) + 1 = (2 : ZMod (q ^ (m + 1))) ^ k := by
        have h := congrArg (fun n : ℕ => (n : ZMod (q ^ (m + 1)))) h2pow
        simpa using h
      push_cast at hcast
      linear_combination hcast
    have hu2 : u ^ k * (2 : ZMod (q ^ (m + 1))) ^ k = 1 := by
      rw [← mul_pow, inv2Mod_mul_two hq (m + 1), one_pow]
    calc u ^ k - 1 = u ^ k * (1 - (2 : ZMod (q ^ (m + 1))) ^ k) := by
          rw [mul_sub, mul_one, hu2]
      _ = u ^ k * (-((q : ZMod (q ^ (m + 1))) * (bk : ZMod (q ^ (m + 1))))) := by rw [h1]
      _ = (q : ZMod (q ^ (m + 1))) * (-(u ^ k * (bk : ZMod (q ^ (m + 1))))) := by ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hinner : ∀ j : ZMod q,
      eChar (q ^ (m + 1)) ((u ^ k - 1) * ((s.val + j.val * q ^ m : ℕ) : ZMod (q ^ (m + 1)))) *
        phiTiltedF q ρ m (um ^ k * cast ((s.val + j.val * q ^ m : ℕ) : ZMod (q ^ (m + 1)))) *
        starRingEnd ℂ (phiTiltedF q ρ m (cast ((s.val + j.val * q ^ m : ℕ) : ZMod (q ^ (m + 1))))) =
      eChar (q ^ m) (-(um ^ k * (bk : ZMod (q ^ m)) * s)) *
        phiTiltedF q ρ m (um ^ k * s) * starRingEnd ℂ (phiTiltedF q ρ m s) := fun j => by
    have hcast_sj : cast ((s.val + j.val * q ^ m : ℕ) : ZMod (q ^ (m + 1))) = s := by
      rw [map_natCast]; push_cast
      have hqm : (q : ZMod (q ^ m)) ^ m = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hqm, mul_zero, add_zero, ZMod.natCast_zmod_val]
    rw [hcast_sj, hsub_eq, mul_assoc (q : ZMod (q ^ (m + 1))), eChar_mul_q, map_mul, map_neg,
      map_mul, map_pow, map_natCast, hcast_u, hcast_sj, neg_mul]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rfl

/-- The `(n1, n2)` pair-term in the 2-step Neumann expansion of `shellIPTilted q ρ r k` over `S_{r-1}`. -/
def pairTerm (q : ℕ) (ρ : ℝ) (r k n1 n2 : ℕ) : ℂ :=
  (q : ℂ) * (ρ : ℂ) ^ 2 * ((1 - ρ : ℂ) ^ (n1 + n2)) *
    ∑ s ∈ shell q (r - 1),
      eChar (q ^ (r - 1))
        (-((inv2Mod q (r - 1)) ^ k * (((2 ^ k - 1) / q : ℕ) : ZMod (q ^ (r - 1))) * s)) *
      hShellTilted q ρ (r - 1) ((inv2Mod q (r - 1)) ^ (n1 + k) * s) *
      starRingEnd ℂ (hShellTilted q ρ (r - 1) ((inv2Mod q (r - 1)) ^ n2 * s))

/-- Exact top-digit factoring of `pairTerm q ρ r k n1 n2` over `j : ZMod q` and `t ∈ shell q (r - 2)`,
retaining `(inv2Mod q (r - 2)) ^ k` in full generality for all `r ≥ 3`. -/
theorem pairTerm_factor_top_digit {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) (ρ : ℝ)
    {r : ℕ} (hr : 3 ≤ r) {k : ℕ} (hdvd : orderOf (2 : ZMod q) ∣ k) (n1 n2 : ℕ) :
    pairTerm q ρ r k n1 n2 =
      (q : ℂ) * (ρ : ℂ) ^ 2 * ((1 - ρ : ℂ) ^ (n1 + n2)) *
        (∑ j : ZMod q,
          eChar q
            ((-(2 : ZMod q) * (((2 ^ k - 1) / q : ℕ) : ZMod q) +
              ((2 : ZMod q)⁻¹) ^ n1 - ((2 : ZMod q)⁻¹) ^ n2) * j)) *
        ∑ t ∈ shell q (r - 2),
          eChar (q ^ (r - 1))
            ((-(2 : ZMod (q ^ (r - 1))) * (inv2Mod q (r - 1)) ^ k *
                (((2 ^ k - 1) / q : ℕ) : ZMod (q ^ (r - 1))) +
              (inv2Mod q (r - 1)) ^ (n1 + k) - (inv2Mod q (r - 1)) ^ n2) *
              (t.val : ZMod (q ^ (r - 1)))) *
          phiTiltedF q ρ (r - 2) ((inv2Mod q (r - 2)) ^ (n1 + k) * t) *
          starRingEnd ℂ (phiTiltedF q ρ (r - 2) ((inv2Mod q (r - 2)) ^ n2 * t)) := by
  obtain ⟨p, rfl⟩ : ∃ p, r = p + 2 := ⟨r - 2, by omega⟩
  have hp : 1 ≤ p := by omega
  have : NeZero (q ^ p) := neZero_pow_of_one_le (by omega) p
  have : NeZero (q ^ (p + 1)) := neZero_pow_of_one_le (by omega) (p + 1)
  change pairTerm q ρ (p + 2) k n1 n2 = _
  unfold pairTerm
  change (q : ℂ) * (ρ : ℂ) ^ 2 * ((1 - ρ : ℂ) ^ (n1 + n2)) *
    ∑ s ∈ shell q (p + 1),
      eChar (q ^ (p + 1))
        (-((inv2Mod q (p + 1)) ^ k * (((2 ^ k - 1) / q : ℕ) : ZMod (q ^ (p + 1))) * s)) *
      hShellTilted q ρ (p + 1) ((inv2Mod q (p + 1)) ^ (n1 + k) * s) *
      starRingEnd ℂ (hShellTilted q ρ (p + 1) ((inv2Mod q (p + 1)) ^ n2 * s)) = _
  let u : ZMod (q ^ (p + 1)) := inv2Mod q (p + 1)
  let up : ZMod (q ^ p) := inv2Mod q p
  let cast : ZMod (q ^ (p + 1)) →+* ZMod (q ^ p) :=
    ZMod.castHom (pow_dvd_pow q (Nat.le_succ p)) (ZMod (q ^ p))
  have hcast_u : cast u = up := inv2Mod_compat hq p
  let wk : ZMod (q ^ (p + 1)) := (((2 ^ k - 1) / q : ℕ) : ZMod (q ^ (p + 1)))
  let C : ZMod (q ^ (p + 1)) := -(2 : ZMod (q ^ (p + 1))) * u ^ k * wk + u ^ (n1 + k) - u ^ n2
  have hterm : ∀ s : ZMod (q ^ (p + 1)),
      eChar (q ^ (p + 1)) (-(u ^ k * wk * s)) *
        hShellTilted q ρ (p + 1) (u ^ (n1 + k) * s) *
        starRingEnd ℂ (hShellTilted q ρ (p + 1) (u ^ n2 * s)) =
      eChar (q ^ (p + 1)) (C * (u * s)) *
        phiTiltedF q ρ p (up ^ (n1 + k) * cast (u * s)) *
        starRingEnd ℂ (phiTiltedF q ρ p (up ^ n2 * cast (u * s))) := fun s => by
    rw [hShellTilted_succ, hShellTilted_succ, map_mul (starRingEnd ℂ), star_eChar]
    change eChar (q ^ (p + 1)) (-(u ^ k * wk * s)) *
        (eChar (q ^ (p + 1)) (u * (u ^ (n1 + k) * s)) *
          phiTiltedF q ρ p (cast (u * (u ^ (n1 + k) * s)))) *
        (eChar (q ^ (p + 1)) (-(u * (u ^ n2 * s))) *
          starRingEnd ℂ (phiTiltedF q ρ p (cast (u * (u ^ n2 * s))))) = _
    have hs2 : (2 : ZMod (q ^ (p + 1))) * (u * s) = s := by
      rw [← mul_assoc, two_mul_inv2Mod hq (p + 1), one_mul]
    have hterm1 : -(u ^ k * wk * s) = (-(2 : ZMod (q ^ (p + 1))) * u ^ k * wk) * (u * s) := by
      conv_lhs => rw [← hs2]
      ring
    have harg1 : u * (u ^ (n1 + k) * s) = u ^ (n1 + k) * (u * s) := by ring
    have harg2 : u * (u ^ n2 * s) = u ^ n2 * (u * s) := by ring
    have hcast1 : cast (u * (u ^ (n1 + k) * s)) = up ^ (n1 + k) * cast (u * s) := by
      rw [harg1, map_mul, map_pow, hcast_u]
    have hcast2 : cast (u * (u ^ n2 * s)) = up ^ n2 * cast (u * s) := by
      rw [harg2, map_mul, map_pow, hcast_u]
    have hec :
        eChar (q ^ (p + 1)) (-(u ^ k * wk * s)) *
          eChar (q ^ (p + 1)) (u * (u ^ (n1 + k) * s)) *
          eChar (q ^ (p + 1)) (-(u * (u ^ n2 * s))) =
        eChar (q ^ (p + 1)) (C * (u * s)) := by
      rw [← eChar_add, ← eChar_add]
      congr 1
      dsimp only [C]
      rw [hterm1, harg1, harg2]
      ring
    rw [hcast1, hcast2]
    calc eChar (q ^ (p + 1)) (-(u ^ k * wk * s)) *
          (eChar (q ^ (p + 1)) (u * (u ^ (n1 + k) * s)) *
            phiTiltedF q ρ p (up ^ (n1 + k) * cast (u * s))) *
          (eChar (q ^ (p + 1)) (-(u * (u ^ n2 * s))) *
            starRingEnd ℂ (phiTiltedF q ρ p (up ^ n2 * cast (u * s))))
        = (eChar (q ^ (p + 1)) (-(u ^ k * wk * s)) *
            eChar (q ^ (p + 1)) (u * (u ^ (n1 + k) * s)) *
            eChar (q ^ (p + 1)) (-(u * (u ^ n2 * s)))) *
          phiTiltedF q ρ p (up ^ (n1 + k) * cast (u * s)) *
          starRingEnd ℂ (phiTiltedF q ρ p (up ^ n2 * cast (u * s))) := by ring
      _ = _ := by rw [hec]
  change (q : ℂ) * (ρ : ℂ) ^ 2 * ((1 - ρ : ℂ) ^ (n1 + n2)) *
      ∑ s ∈ shell q (p + 1),
        eChar (q ^ (p + 1)) (-(u ^ k * wk * s)) *
          hShellTilted q ρ (p + 1) (u ^ (n1 + k) * s) *
          starRingEnd ℂ (hShellTilted q ρ (p + 1) (u ^ n2 * s)) = _
  simp_rw [hterm]
  have hreidx :
      ∑ s ∈ shell q (p + 1),
        eChar (q ^ (p + 1)) (C * (u * s)) *
          phiTiltedF q ρ p (up ^ (n1 + k) * cast (u * s)) *
          starRingEnd ℂ (phiTiltedF q ρ p (up ^ n2 * cast (u * s))) =
      ∑ b ∈ shell q (p + 1),
        eChar (q ^ (p + 1)) (C * b) *
          phiTiltedF q ρ p (up ^ (n1 + k) * cast b) *
          starRingEnd ℂ (phiTiltedF q ρ p (up ^ n2 * cast b)) := by
    have := sum_shell_mul_inv2Mod_pow hq hq3 (r := p + 1) (by omega) 1
      (fun b => eChar (q ^ (p + 1)) (C * b) *
        phiTiltedF q ρ p (up ^ (n1 + k) * cast b) *
        starRingEnd ℂ (phiTiltedF q ρ p (up ^ n2 * cast b)))
    simpa [pow_one, u] using this
  rw [hreidx, sum_shell_succ_split hq3 hp]
  have hcastC :
      ZMod.castHom (dvd_pow_of_pos q (by omega : 1 ≤ p + 1)) (ZMod q) C =
        -(2 : ZMod q) * (((2 ^ k - 1) / q : ℕ) : ZMod q) +
          ((2 : ZMod q)⁻¹) ^ n1 - ((2 : ZMod q)⁻¹) ^ n2 := by
    dsimp only [C, wk]
    rw [map_sub, map_add, map_mul, map_mul, map_neg, map_ofNat, map_pow, map_pow, map_pow,
      map_natCast, castHom_inv2Mod_eq_inv_two hq (by omega), pow_add,
      inv_two_pow_eq_one_of_ord_dvd hq hdvd, mul_one, mul_one]
  have hsplit_sum :
      ∑ t ∈ shell q p, ∑ j : ZMod q,
          eChar (q ^ (p + 1)) (C * ((t.val + j.val * q ^ p : ℕ) : ZMod (q ^ (p + 1)))) *
            phiTiltedF q ρ p (up ^ (n1 + k) * cast ((t.val + j.val * q ^ p : ℕ) : ZMod (q ^ (p + 1)))) *
            starRingEnd ℂ (phiTiltedF q ρ p (up ^ n2 * cast ((t.val + j.val * q ^ p : ℕ) : ZMod (q ^ (p + 1))))) =
      (∑ j : ZMod q,
          eChar q ((-(2 : ZMod q) * (((2 ^ k - 1) / q : ℕ) : ZMod q) +
            ((2 : ZMod q)⁻¹) ^ n1 - ((2 : ZMod q)⁻¹) ^ n2) * j)) *
        ∑ t ∈ shell q p,
          eChar (q ^ (p + 1)) (C * (t.val : ZMod (q ^ (p + 1)))) *
            phiTiltedF q ρ p (up ^ (n1 + k) * t) *
            starRingEnd ℂ (phiTiltedF q ρ p (up ^ n2 * t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcast_tj : cast ((t.val + j.val * q ^ p : ℕ) : ZMod (q ^ (p + 1))) = t := by
      rw [map_natCast]; push_cast
      have hqp : (q : ZMod (q ^ p)) ^ p = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hqp, mul_zero, add_zero, ZMod.natCast_zmod_val]
    have hec :
        eChar (q ^ (p + 1)) (C * ((t.val + j.val * q ^ p : ℕ) : ZMod (q ^ (p + 1)))) =
          eChar (q ^ (p + 1)) (C * (t.val : ZMod (q ^ (p + 1)))) *
            eChar q (ZMod.castHom (dvd_pow_of_pos q (by omega : 1 ≤ p + 1)) (ZMod q) C * j) := by
      have hs : ((t.val + j.val * q ^ p : ℕ) : ZMod (q ^ (p + 1))) =
          (t.val : ZMod (q ^ (p + 1))) + ((j.val * q ^ p : ℕ) : ZMod (q ^ (p + 1))) := by
        push_cast; rfl
      rw [hs, mul_add, eChar_add, eChar_mul_pow_top]
    rw [hcast_tj, hec, hcastC]
    ring
  rw [hsplit_sum]
  change (q : ℂ) * (ρ : ℂ) ^ 2 * ((1 - ρ : ℂ) ^ (n1 + n2)) *
      ((∑ j : ZMod q,
          eChar q ((-(2 : ZMod q) * (((2 ^ k - 1) / q : ℕ) : ZMod q) +
            ((2 : ZMod q)⁻¹) ^ n1 - ((2 : ZMod q)⁻¹) ^ n2) * j)) *
        ∑ t ∈ shell q p,
          eChar (q ^ (p + 1)) (C * (t.val : ZMod (q ^ (p + 1)))) *
            phiTiltedF q ρ p (up ^ (n1 + k) * t) *
            starRingEnd ℂ (phiTiltedF q ρ p (up ^ n2 * t))) =
      (q : ℂ) * (ρ : ℂ) ^ 2 * ((1 - ρ : ℂ) ^ (n1 + n2)) *
        (∑ j : ZMod q,
          eChar q ((-(2 : ZMod q) * (((2 ^ k - 1) / q : ℕ) : ZMod q) +
            ((2 : ZMod q)⁻¹) ^ n1 - ((2 : ZMod q)⁻¹) ^ n2) * j)) *
        ∑ t ∈ shell q p,
          eChar (q ^ (p + 1)) (C * (t.val : ZMod (q ^ (p + 1)))) *
            phiTiltedF q ρ p (up ^ (n1 + k) * t) *
            starRingEnd ℂ (phiTiltedF q ρ p (up ^ n2 * t))
  ring

/-- **2-Step Fermat-Quotient Orthogonality (`two_step_fermat_quotient_orthogonality`)**:
For every odd `q ≥ 3`, `r ≥ 3`, `k` with `orderOf (2 : ZMod q) ∣ k`, and any `(n1, n2)`,
the `(n1, n2)` pair term `pairTerm q ρ r k n1 n2` vanishes identically whenever
`-(2 : ZMod q) * ((2^k - 1)/q : ZMod q) + (2 : ZMod q)⁻¹ ^ n1 - (2 : ZMod q)⁻¹ ^ n2 ≠ 0`. -/
theorem two_step_fermat_quotient_orthogonality {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (ρ : ℝ)
    {r : ℕ} (hr : 3 ≤ r) {k : ℕ} (hdvd : orderOf (2 : ZMod q) ∣ k) (n1 n2 : ℕ)
    (hphase :
      -(2 : ZMod q) * (((2 ^ k - 1) / q : ℕ) : ZMod q) +
        ((2 : ZMod q)⁻¹) ^ n1 - ((2 : ZMod q)⁻¹) ^ n2 ≠ 0) :
    pairTerm q ρ r k n1 n2 = 0 := by
  have : NeZero q := neZero_of_one_le (by omega)
  rw [pairTerm_factor_top_digit hq hq3 ρ hr hdvd n1 n2, sum_eChar_mul, ite_eq_right hphase]
  ring

lemma summable_pairTerm {q : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (r k : ℕ) :
    Summable (fun p : ℕ × ℕ => pairTerm q ρ r k p.1 p.2) := by
  have h1mρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
  have h1mρ_lt1 : 1 - ρ < 1 := by linarith [hρ.1]
  have hnorm_1mρ : ‖(1 - ρ : ℂ)‖ = 1 - ρ := by
    have : (1 - ρ : ℂ) = ((1 - ρ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1mρ_pos]
  have hgeom : Summable (fun n : ℕ => (1 - ρ) ^ n) :=
    summable_geometric_of_lt_one (le_of_lt h1mρ_pos) h1mρ_lt1
  have hprod : Summable (fun p : ℕ × ℕ => (1 - ρ) ^ p.1 * (1 - ρ) ^ p.2) :=
    Summable.mul_of_nonneg hgeom hgeom
      (fun _ => pow_nonneg (le_of_lt h1mρ_pos) _)
      (fun _ => pow_nonneg (le_of_lt h1mρ_pos) _)
  set C : ℝ := ‖(q : ℂ) * (ρ : ℂ) ^ 2‖ * ((shell q (r - 1)).card : ℝ)
  refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => C * ((1 - ρ) ^ p.1 * (1 - ρ) ^ p.2))
    (hprod.mul_left C) fun p => ?_
  unfold pairTerm
  rw [norm_mul, norm_mul, norm_pow, hnorm_1mρ, pow_add]
  have hsum_le :
      ‖∑ s ∈ shell q (r - 1),
          eChar (q ^ (r - 1))
            (-((inv2Mod q (r - 1)) ^ k * (((2 ^ k - 1) / q : ℕ) : ZMod (q ^ (r - 1))) * s)) *
          hShellTilted q ρ (r - 1) ((inv2Mod q (r - 1)) ^ (p.1 + k) * s) *
          starRingEnd ℂ (hShellTilted q ρ (r - 1) ((inv2Mod q (r - 1)) ^ p.2 * s))‖ ≤
        ((shell q (r - 1)).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hle1 : ∀ s ∈ shell q (r - 1),
        ‖eChar (q ^ (r - 1))
            (-((inv2Mod q (r - 1)) ^ k * (((2 ^ k - 1) / q : ℕ) : ZMod (q ^ (r - 1))) * s)) *
          hShellTilted q ρ (r - 1) ((inv2Mod q (r - 1)) ^ (p.1 + k) * s) *
          starRingEnd ℂ (hShellTilted q ρ (r - 1) ((inv2Mod q (r - 1)) ^ p.2 * s))‖ ≤ 1 := by
      intro s _
      rw [norm_mul, norm_mul, norm_eChar, one_mul, RCLike.norm_conj]
      calc ‖hShellTilted q ρ (r - 1) ((inv2Mod q (r - 1)) ^ (p.1 + k) * s)‖ *
            ‖hShellTilted q ρ (r - 1) ((inv2Mod q (r - 1)) ^ p.2 * s)‖
          ≤ 1 * 1 := mul_le_mul (norm_hShellTilted_le_one q hρ _ _)
            (norm_hShellTilted_le_one q hρ _ _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact (Finset.sum_le_sum hle1).trans (by simp)
  calc ‖(q : ℂ) * (ρ : ℂ) ^ 2‖ * ((1 - ρ) ^ p.1 * (1 - ρ) ^ p.2) *
        ‖∑ s ∈ shell q (r - 1),
          eChar (q ^ (r - 1))
            (-((inv2Mod q (r - 1)) ^ k * (((2 ^ k - 1) / q : ℕ) : ZMod (q ^ (r - 1))) * s)) *
          hShellTilted q ρ (r - 1) ((inv2Mod q (r - 1)) ^ (p.1 + k) * s) *
          starRingEnd ℂ (hShellTilted q ρ (r - 1) ((inv2Mod q (r - 1)) ^ p.2 * s))‖
      ≤ ‖(q : ℂ) * (ρ : ℂ) ^ 2‖ * ((1 - ρ) ^ p.1 * (1 - ρ) ^ p.2) * ((shell q (r - 1)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C * ((1 - ρ) ^ p.1 * (1 - ρ) ^ p.2) := by dsimp only [C]; ring

/-- **Exact 2-step `tsum` expansion of `shellIPTilted`**:
for every odd `q ≥ 3`, `ρ ∈ (0, 1)`, `r ≥ 3`, and `k` with `orderOf (2 : ZMod q) ∣ k`,
`shellIPTilted q ρ r k = ∑' p : ℕ × ℕ, pairTerm q ρ r k p.1 p.2`. -/
theorem shellIPTilted_eq_tsum_pairTerm {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {r : ℕ} (hr : 3 ≤ r)
    {k : ℕ} (hdvd : orderOf (2 : ZMod q) ∣ k) :
    shellIPTilted q ρ r k = ∑' p : ℕ × ℕ, pairTerm q ρ r k p.1 p.2 := by
  rw [shellIPTilted_eq_prev_shell_of_dvd_ord hq hq3 ρ (by omega) hdvd]
  have h1mρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
  have h1mρ_lt1 : 1 - ρ < 1 := by linarith [hρ.1]
  have hnorm_1mρ : ‖(1 - ρ : ℂ)‖ = 1 - ρ := by
    have : (1 - ρ : ℂ) = ((1 - ρ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1mρ_pos]
  let u := inv2Mod q (r - 1)
  let wk : ZMod (q ^ (r - 1)) := (((2 ^ k - 1) / q : ℕ) : ZMod (q ^ (r - 1)))
  let F : ZMod (q ^ (r - 1)) → ℕ × ℕ → ℂ := fun s p =>
    (q : ℂ) * (ρ : ℂ) ^ 2 * ((1 - ρ : ℂ) ^ (p.1 + p.2)) *
      (eChar (q ^ (r - 1)) (-(u ^ k * wk * s)) *
        hShellTilted q ρ (r - 1) (u ^ (p.1 + k) * s) *
        starRingEnd ℂ (hShellTilted q ρ (r - 1) (u ^ p.2 * s)))
  have hterm_tsum : ∀ s ∈ shell q (r - 1),
      (q : ℂ) * (eChar (q ^ (r - 1)) (-(u ^ k * wk * s)) *
          phiTiltedF q ρ (r - 1) (u ^ k * s) *
          starRingEnd ℂ (phiTiltedF q ρ (r - 1) s)) =
        ∑' p : ℕ × ℕ, F s p := by
    intro s _
    have hs1 : Summable (fun n1 : ℕ =>
        ‖((1 - ρ : ℂ) ^ n1) * hShellTilted q ρ (r - 1) (u ^ n1 * (u ^ k * s))‖) :=
      summable_norm_neumann_hShellTilted q hρ (r - 1) (u ^ k * s)
    have hs2 : Summable (fun n2 : ℕ =>
        ‖starRingEnd ℂ (((1 - ρ : ℂ) ^ n2) * hShellTilted q ρ (r - 1) (u ^ n2 * s))‖) := by
      simpa only [RCLike.norm_conj] using summable_norm_neumann_hShellTilted q hρ (r - 1) s
    have hphi1 : phiTiltedF q ρ (r - 1) (u ^ k * s) =
        (ρ : ℂ) * ∑' n1 : ℕ, ((1 - ρ : ℂ) ^ n1) *
          hShellTilted q ρ (r - 1) (u ^ n1 * (u ^ k * s)) :=
      phiTiltedF_neumann_eq q hρ (by omega) (u ^ k * s)
    have hphi2 : starRingEnd ℂ (phiTiltedF q ρ (r - 1) s) =
        (ρ : ℂ) * ∑' n2 : ℕ, starRingEnd ℂ (((1 - ρ : ℂ) ^ n2) *
          hShellTilted q ρ (r - 1) (u ^ n2 * s)) := by
      rw [phiTiltedF_neumann_eq q hρ (by omega) s, map_mul, Complex.conj_ofReal]
      congr 1
      exact Complex.conjCLE.map_tsum
    rw [hphi1, hphi2]
    have hprod_tsum :
        (∑' n1 : ℕ, ((1 - ρ : ℂ) ^ n1) * hShellTilted q ρ (r - 1) (u ^ n1 * (u ^ k * s))) *
          (∑' n2 : ℕ, starRingEnd ℂ (((1 - ρ : ℂ) ^ n2) * hShellTilted q ρ (r - 1) (u ^ n2 * s))) =
        ∑' p : ℕ × ℕ,
          (((1 - ρ : ℂ) ^ p.1) * hShellTilted q ρ (r - 1) (u ^ p.1 * (u ^ k * s))) *
            starRingEnd ℂ (((1 - ρ : ℂ) ^ p.2) * hShellTilted q ρ (r - 1) (u ^ p.2 * s)) :=
      tsum_mul_tsum_of_summable_norm hs1 hs2
    have hrearr :
        (q : ℂ) * (eChar (q ^ (r - 1)) (-(u ^ k * wk * s)) *
            ((ρ : ℂ) * ∑' n1 : ℕ, ((1 - ρ : ℂ) ^ n1) *
              hShellTilted q ρ (r - 1) (u ^ n1 * (u ^ k * s))) *
            ((ρ : ℂ) * ∑' n2 : ℕ, starRingEnd ℂ (((1 - ρ : ℂ) ^ n2) *
              hShellTilted q ρ (r - 1) (u ^ n2 * s)))) =
          ((q : ℂ) * (ρ : ℂ) ^ 2 * eChar (q ^ (r - 1)) (-(u ^ k * wk * s))) *
            ((∑' n1 : ℕ, ((1 - ρ : ℂ) ^ n1) * hShellTilted q ρ (r - 1) (u ^ n1 * (u ^ k * s))) *
              (∑' n2 : ℕ, starRingEnd ℂ (((1 - ρ : ℂ) ^ n2) * hShellTilted q ρ (r - 1) (u ^ n2 * s)))) := by
      ring
    rw [hrearr, hprod_tsum, ← tsum_mul_left]
    congr 1
    funext p
    dsimp only [F]
    have hconj1mρ : starRingEnd ℂ ((1 - ρ : ℂ) ^ p.2) = (1 - ρ : ℂ) ^ p.2 := by
      rw [map_pow, map_sub, map_one, Complex.conj_ofReal]
    rw [map_mul, hconj1mρ, pow_add, ← mul_assoc (u ^ p.1), ← pow_add]
    ring
  have hFsumm : ∀ s ∈ shell q (r - 1), Summable (F s) := by
    intro s _
    have hgeom : Summable (fun n : ℕ => (1 - ρ) ^ n) :=
      summable_geometric_of_lt_one (le_of_lt h1mρ_pos) h1mρ_lt1
    have hprod : Summable (fun p : ℕ × ℕ => (1 - ρ) ^ p.1 * (1 - ρ) ^ p.2) :=
      Summable.mul_of_nonneg hgeom hgeom
        (fun _ => pow_nonneg (le_of_lt h1mρ_pos) _)
        (fun _ => pow_nonneg (le_of_lt h1mρ_pos) _)
    refine Summable.of_norm_bounded
      (g := fun p : ℕ × ℕ => ‖(q : ℂ) * (ρ : ℂ) ^ 2‖ * ((1 - ρ) ^ p.1 * (1 - ρ) ^ p.2))
      (hprod.mul_left _) fun p => ?_
    have hnorm_F : ‖F s p‖ =
        ‖(q : ℂ) * (ρ : ℂ) ^ 2‖ * ((1 - ρ) ^ p.1 * (1 - ρ) ^ p.2) *
          (‖hShellTilted q ρ (r - 1) (u ^ (p.1 + k) * s)‖ *
            ‖hShellTilted q ρ (r - 1) (u ^ p.2 * s)‖) := by
      dsimp only [F]
      rw [norm_mul ((q : ℂ) * (ρ : ℂ) ^ 2 * (1 - ρ : ℂ) ^ (p.1 + p.2)),
        norm_mul ((q : ℂ) * (ρ : ℂ) ^ 2), norm_pow, hnorm_1mρ, pow_add,
        norm_mul (eChar _ _ * _), norm_mul (eChar _ _), norm_eChar, one_mul, RCLike.norm_conj]
    rw [hnorm_F]
    have hle1 :
        ‖hShellTilted q ρ (r - 1) (u ^ (p.1 + k) * s)‖ *
          ‖hShellTilted q ρ (r - 1) (u ^ p.2 * s)‖ ≤ 1 := by
      calc ‖hShellTilted q ρ (r - 1) (u ^ (p.1 + k) * s)‖ *
            ‖hShellTilted q ρ (r - 1) (u ^ p.2 * s)‖
          ≤ 1 * 1 := mul_le_mul (norm_hShellTilted_le_one q hρ _ _)
            (norm_hShellTilted_le_one q hρ _ _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖(q : ℂ) * (ρ : ℂ) ^ 2‖ * ((1 - ρ) ^ p.1 * (1 - ρ) ^ p.2) *
            (‖hShellTilted q ρ (r - 1) (u ^ (p.1 + k) * s)‖ *
              ‖hShellTilted q ρ (r - 1) (u ^ p.2 * s)‖)
        ≤ ‖(q : ℂ) * (ρ : ℂ) ^ 2‖ * ((1 - ρ) ^ p.1 * (1 - ρ) ^ p.2) * 1 :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = ‖(q : ℂ) * (ρ : ℂ) ^ 2‖ * ((1 - ρ) ^ p.1 * (1 - ρ) ^ p.2) := mul_one _
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm_tsum, ← Summable.tsum_finsetSum hFsumm]
  congr 1
  funext p
  unfold pairTerm
  dsimp only [F, u, wk]
  rw [Finset.mul_sum]

/-- **Linearity of Fermat quotients along multiples of `d_q = ord_q(2)` (`fermatQuotient_mul_ord_mod`)**:
for every odd `q ≥ 3` and every `m : ℕ`,
`((2 ^ (m * d_q) - 1) / q : ZMod q) = (m : ZMod q) * ((2 ^ d_q - 1) / q : ZMod q)`. -/
theorem fermatQuotient_mul_ord_mod {q : ℕ} (_hq : Odd q) (hq3 : 3 ≤ q) (m : ℕ) :
    (((2 ^ (m * orderOf (2 : ZMod q)) - 1) / q : ℕ) : ZMod q) =
      (m : ZMod q) * (((2 ^ orderOf (2 : ZMod q) - 1) / q : ℕ) : ZMod q) := by
  set d : ℕ := orderOf (2 : ZMod q)
  set w : ℕ := (2 ^ d - 1) / q
  have hdvd : q ∣ 2 ^ d - 1 := dvd_two_pow_sub_one_of_ord_dvd hq3 dvd_rfl
  have h2d : 2 ^ d = 1 + q * w := by
    have hqw : q * w = 2 ^ d - 1 := Nat.mul_div_cancel' hdvd
    have hge : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  induction m with
  | zero => simp
  | succ m ih =>
    set wm : ℕ := (2 ^ (m * d) - 1) / q
    have hdvd_m : q ∣ 2 ^ (m * d) - 1 :=
      dvd_two_pow_sub_one_of_ord_dvd hq3 (dvd_mul_left d m)
    have h2md : 2 ^ (m * d) = 1 + q * wm := by
      have hqwm : q * wm = 2 ^ (m * d) - 1 := Nat.mul_div_cancel' hdvd_m
      have hge : 1 ≤ 2 ^ (m * d) := Nat.one_le_two_pow
      omega
    have h2next : 2 ^ ((m + 1) * d) = 1 + q * (wm + w + q * wm * w) := by
      calc 2 ^ ((m + 1) * d) = 2 ^ (m * d + d) := by congr 1; ring
        _ = 2 ^ (m * d) * 2 ^ d := pow_add 2 (m * d) d
        _ = (1 + q * wm) * (1 + q * w) := by rw [h2md, h2d]
        _ = 1 + q * (wm + w + q * wm * w) := by ring
    have hdiv_next : (2 ^ ((m + 1) * d) - 1) / q = wm + w + q * wm * w := by
      rw [h2next, Nat.add_sub_cancel_left, Nat.mul_div_right _ (by omega : 0 < q)]
    rw [hdiv_next]
    push_cast
    rw [ih, ZMod.natCast_self, zero_mul, zero_mul, add_zero]
    ring

/-- **Diagonal Vanishing for Non-Wieferich Odd Primes (`two_step_diag_vanishes_of_non_wieferich`)**:
for every odd prime `q ≥ 5` satisfying `¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)`, every `r ≥ 3`,
every `m ≥ 1` with `¬ q ∣ m`, and every `n : ℕ`, the diagonal pair term vanishes identically:
`pairTerm q ρ r (m * orderOf (2 : ZMod q)) n n = 0`. -/
theorem two_step_diag_vanishes_of_non_wieferich {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ : ℝ} {r m : ℕ} (hr : 3 ≤ r) (_hm : 1 ≤ m) (hndvd : ¬ q ∣ m) (n : ℕ) :
    pairTerm q ρ r (m * orderOf (2 : ZMod q)) n n = 0 := by
  have hodd : Odd q := prime_odd_of_three_le hq (by omega)
  have : Fact (Nat.Prime q) := ⟨hq⟩
  refine two_step_fermat_quotient_orthogonality hodd (by omega) ρ hr (dvd_mul_left _ m) n n ?_
  rw [add_sub_cancel_right, fermatQuotient_mul_ord_mod hodd (by omega) m]
  have hneg2_ne : -(2 : ZMod q) ≠ 0 := by
    rw [neg_ne_zero]
    exact (isUnit_two_zmod_prime hq (by omega)).ne_zero
  have hm_ne : (m : ZMod q) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff m q).mp h0)
  have hw_ne : (((2 ^ orderOf (2 : ZMod q) - 1) / q : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd_w : q ∣ (2 ^ orderOf (2 : ZMod q) - 1) / q :=
      (ZMod.natCast_eq_zero_iff _ q).mp h0
    have hdvd_1 : q ∣ 2 ^ orderOf (2 : ZMod q) - 1 :=
      dvd_two_pow_sub_one_of_ord_dvd (by omega) dvd_rfl
    apply hW
    rcases hdvd_w with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul := Nat.mul_div_cancel' hdvd_1
    rw [ht] at hmul
    rw [← hmul]
    ring
  exact mul_ne_zero hneg2_ne (mul_ne_zero hm_ne hw_ne)

end CollatzAnalytic
