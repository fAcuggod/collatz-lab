module

public import CollatzAnalytic.H021WallsAndCollapse

@[expose] public section

/-!
# H021 Part 2 — Exact Frontier of Generalized Krasikov–Lagarias Convergence (`W9-Nec`, `ColdPointExclusionQ`, 5-Way Pointwise-to-Uniform Collapse, `W4-Sharp`, `W10`, and `DenseOrEmptyColdSet`)

This module formalizes the complete exact-frontier characterization discovered in Rondas 2–3
and the `ColdPointExclusionQ` micro-screen of `collatz-lab`:

1. **Sub-Factorization, Supermultiplicativity, and Fekete Limit (`lambdaUnif`):**
   - Defines normalized base-coset densities `normTiltedDens q n hq lam i = C1⁻¹ * D_{n+1}(i)`
     and their level minima `normMinDens q n hq lam = C1⁻¹ * m_{n+1}`.
   - Proves via `F_KL_q_tilted_level_eq` (`H016`) the exact projective sub-factorization
     `normMinDens q b _ lam * normTiltedDens q a _ lam (projToQ i) ≤ normTiltedDens q (a + b) _ lam i`,
     yielding exact supermultiplicativity `m_a * m_b ≤ m_{a + b}` and the Fekete limit
     `Tendsto (fun n => n⁻¹ * log (m_n)) atTop (nhds (lambdaUnif q _ lam))` with `lambdaUnif ≤ 0`.
2. **Wall 9 (`W9-Nec`) & `ColdPointExclusionQ` (Asymptotic Completeness of `golden_bridge`):**
   - **`W9-Nec` (`wall9_necessity_minTiltedDensity`, `wall9_necessity_lambdaUnif`):**
     Any finite-level feasible witness `IsFeasible_q q k0 _ hk0 lam c` (`1 < lam`) forces
     `(C1 / max c) * Phi(q, lam)^n ≤ minTiltedDensity_q q (n + 1) _ lam` for all `n` and
     `log (phiBalance q lam) ≤ lambdaUnif q _ lam`. Consequently,
     `lambdaK_q q k → lamCrit q` necessitates `limsup_{lam ↑ lamCrit} lambdaUnif q _ lam = 0`.
   - **`ColdPointExclusionQ` (`lambdaK_q_ge_of_log_phiBalance_lt_lambdaUnif`,
     `tendsto_lambdaK_q_of_coldPointExclusion`):**
     Conversely, whenever `log (phiBalance q lam) < lambdaUnif q _ lam` (equivalently
     `< lambdaPt q _ lam`), an explicit single-jump strictly positive `golden_bridge` weight
     vector proves `∀ k ≥ M, lam ≤ lambdaK_q q k`, establishing asymptotic completeness of
     `H016`'s `lambdaK_q_ge_of_golden_bridge`.
3. **Exact 5-Way Pointwise-to-Uniform Collapse (`ZAdic q`):**
   - Proves via compactness of `ZAdic q` (`H014`) + strong induction on the sub-factorization:
     `lambdaPtLiminf = lambdaPtLimsup = lambdaUnif = sup_{L ≥ 1} log (bellmanRate L)`
     `= (1 - sup_x lowerLocalDim x) * log q = -lim_{p → ∞} p⁻¹ limsup_n n⁻¹ log E[D_n^(-p)]`,
     and `lambdaUnif = 0 ↔ ∀ p > 0, Tendsto (fun n => n⁻¹ * log E[D_n^(-p)]) atTop (nhds 0)`.
4. **Wall 4 Sharp (`W4-Sharp`, Quantitative Dark-Band Cold-Point Wall):**
   - Proves unconditionally for every odd non-Wieferich prime `q ≥ 5` and every `lam > 1` in the
     dark band `rhoH q < 1 - lam⁻¹` that
     `lambdaUnif q _ lam ≤ -(rhoH q)⁻¹ * binKL (rhoH q) (1 - lam⁻¹) < 0`.
5. **Wall 10 (`W10-NoSubsolutionAtCrit`) & `DenseOrEmptyColdSet`:**
   - Proves the exact finite-level cylinder-mean identity for the base-coset transfer operator
     `baseTransferStep`, yielding both:
     - `wall10_no_bounded_subsolution`: no nonzero nonneg finite-level subsolution satisfies
       `u ∘ projQ ≤ T u` whenever `1 < q * (1 - lam⁻¹)` (including `lamCrit q`).
     - `wall10_clippedIter_mean_tendsto_zero`: the clipped cone iteration `R_0^k(1)` collapses
       in mean (`baseMeanQ (R_0^k 1) → 0`) under `1 < q * (1 - lam⁻¹)`.
   - Proves via non-Wieferich `shiftQ_orbit_surj` (`H015`) that for every `γ : ℝ`, the cold set
     `coldSet q _ lam γ ⊆ ZAdic q` is either empty or dense.
-/

noncomputable section

open scoped BigOperators Topology Classical
open Finset Filter Topology Set

namespace CollatzAnalytic

open ZAdic

private lemma neZero_of_five_le {q : ℕ} (hq5 : 5 ≤ q) : NeZero q := ⟨by omega⟩
private lemma neZero_pow_of_five_le {q : ℕ} (hq5 : 5 ≤ q) (k : ℕ) : NeZero (q ^ k) :=
  ⟨pow_ne_zero k (by omega)⟩

/-! ## Section 1 — Normalized Base-Coset Density, Sub-Factorization, and Fekete Limit -/

/-- Normalized level-`(n + 1)` base-coset density `D_{n+1}(i) / C_1(q, λ)` on `Fin (q^n)`. -/
def normTiltedDens (q n : ℕ) (hq : 3 ≤ q) (lam : ℝ) (i : Fin (q ^ n)) : ℝ :=
  (C1_q q lam)⁻¹ * tiltedDensity_q q (n + 1) (n + 1) hq (Nat.succ_pos n) lam i

/-- Normalized level-`(n + 1)` minimum density `m_n(q, λ) = C_1(q, λ)⁻¹ * min_i D_{n+1}(i)`. -/
def normMinDens (q n : ℕ) (hq : 3 ≤ q) (lam : ℝ) : ℝ :=
  (C1_q q lam)⁻¹ * minTiltedDensity_q q (n + 1) hq (Nat.succ_pos n) lam

/-- Projective normalized density evaluated at `x : ZAdic q` at depth `n`. -/
def normDensZAdic (q n : ℕ) (hq : 3 ≤ q) (lam : ℝ) (x : ZAdic q) : ℝ :=
  have : NeZero (q ^ n) := ⟨pow_ne_zero n (by omega)⟩
  normTiltedDens q n hq lam ⟨(x.1 n).val, (x.1 n).val_lt⟩

lemma normTiltedDens_congr {q n₁ n₂ : ℕ} (hq : 3 ≤ q) (h : n₁ = n₂) (lam : ℝ)
    (i : Fin (q ^ n₁)) :
    normTiltedDens q n₁ hq lam i = normTiltedDens q n₂ hq lam (Fin.cast (by rw [h]) i) := by
  subst h; rfl

lemma normMinDens_zero (q : ℕ) (hq : Nat.Prime q) (hq3 : 3 ≤ q) {lam : ℝ} (hlam : 1 < lam) :
    normMinDens q 0 hq3 lam = 1 := by
  unfold normMinDens
  rw [minTiltedDensity_q_one_eq_C1]
  exact inv_mul_cancel₀ (C1_q_pos hq hq3 hlam).ne'

lemma normMinDens_pos {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    0 < normMinDens q n (by omega) lam :=
  mul_pos (inv_pos.mpr (C1_q_pos hq (by omega) hlam))
    (minTiltedDensity_q_pos hq hq5 hW (Nat.succ_pos n) hlam)

lemma normTiltedDens_pos {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (i : Fin (q ^ n)) :
    0 < normTiltedDens q n (by omega) lam i :=
  mul_pos (inv_pos.mpr (C1_q_pos hq (by omega) hlam))
    (tiltedDensity_q_pos hq hq5 hW (k := n + 1) (Nat.succ_pos n) hlam i)

lemma normDensZAdic_pos {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (x : ZAdic q) :
    0 < normDensZAdic q n (by omega) lam x :=
  normTiltedDens_pos hq hq5 hW hlam _

lemma normMinDens_le_normTiltedDens {q n : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    {lam : ℝ} (hlam : 1 < lam) (i : Fin (q ^ n)) :
    normMinDens q n hq3 lam ≤ normTiltedDens q n hq3 lam i :=
  mul_le_mul_of_nonneg_left (minTiltedDensity_q_le hq3 (Nat.succ_pos n) lam i)
    (inv_nonneg.mpr (C1_q_pos hq hq3 hlam).le)

lemma normMinDens_le_one {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    normMinDens q n (by omega) lam ≤ 1 := by
  have hanti := minTiltedDensity_q_antitone hq hq5 hW hlam (le_refl 1) (Nat.succ_pos n)
  rw [minTiltedDensity_q_one_eq_C1] at hanti
  unfold normMinDens
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  calc
    (C1_q q lam)⁻¹ * minTiltedDensity_q q (n + 1) (by omega) (Nat.succ_pos n) lam
      ≤ (C1_q q lam)⁻¹ * C1_q q lam := mul_le_mul_of_nonneg_left hanti (inv_nonneg.mpr hC1.le)
    _ = 1 := inv_mul_cancel₀ hC1.ne'

lemma normTiltedDens_le_q_pow {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (i : Fin (q ^ n)) :
    normTiltedDens q n (by omega) lam i ≤ (q : ℝ) ^ n := by
  unfold normTiltedDens
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  have hle_sum : tiltedDensity_q q (n + 1) (n + 1) (by omega) (Nat.succ_pos n) lam i ≤
      ∑ j : Fin (q ^ n), tiltedDensity_q q (n + 1) (n + 1) (by omega) (Nat.succ_pos n) lam j :=
    Finset.single_le_sum (fun j _ => (tiltedDensity_q_pos hq hq5 hW (Nat.succ_pos n) hlam j).le)
      (Finset.mem_univ i)
  have hsum := tiltedDensity_q_sum hq hq5 hW (Nat.succ_pos n) hlam
  calc
    (C1_q q lam)⁻¹ * tiltedDensity_q q (n + 1) (n + 1) (by omega) (Nat.succ_pos n) lam i
      ≤ (C1_q q lam)⁻¹ * ((q : ℝ) ^ n * C1_q q lam) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hC1.le)
          simpa using hle_sum.trans hsum.le
    _ = (q : ℝ) ^ n := by field_simp [hC1.ne']

lemma tiltedDensity_q_lift_eq {q k m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m) (_hmk : m ≤ k)
    (lam : ℝ) (i : Fin (q ^ (k - 1))) :
    tiltedDensity_q q k m hq hm lam i =
      tiltedDensity_q q m m hq hm lam (projToQ q k m hq i) := by
  unfold tiltedDensity_q
  rw [projToQ_self]

lemma tiltedDensity_q_congr_m {q k m₁ m₂ : ℕ} (hq : 3 ≤ q) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h : m₁ = m₂) (lam : ℝ) (i : Fin (q ^ (k - 1))) :
    tiltedDensity_q q k m₁ hq hm₁ lam i = tiltedDensity_q q k m₂ hq hm₂ lam i := by
  subst h; rfl

/-- Monotonicity of `F_KL_q` in the input vector `c`. -/
lemma F_KL_q_mono {q k : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 2 ≤ k)
    {lam : ℝ} (hlam : 1 < lam) {c1 c2 : Fin (q ^ (k - 1)) → ℝ}
    (hle : ∀ i, c1 i ≤ c2 i) (i : Fin (q ^ (k - 1))) :
    F_KL_q q k hq3 hk lam c1 i ≤ F_KL_q q k hq3 hk lam c2 i := by
  rcases inv_dq_mem_Ioo hq hq3 hlam with ⟨hr0, hr1⟩
  exact spineInv_q_mono hq3 hk hr0.le hr1 (fun j => f_KL_q_mono hq3 hk (by linarith) hle j) i

/-- Positive homogeneity of `F_KL_q`. -/
lemma F_KL_q_smul_nonneg {q k : ℕ} (hq : 3 ≤ q) (hk : 2 ≤ k) (lam : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (c : Fin (q ^ (k - 1)) → ℝ) (i : Fin (q ^ (k - 1))) :
    F_KL_q q k hq hk lam (fun j => a * c j) i = a * F_KL_q q k hq hk lam c i := by
  unfold F_KL_q spineInv_q
  have hfun : ∀ j, f_KL_q q k hq hk lam (fun u => a * c u) j = a * f_KL_q q k hq hk lam c j :=
    fun j => f_KL_q_smul_nonneg hq hk lam ha c j
  simp_rw [hfun, ← mul_assoc, mul_comm ((lam ^ dq q)⁻¹ ^ _) a, mul_assoc, ← Finset.mul_sum]
  ring

/-- **Key 5-Line Projective Sub-Factorization (`normMinDens_mul_normTiltedDens_le`):**
For every odd non-Wieferich prime `q ≥ 5`, `1 < lam`, `a, b : ℕ`, and `i : Fin (q ^ (a + b))`:
`normMinDens q b _ lam * normTiltedDens q a _ lam (projToQ ... i) ≤ normTiltedDens q (a + b) _ lam i`. -/
theorem normMinDens_mul_normTiltedDens_le {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (a b : ℕ) (i : Fin (q ^ (a + b))) :
    normMinDens q b (by omega) lam *
        normTiltedDens q a (by omega) lam (projToQ q (a + b + 1) (a + 1) (by omega) i) ≤
      normTiltedDens q (a + b) (by omega) lam i := by
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  have hmb_pos : 0 < normMinDens q b (by omega) lam := normMinDens_pos hq hq5 hW hlam
  by_cases ha0 : a = 0
  · subst ha0
    have h1 : normTiltedDens q 0 (by omega) lam (projToQ q (0 + b + 1) (0 + 1) (by omega) i) = 1 := by
      unfold normTiltedDens
      rw [tiltedDensity_q_one_eq_C1, inv_mul_cancel₀ hC1.ne']
    rw [h1, mul_one, normTiltedDens_congr (by omega) (Nat.zero_add b) lam i]
    exact normMinDens_le_normTiltedDens hq (by omega) hlam _
  · set K : ℕ := a + b + 1
    have hK2 : 2 ≤ K := by omega
    have hphi_pos : 0 < phiBalance (q : ℝ) lam := phiBalance_pos_of_one_lt (by positivity) hlam
    -- Prove by induction on `j ≤ a`:
    -- `normMinDens q b _ lam * tiltedDensity_q q K (j + 1) _ lam u ≤ tiltedDensity_q q K (b + j + 1) _ lam u`.
    have hind : ∀ j : ℕ, j ≤ a → ∀ u : Fin (q ^ (K - 1)),
        normMinDens q b (by omega) lam *
            tiltedDensity_q q K (j + 1) (by omega) (Nat.succ_pos j) lam u ≤
          tiltedDensity_q q K (b + j + 1) (by omega) (by omega) lam u := by
      intro j
      induction j with
      | zero =>
        intro _ u
        rw [tiltedDensity_q_one_eq_C1]
        unfold normMinDens
        have hcancel : (C1_q q lam)⁻¹ * minTiltedDensity_q q (b + 1) (by omega) (Nat.succ_pos b) lam * C1_q q lam =
            minTiltedDensity_q q (b + 1) (by omega) (Nat.succ_pos b) lam := by
          field_simp [hC1.ne']
        rw [hcancel, tiltedDensity_q_lift_eq (by omega) (by omega) (by omega)]
        exact minTiltedDensity_q_le (by omega) (by omega) lam _
      | succ j ih =>
        intro hj u
        have hstep := F_KL_q_mono hq (by omega) hK2 hlam (ih (by omega)) u
        rw [F_KL_q_smul_nonneg (by omega) hK2 lam hmb_pos.le] at hstep
        have heq1 := F_KL_q_tilted_level_eq hq hq5 hW hK2 (m := j + 2) (by omega) (by omega) hlam u
        have heq2 := F_KL_q_tilted_level_eq hq hq5 hW hK2 (m := b + j + 2) (by omega) (by omega) hlam u
        have hsub1 : j + 2 - 1 = j + 1 := by omega
        have hsub2 : b + j + 2 - 1 = b + j + 1 := by omega
        have hcongr1 : tiltedDensity_q q K (j + 2 - 1) (by omega) (by omega) lam =
            tiltedDensity_q q K (j + 1) (by omega) (Nat.succ_pos j) lam :=
          funext fun z => tiltedDensity_q_congr_m (by omega) (by omega) (Nat.succ_pos j) hsub1 lam z
        have hcongr2 : tiltedDensity_q q K (b + j + 2 - 1) (by omega) (by omega) lam =
            tiltedDensity_q q K (b + j + 1) (by omega) (by omega) lam :=
          funext fun z => tiltedDensity_q_congr_m (by omega) (by omega) (by omega) hsub2 lam z
        rw [hcongr1] at heq1
        rw [hcongr2] at heq2
        rw [heq1, heq2] at hstep
        have hinv_pos : 0 < (phiBalance (q : ℝ) lam)⁻¹ := inv_pos.mpr hphi_pos
        have hrew : normMinDens q b (by omega) lam *
            ((phiBalance (q : ℝ) lam)⁻¹ * tiltedDensity_q q K (j + 2) (by omega) (by omega) lam u) =
            (phiBalance (q : ℝ) lam)⁻¹ *
              (normMinDens q b (by omega) lam *
                tiltedDensity_q q K (j + 2) (by omega) (by omega) lam u) := by ring
        rw [hrew] at hstep
        have hfin_j := le_of_mul_le_mul_left hstep hinv_pos
        rwa [tiltedDensity_q_congr_m (by omega) (by omega) (by omega) (show b + j + 2 = b + (j + 1) + 1 by omega)] at hfin_j
    have hfin := hind a le_rfl i
    have hmul := mul_le_mul_of_nonneg_left hfin (inv_nonneg.mpr hC1.le)
    have h_ab : b + a + 1 = K := by omega
    have haK : a + 1 ≤ K := by omega
    unfold normTiltedDens
    have hlhs : (C1_q q lam)⁻¹ * (normMinDens q b (by omega) lam *
        tiltedDensity_q q K (a + 1) (by omega) (Nat.succ_pos a) lam i) =
        normMinDens q b (by omega) lam *
          ((C1_q q lam)⁻¹ * tiltedDensity_q q (a + 1) (a + 1) (by omega) (Nat.succ_pos a) lam
            (projToQ q K (a + 1) (by omega) i)) := by
      rw [tiltedDensity_q_lift_eq (by omega) (Nat.succ_pos a) haK]; ring
    have hK1 : 1 ≤ K := by omega
    have hrhs : (C1_q q lam)⁻¹ * tiltedDensity_q q K (b + a + 1) (by omega) (by omega) lam i =
        (C1_q q lam)⁻¹ * tiltedDensity_q q K K (by omega) hK1 lam i := by
      congr 1
      exact tiltedDensity_q_congr_m (k := K) (by omega) (by omega) hK1 h_ab lam i
    rw [hlhs, hrhs] at hmul
    exact hmul

/-- **Exact Supermultiplicativity (`normMinDens_supermul`):**
`normMinDens q a _ lam * normMinDens q b _ lam ≤ normMinDens q (a + b) _ lam`. -/
theorem normMinDens_supermul {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (a b : ℕ) :
    normMinDens q a (by omega) lam * normMinDens q b (by omega) lam ≤
      normMinDens q (a + b) (by omega) lam := by
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  have hmb_pos : 0 < normMinDens q b (by omega) lam := normMinDens_pos hq hq5 hW hlam
  unfold normMinDens
  have hle_min : C1_q q lam * (normMinDens q a (by omega) lam * normMinDens q b (by omega) lam) ≤
      minTiltedDensity_q q (a + b + 1) (by omega) (Nat.succ_pos _) lam := by
    refine le_minTiltedDensity_q (by omega) (Nat.succ_pos _) fun i => ?_
    have h1 := normMinDens_mul_normTiltedDens_le hq hq5 hW hlam a b i
    have h2 : normMinDens q b (by omega) lam * normMinDens q a (by omega) lam ≤
        normTiltedDens q (a + b) (by omega) lam i :=
      (mul_le_mul_of_nonneg_left (normMinDens_le_normTiltedDens hq (by omega) hlam _) hmb_pos.le).trans h1
    have h3 := mul_le_mul_of_nonneg_left h2 hC1.le
    unfold normTiltedDens at h3
    rw [mul_inv_cancel_left₀ hC1.ne'] at h3
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle_min (inv_nonneg.mpr hC1.le)
  rw [← mul_assoc, inv_mul_cancel₀ hC1.ne', one_mul] at hmul
  exact hmul

/-- Uniform Fekete growth exponent `Λ_unif(q, λ) = sup_{n ≥ 1} (1/n) log m_n(q, λ) ≤ 0`. -/
def lambdaUnif (q : ℕ) (hq : 3 ≤ q) (lam : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (n : ℝ)⁻¹ * Real.log (normMinDens q n hq lam)}

lemma lambdaUnif_set_nonempty (q : ℕ) (hq : 3 ≤ q) (lam : ℝ) :
    {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (n : ℝ)⁻¹ * Real.log (normMinDens q n hq lam)}.Nonempty :=
  ⟨((1 : ℕ) : ℝ)⁻¹ * Real.log (normMinDens q 1 hq lam), 1, le_rfl, rfl⟩

lemma lambdaUnif_set_bddAbove {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    BddAbove {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨n, hn, rfl⟩
  have hlog : Real.log (normMinDens q n (by omega) lam) ≤ 0 :=
    Real.log_nonpos (normMinDens_pos hq hq5 hW hlam).le (normMinDens_le_one hq hq5 hW hlam)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog

lemma lambdaUnif_le_zero {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    lambdaUnif q (by omega) lam ≤ 0 := by
  unfold lambdaUnif
  refine csSup_le (lambdaUnif_set_nonempty q (by omega) lam) ?_
  rintro r ⟨n, hn, rfl⟩
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (Real.log_nonpos (normMinDens_pos hq hq5 hW hlam).le (normMinDens_le_one hq hq5 hW hlam))

lemma inv_mul_log_normMinDens_le_lambdaUnif {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam) ≤ lambdaUnif q (by omega) lam :=
  le_csSup (lambdaUnif_set_bddAbove hq hq5 hW hlam) ⟨n, hn, rfl⟩

lemma normMinDens_pow_le_mul {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) (m k : ℕ) :
    (normMinDens q m (by omega) lam) ^ k ≤ normMinDens q (k * m) (by omega) lam := by
  induction k with
  | zero =>
    simp [normMinDens_zero q hq (by omega) hlam]
  | succ k ih =>
    rw [pow_succ, show (k + 1) * m = k * m + m by ring]
    have hmul := mul_le_mul_of_nonneg_right ih (normMinDens_pos (n := m) hq hq5 hW hlam).le
    exact hmul.trans (normMinDens_supermul hq hq5 hW hlam (k * m) m)

/-- **Fekete Limit Theorem (`tendsto_inv_mul_log_normMinDens`):**
`(1 / n) * log (normMinDens q n lam) → lambdaUnif q lam` as `n → ∞`. -/
theorem tendsto_inv_mul_log_normMinDens {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam))
      Filter.atTop (nhds (lambdaUnif q (by omega) lam)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `m ≥ 1` with `lambdaUnif - ε / 2 < (1 / m) * log (normMinDens m)`.
  have hlt_sup : lambdaUnif q (by omega) lam - ε / 2 <
      sSup {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam)} := by
    change lambdaUnif q (by omega) lam - ε / 2 < lambdaUnif q (by omega) lam
    linarith
  have hex : ∃ r ∈ {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam)},
      lambdaUnif q (by omega) lam - ε / 2 < r :=
    exists_lt_of_lt_csSup (lambdaUnif_set_nonempty q (by omega) lam) hlt_sup
  rcases hex with ⟨_, ⟨m, hm1, rfl⟩, hm_gt⟩
  set c_r : ℝ := Finset.inf' (Finset.range m) (Finset.nonempty_range_iff.mpr (by omega))
    (fun r => Real.log (normMinDens q r (by omega) lam))
  set B : ℝ := |Real.log (normMinDens q m (by omega) lam)| + |c_r| + 1
  have hB_pos : 0 < B := by positivity
  set N0 : ℕ := max 1 (Nat.ceil (2 * B / ε) + 1)
  refine ⟨N0, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hup := inv_mul_log_normMinDens_le_lambdaUnif hq hq5 hW hlam hn1
  -- Euclidean division `n = k * m + r`, `r < m`.
  set k : ℕ := n / m
  set r : ℕ := n % m
  have hdiv : k * m + r = n := by rw [mul_comm]; exact Nat.div_add_mod n m
  have hr_lt : r < m := Nat.mod_lt n (by omega)
  have hsuper : (normMinDens q m (by omega) lam) ^ k * normMinDens q r (by omega) lam ≤
      normMinDens q n (by omega) lam := by
    rw [← hdiv]
    exact (mul_le_mul_of_nonneg_right (normMinDens_pow_le_mul hq hq5 hW hlam m k)
      (normMinDens_pos hq hq5 hW hlam).le).trans (normMinDens_supermul hq hq5 hW hlam (k * m) r)
  have hlog_ge : (k : ℝ) * Real.log (normMinDens q m (by omega) lam) +
      Real.log (normMinDens q r (by omega) lam) ≤ Real.log (normMinDens q n (by omega) lam) := by
    have h1 := Real.log_le_log (mul_pos (pow_pos (normMinDens_pos hq hq5 hW hlam) k)
      (normMinDens_pos hq hq5 hW hlam)) hsuper
    rwa [Real.log_mul (pow_pos (normMinDens_pos hq hq5 hW hlam) k).ne'
      (normMinDens_pos hq hq5 hW hlam).ne', Real.log_pow] at h1
  have hcr_le : c_r ≤ Real.log (normMinDens q r (by omega) lam) :=
    Finset.inf'_le _ (Finset.mem_range.mpr hr_lt)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_cast : (n : ℝ) / (m : ℝ) - 1 ≤ (k : ℝ) := by
    have h1 : (k : ℝ) * (m : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
    have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr_lt.le
    rw [div_sub_one hm_pos.ne', div_le_iff₀ hm_pos]
    linarith
  have hlogm_np : Real.log (normMinDens q m (by omega) lam) ≤ 0 :=
    Real.log_nonpos (normMinDens_pos hq hq5 hW hlam).le (normMinDens_le_one hq hq5 hW hlam)
  have hk_mul : (k : ℝ) * Real.log (normMinDens q m (by omega) lam) ≥
      ((n : ℝ) / (m : ℝ)) * Real.log (normMinDens q m (by omega) lam) := by
    have hkm_le : (k : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      have h1 : (k : ℝ) * (m : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      rw [le_div_iff₀ hm_pos]
      linarith [Nat.cast_nonneg (α := ℝ) r]
    exact mul_le_mul_of_nonpos_right hkm_le hlogm_np
  have hlow_n : (n : ℝ) * ((m : ℝ)⁻¹ * Real.log (normMinDens q m (by omega) lam)) + c_r ≤
      Real.log (normMinDens q n (by omega) lam) := by
    have : ((n : ℝ) / (m : ℝ)) * Real.log (normMinDens q m (by omega) lam) =
        (n : ℝ) * ((m : ℝ)⁻¹ * Real.log (normMinDens q m (by omega) lam)) := by
      rw [div_eq_mul_inv, mul_assoc]
    linarith
  have hlow_div : (m : ℝ)⁻¹ * Real.log (normMinDens q m (by omega) lam) - B / (n : ℝ) ≤
      (n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam) := by
    have h1 := mul_le_mul_of_nonneg_left hlow_n (inv_nonneg.mpr hn_pos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at h1
    have hcr_ge : -B ≤ c_r := by dsimp only [B]; linarith [neg_abs_le c_r, abs_nonneg (Real.log (normMinDens q m (by omega) lam))]
    have h2 : -(B / (n : ℝ)) ≤ (n : ℝ)⁻¹ * c_r := by
      rw [div_eq_inv_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left hcr_ge (inv_nonneg.mpr hn_pos.le)
    linarith
  have hBn_lt : B / (n : ℝ) < ε / 2 := by
    have hle : Nat.ceil (2 * B / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hlt_r : 2 * B / ε < (n : ℝ) := by
      have hc : 2 * B / ε ≤ (Nat.ceil (2 * B / ε) : ℝ) := Nat.le_ceil _
      have h1 : (Nat.ceil (2 * B / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hle
      linarith
    rw [div_lt_iff₀ hn_pos]
    have := (div_lt_iff₀ hε).mp hlt_r
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## Section 2 — Wall 9 (`W9-Nec`) & `ColdPointExclusionQ` (Asymptotic Completeness) -/

/-- Iterative lifting of a level-`k0` feasible witness to any level `k0 + d` with identical `sup`. -/
lemma exists_feasible_lift_le {q k0 : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk0 : 2 ≤ k0)
    {lam : ℝ} (hlam : 1 < lam) {c : Fin (q ^ (k0 - 1)) → ℝ} (hc : IsFeasible_q q k0 hq3 hk0 lam c)
    (M : ℝ) (hM : ∀ i, c i ≤ M) (d : ℕ) :
    ∃ c' : Fin (q ^ (k0 + d - 1)) → ℝ,
      IsFeasible_q q (k0 + d) hq3 (by omega) lam c' ∧ ∀ i, c' i ≤ M := by
  induction d with
  | zero => exact ⟨c, hc, hM⟩
  | succ d ih =>
    rcases ih with ⟨c_d, hcd_feas, hcd_le⟩
    have hlift := isFeasible_q_lift hq hq3 (k := k0 + d) (by omega) (by linarith) hcd_feas
    refine ⟨fun i => c_d (projQ q (k0 + d + 1) hq3 (by omega) i), hlift, fun i => hcd_le _⟩

/-- **Wall 9 (`W9-Nec`, Finite-Scale Necessity of `G3A`):**
If `lam > 1` is feasible at ANY finite level `k0 ≥ 2` with witness `c` (`M_c := sup c ≥ 1`),
then for EVERY `n : ℕ`:
`M_c⁻¹ * (phiBalance q lam)^n ≤ normMinDens q n _ lam`,
equivalently `(C1_q q lam / M_c) * (phiBalance q lam)^n ≤ minTiltedDensity_q q (n + 1) _ lam`. -/
theorem wall9_necessity_minTiltedDensity {q k0 : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk0 : 2 ≤ k0) {lam : ℝ} (hlam : 1 < lam)
    {c : Fin (q ^ (k0 - 1)) → ℝ} (hc : IsFeasible_q q k0 (by omega) hk0 lam c) :
    let M : ℝ := (Finset.univ : Finset (Fin (q ^ (k0 - 1)))).sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pow_pos hq.pos⟩⟩) c
    0 < M ∧ ∀ n : ℕ,
      (C1_q q lam / M) * (phiBalance (q : ℝ) lam) ^ n ≤
        minTiltedDensity_q q (n + 1) (by omega) (Nat.succ_pos n) lam := by
  intro M
  have hM_ge1 : 1 ≤ M :=
    (hc.1 ⟨0, Nat.pow_pos hq.pos⟩).trans (Finset.le_sup' c (Finset.mem_univ _))
  have hM_pos : 0 < M := by linarith
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  have hphi_pos : 0 < phiBalance (q : ℝ) lam := phiBalance_pos_of_one_lt (by positivity) hlam
  refine ⟨hM_pos, fun n => ?_⟩
  rcases exists_feasible_lift_le hq (by omega) hk0 hlam hc M
    (fun i => Finset.le_sup' c (Finset.mem_univ i)) n with ⟨cK, hcK_feas, hcK_le⟩
  have hcK_F : ∀ i, cK i ≤ F_KL_q q (k0 + n) (by omega) (by omega) lam cK i :=
    F_KL_q_ge_self hq hq5 hW (k := k0 + n) (by omega) hlam hcK_feas.2
  -- 3-line induction on `j ≤ n`: `cK i ≤ (M / C1) * Phi^{-j} * tiltedDensity_q q (k0 + n) (j + 1) _ lam i`.
  have hind : ∀ j : ℕ, j ≤ n → ∀ i : Fin (q ^ (k0 + n - 1)),
      cK i ≤ (M / C1_q q lam) * (phiBalance (q : ℝ) lam)⁻¹ ^ j *
        tiltedDensity_q q (k0 + n) (j + 1) (by omega) (Nat.succ_pos j) lam i := by
    intro j
    induction j with
    | zero =>
      intro _ i
      rw [pow_zero, mul_one, tiltedDensity_q_one_eq_C1, div_mul_cancel₀ _ hC1.ne']
      exact hcK_le i
    | succ j ih =>
      intro hj i
      have h1 := (hcK_F i).trans (F_KL_q_mono hq (by omega) (by omega) hlam (ih (by omega)) i)
      have hcoef_nn : 0 ≤ (M / C1_q q lam) * (phiBalance (q : ℝ) lam)⁻¹ ^ j := by positivity
      rw [F_KL_q_smul_nonneg (by omega) (by omega) lam hcoef_nn] at h1
      have heq_f := F_KL_q_tilted_level_eq hq hq5 hW (by omega) (m := j + 2) (by omega) (by omega) hlam i
      have hcongr : tiltedDensity_q q (k0 + n) (j + 2 - 1) (by omega) (by omega) lam =
          tiltedDensity_q q (k0 + n) (j + 1) (by omega) (Nat.succ_pos j) lam :=
        funext fun z => tiltedDensity_q_congr_m (by omega) (by omega) (Nat.succ_pos j) (by omega) lam z
      rw [hcongr] at heq_f
      rw [heq_f] at h1
      calc
        cK i ≤ (M / C1_q q lam) * (phiBalance (q : ℝ) lam)⁻¹ ^ j *
            ((phiBalance (q : ℝ) lam)⁻¹ * tiltedDensity_q q (k0 + n) (j + 2) (by omega) (by omega) lam i) := h1
        _ = (M / C1_q q lam) * (phiBalance (q : ℝ) lam)⁻¹ ^ (j + 1) *
            tiltedDensity_q q (k0 + n) (j + 2) (by omega) (by omega) lam i := by rw [pow_succ]; ring
  refine le_minTiltedDensity_q (by omega) (Nat.succ_pos n) fun r => ?_
  -- Lift `r : Fin (q^n)` to `i : Fin (q^(k0 + n - 1))` with `projToQ q (k0 + n) (n + 1) i = r`.
  have hlt : r.val < q ^ (k0 + n - 1) :=
    lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right hq.pos (by omega))
  let i : Fin (q ^ (k0 + n - 1)) := ⟨r.val, hlt⟩
  have hproj : projToQ q (k0 + n) (n + 1) (by omega) i = r := by
    apply Fin.ext
    change r.val % q ^ n = r.val
    exact Nat.mod_eq_of_lt r.isLt
  have hfin := (hcK_feas.1 i).trans (hind n le_rfl i)
  rw [tiltedDensity_q_lift_eq (by omega) (Nat.succ_pos n) (by omega), hproj] at hfin
  have hpos_fac : 0 < (C1_q q lam / M) * (phiBalance (q : ℝ) lam) ^ n := by positivity
  have hmul := mul_le_mul_of_nonneg_left hfin hpos_fac.le
  rw [mul_one] at hmul
  have hcancel : (C1_q q lam / M) * (phiBalance (q : ℝ) lam) ^ n *
      ((M / C1_q q lam) * (phiBalance (q : ℝ) lam)⁻¹ ^ n *
        tiltedDensity_q q (n + 1) (n + 1) (by omega) (Nat.succ_pos n) lam r) =
      tiltedDensity_q q (n + 1) (n + 1) (by omega) (Nat.succ_pos n) lam r := by
    rw [inv_pow]
    field_simp [hM_pos.ne', hC1.ne', (pow_pos hphi_pos n).ne']
  rwa [hcancel] at hmul

/-- **Wall 9 (`W9-Nec`, Asymptotic Necessity on `lambdaUnif`):**
Any `lam > 1` feasible at any finite level `k0 ≥ 2` satisfies `log (phiBalance q lam) ≤ lambdaUnif q lam`. -/
theorem wall9_necessity_lambdaUnif {q k0 : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk0 : 2 ≤ k0) {lam : ℝ} (hlam : 1 < lam)
    (hfeas : ∃ c, IsFeasible_q q k0 (by omega) hk0 lam c) :
    Real.log (phiBalance (q : ℝ) lam) ≤ lambdaUnif q (by omega) lam := by
  rcases hfeas with ⟨c, hc⟩
  rcases wall9_necessity_minTiltedDensity hq hq5 hW hk0 hlam hc with ⟨hM_pos, hbound⟩
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  have hphi_pos : 0 < phiBalance (q : ℝ) lam := phiBalance_pos_of_one_lt (by positivity) hlam
  set M : ℝ := (Finset.univ : Finset (Fin (q ^ (k0 - 1)))).sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pow_pos hq.pos⟩⟩) c
  have hseq_le : ∀ n : ℕ, 1 ≤ n →
      Real.log (phiBalance (q : ℝ) lam) - (n : ℝ)⁻¹ * Real.log M ≤
        (n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnorm : M⁻¹ * (phiBalance (q : ℝ) lam) ^ n ≤ normMinDens q n (by omega) lam := by
      unfold normMinDens
      have h1 := mul_le_mul_of_nonneg_left (hbound n) (inv_nonneg.mpr hC1.le)
      have hlhs : (C1_q q lam)⁻¹ * ((C1_q q lam / M) * (phiBalance (q : ℝ) lam) ^ n) =
          M⁻¹ * (phiBalance (q : ℝ) lam) ^ n := by field_simp [hC1.ne', hM_pos.ne']
      rwa [hlhs] at h1
    have hlog := Real.log_le_log (mul_pos (inv_pos.mpr hM_pos) (pow_pos hphi_pos n)) hnorm
    rw [Real.log_mul (inv_pos.mpr hM_pos).ne' (pow_pos hphi_pos n).ne',
      Real.log_inv, Real.log_pow] at hlog
    have hdiv := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hdiv
    linarith
  have htend_lhs : Filter.Tendsto (fun n : ℕ => Real.log (phiBalance (q : ℝ) lam) - (n : ℝ)⁻¹ * Real.log M)
      Filter.atTop (nhds (Real.log (phiBalance (q : ℝ) lam))) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log M) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log M)
    simpa using tendsto_const_nhds.sub h0
  exact le_of_tendsto_of_tendsto htend_lhs (tendsto_inv_mul_log_normMinDens hq hq5 hW hlam)
    (Filter.eventually_atTop.mpr ⟨1, hseq_le⟩)

/-- **Wall 9 Convergence Necessity (`wall9_necessity_of_tendsto_lambdaK_q`):**
Without assuming downward closure of `feasibleSet_q`, convergence `lambdaK_q q k → lamCrit q`
forces `∃ lam ∈ (lamCrit q - ε, lamCrit q), -ε < lambdaUnif q lam` for every `ε > 0`
(i.e. `limsup_{lam ↑ lamCrit q} lambdaUnif q lam = 0`). -/
theorem wall9_necessity_of_tendsto_lambdaK_q {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (hconv : Filter.Tendsto
      (fun k : ℕ => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      Filter.atTop (nhds (lamCrit (q : ℝ)))) :
    ∀ ε : ℝ, 0 < ε → ∃ lam ∈ Set.Ioo (lamCrit (q : ℝ) - ε) (lamCrit (q : ℝ)),
      1 < lam ∧ -ε < lambdaUnif q (by omega) lam := by
  intro ε hε
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have hL_gt1 : 1 < lamCrit (q : ℝ) := (lamCrit_mem_Ioo hq4).1
  -- Continuity of `log (phiBalance q lam)` at `lamCrit q` (value `log 1 = 0`).
  have hcont_phi : ContinuousAt (fun x : ℝ => Real.log (phiBalance (q : ℝ) x)) (lamCrit (q : ℝ)) := by
    have hphi_pos : phiBalance (q : ℝ) (lamCrit (q : ℝ)) ≠ 0 :=
      (phiBalance_pos_of_one_lt (by positivity) hL_gt1).ne'
    have hcont1 : ContinuousAt (phiBalance (q : ℝ)) (lamCrit (q : ℝ)) := by
      unfold phiBalance
      refine ContinuousAt.div ?_ ?_ (Real.rpow_pos_of_pos (by linarith) _).ne'
      · exact continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
      · exact continuousAt_id.rpow continuousAt_const (Or.inl (ne_of_gt (show (0 : ℝ) < lamCrit (q : ℝ) by linarith)))
    exact (Real.continuousAt_log hphi_pos).comp hcont1
  have hlog_at_L : Real.log (phiBalance (q : ℝ) (lamCrit (q : ℝ))) = 0 := by
    rw [phiBalance_lamCrit hq4, Real.log_one]
  rcases Metric.continuousAt_iff.mp hcont_phi ε hε with ⟨δ, hδ_pos, hδ⟩
  set δ' : ℝ := min δ (min ε (lamCrit (q : ℝ) - 1))
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (lt_min hε (by linarith))
  rcases Metric.tendsto_atTop.mp hconv δ' hδ'_pos with ⟨K0, hK0⟩
  set k : ℕ := max 2 K0
  have hk2 : 2 ≤ k := le_max_left 2 K0
  have hdist := hK0 k (le_max_right 2 K0)
  simp only [hk2, ↓reduceDIte] at hdist
  set lam : ℝ := lambdaK_q q k (by omega) hk2
  have hlam_mem := lambdaK_q_mem_Ioo hq hq5 hW hk2
  rcases lambdaK_q_attained hq hq5 hW hk2 with ⟨cK, hcK_feas, _⟩
  have hlam_close : |lam - lamCrit (q : ℝ)| < δ' := by rwa [Real.dist_eq] at hdist
  have hlam_gt : lamCrit (q : ℝ) - ε < lam := by
    have h1 := (abs_lt.mp hlam_close).1
    have h2 : δ' ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hlog_gt : -ε < Real.log (phiBalance (q : ℝ) lam) := by
    have hdist_δ : dist lam (lamCrit (q : ℝ)) < δ :=
      lt_of_lt_of_le (by rwa [Real.dist_eq]) (min_le_left _ _)
    have hphi_d := hδ hdist_δ
    rw [Real.dist_eq, hlog_at_L, sub_zero, abs_lt] at hphi_d
    exact hphi_d.1
  have hW9 := wall9_necessity_lambdaUnif hq hq5 hW hk2 hlam_mem.1 ⟨cK, hcK_feas⟩
  exact ⟨lam, ⟨hlam_gt, hlam_mem.2⟩, hlam_mem.1, lt_of_lt_of_le hlog_gt hW9⟩

/-- **Asymptotic Completeness of `golden_bridge` (`lambdaK_q_ge_of_log_phiBalance_lt_lambdaUnif`):**
Whenever `lam ∈ (1, lamCrit q)` satisfies `log (phiBalance q lam) < lambdaUnif q lam`, an explicit
strictly positive single-jump `golden_bridge` weight vector yields `∀ k ≥ M, lam ≤ lambdaK_q q k`. -/
theorem lambdaK_q_ge_of_log_phiBalance_lt_lambdaUnif {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)))
    (hlt : Real.log (phiBalance (q : ℝ) lam) < lambdaUnif q (by omega) lam) :
    ∃ (M : ℕ) (_ : 2 ≤ M), ∀ (k : ℕ) (hk : M ≤ k), lam ≤ lambdaK_q q k (by omega) (by omega) := by
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam.1
  have hphi_pos : 0 < phiBalance (q : ℝ) lam := phiBalance_pos_of_one_lt (by positivity) hlam.1
  -- Pick `n ≥ 1` with `log (phiBalance q lam) < n⁻¹ * log (normMinDens q n lam)`, i.e. `Phi^n < m_n`.
  rcases exists_lt_of_lt_csSup (lambdaUnif_set_nonempty q (by omega) lam) hlt with
    ⟨_, ⟨n, hn1, rfl⟩, hn_gt⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hphi_pow_lt : (phiBalance (q : ℝ) lam) ^ n < normMinDens q n (by omega) lam := by
    have hlog_lt : Real.log ((phiBalance (q : ℝ) lam) ^ n) <
        Real.log (normMinDens q n (by omega) lam) := by
      rw [Real.log_pow]
      exact (lt_inv_mul_iff₀ hn_pos).mp hn_gt
    exact (Real.log_lt_log_iff (pow_pos hphi_pos n) (normMinDens_pos hq hq5 hW hlam.1)).mp hlog_lt
  set mn : ℝ := normMinDens q n (by omega) lam
  have hmn_pos : 0 < mn := normMinDens_pos hq hq5 hW hlam.1
  set ε : ℝ := (1 - (phiBalance (q : ℝ) lam) ^ n / mn) / 2
  have hratio_lt1 : (phiBalance (q : ℝ) lam) ^ n / mn < 1 := (div_lt_one hmn_pos).mpr hphi_pow_lt
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have h1ε_ge : (phiBalance (q : ℝ) lam) ^ n / mn ≤ 1 - ε := by dsimp only [ε]; linarith
  refine ⟨n + 1, by omega, fun k hk => ?_⟩
  let w : Fin k → ℝ := fun j =>
    if j.val < n then (phiBalance (q : ℝ) lam)⁻¹ ^ j.val
    else ε * (phiBalance (q : ℝ) lam)⁻¹ ^ j.val
  have hw_pos : ∀ j : Fin k, 0 < w j := fun j => by
    dsimp only [w]
    split_ifs
    · exact pow_pos (inv_pos.mpr hphi_pos) _
    · exact mul_pos hε_pos (pow_pos (inv_pos.mpr hphi_pos) _)
  refine lambdaK_q_ge_of_golden_bridge hq hq5 hW (by omega) hlam.1 hlam.2 w hw_pos fun i => ?_
  have hw0 : w ⟨0, by omega⟩ = 1 := by
    dsimp only [w]
    have : 0 < n := by omega
    simp [this]
  -- Every summand vanishes except `m = n - 1`, where `(w_{n-1}/Phi - w_n) = (1 - ε) * Phi^{-n}`.
  let m0 : Fin (k - 1) := ⟨n - 1, by omega⟩
  have hsum_single :
      ∑ m : Fin (k - 1),
          (w ⟨m.val, by omega⟩ / phiBalance (q : ℝ) lam - w ⟨m.val + 1, by omega⟩) *
            tiltedDensity_q q k (m.val + 2) (by omega) (by omega) lam i =
        (1 - ε) * (phiBalance (q : ℝ) lam)⁻¹ ^ n *
          tiltedDensity_q q k (n + 1) (by omega) (by omega) lam i := by
    rw [Finset.sum_eq_single m0]
    · have hm0_val : m0.val = n - 1 := rfl
      have hlt1 : m0.val < n := by omega
      have hnot2 : ¬ m0.val + 1 < n := by omega
      have hm0_add1 : m0.val + 1 = n := by omega
      have hm0_add2 : m0.val + 2 = n + 1 := by omega
      dsimp only [w]
      simp only [hlt1, hm0_add1, lt_irrefl, ↓reduceIte]
      have hdiv_pow : (phiBalance (q : ℝ) lam)⁻¹ ^ m0.val / phiBalance (q : ℝ) lam =
          (phiBalance (q : ℝ) lam)⁻¹ ^ n := by
        rw [div_eq_mul_inv, ← pow_succ, hm0_add1]
      rw [hdiv_pow]
      have hdens_eq : tiltedDensity_q q k (m0.val + 2) (by omega) (by omega) lam i =
          tiltedDensity_q q k (n + 1) (by omega) (by omega) lam i :=
        tiltedDensity_q_congr_m (by omega) (by omega) (by omega) hm0_add2 lam i
      rw [hdens_eq]; ring
    · intro m _ hm_ne
      have hne_val : m.val ≠ n - 1 := fun h => hm_ne (Fin.ext h)
      dsimp only [w]
      by_cases hlt_m : m.val < n
      · have hlt_m1 : m.val + 1 < n := by omega
        simp only [hlt_m, hlt_m1, ↓reduceIte]
        have : (phiBalance (q : ℝ) lam)⁻¹ ^ m.val / phiBalance (q : ℝ) lam -
            (phiBalance (q : ℝ) lam)⁻¹ ^ (m.val + 1) = 0 := by
          rw [div_eq_mul_inv, ← pow_succ, sub_self]
        rw [this, zero_mul]
      · have hnot_m1 : ¬ m.val + 1 < n := by omega
        simp only [hlt_m, hnot_m1, ↓reduceIte]
        have : ε * (phiBalance (q : ℝ) lam)⁻¹ ^ m.val / phiBalance (q : ℝ) lam -
            ε * (phiBalance (q : ℝ) lam)⁻¹ ^ (m.val + 1) = 0 := by
          rw [div_eq_mul_inv, mul_assoc, ← pow_succ, sub_self]
        rw [this, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ m0) hnot
  rw [hsum_single, hw0, one_mul]
  have hdens_ge : C1_q q lam * mn ≤ tiltedDensity_q q k (n + 1) (by omega) (by omega) lam i := by
    rw [tiltedDensity_q_lift_eq (by omega) (Nat.succ_pos n) (by omega)]
    dsimp only [mn]
    unfold normMinDens
    rw [← mul_assoc, mul_inv_cancel₀ hC1.ne', one_mul]
    exact minTiltedDensity_q_le (by omega) (Nat.succ_pos n) lam _
  have hcoef_nn : 0 ≤ (1 - ε) * (phiBalance (q : ℝ) lam)⁻¹ ^ n :=
    mul_nonneg (by linarith [div_nonneg (pow_nonneg hphi_pos.le n) hmn_pos.le])
      (pow_nonneg (inv_nonneg.mpr hphi_pos.le) n)
  have hprod_ge : C1_q q lam ≤
      (1 - ε) * (phiBalance (q : ℝ) lam)⁻¹ ^ n * (C1_q q lam * mn) := by
    have h1 : 1 ≤ (1 - ε) * (phiBalance (q : ℝ) lam)⁻¹ ^ n * mn := by
      have h2 := mul_le_mul_of_nonneg_right h1ε_ge (mul_nonneg (pow_nonneg (inv_nonneg.mpr hphi_pos.le) n) hmn_pos.le)
      have hlhs : (phiBalance (q : ℝ) lam) ^ n / mn * ((phiBalance (q : ℝ) lam)⁻¹ ^ n * mn) = 1 := by
        rw [inv_pow]; field_simp [hmn_pos.ne', (pow_pos hphi_pos n).ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hC1.le
    linarith
  have hfin := hprod_ge.trans (mul_le_mul_of_nonneg_left hdens_ge hcoef_nn)
  linarith

/-! ## Section 3 — Exact 5-Way Pointwise-to-Uniform Collapse (`ZAdic q`) -/

/-- Pointwise `limsup` exponent on `ZAdic q`: `inf_x limsup_n n⁻¹ log (normDensZAdic n x)`. -/
def lambdaPtLimsup (q : ℕ) (hq : 3 ≤ q) (lam : ℝ) : ℝ :=
  sInf (Set.range fun x : ZAdic q =>
    Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n hq lam x)) Filter.atTop)

/-- Pointwise `liminf` exponent on `ZAdic q`: `inf_x liminf_n n⁻¹ log (normDensZAdic n x)`. -/
def lambdaPtLiminf (q : ℕ) (hq : 3 ≤ q) (lam : ℝ) : ℝ :=
  sInf (Set.range fun x : ZAdic q =>
    Filter.liminf (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n hq lam x)) Filter.atTop)

lemma normDensZAdic_seq_bounds {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) (x : ZAdic q) :
    (∀ n : ℕ, 1 ≤ n →
      Real.log (normMinDens q 1 (by omega) lam) ≤
        (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x) ≤ Real.log (q : ℝ)) := by
  have hm1_pos : 0 < normMinDens q 1 (by omega) lam := normMinDens_pos hq hq5 hW hlam
  constructor
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow : (normMinDens q 1 (by omega) lam) ^ n ≤ normDensZAdic q n (by omega) lam x := by
      have h1 := normMinDens_pow_le_mul hq hq5 hW hlam 1 n
      rw [mul_one] at h1
      exact h1.trans (normMinDens_le_normTiltedDens hq (by omega) hlam _)
    have hlog := Real.log_le_log (pow_pos hm1_pos n) hpow
    rw [Real.log_pow] at hlog
    have hdiv := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hdiv
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hle : normDensZAdic q n (by omega) lam x ≤ (q : ℝ) ^ n :=
      normTiltedDens_le_q_pow hq hq5 hW hlam _
    have hlog := Real.log_le_log (normTiltedDens_pos hq hq5 hW hlam _) hle
    rw [Real.log_pow] at hlog
    have hdiv := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hdiv

/-- **4-Line Pointwise-to-Uniform Collapse (`lambdaPt_eq_lambdaUnif`):**
By compactness of `ZAdic q` + strong induction on the sub-factorization
`normMinDens q b _ lam * normTiltedDens q a _ lam (projToQ i) ≤ normTiltedDens q (a + b) _ lam i`,
`lambdaPtLiminf q lam = lambdaUnif q lam` and `lambdaPtLimsup q lam = lambdaUnif q lam`. -/
theorem lambdaPt_eq_lambdaUnif {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    lambdaPtLiminf q (by omega) lam = lambdaUnif q (by omega) lam ∧
    lambdaPtLimsup q (by omega) lam = lambdaUnif q (by omega) lam := by
  have : NeZero q := neZero_of_five_le hq5
  -- First show `lambdaUnif ≤ liminf_n n⁻¹ log (normDensZAdic n x) ≤ limsup_n n⁻¹ log (normDensZAdic n x)` for every `x`.
  have hle_pt : ∀ x : ZAdic q,
      lambdaUnif q (by omega) lam ≤
        Filter.liminf (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) Filter.atTop ∧
      Filter.liminf (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) Filter.atTop ≤
        Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) Filter.atTop := by
    intro x
    rcases normDensZAdic_seq_bounds hq hq5 hW hlam x with ⟨hlo, hhi⟩
    have hbd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) :=
      ⟨Real.log (q : ℝ), Filter.eventually_atTop.mpr ⟨1, hhi⟩⟩
    have hbd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) :=
      ⟨Real.log (normMinDens q 1 (by omega) lam), Filter.eventually_atTop.mpr ⟨1, hlo⟩⟩
    have hpt_ge : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam) ≤
          (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x) := fun n hn =>
      mul_le_mul_of_nonneg_left
        (Real.log_le_log (normMinDens_pos hq hq5 hW hlam)
          (normMinDens_le_normTiltedDens hq (by omega) hlam _)) (by positivity)
    have htend := tendsto_inv_mul_log_normMinDens hq hq5 hW hlam
    have hliminf_ge : lambdaUnif q (by omega) lam ≤
        Filter.liminf (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) Filter.atTop := by
      rw [← htend.liminf_eq]
      exact Filter.liminf_le_liminf (Filter.eventually_atTop.mpr ⟨1, hpt_ge⟩)
        htend.isBoundedUnder_ge hbd_above.isCoboundedUnder_ge
    exact ⟨hliminf_ge, Filter.liminf_le_limsup hbd_above hbd_below⟩
  have h1 : lambdaUnif q (by omega) lam ≤ lambdaPtLiminf q (by omega) lam := by
    refine le_csInf ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact (hle_pt x).1
  have h2 : lambdaPtLiminf q (by omega) lam ≤ lambdaPtLimsup q (by omega) lam := by
    refine le_csInf ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    have hbdd : BddBelow (Set.range fun y : ZAdic q =>
        Filter.liminf (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam y)) Filter.atTop) :=
      ⟨lambdaUnif q (by omega) lam, by rintro _ ⟨y, rfl⟩; exact (hle_pt y).1⟩
    exact (csInf_le hbdd ⟨x, rfl⟩).trans (hle_pt x).2
  -- Key 4-line collapse: `lambdaPtLimsup ≤ lambdaUnif` via compactness of `ZAdic q` + strong induction.
  have h3 : lambdaPtLimsup q (by omega) lam ≤ lambdaUnif q (by omega) lam := by
    by_contra hlt
    push Not at hlt
    set α : ℝ := (lambdaUnif q (by omega) lam + lambdaPtLimsup q (by omega) lam) / 2
    have hα_gt : lambdaUnif q (by omega) lam < α := by dsimp only [α]; linarith
    have hα_lt : α < lambdaPtLimsup q (by omega) lam := by dsimp only [α]; linarith
    have hbdd_sup : BddBelow (Set.range fun y : ZAdic q =>
        Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam y)) Filter.atTop) :=
      ⟨lambdaUnif q (by omega) lam, by rintro _ ⟨y, rfl⟩; exact (hle_pt y).1.trans (hle_pt y).2⟩
    -- For every `x : ZAdic q`, `∃ n ≥ 1` with `exp (α * n) ≤ normDensZAdic q n _ lam x`.
    have hcov : ∀ x : ZAdic q, ∃ n : ℕ, 1 ≤ n ∧
        Real.exp (α * (n : ℝ)) ≤ normDensZAdic q n (by omega) lam x := by
      intro x
      have hx_gt : α < Filter.limsup
          (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) Filter.atTop :=
        lt_of_lt_of_le hα_lt (csInf_le hbdd_sup ⟨x, rfl⟩)
      rcases normDensZAdic_seq_bounds hq hq5 hW hlam x with ⟨hlo, _⟩
      have hbd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
          (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) :=
        ⟨Real.log (normMinDens q 1 (by omega) lam), Filter.eventually_atTop.mpr ⟨1, hlo⟩⟩
      have hfreq := Filter.frequently_lt_of_lt_limsup hbd_below.isCoboundedUnder_le hx_gt
      rcases (Filter.frequently_atTop.mp hfreq) 1 with ⟨n, hn1, hngt⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      refine ⟨n, hn1, ?_⟩
      have hlog : α * (n : ℝ) < Real.log (normDensZAdic q n (by omega) lam x) := by
        have := (lt_inv_mul_iff₀ hn_pos).mp hngt
        linarith
      exact (Real.le_log_iff_exp_le (normTiltedDens_pos hq hq5 hW hlam _)).mp hlog.le
    -- Cover `ZAdic q` by open cylinders `cylinder q (n x) (x.1 (n x))`.
    choose nx hnx1 hnx_ge using hcov
    have hopen : ∀ x : ZAdic q, IsOpen (cylinder q (nx x) (x.1 (nx x))) :=
      fun x => isOpen_cylinder q (nx x) (x.1 (nx x))
    have hmem_cyl : ∀ x : ZAdic q, x ∈ cylinder q (nx x) (x.1 (nx x)) :=
      fun x => rfl
    rcases (isCompact_univ : IsCompact (Set.univ : Set (ZAdic q))).elim_finite_subcover
      (fun x => cylinder q (nx x) (x.1 (nx x))) hopen
      (fun x _ => Set.mem_iUnion.mpr ⟨x, hmem_cyl x⟩) with ⟨T, hT⟩
    set N : ℕ := T.sup nx + 1
    have hN1 : 1 ≤ N := by omega
    have hunif_hit : ∀ x : ZAdic q, ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
        Real.exp (α * (n : ℝ)) ≤ normDensZAdic q n (by omega) lam x := by
      intro x
      have hxT := hT (Set.mem_univ x)
      rw [Set.mem_iUnion₂] at hxT
      rcases hxT with ⟨y, hyT, hxy⟩
      refine ⟨nx y, hnx1 y, ?_, ?_⟩
      · have hle : nx y ≤ T.sup nx := Finset.le_sup hyT
        omega
      · have heq : x.1 (nx y) = y.1 (nx y) := hxy
        have hdens : normDensZAdic q (nx y) (by omega) lam x =
            normDensZAdic q (nx y) (by omega) lam y := by
          unfold normDensZAdic; simp [heq]
        rw [hdens]
        exact hnx_ge y
    -- Set `c := min_{0 ≤ j < N} exp (-α * j) * normMinDens q j _ lam > 0`.
    set c : ℝ := Finset.inf' (Finset.range N) (Finset.nonempty_range_iff.mpr (by omega))
      (fun j => Real.exp (-α * (j : ℝ)) * normMinDens q j (by omega) lam)
    have hc_pos : 0 < c := by
      rw [Finset.lt_inf'_iff]
      intro j _
      exact mul_pos (Real.exp_pos _) (normMinDens_pos hq hq5 hW hlam)
    -- Strong induction on `r : ℕ`: `c * exp (α * r) ≤ normMinDens q r _ lam`.
    have hstrong : ∀ r : ℕ, c * Real.exp (α * (r : ℝ)) ≤ normMinDens q r (by omega) lam := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        by_cases hrN : r < N
        · have hc_le : c ≤ Real.exp (-α * (r : ℝ)) * normMinDens q r (by omega) lam :=
            Finset.inf'_le _ (Finset.mem_range.mpr hrN)
          have hmul := mul_le_mul_of_nonneg_right hc_le (Real.exp_pos (α * (r : ℝ))).le
          have hcancel : Real.exp (-α * (r : ℝ)) * normMinDens q r (by omega) lam * Real.exp (α * (r : ℝ)) =
              normMinDens q r (by omega) lam := by
            rw [mul_comm (Real.exp (-α * (r : ℝ))), mul_assoc, ← Real.exp_add]
            simp
          rwa [hcancel] at hmul
        · have hr_ge : N ≤ r := by omega
          have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
          unfold normMinDens
          have hle_min : C1_q q lam * (c * Real.exp (α * (r : ℝ))) ≤
              minTiltedDensity_q q (r + 1) (by omega) (Nat.succ_pos r) lam := by
            refine le_minTiltedDensity_q (by omega) (Nat.succ_pos r) fun i => ?_
            -- Lift `i : Fin (q^r)` to `x : ZAdic q` with `(x.1 r).val = i.val`!
            let x : ZAdic q := (i.val : ZAdic q)
            have : NeZero (q ^ r) := neZero_pow_of_five_le hq5 r
            rcases hunif_hit x with ⟨n, hn1, hnN, hn_ge⟩
            have hnr : n ≤ r := le_trans hnN hr_ge
            have hih := ih (r - n) (by omega)
            have hsum_nr : n + (r - n) = r := Nat.add_sub_of_le hnr
            -- Sub-factorization with `a = n`, `b = r - n`:
            let iCast : Fin (q ^ (n + (r - n))) := Fin.cast (by congr 1; omega) i
            have hsub := normMinDens_mul_normTiltedDens_le hq hq5 hW hlam n (r - n) iCast
            have hproj_eq :
                projToQ q (n + (r - n) + 1) (n + 1) (by omega) iCast =
                ⟨(x.1 n).val, (x.1 n).val_lt⟩ := by
              have : NeZero (q ^ n) := neZero_pow_of_five_le hq5 n
              apply Fin.ext
              have hnat : ∀ m : ℕ, ((m : ZAdic q).1 n) = (m : ZMod (q ^ n)) := by
                intro m
                induction m with
                | zero => rfl
                | succ k ihk => simp [ZAdic.add_val, ihk]
              have hx_n : x.1 n = (i.val : ZMod (q ^ n)) := hnat i.val
              change iCast.val % q ^ n = (x.1 n).val
              rw [hx_n, ZMod.val_natCast]; rfl
            have hdens_eq :
                normTiltedDens q (n + (r - n)) (by omega) lam iCast =
                normTiltedDens q r (by omega) lam i :=
              normTiltedDens_congr (by omega) hsum_nr lam iCast
            rw [hproj_eq, hdens_eq] at hsub
            dsimp only [normDensZAdic] at hn_ge
            have hnorm_ge : c * Real.exp (α * (r : ℝ)) ≤ normTiltedDens q r (by omega) lam i := by
              have hprod : c * Real.exp (α * (r : ℝ)) =
                  (c * Real.exp (α * ((r - n : ℕ) : ℝ))) * Real.exp (α * (n : ℝ)) := by
                rw [mul_assoc, ← Real.exp_add]
                congr 2
                have hcast : ((r - n : ℕ) : ℝ) + (n : ℝ) = (r : ℝ) := by
                  exact_mod_cast Nat.sub_add_cancel hnr
                rw [← mul_add, hcast]
              rw [hprod]
              exact (mul_le_mul hih hn_ge (Real.exp_pos _).le (normMinDens_pos hq hq5 hW hlam).le).trans hsub
            have hmul := mul_le_mul_of_nonneg_left hnorm_ge hC1.le
            unfold normTiltedDens at hmul
            rwa [mul_inv_cancel_left₀ hC1.ne'] at hmul
          have hmul := mul_le_mul_of_nonneg_left hle_min (inv_nonneg.mpr hC1.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hC1.ne', one_mul] at hmul
    -- Taking `r⁻¹ * log` as `r → ∞` gives `α ≤ lambdaUnif`, contradicting `lambdaUnif < α`!
    have hα_le : α ≤ lambdaUnif q (by omega) lam := by
      have hseq : ∀ r : ℕ, 1 ≤ r →
          α + (r : ℝ)⁻¹ * Real.log c ≤ (r : ℝ)⁻¹ * Real.log (normMinDens q r (by omega) lam) := by
        intro r hr
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        have hlog := Real.log_le_log (mul_pos hc_pos (Real.exp_pos _)) (hstrong r)
        rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
        have hdiv := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hr_pos.le)
        rw [mul_add, mul_comm α (r : ℝ), ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] at hdiv
        linarith
      have htend_lhs : Filter.Tendsto (fun r : ℕ => α + (r : ℝ)⁻¹ * Real.log c) Filter.atTop (nhds α) := by
        have h0 : Filter.Tendsto (fun r : ℕ => (r : ℝ)⁻¹ * Real.log c) Filter.atTop (nhds 0) := by
          simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log c)
        simpa using tendsto_const_nhds.add h0
      exact le_of_tendsto_of_tendsto htend_lhs (tendsto_inv_mul_log_normMinDens hq hq5 hW hlam)
        (Filter.eventually_atTop.mpr ⟨1, hseq⟩)
    linarith
  exact ⟨le_antisymm (h2.trans h3) h1, le_antisymm h3 (h1.trans h2)⟩

/-- **Pointwise Cold-Point Exclusion Theorem (`tendsto_lambdaK_q_of_coldPointExclusion`):**
If along some sequence `lamSeq j ↑ lamCrit q` inside `(1, lamCrit q)` we have
`log (phiBalance q (lamSeq j)) < lambdaPtLimsup q (lamSeq j)`, then `lambdaK_q q k → lamCrit q`. -/
theorem tendsto_lambdaK_q_of_coldPointExclusion {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (lamSeq : ℕ → ℝ)
    (hmem : ∀ j, lamSeq j ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)))
    (htend : Filter.Tendsto lamSeq Filter.atTop (nhds (lamCrit (q : ℝ))))
    (hcold : ∀ j, Real.log (phiBalance (q : ℝ) (lamSeq j)) < lambdaPtLimsup q (by omega) (lamSeq j)) :
    Filter.Tendsto
      (fun k : ℕ => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      Filter.atTop (nhds (lamCrit (q : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp htend ε hε with ⟨J, hJ⟩
  have hj_dist := hJ J le_rfl
  rw [Real.dist_eq, abs_lt] at hj_dist
  have hlt_unif : Real.log (phiBalance (q : ℝ) (lamSeq J)) < lambdaUnif q (by omega) (lamSeq J) := by
    rw [← (lambdaPt_eq_lambdaUnif hq hq5 hW (hmem J).1).2]
    exact hcold J
  rcases lambdaK_q_ge_of_log_phiBalance_lt_lambdaUnif hq hq5 hW (hmem J) hlt_unif with
    ⟨M, hM2, hM⟩
  refine ⟨M, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := le_trans hM2 hk
  simp only [hk2, ↓reduceDIte]
  have hle_crit := lambdaK_q_le_lamCrit hq hq5 hW hk2
  have hge_J := hM k hk
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Lower local dimension `d_lower(μ_{q,ρ}, x) = liminf_n (-log (q^{-n} * normDensZAdic n x)) / (n log q)`. -/
def lowerLocalDim (q : ℕ) (hq : 3 ≤ q) (lam : ℝ) (x : ZAdic q) : ℝ :=
  Filter.liminf
    (fun n : ℕ => -Real.log (((q : ℝ) ^ n)⁻¹ * normDensZAdic q n hq lam x) / ((n : ℝ) * Real.log (q : ℝ)))
    Filter.atTop

/-- **Local-Dimension Equivalence (`lambdaUnif_eq_one_sub_sup_lowerLocalDim`):**
`lambdaUnif q lam = (1 - sup_x lowerLocalDim q lam x) * log q`. -/
theorem lambdaUnif_eq_one_sub_sup_lowerLocalDim {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    lambdaUnif q (by omega) lam =
      (1 - sSup (Set.range (lowerLocalDim q (by omega) lam))) * Real.log (q : ℝ) := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hpt : ∀ x : ZAdic q,
      lowerLocalDim q (by omega) lam x =
        1 - (Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x))
          Filter.atTop) / Real.log (q : ℝ) := by
    intro x
    rcases normDensZAdic_seq_bounds hq hq5 hW hlam x with ⟨hlo, hhi⟩
    have hbd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) :=
      ⟨Real.log (q : ℝ), Filter.eventually_atTop.mpr ⟨1, hhi⟩⟩
    have hbd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) :=
      ⟨Real.log (normMinDens q 1 (by omega) lam), Filter.eventually_atTop.mpr ⟨1, hlo⟩⟩
    have hcongr : ∀ᶠ n : ℕ in Filter.atTop,
        -Real.log (((q : ℝ) ^ n)⁻¹ * normDensZAdic q n (by omega) lam x) / ((n : ℝ) * Real.log (q : ℝ)) =
          1 - ((Real.log (q : ℝ))⁻¹ * ((n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x))) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
      rw [Real.log_mul (inv_pos.mpr hqpow_pos).ne' (normDensZAdic_pos hq hq5 hW hlam x).ne',
        Real.log_inv, Real.log_pow]
      field_simp [hn_pos.ne', hlogq.ne']
      ring
    unfold lowerLocalDim
    rw [Filter.liminf_congr hcongr]
    -- `liminf (1 - c * f) = 1 - c * limsup f` for `c > 0`!
    let f : ℕ → ℝ := fun n => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)
    let c : ℝ := (Real.log (q : ℝ))⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hlogq
    have hbd_g_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n => 1 - c * f n) := by
      refine ⟨1 - c * Real.log (normMinDens q 1 (by omega) lam),
        Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)⟩
      have h1 : c * Real.log (normMinDens q 1 (by omega) lam) ≤ c * f n :=
        mul_le_mul_of_nonneg_left (hlo n hn) hc_pos.le
      linarith only [h1]
    have hbd_g_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n => 1 - c * f n) := by
      refine ⟨1 - c * Real.log (q : ℝ),
        Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)⟩
      have h1 : c * f n ≤ c * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_left (hhi n hn) hc_pos.le
      linarith only [h1]
    have hlim_eq : Filter.liminf (fun n => 1 - c * f n) Filter.atTop =
        1 - c * Filter.limsup f Filter.atTop := by
      apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        have hlt : Filter.limsup f Filter.atTop - ε / c < Filter.limsup f Filter.atTop := by
          have : 0 < ε / c := div_pos hε hc_pos; linarith
        have hfreq := Filter.frequently_lt_of_lt_limsup hbd_below.isCoboundedUnder_le hlt
        refine Filter.liminf_le_of_frequently_le ?_ hbd_g_below
        refine hfreq.mono fun n hn => ?_
        have hmul := mul_lt_mul_of_pos_left hn hc_pos
        rw [mul_sub, mul_div_cancel₀ _ hc_pos.ne'] at hmul
        linarith
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        have hlt : Filter.limsup f Filter.atTop < Filter.limsup f Filter.atTop + ε / c := by
          have : 0 < ε / c := div_pos hε hc_pos; linarith
        have hev := Filter.eventually_lt_of_limsup_lt hlt hbd_above
        have hle_ev : ∀ᶠ n : ℕ in Filter.atTop, 1 - c * Filter.limsup f Filter.atTop - ε ≤ 1 - c * f n := by
          refine hev.mono fun n hn => ?_
          have hmul := mul_lt_mul_of_pos_left hn hc_pos
          rw [mul_add, mul_div_cancel₀ _ hc_pos.ne'] at hmul
          linarith
        have h1 := Filter.le_liminf_of_le hbd_g_above.isCoboundedUnder_ge hle_ev
        linarith
    rw [hlim_eq]
    dsimp only [c]; rw [div_eq_inv_mul]
  -- Now `sSup (range lowerLocalDim) = 1 - lambdaPtLimsup / log q = 1 - lambdaUnif / log q`.
  have hsup_eq : sSup (Set.range (lowerLocalDim q (by omega) lam)) =
      1 - lambdaPtLimsup q (by omega) lam / Real.log (q : ℝ) := by
    have hne : (Set.range (lowerLocalDim q (by omega) lam)).Nonempty := ⟨_, 0, rfl⟩
    have hbdd_sup : BddBelow (Set.range fun x : ZAdic q =>
        Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) Filter.atTop) := by
      refine ⟨Real.log (normMinDens q 1 (by omega) lam), ?_⟩
      rintro _ ⟨x, rfl⟩
      rcases normDensZAdic_seq_bounds hq hq5 hW hlam x with ⟨hlo, hhi⟩
      exact Filter.le_limsup_of_le ⟨Real.log (q : ℝ), Filter.eventually_atTop.mpr ⟨1, hhi⟩⟩
        fun b hb => le_trans (by
          rcases Filter.eventually_atTop.mp hb with ⟨N, hN⟩
          exact (hlo (max 1 N) (le_max_left 1 N)).trans (hN (max 1 N) (le_max_right 1 N))) le_rfl
    apply le_antisymm
    · refine csSup_le hne ?_
      rintro _ ⟨x, rfl⟩
      rw [hpt x]
      have hle : lambdaPtLimsup q (by omega) lam ≤
          Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) Filter.atTop :=
        csInf_le hbdd_sup ⟨x, rfl⟩
      have hdiv := div_le_div_of_nonneg_right hle hlogq.le
      linarith
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hlogq]
      -- Equivalently `lambdaPtLimsup ≥ (1 - sSup) * log q`.
      have hbdd_dim : BddAbove (Set.range (lowerLocalDim q (by omega) lam)) := by
        refine ⟨1 - lambdaPtLimsup q (by omega) lam / Real.log (q : ℝ), ?_⟩
        rintro _ ⟨x, rfl⟩
        rw [hpt x]
        have hle : lambdaPtLimsup q (by omega) lam ≤
            Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) Filter.atTop :=
          csInf_le hbdd_sup ⟨x, rfl⟩
        have hdiv := div_le_div_of_nonneg_right hle hlogq.le
        linarith
      have hinf_ge : (1 - sSup (Set.range (lowerLocalDim q (by omega) lam))) * Real.log (q : ℝ) ≤
          lambdaPtLimsup q (by omega) lam := by
        refine le_csInf ⟨_, 0, rfl⟩ ?_
        rintro _ ⟨x, rfl⟩
        have hx_le : lowerLocalDim q (by omega) lam x ≤
            sSup (Set.range (lowerLocalDim q (by omega) lam)) := le_csSup hbdd_dim ⟨x, rfl⟩
        rw [hpt x] at hx_le
        have h1 : 1 - sSup (Set.range (lowerLocalDim q (by omega) lam)) ≤
            Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) Filter.atTop /
              Real.log (q : ℝ) := by linarith
        exact (le_div_iff₀ hlogq).mp h1
      exact hinf_ge
  rw [hsup_eq, (lambdaPt_eq_lambdaUnif hq hq5 hW hlam).2]
  field_simp [hlogq.ne']
  ring

/-- Universal fiber-constant identity for `fiberMin_q` valid at ALL levels `n ≥ 0` (including `n = 0`). -/
lemma fiberMin_q_lift_const_all {q n : ℕ} (hq : 3 ≤ q) (u : Fin (q ^ n) → ℝ) (r : Fin (q ^ n)) :
    fiberMin_q q (n + 2) hq (by omega) (fun j => u (projQ q (n + 2) hq (by omega) j)) r = u r := by
  apply le_antisymm
  · have h := fiberMin_q_le hq (k := n + 2) (by omega)
      (fun j => u (projQ q (n + 2) hq (by omega) j)) r ⟨0, by omega⟩
    rwa [projQ_liftQ hq (k := n + 2) (by omega)] at h
  · refine le_fiberMin_q hq (k := n + 2) (by omega) _ r fun a => ?_
    rw [projQ_liftQ hq (k := n + 2) (by omega)]

/-- Base-coset 1-step linear transfer operator `T_n : (Fin (q^n) → ℝ) → (Fin (q^(n+1)) → ℝ)`. -/
def baseTransferStep (q n : ℕ) (hq : 3 ≤ q) (lam : ℝ) (u : Fin (q ^ n) → ℝ)
    (i : Fin (q ^ (n + 1))) : ℝ :=
  phiBalance (q : ℝ) lam *
    F_KL_q q (n + 2) hq (by omega) lam (fun j => u (projQ q (n + 2) hq (by omega) j)) i

/-- Depth-`L` min-sum Bellman operator `B_L u(b) = min_{a < q} (T_L u)(liftQ b a)`. -/
def bellmanOp (q L : ℕ) (hq : 3 ≤ q) (lam : ℝ) (u : Fin (q ^ L) → ℝ) (b : Fin (q ^ L)) : ℝ :=
  fiberMin_q q (L + 2) hq (by omega) (baseTransferStep q L hq lam u) b

/-- Depth-`L` Bellman / Collatz–Wielandt lower spectral rate `γ_L(q, λ)`. -/
def bellmanRate (q L : ℕ) (hq : 3 ≤ q) (lam : ℝ) : ℝ :=
  sSup {γ : ℝ | 0 < γ ∧ ∃ u : Fin (q ^ L) → ℝ, (∀ b, 0 < u b) ∧
    ∀ b, γ * u b ≤ bellmanOp q L hq lam u b}

lemma baseTransferStep_mono {q n : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) {lam : ℝ} (hlam : 1 < lam)
    {u1 u2 : Fin (q ^ n) → ℝ} (hle : ∀ b, u1 b ≤ u2 b) (i : Fin (q ^ (n + 1))) :
    baseTransferStep q n hq3 lam u1 i ≤ baseTransferStep q n hq3 lam u2 i :=
  mul_le_mul_of_nonneg_left
    (F_KL_q_mono hq hq3 (k := n + 2) (by omega) hlam (fun j => hle _) i)
    (phiBalance_pos_of_one_lt (Nat.cast_pos.mpr hq.pos) hlam).le

lemma baseTransferStep_smul_nonneg {q n : ℕ} (hq : 3 ≤ q) (lam : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (u : Fin (q ^ n) → ℝ) (i : Fin (q ^ (n + 1))) :
    baseTransferStep q n hq lam (fun b => a * u b) i = a * baseTransferStep q n hq lam u i := by
  unfold baseTransferStep
  rw [F_KL_q_smul_nonneg (k := n + 2) hq (by omega) lam ha]
  ring

lemma baseTransferStep_add {q n : ℕ} (hq : 3 ≤ q) (lam : ℝ)
    (u1 u2 : Fin (q ^ n) → ℝ) (i : Fin (q ^ (n + 1))) :
    baseTransferStep q n hq lam (fun b => u1 b + u2 b) i =
      baseTransferStep q n hq lam u1 i + baseTransferStep q n hq lam u2 i := by
  have hf_add : ∀ x : Fin (q ^ (n + 1)),
      f_KL_q q (n + 2) hq (by omega) lam
          (fun j => u1 (projQ q (n + 2) hq (by omega) j) + u2 (projQ q (n + 2) hq (by omega) j)) x =
        f_KL_q q (n + 2) hq (by omega) lam (fun j => u1 (projQ q (n + 2) hq (by omega) j)) x +
        f_KL_q q (n + 2) hq (by omega) lam (fun j => u2 (projQ q (n + 2) hq (by omega) j)) x := by
    intro x
    unfold f_KL_q
    cases branchExpQ q x.val with
    | none => ring
    | some e =>
      dsimp only
      rw [fiberMin_q_lift_const_all (n := n) hq (fun b => u1 b + u2 b),
        fiberMin_q_lift_const_all (n := n) hq u1,
        fiberMin_q_lift_const_all (n := n) hq u2]
      ring
  unfold baseTransferStep F_KL_q spineInv_q
  dsimp only
  have hsum : ∑ t : Fin (q ^ (n + 2 - 1)),
      ((lam ^ dq q)⁻¹) ^ t.val *
        f_KL_q q (n + 2) hq (by omega) lam
          (fun j => u1 (projQ q (n + 2) hq (by omega) j) + u2 (projQ q (n + 2) hq (by omega) j))
          ((shiftQ q (n + 2) hq (by omega))^[t.val] i) =
      (∑ t : Fin (q ^ (n + 2 - 1)),
        ((lam ^ dq q)⁻¹) ^ t.val *
          f_KL_q q (n + 2) hq (by omega) lam (fun j => u1 (projQ q (n + 2) hq (by omega) j))
            ((shiftQ q (n + 2) hq (by omega))^[t.val] i)) +
      (∑ t : Fin (q ^ (n + 2 - 1)),
        ((lam ^ dq q)⁻¹) ^ t.val *
          f_KL_q q (n + 2) hq (by omega) lam (fun j => u2 (projQ q (n + 2) hq (by omega) j))
            ((shiftQ q (n + 2) hq (by omega))^[t.val] i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hf_add]; ring
  rw [hsum]; ring

lemma baseTransferStep_normTiltedDens {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    {n m : ℕ} (hmn : m ≤ n) (i : Fin (q ^ (n + 1))) :
    baseTransferStep q n (by omega) lam
        (fun b => normTiltedDens q m (by omega) lam (projToQ q (n + 1) (m + 1) (by omega) b)) i =
      normTiltedDens q (m + 1) (by omega) lam (projToQ q (n + 2) (m + 2) (by omega) i) := by
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  have hphi_pos : 0 < phiBalance (q : ℝ) lam := phiBalance_pos_of_one_lt (by positivity) hlam
  unfold baseTransferStep
  have hfun : (fun j : Fin (q ^ (n + 1)) =>
      normTiltedDens q m (by omega) lam
        (projToQ q (n + 1) (m + 1) (by omega) (projQ q (n + 2) (by omega) (by omega) j))) =
      fun j => (C1_q q lam)⁻¹ * tiltedDensity_q q (n + 2) (m + 1) (by omega) (Nat.succ_pos m) lam j := by
    funext j
    unfold normTiltedDens tiltedDensity_q
    rw [projToQ_self]
    have hp : projToQ q (n + 1) (m + 1) (by omega) (projQ q (n + 2) (by omega) (by omega) j) =
        projToQ q (n + 2) (m + 1) (by omega) j := by
      apply Fin.ext
      change (j.val % q ^ n) % q ^ m = j.val % q ^ m
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow q hmn)
    rw [hp]
  change phiBalance (q : ℝ) lam *
      F_KL_q q (n + 2) (by omega) (by omega) lam
        (fun j : Fin (q ^ (n + 1)) =>
          normTiltedDens q m (by omega) lam
            (projToQ q (n + 1) (m + 1) (by omega) (projQ q (n + 2) (by omega) (by omega) j))) i = _
  rw [hfun, F_KL_q_smul_nonneg (k := n + 2) (by omega) (by omega) lam (inv_nonneg.mpr hC1.le)]
  have heq_f := F_KL_q_tilted_level_eq hq hq5 hW (k := n + 2) (by omega) (m := m + 2) (by omega) (by omega) hlam i
  have hcongr : tiltedDensity_q q (n + 2) (m + 2 - 1) (by omega) (by omega) lam =
      tiltedDensity_q q (n + 2) (m + 1) (by omega) (Nat.succ_pos m) lam :=
    funext fun z => tiltedDensity_q_congr_m (by omega) (by omega) (Nat.succ_pos m) (by omega) lam z
  rw [hcongr] at heq_f
  rw [heq_f]
  unfold normTiltedDens
  rw [tiltedDensity_q_lift_eq (by omega) (by omega) (by omega)]
  field_simp [hphi_pos.ne']

/-- Projective lifting invariance of `baseTransferStep`: applying `baseTransferStep` at level `L + d`
to a lifted function `u ∘ projToQ` yields `baseTransferStep L u ∘ projToQ`. -/
lemma baseTransferStep_lift_eq {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    {L : ℕ} (d : ℕ) (u : Fin (q ^ L) → ℝ) (j : Fin (q ^ (L + d + 1))) :
    baseTransferStep q (L + d) (by omega) lam
        (fun b => u (projToQ q (L + d + 1) (L + 1) (by omega) b)) j =
      baseTransferStep q L (by omega) lam u (projToQ q (L + d + 2) (L + 2) (by omega) j) := by
  rcases inv_dq_mem_Ioo hq (by omega) hlam with ⟨hr0, hr1⟩
  have hden : 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (L + d + 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico hr0.le hr1 (Nat.pow_pos hq.pos))
  have hdenL : 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (L + 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico hr0.le hr1 (Nat.pow_pos hq.pos))
  have hproj_res : ∀ (m : ℕ) (hm : m ≤ L + d + 1) (z : Fin (q ^ (L + d + 1))),
      resQ q (m + 1) (projToQ q (L + d + 2) (m + 1) (by omega) z) = resQ q (L + d + 2) z % q ^ (m + 1) := by
    intro m hm z
    unfold resQ projToQ
    change q * (z.val % q ^ m) + (q + 1) / 2 = (q * z.val + (q + 1) / 2) % q ^ (m + 1)
    have hdm := Nat.div_add_mod z.val (q ^ m)
    have hqpow : q ^ (m + 1) = q * q ^ m := by rw [pow_succ']
    have hlt : q * (z.val % q ^ m) + (q + 1) / 2 < q * q ^ m := by
      have h1 : z.val % q ^ m + 1 ≤ q ^ m := Nat.mod_lt _ (Nat.pow_pos hq.pos)
      have h2 : (q + 1) / 2 < q := halfMod_lt (by omega)
      nlinarith
    rw [hqpow]
    calc
      q * (z.val % q ^ m) + (q + 1) / 2
        = (q * (z.val % q ^ m) + (q + 1) / 2) % (q * q ^ m) := (Nat.mod_eq_of_lt hlt).symm
      _ = (q * (z.val % q ^ m) + (q + 1) / 2 + (q * q ^ m) * (z.val / q ^ m)) % (q * q ^ m) :=
            (Nat.add_mul_mod_self_left _ _ _).symm
      _ = (q * (q ^ m * (z.val / q ^ m) + z.val % q ^ m) + (q + 1) / 2) % (q * q ^ m) := by congr 1; ring
      _ = (q * z.val + (q + 1) / 2) % (q * q ^ m) := by rw [hdm]
  have hshift_comm : ∀ x : Fin (q ^ (L + d + 1)),
      projToQ q (L + d + 2) (L + 2) (by omega) (shiftQ q (L + d + 2) (by omega) (by omega) x) =
        shiftQ q (L + 2) (by omega) (by omega) (projToQ q (L + d + 2) (L + 2) (by omega) x) := by
    intro x
    have h1 := resQ_shiftQ hq (by omega) (k := L + d + 2) (by omega) x
    have h2 := resQ_shiftQ hq (by omega) (k := L + 2) (by omega) (projToQ q (L + d + 2) (L + 2) (by omega) x)
    have hres_eq : resQ q (L + 2) (projToQ q (L + d + 2) (L + 2) (by omega)
        (shiftQ q (L + d + 2) (by omega) (by omega) x)) =
        resQ q (L + 2) (shiftQ q (L + 2) (by omega) (by omega) (projToQ q (L + d + 2) (L + 2) (by omega) x)) := by
      rw [hproj_res (L + 1) (by omega), h1, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow q (by omega)), h2,
        hproj_res (L + 1) (by omega), Nat.mul_mod_mod]
    unfold resQ at hres_eq
    apply Fin.ext; have := hq.pos; nlinarith
  have hbr_eq : ∀ x : Fin (q ^ (L + d + 1)),
      branchExpQ q x.val = branchExpQ q (projToQ q (L + d + 2) (L + 2) (by omega) x).val := by
    intro x
    unfold branchExpQ cosetExpQ
    have hval_p : (projToQ q (L + d + 2) (L + 2) (by omega) x).val = x.val % q ^ (L + 1) := rfl
    rw [hval_p]
    have hmod : (2 * (x.val % q ^ (L + 1)) + 1) % q = (2 * x.val + 1) % q := by
      have hdvd : q ∣ q ^ (L + 1) := ⟨q ^ L, by rw [pow_succ']⟩
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.mul_mod, ← Nat.add_mod]
    have hiff : ∀ e : Fin (dq q),
        (2 ^ (e.val + 1) * (2 * x.val + 1)) % q = 1 ↔
          (2 ^ (e.val + 1) * (2 * (x.val % q ^ (L + 1)) + 1)) % q = 1 := fun e => by
      rw [Nat.mul_mod (2 ^ (e.val + 1)) (2 * x.val + 1),
        Nat.mul_mod (2 ^ (e.val + 1)) (2 * (x.val % q ^ (L + 1)) + 1), hmod]
    split_ifs with h1 h2 h2
    · congr 1
      exact cosetExpQ_unique hq (by omega) (Classical.choose_spec h1)
        ((hiff _).mpr (Classical.choose_spec h2))
    · exfalso; rcases h1 with ⟨e, he⟩; exact h2 ⟨e, (hiff e).mp he⟩
    · exfalso; rcases h2 with ⟨e, he⟩; exact h1 ⟨e, (hiff e).mpr he⟩
    · rfl
  have htau_comm : ∀ (e : Fin (dq q)) (x : Fin (q ^ (L + d + 1))),
      branchExpQ q x.val = some e →
      projToQ q (L + d + 1) (L + 1) (by omega) (tauQOfExp q (L + d + 2) (by omega) (by omega) e.val x) =
        tauQOfExp q (L + 2) (by omega) (by omega) e.val (projToQ q (L + d + 2) (L + 2) (by omega) x) := by
    intro e x hbx
    have hbx' : branchExpQ q (projToQ q (L + d + 2) (L + 2) (by omega) x).val = some e :=
      (hbr_eq x).symm.trans hbx
    have hr1 : resQ q (L + d + 1) (tauQOfExp q (L + d + 2) (by omega) (by omega) e.val x) =
        (2 ^ e.val * (2 * x.val + 1)) % q ^ (L + d + 1) :=
      resQ_tauQOfExp hq (by omega) (k := L + d + 2) (by omega) hbx
    have hr2 : resQ q (L + 1) (tauQOfExp q (L + 2) (by omega) (by omega) e.val
        (projToQ q (L + d + 2) (L + 2) (by omega) x)) =
        (2 ^ e.val * (2 * (projToQ q (L + d + 2) (L + 2) (by omega) x).val + 1)) % q ^ (L + 1) :=
      resQ_tauQOfExp hq (by omega) (k := L + 2) (by omega) hbx'
    have hproj_res' : ∀ z : Fin (q ^ (L + d)),
        resQ q (L + 1) (projToQ q (L + d + 1) (L + 1) (by omega) z) = resQ q (L + d + 1) z % q ^ (L + 1) := by
      intro z; unfold resQ projToQ
      change q * (z.val % q ^ L) + (q + 1) / 2 = (q * z.val + (q + 1) / 2) % q ^ (L + 1)
      have hdm := Nat.div_add_mod z.val (q ^ L)
      have hqpow : q ^ (L + 1) = q * q ^ L := by rw [pow_succ']
      have hlt : q * (z.val % q ^ L) + (q + 1) / 2 < q * q ^ L := by
        have h1 : z.val % q ^ L + 1 ≤ q ^ L := Nat.mod_lt _ (Nat.pow_pos hq.pos)
        have h2 : (q + 1) / 2 < q := halfMod_lt (by omega)
        nlinarith
      rw [hqpow]
      calc
        q * (z.val % q ^ L) + (q + 1) / 2
          = (q * (z.val % q ^ L) + (q + 1) / 2) % (q * q ^ L) := (Nat.mod_eq_of_lt hlt).symm
        _ = (q * (z.val % q ^ L) + (q + 1) / 2 + (q * q ^ L) * (z.val / q ^ L)) % (q * q ^ L) :=
              (Nat.add_mul_mod_self_left _ _ _).symm
        _ = (q * (q ^ L * (z.val / q ^ L) + z.val % q ^ L) + (q + 1) / 2) % (q * q ^ L) := by congr 1; ring
        _ = (q * z.val + (q + 1) / 2) % (q * q ^ L) := by rw [hdm]
    have hres_eq : resQ q (L + 1) (projToQ q (L + d + 1) (L + 1) (by omega)
        (tauQOfExp q (L + d + 2) (by omega) (by omega) e.val x)) =
        resQ q (L + 1) (tauQOfExp q (L + 2) (by omega) (by omega) e.val
          (projToQ q (L + d + 2) (L + 2) (by omega) x)) := by
      rw [hproj_res', hr1, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow q (by omega)), hr2]
      have hxval : (projToQ q (L + d + 2) (L + 2) (by omega) x).val = x.val % q ^ (L + 1) := rfl
      rw [hxval, Nat.mul_mod (2 ^ e.val) (2 * x.val + 1), Nat.add_mod (2 * x.val) 1,
        Nat.mul_mod 2 x.val, Nat.mul_mod (2 ^ e.val) (2 * (x.val % q ^ (L + 1)) + 1),
        Nat.add_mod (2 * (x.val % q ^ (L + 1))) 1, Nat.mul_mod 2 (x.val % q ^ (L + 1)), Nat.mod_mod]
    unfold resQ at hres_eq
    apply Fin.ext; have := hq.pos; nlinarith
  have hf_eq : ∀ x : Fin (q ^ (L + d + 1)),
      f_KL_q q (L + d + 2) (by omega) (by omega) lam
        (fun y => u (projToQ q (L + d + 1) (L + 1) (by omega)
          (projQ q (L + d + 2) (by omega) (by omega) y))) x =
      f_KL_q q (L + 2) (by omega) (by omega) lam
        (fun y => u (projQ q (L + 2) (by omega) (by omega) y))
        (projToQ q (L + d + 2) (L + 2) (by omega) x) := by
    intro x
    unfold f_KL_q
    rw [hbr_eq x]
    cases hbm : branchExpQ q (projToQ q (L + d + 2) (L + 2) (by omega) x).val with
    | none => rfl
    | some e =>
      dsimp only
      rw [fiberMin_q_lift_const_all (n := L + d) (by omega)
          (fun b => u (projToQ q (L + d + 1) (L + 1) (by omega) b)),
        fiberMin_q_lift_const_all (n := L) (by omega) u,
        htau_comm e x ((hbr_eq x).trans hbm)]
  unfold baseTransferStep
  congr 1
  have hstep_v : ∀ x : Fin (q ^ (L + d + 1)),
      F_KL_q q (L + 2) (by omega) (by omega) lam
        (fun y => u (projQ q (L + 2) (by omega) (by omega) y))
        (projToQ q (L + d + 2) (L + 2) (by omega) x) -
      (lam ^ dq q)⁻¹ *
        F_KL_q q (L + 2) (by omega) (by omega) lam
          (fun y => u (projQ q (L + 2) (by omega) (by omega) y))
          (projToQ q (L + d + 2) (L + 2) (by omega) (shiftQ q (L + d + 2) (by omega) (by omega) x)) =
      f_KL_q q (L + d + 2) (by omega) (by omega) lam
        (fun y => u (projToQ q (L + d + 1) (L + 1) (by omega)
          (projQ q (L + d + 2) (by omega) (by omega) y))) x := by
    intro x
    rw [hshift_comm x, hf_eq x]
    exact spineInv_q_shift_identity hq hq5 hW (k := L + 2) (by omega) hdenL _ _
  have hinv_v := spineInv_q_self_sub_shift hq hq5 hW (k := L + d + 2) (by omega) hden
    (fun x => F_KL_q q (L + 2) (by omega) (by omega) lam
      (fun y => u (projQ q (L + 2) (by omega) (by omega) y))
      (projToQ q (L + d + 2) (L + 2) (by omega) x)) j
  have hcongr :
      spineInv_q q (L + d + 2) (by omega) (by omega) (lam ^ dq q)⁻¹
        (fun x => F_KL_q q (L + 2) (by omega) (by omega) lam
            (fun y => u (projQ q (L + 2) (by omega) (by omega) y))
            (projToQ q (L + d + 2) (L + 2) (by omega) x) -
          (lam ^ dq q)⁻¹ *
            F_KL_q q (L + 2) (by omega) (by omega) lam
              (fun y => u (projQ q (L + 2) (by omega) (by omega) y))
              (projToQ q (L + d + 2) (L + 2) (by omega) (shiftQ q (L + d + 2) (by omega) (by omega) x))) j =
      spineInv_q q (L + d + 2) (by omega) (by omega) (lam ^ dq q)⁻¹
        (f_KL_q q (L + d + 2) (by omega) (by omega) lam
          (fun y => u (projToQ q (L + d + 1) (L + 1) (by omega)
            (projQ q (L + d + 2) (by omega) (by omega) y)))) j := by
    unfold spineInv_q
    congr 1; refine Finset.sum_congr rfl fun t _ => by dsimp only; rw [hstep_v]
  rw [hcongr] at hinv_v
  exact hinv_v

/-- **Bellman Spectral Equivalence (`sSup_log_bellmanRate_eq_lambdaUnif`):**
`sup_{L ≥ 1} log (bellmanRate q lam L) = lambdaUnif q lam`. -/
theorem sSup_log_bellmanRate_eq_lambdaUnif {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    sSup {r : ℝ | ∃ L : ℕ, 1 ≤ L ∧ r = Real.log (bellmanRate q L (by omega) lam)} =
      lambdaUnif q (by omega) lam := by
  -- 1) For every `L ≥ 1`, `bellmanRate L ≤ exp (lambdaUnif)` (via our `W9`-style induction!).
  have hrate_le : ∀ L : ℕ, 1 ≤ L →
      ∀ γ : ℝ, 0 < γ →
        (∃ u : Fin (q ^ L) → ℝ, (∀ b, 0 < u b) ∧ ∀ b, γ * u b ≤ bellmanOp q L (by omega) lam u b) →
        Real.log γ ≤ lambdaUnif q (by omega) lam := by
    intro L hL γ hγ ⟨u, hu_pos, hu_ge⟩
    have hphi_pos : 0 < phiBalance (q : ℝ) lam := phiBalance_pos_of_one_lt (by positivity) hlam
    set m_u : ℝ := Finset.inf' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pow_pos hq.pos⟩⟩) u
    set M_u : ℝ := Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pow_pos hq.pos⟩⟩) u
    have hmu_pos : 0 < m_u := (Finset.lt_inf'_iff (s := Finset.univ) _).mpr fun b _ => hu_pos b
    have hMu_pos : 0 < M_u := lt_of_lt_of_le (hu_pos ⟨0, Nat.pow_pos hq.pos⟩)
      (Finset.le_sup' u (Finset.mem_univ _))
    -- Lift `u` to level `L + n` and show by induction on `j ≤ n` that
    -- `γ^j * u (projToQ i) ≤ M_u * normTiltedDens q j _ lam (projToQ i)`!
    -- Wait: check `γ * u (projQ i) ≤ baseTransferStep L u i` directly from `bellmanOp`!
    have hstep_L : ∀ i : Fin (q ^ (L + 1)),
        γ * u (projQ q (L + 2) (by omega) (by omega) i) ≤ baseTransferStep q L (by omega) lam u i := by
      intro i
      have h1 := hu_ge (projQ q (L + 2) (by omega) (by omega) i)
      unfold bellmanOp at h1
      have hdecomp := liftQ_projQ_fiberIdxQ (by omega) (by omega : 2 ≤ L + 2) i
      have h2 := fiberMin_q_le (by omega) (by omega : 2 ≤ L + 2) (baseTransferStep q L (by omega) lam u)
        (projQ q (L + 2) (by omega) (by omega) i) (fiberIdxQ q (L + 2) (by omega) (by omega) i)
      rw [hdecomp] at h2
      exact h1.trans h2
    -- Lifting `γ * u_d (projQ i) ≤ baseTransferStep (L + d) u_d i` for all `d`!
    -- Specifically, `baseTransferStep (L + d) (u ∘ projToQ) i = baseTransferStep L u (projToQ i)`!
    have hstep_lift : ∀ (d : ℕ) (i : Fin (q ^ (L + d + 1))),
        γ * u (projToQ q (L + d + 2) (L + 1) (by omega) i) ≤
          baseTransferStep q (L + d) (by omega) lam
            (fun b => u (projToQ q (L + d + 1) (L + 1) (by omega) b)) i := by
      intro d i
      rw [baseTransferStep_lift_eq hq hq5 hW hlam d u i]
      have hproj_eq : projQ q (L + 2) (by omega) (by omega)
          (projToQ q (L + d + 2) (L + 2) (by omega) i) =
          projToQ q (L + d + 2) (L + 1) (by omega) i := by
        apply Fin.ext
        change (i.val % q ^ (L + 1)) % q ^ L = i.val % q ^ L
        exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow q (Nat.le_succ L))
      rw [← hproj_eq]
      exact hstep_L (projToQ q (L + d + 2) (L + 2) (by omega) i)
    -- Induction on `n`: `γ^n * m_u ≤ M_u * normMinDens q n _ lam`!
    have hpow_le : ∀ n : ℕ, γ ^ n * m_u ≤ M_u * normMinDens q n (by omega) lam := by
      intro n
      have hind : ∀ j : ℕ, ∀ i : Fin (q ^ (L + j)),
          γ ^ j * u (projToQ q (L + j + 1) (L + 1) (by omega) i) ≤
            M_u * normTiltedDens q j (by omega) lam (projToQ q (L + j + 1) (j + 1) (by omega) i) := by
        intro j
        induction j with
        | zero =>
          intro i
          rw [pow_zero, one_mul]
          have h1 : normTiltedDens q 0 (by omega) lam (projToQ q (L + 0 + 1) 1 (by omega) i) = 1 := by
            unfold normTiltedDens
            rw [tiltedDensity_q_one_eq_C1, inv_mul_cancel₀ (C1_q_pos hq (by omega) hlam).ne']
          rw [h1, mul_one]
          exact Finset.le_sup' u (Finset.mem_univ _)
        | succ j ih =>
          intro i
          have hmono := baseTransferStep_mono hq (by omega) hlam ih i
          rw [baseTransferStep_smul_nonneg (by omega) lam (pow_nonneg hγ.le j),
            baseTransferStep_smul_nonneg (by omega) lam hMu_pos.le,
            baseTransferStep_normTiltedDens hq hq5 hW hlam (n := L + j) (m := j) (Nat.le_add_left j L) i] at hmono
          have hst := hstep_lift j i
          have hpu : projToQ q (L + (j + 1) + 1) (L + 1) (by omega) i =
              projToQ q (L + j + 2) (L + 1) (by omega) i := Fin.ext rfl
          calc
            γ ^ (j + 1) * u (projToQ q (L + (j + 1) + 1) (L + 1) (by omega) i)
              = γ ^ j * (γ * u (projToQ q (L + j + 2) (L + 1) (by omega) i)) := by rw [hpu, pow_succ]; ring
            _ ≤ γ ^ j * baseTransferStep q (L + j) (by omega) lam
                  (fun b => u (projToQ q (L + j + 1) (L + 1) (by omega) b)) i :=
                  mul_le_mul_of_nonneg_left hst (pow_nonneg hγ.le j)
            _ ≤ M_u * normTiltedDens q (j + 1) (by omega) lam
                  (projToQ q (L + (j + 1) + 1) (j + 2) (by omega) i) := hmono
      have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
      unfold normMinDens
      have hle_min : C1_q q lam * (γ ^ n * m_u / M_u) ≤
          minTiltedDensity_q q (n + 1) (by omega) (Nat.succ_pos n) lam := by
        refine le_minTiltedDensity_q (by omega) (Nat.succ_pos n) fun r => ?_
        let i : Fin (q ^ (L + n)) := ⟨r.val, lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right hq.pos (by omega))⟩
        have hproj : projToQ q (L + n + 1) (n + 1) (by omega) i = r := by
          apply Fin.ext; change r.val % q ^ n = r.val; exact Nat.mod_eq_of_lt r.isLt
        have h1 := hind n i
        rw [hproj] at h1
        have h2 : γ ^ n * m_u ≤ M_u * normTiltedDens q n (by omega) lam r :=
          (mul_le_mul_of_nonneg_left (Finset.inf'_le u (Finset.mem_univ _)) (pow_nonneg hγ.le n)).trans h1
        have h3 : γ ^ n * m_u / M_u ≤ normTiltedDens q n (by omega) lam r :=
          (div_le_iff₀ hMu_pos).mpr (by linarith)
        have h4 := mul_le_mul_of_nonneg_left h3 hC1.le
        unfold normTiltedDens at h4
        rwa [mul_inv_cancel_left₀ hC1.ne'] at h4
      have hmul := mul_le_mul_of_nonneg_left hle_min (inv_nonneg.mpr hC1.le)
      rw [← mul_assoc, inv_mul_cancel₀ hC1.ne', one_mul] at hmul
      have hfin := mul_le_mul_of_nonneg_left hmul hMu_pos.le
      rwa [mul_div_cancel₀ _ hMu_pos.ne'] at hfin
    -- Let `n → ∞` to obtain `log γ ≤ lambdaUnif`.
    have hseq : ∀ n : ℕ, 1 ≤ n →
        Real.log γ + (n : ℝ)⁻¹ * Real.log (m_u / M_u) ≤
          (n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hdiv_le : γ ^ n * (m_u / M_u) ≤ normMinDens q n (by omega) lam := by
        rw [mul_div_assoc']; exact (div_le_iff₀ hMu_pos).mpr (by linarith [hpow_le n])
      have hlog := Real.log_le_log (mul_pos (pow_pos hγ n) (div_pos hmu_pos hMu_pos)) hdiv_le
      rw [Real.log_mul (pow_pos hγ n).ne' (div_pos hmu_pos hMu_pos).ne', Real.log_pow] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
      linarith
    have htend_lhs : Filter.Tendsto (fun n : ℕ => Real.log γ + (n : ℝ)⁻¹ * Real.log (m_u / M_u))
        Filter.atTop (nhds (Real.log γ)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (m_u / M_u)) Filter.atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log (m_u / M_u))
      simpa using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto htend_lhs (tendsto_inv_mul_log_normMinDens hq hq5 hW hlam)
      (Filter.eventually_atTop.mpr ⟨1, hseq⟩)
  -- 2) For every `L ≥ 1`, `bellmanRate L` set is nonempty (witnessed by `u = 1`, `γ = normMinDens 1`) and bounded above by `exp (lambdaUnif)`.
  have hbell_nonempty : ∀ L : ℕ, 1 ≤ L →
      {γ : ℝ | 0 < γ ∧ ∃ u : Fin (q ^ L) → ℝ, (∀ b, 0 < u b) ∧
        ∀ b, γ * u b ≤ bellmanOp q L (by omega) lam u b}.Nonempty := by
    intro L hL
    refine ⟨normMinDens q 1 (by omega) lam, normMinDens_pos hq hq5 hW hlam, fun _ => 1, fun _ => zero_lt_one, fun b => ?_⟩
    rw [mul_one]
    unfold bellmanOp
    refine le_fiberMin_q (by omega) (k := L + 2) (by omega) _ b fun j => ?_
    have h1 : baseTransferStep q L (by omega) lam (fun _ => 1) (liftQ q (L + 2) (by omega) (by omega) b j) =
        normTiltedDens q 1 (by omega) lam (projToQ q (L + 2) 2 (by omega) (liftQ q (L + 2) (by omega) (by omega) b j)) := by
      have hzero : (fun _ : Fin (q ^ L) => (1 : ℝ)) =
          fun x => normTiltedDens q 0 (by omega) lam (projToQ q (L + 1) 1 (by omega) x) := by
        funext x; unfold normTiltedDens; rw [tiltedDensity_q_one_eq_C1, inv_mul_cancel₀ (C1_q_pos hq (by omega) hlam).ne']
      rw [hzero]
      exact baseTransferStep_normTiltedDens hq hq5 hW hlam (Nat.zero_le L) _
    rw [h1]
    exact normMinDens_le_normTiltedDens hq (by omega) hlam _
  have hbell_le : ∀ L : ℕ, 1 ≤ L → bellmanRate q L (by omega) lam ≤ Real.exp (lambdaUnif q (by omega) lam) := by
    intro L hL
    unfold bellmanRate
    refine csSup_le (hbell_nonempty L hL) ?_
    rintro γ ⟨hγ_pos, hu⟩
    exact (Real.log_le_iff_le_exp hγ_pos).mp (hrate_le L hL γ hγ_pos hu)
  have hbell_pos : ∀ L : ℕ, 1 ≤ L → 0 < bellmanRate q L (by omega) lam := by
    intro L hL
    rcases hbell_nonempty L hL with ⟨γ0, hγ0_pos, hu0⟩
    have hbdd : BddAbove {γ : ℝ | 0 < γ ∧ ∃ u : Fin (q ^ L) → ℝ, (∀ b, 0 < u b) ∧
        ∀ b, γ * u b ≤ bellmanOp q L (by omega) lam u b} :=
      ⟨Real.exp (lambdaUnif q (by omega) lam), fun γ ⟨hγ, hu⟩ =>
        (Real.log_le_iff_le_exp hγ).mp (hrate_le L hL γ hγ hu)⟩
    exact lt_of_lt_of_le hγ0_pos (le_csSup hbdd ⟨hγ0_pos, hu0⟩)
  -- 3) Lower bound: for every `α < lambdaUnif`, pick `n ≥ 1` with `exp (α * n) < normMinDens q n lam`;
  --    then `u(b) := ∑_{j < n} exp (-α * j) * normTiltedDens j (projToQ b)` on `Fin (q^n)` gives `bellmanRate n ≥ exp α`!
  apply le_antisymm
  · refine csSup_le ⟨Real.log (bellmanRate q 1 (by omega) lam), 1, le_rfl, rfl⟩ ?_
    rintro _ ⟨L, hL, rfl⟩
    exact (Real.log_le_iff_le_exp (hbell_pos L hL)).mpr (hbell_le L hL)
  · by_contra hlt
    push Not at hlt
    set α : ℝ := (sSup {r : ℝ | ∃ L : ℕ, 1 ≤ L ∧ r = Real.log (bellmanRate q L (by omega) lam)} +
      lambdaUnif q (by omega) lam) / 2
    have hα_lt : α < lambdaUnif q (by omega) lam := by dsimp only [α]; linarith
    have hα_gt : sSup {r : ℝ | ∃ L : ℕ, 1 ≤ L ∧ r = Real.log (bellmanRate q L (by omega) lam)} < α := by
      dsimp only [α]; linarith
    rcases exists_lt_of_lt_csSup (lambdaUnif_set_nonempty q (by omega) lam) hα_lt with
      ⟨_, ⟨n, hn1, rfl⟩, hn_gt⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hexp_lt : Real.exp (α * ((m + 1 : ℕ) : ℝ)) < normMinDens q (m + 1) (by omega) lam :=
      (Real.lt_log_iff_exp_lt (normMinDens_pos hq hq5 hW hlam)).mp (by
        have := (lt_inv_mul_iff₀ hn_pos).mp hn_gt; linarith)
    let u : Fin (q ^ (m + 1)) → ℝ := fun b =>
      ∑ j ∈ Finset.range (m + 1),
        Real.exp (-α * (j : ℝ)) *
          normTiltedDens q j (by omega) lam (projToQ q (m + 2) (j + 1) (by omega) b)
    have hu_pos : ∀ b : Fin (q ^ (m + 1)), 0 < u b := fun b => by
      have h0_mem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
      have h0_pos : 0 < Real.exp (-α * ((0 : ℕ) : ℝ)) *
          normTiltedDens q 0 (by omega) lam (projToQ q (m + 2) (0 + 1) (by omega) b) :=
        mul_pos (Real.exp_pos _) (normTiltedDens_pos hq hq5 hW hlam _)
      exact lt_of_lt_of_le h0_pos (Finset.single_le_sum
        (f := fun j : ℕ => Real.exp (-α * (j : ℝ)) *
          normTiltedDens q j (by omega) lam (projToQ q (m + 2) (j + 1) (by omega) b))
        (fun j _ => mul_nonneg (Real.exp_pos _).le (normTiltedDens_pos (n := j) hq hq5 hW hlam _).le) h0_mem)
    -- Linearity of `baseTransferStep` over `Finset.range (m + 1)`!
    have hT_sum : ∀ (S : Finset ℕ) (f : ℕ → Fin (q ^ (m + 1)) → ℝ) (i : Fin (q ^ (m + 2))),
        baseTransferStep q (m + 1) (by omega) lam (fun b => ∑ j ∈ S, f j b) i =
          ∑ j ∈ S, baseTransferStep q (m + 1) (by omega) lam (f j) i := by
      intro S f i
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have hzero : baseTransferStep q (m + 1) (by omega) lam (fun _ => 0) i = 0 := by
          have := baseTransferStep_smul_nonneg (q := q) (n := m + 1) (by omega) lam le_rfl (fun _ => 0) i
          simpa using this
        exact hzero
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [baseTransferStep_add (by omega) lam, ih]
    have hTu_ge : ∀ i : Fin (q ^ (m + 2)),
        Real.exp α * u (projQ q (m + 3) (by omega) (by omega) i) ≤
          baseTransferStep q (m + 1) (by omega) lam u i := by
      intro i
      dsimp only [u]
      rw [hT_sum]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          baseTransferStep q (m + 1) (by omega) lam
            (fun b => Real.exp (-α * (j : ℝ)) *
              normTiltedDens q j (by omega) lam (projToQ q (m + 2) (j + 1) (by omega) b)) i =
          Real.exp (-α * (j : ℝ)) *
            normTiltedDens q (j + 1) (by omega) lam (projToQ q (m + 3) (j + 2) (by omega) i) := by
        intro j hj
        have hjn : j ≤ m + 1 := (Finset.mem_range.mp hj).le
        rw [baseTransferStep_smul_nonneg (by omega) lam (Real.exp_pos _).le,
          baseTransferStep_normTiltedDens hq hq5 hW hlam hjn i]
      rw [Finset.sum_congr rfl hterm]
      -- Reindex `j ↦ j + 1` in `Real.exp α * u`:
      have hlhs_eq :
          Real.exp α * ∑ j ∈ Finset.range (m + 1),
            Real.exp (-α * (j : ℝ)) *
              normTiltedDens q j (by omega) lam
                (projToQ q (m + 2) (j + 1) (by omega) (projQ q (m + 3) (by omega) (by omega) i)) =
          Real.exp α * 1 +
            ∑ j ∈ Finset.range m,
              Real.exp (-α * (j : ℝ)) *
                normTiltedDens q (j + 1) (by omega) lam (projToQ q (m + 3) (j + 2) (by omega) i) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        have h0 : Real.exp (-α * ((0 : ℕ) : ℝ)) *
            normTiltedDens q 0 (by omega) lam
              (projToQ q (m + 2) 1 (by omega) (projQ q (m + 3) (by omega) (by omega) i)) = 1 := by
          unfold normTiltedDens
          rw [tiltedDensity_q_one_eq_C1, inv_mul_cancel₀ (C1_q_pos hq (by omega) hlam).ne']
          simp
        rw [h0, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j + 1 ≤ m + 1 := by have := Finset.mem_range.mp hj; omega
        have hproj_eq :
            projToQ q (m + 2) (j + 2) (by omega) (projQ q (m + 3) (by omega) (by omega) i) =
              projToQ q (m + 3) (j + 2) (by omega) i := by
          apply Fin.ext
          change (i.val % q ^ (m + 1)) % q ^ (j + 1) = i.val % q ^ (j + 1)
          exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow q hjn)
        rw [hproj_eq, ← mul_assoc, ← Real.exp_add]
        congr 2; push_cast; ring
      have hrhs_eq :
          ∑ j ∈ Finset.range (m + 1),
            Real.exp (-α * (j : ℝ)) *
              normTiltedDens q (j + 1) (by omega) lam (projToQ q (m + 3) (j + 2) (by omega) i) =
          (∑ j ∈ Finset.range m,
            Real.exp (-α * (j : ℝ)) *
              normTiltedDens q (j + 1) (by omega) lam (projToQ q (m + 3) (j + 2) (by omega) i)) +
          Real.exp (-α * (m : ℝ)) *
            normTiltedDens q (m + 1) (by omega) lam (projToQ q (m + 3) (m + 2) (by omega) i) :=
        Finset.sum_range_succ _ m
      rw [hlhs_eq, hrhs_eq]
      have hlast_ge : Real.exp α * 1 ≤
          Real.exp (-α * (m : ℝ)) *
            normTiltedDens q (m + 1) (by omega) lam (projToQ q (m + 3) (m + 2) (by omega) i) := by
        have hdens : Real.exp (α * ((m + 1 : ℕ) : ℝ)) ≤
            normTiltedDens q (m + 1) (by omega) lam (projToQ q (m + 3) (m + 2) (by omega) i) :=
          hexp_lt.le.trans (normMinDens_le_normTiltedDens hq (by omega) hlam _)
        have hmul := mul_le_mul_of_nonneg_left hdens (Real.exp_pos (-α * (m : ℝ))).le
        have hexp_eq : Real.exp (-α * (m : ℝ)) * Real.exp (α * ((m + 1 : ℕ) : ℝ)) = Real.exp α * 1 := by
          rw [← Real.exp_add, mul_one]
          congr 1; push_cast; ring
        linarith
      linarith
    have hbell_ge : Real.exp α ≤ bellmanRate q (m + 1) (by omega) lam := by
      have hbdd : BddAbove {γ : ℝ | 0 < γ ∧ ∃ u : Fin (q ^ (m + 1)) → ℝ, (∀ b, 0 < u b) ∧
          ∀ b, γ * u b ≤ bellmanOp q (m + 1) (by omega) lam u b} :=
        ⟨Real.exp (lambdaUnif q (by omega) lam), fun γ ⟨hγ, hu⟩ =>
          (Real.log_le_iff_le_exp hγ).mp (hrate_le (m + 1) (Nat.succ_pos m) γ hγ hu)⟩
      refine le_csSup hbdd ⟨Real.exp_pos α, u, hu_pos, fun b => ?_⟩
      unfold bellmanOp
      refine le_fiberMin_q (by omega) (k := m + 3) (by omega) _ b fun j => ?_
      have h1 := hTu_ge (liftQ q (m + 3) (by omega) (by omega) b j)
      rwa [projQ_liftQ (by omega) (by omega)] at h1
    have hlog_ge : α ≤ Real.log (bellmanRate q (m + 1) (by omega) lam) :=
      (Real.le_log_iff_exp_le (hbell_pos (m + 1) (Nat.succ_pos m))).mpr hbell_ge
    have hbdd_outer : BddAbove {r : ℝ | ∃ L : ℕ, 1 ≤ L ∧ r = Real.log (bellmanRate q L (by omega) lam)} := by
      refine ⟨lambdaUnif q (by omega) lam, ?_⟩
      rintro _ ⟨L, hL, rfl⟩
      exact (Real.log_le_iff_le_exp (hbell_pos L hL)).mpr (hbell_le L hL)
    have hle_sup := le_csSup hbdd_outer ⟨m + 1, Nat.succ_pos m, rfl⟩
    linarith

/-- Negative-`p` moment mean `E[(D_{n+1} / C_1)^(-p)]` on `Fin (q^n)`. -/
def negMomentMean (q n : ℕ) (hq : 3 ≤ q) (lam p : ℝ) : ℝ :=
  ((q : ℝ) ^ n)⁻¹ * ∑ i : Fin (q ^ n), (normTiltedDens q n hq lam i) ^ (-p)

lemma negMomentMean_bounds {q n : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam p : ℝ} (hlam : 1 < lam) (hp : 0 < p) :
    ((q : ℝ) ^ n)⁻¹ * (normMinDens q n (by omega) lam) ^ (-p) ≤ negMomentMean q n (by omega) lam p ∧
    negMomentMean q n (by omega) lam p ≤ (normMinDens q n (by omega) lam) ^ (-p) ∧
    1 ≤ negMomentMean q n (by omega) lam p := by
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hm_pos : 0 < normMinDens q n (by omega) lam := normMinDens_pos hq hq5 hW hlam
  -- Attained minimum index `i0`.
  have hne : (Finset.univ : Finset (Fin (q ^ (n + 1 - 1)))).Nonempty := ⟨⟨0, Nat.pow_pos hq.pos⟩, Finset.mem_univ _⟩
  rcases Finset.exists_mem_eq_inf' hne
      (fun i : Fin (q ^ (n + 1 - 1)) => tiltedDensity_q q (n + 1) (n + 1) (by omega) (Nat.succ_pos n) lam i) with
    ⟨i0, _, hi0⟩
  have hmin_eq : normTiltedDens q n (by omega) lam i0 = normMinDens q n (by omega) lam := by
    unfold normTiltedDens normMinDens minTiltedDensity_q
    rw [hi0]
  refine ⟨?_, ?_, ?_⟩
  · unfold negMomentMean
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hqn_pos.le)
    rw [← hmin_eq]
    exact Finset.single_le_sum (fun i _ => Real.rpow_nonneg (normTiltedDens_pos hq hq5 hW hlam i).le _)
      (Finset.mem_univ i0)
  · unfold negMomentMean
    have hpt : ∀ i : Fin (q ^ n),
        (normTiltedDens q n (by omega) lam i) ^ (-p) ≤ (normMinDens q n (by omega) lam) ^ (-p) := fun i =>
      Real.rpow_le_rpow_of_nonpos hm_pos (normMinDens_le_normTiltedDens hq (by omega) hlam i) (by linarith)
    calc
      ((q : ℝ) ^ n)⁻¹ * ∑ i : Fin (q ^ n), (normTiltedDens q n (by omega) lam i) ^ (-p)
        ≤ ((q : ℝ) ^ n)⁻¹ * ∑ _i : Fin (q ^ n), (normMinDens q n (by omega) lam) ^ (-p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) (inv_nonneg.mpr hqn_pos.le)
      _ = (normMinDens q n (by omega) lam) ^ (-p) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            ← mul_assoc, inv_mul_cancel₀ hqn_pos.ne', one_mul]
  · -- Elementary tangent `1 - p * (x - 1) ≤ x^(-p)` via `Real.log_le_sub_one_of_pos` + `Real.add_one_le_exp`.
    have hmean1 : ((q : ℝ) ^ n)⁻¹ * ∑ i : Fin (q ^ n), normTiltedDens q n (by omega) lam i = 1 := by
      unfold normTiltedDens
      have hsum := tiltedDensity_q_sum hq hq5 hW (k := n + 1) (Nat.succ_pos n) hlam
      change ∑ i : Fin (q ^ n), tiltedDensity_q q (n + 1) (n + 1) (by omega) (Nat.succ_pos n) lam i =
        (q : ℝ) ^ n * C1_q q lam at hsum
      rw [← Finset.mul_sum, hsum]
      have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
      field_simp [hqn_pos.ne', hC1.ne']
    have htang : ∀ i : Fin (q ^ n),
        1 - p * (normTiltedDens q n (by omega) lam i - 1) ≤
          (normTiltedDens q n (by omega) lam i) ^ (-p) := by
      intro i
      have hx : 0 < normTiltedDens q n (by omega) lam i := normTiltedDens_pos hq hq5 hW hlam i
      have hlog : Real.log (normTiltedDens q n (by omega) lam i) ≤
          normTiltedDens q n (by omega) lam i - 1 := Real.log_le_sub_one_of_pos hx
      have h1 : -p * (normTiltedDens q n (by omega) lam i - 1) ≤
          -p * Real.log (normTiltedDens q n (by omega) lam i) :=
        mul_le_mul_of_nonpos_left hlog (by linarith)
      have h2 := Real.add_one_le_exp (-p * Real.log (normTiltedDens q n (by omega) lam i))
      rw [Real.rpow_def_of_pos hx, mul_comm (Real.log _)]
      linarith
    have hsum_eq : ∑ i : Fin (q ^ n), normTiltedDens q n (by omega) lam i = (q : ℝ) ^ n := by
      have := (inv_mul_eq_iff_eq_mul₀ hqn_pos.ne').mp hmean1
      linarith
    unfold negMomentMean
    calc
      (1 : ℝ) = ((q : ℝ) ^ n)⁻¹ * ∑ i : Fin (q ^ n), (1 - p * (normTiltedDens q n (by omega) lam i - 1)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
          rw [hsum_eq]; field_simp [hqn_pos.ne']; ring
      _ ≤ ((q : ℝ) ^ n)⁻¹ * ∑ i : Fin (q ^ n), (normTiltedDens q n (by omega) lam i) ^ (-p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => htang i) (inv_nonneg.mpr hqn_pos.le)

/-- **Negative-`p` Moment Spectral Limit (`tendsto_inv_mul_limsup_log_negMomentMean`):**
`p⁻¹ * limsup_n n⁻¹ log E[(D_{n+1}/C_1)^(-p)] → -lambdaUnif q lam` as `p → +∞`, and
`lambdaUnif q lam = 0 ↔ ∀ p > 0, Tendsto (fun n => n⁻¹ log E[(D_{n+1}/C_1)^(-p)]) atTop (nhds 0)`. -/
theorem tendsto_inv_mul_limsup_log_negMomentMean {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    Filter.Tendsto
      (fun p : ℝ => p⁻¹ * Filter.limsup
        (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (negMomentMean q n (by omega) lam p)) Filter.atTop)
      Filter.atTop (nhds (-lambdaUnif q (by omega) lam)) := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hpinch : ∀ p : ℝ, 0 < p →
      -lambdaUnif q (by omega) lam - Real.log (q : ℝ) / p ≤
        p⁻¹ * Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (negMomentMean q n (by omega) lam p)) Filter.atTop ∧
      p⁻¹ * Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (negMomentMean q n (by omega) lam p)) Filter.atTop ≤
        -lambdaUnif q (by omega) lam := by
    intro p hp
    have hlo_n : ∀ n : ℕ, 1 ≤ n →
        -Real.log (q : ℝ) + (-p) * ((n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam)) ≤
          (n : ℝ)⁻¹ * Real.log (negMomentMean q n (by omega) lam p) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
      have hm_pos : 0 < normMinDens q n (by omega) lam := normMinDens_pos hq hq5 hW hlam
      have h1 := (negMomentMean_bounds (n := n) hq hq5 hW hlam hp).1
      have hlog := Real.log_le_log (mul_pos (inv_pos.mpr hqn_pos) (Real.rpow_pos_of_pos hm_pos _)) h1
      rw [Real.log_mul (inv_pos.mpr hqn_pos).ne' (Real.rpow_pos_of_pos hm_pos _).ne',
        Real.log_inv, Real.log_pow, Real.log_rpow hm_pos] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
      rw [mul_add, mul_neg, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
      linarith
    have hhi_n : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ)⁻¹ * Real.log (negMomentMean q n (by omega) lam p) ≤
          (-p) * ((n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hm_pos : 0 < normMinDens q n (by omega) lam := normMinDens_pos hq hq5 hW hlam
      have h2 := (negMomentMean_bounds (n := n) hq hq5 hW hlam hp).2.1
      have h3 := (negMomentMean_bounds (n := n) hq hq5 hW hlam hp).2.2
      have hlog := Real.log_le_log (by linarith) h2
      rw [Real.log_rpow hm_pos] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
      linarith
    have htend_m := tendsto_inv_mul_log_normMinDens hq hq5 hW hlam
    have htend_hi := htend_m.const_mul (-p)
    have htend_lo : Filter.Tendsto
        (fun n : ℕ => -Real.log (q : ℝ) + (-p) * ((n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam)))
        Filter.atTop (nhds (-Real.log (q : ℝ) + (-p) * lambdaUnif q (by omega) lam)) :=
      tendsto_const_nhds.add htend_hi
    have hbd_a : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (negMomentMean q n (by omega) lam p)) := by
      rcases htend_hi.isBoundedUnder_le with ⟨M, hM⟩
      rw [Filter.eventually_map] at hM
      refine ⟨M, Filter.eventually_map.mpr ?_⟩
      have hge1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩
      filter_upwards [hM, hge1] with n hnM hn1
      exact (hhi_n n hn1).trans hnM
    have hbd_b : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (negMomentMean q n (by omega) lam p)) :=
      ⟨0, Filter.eventually_atTop.mpr ⟨1, fun n hn =>
        mul_nonneg (by positivity) (Real.log_nonneg (negMomentMean_bounds (n := n) hq hq5 hW hlam hp).2.2)⟩⟩
    have hsup_ge : -Real.log (q : ℝ) + (-p) * lambdaUnif q (by omega) lam ≤
        Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (negMomentMean q n (by omega) lam p)) Filter.atTop := by
      rw [← htend_lo.limsup_eq]
      exact Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, hlo_n⟩)
        htend_lo.isBoundedUnder_ge.isCoboundedUnder_le hbd_a
    have hsup_le : Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (negMomentMean q n (by omega) lam p)) Filter.atTop ≤
        (-p) * lambdaUnif q (by omega) lam := by
      rw [← htend_hi.limsup_eq]
      exact Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, hhi_n⟩)
        hbd_b.isCoboundedUnder_le htend_hi.isBoundedUnder_le
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hsup_ge (inv_nonneg.mpr hp.le)
      have heq : p⁻¹ * (-Real.log (q : ℝ) + (-p) * lambdaUnif q (by omega) lam) =
          -lambdaUnif q (by omega) lam - Real.log (q : ℝ) / p := by
        field_simp [hp.ne']; ring
      linarith
    · have hmul := mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.mpr hp.le)
      have heq : p⁻¹ * ((-p) * lambdaUnif q (by omega) lam) = -lambdaUnif q (by omega) lam := by
        field_simp [hp.ne']
      linarith
  have htend_lo : Filter.Tendsto (fun p : ℝ => -lambdaUnif q (by omega) lam - Real.log (q : ℝ) / p)
      Filter.atTop (nhds (-lambdaUnif q (by omega) lam)) := by
    have h0 : Filter.Tendsto (fun p : ℝ => Real.log (q : ℝ) / p) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun p : ℝ => Real.log (q : ℝ) * p⁻¹) Filter.atTop (nhds (Real.log (q : ℝ) * 0)) :=
        tendsto_const_nhds.mul tendsto_inv_atTop_zero
      simpa [div_eq_mul_inv] using h1
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds
    (Filter.eventually_atTop.mpr ⟨1, fun p hp => (hpinch p (by linarith)).1⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun p hp => (hpinch p (by linarith)).2⟩)

theorem lambdaUnif_eq_zero_iff_negMomentMean_tendsto_zero {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    lambdaUnif q (by omega) lam = 0 ↔
      ∀ p : ℝ, 0 < p →
        Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (negMomentMean q n (by omega) lam p))
          Filter.atTop (nhds 0) := by
  constructor
  · intro h0 p hp
    have hlo : ∀ᶠ n : ℕ in Filter.atTop,
        (0 : ℝ) ≤ (n : ℝ)⁻¹ * Real.log (negMomentMean q n (by omega) lam p) :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn =>
        mul_nonneg (by positivity) (Real.log_nonneg (negMomentMean_bounds (n := n) hq hq5 hW hlam hp).2.2)⟩
    have hhi : ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ)⁻¹ * Real.log (negMomentMean q n (by omega) lam p) ≤
          (-p) * ((n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam)) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hm_pos := normMinDens_pos hq hq5 hW hlam (n := n)
      have h2 := (negMomentMean_bounds hq hq5 hW hlam hp (n := n)).2.1
      have h3 := (negMomentMean_bounds hq hq5 hW hlam hp (n := n)).2.2
      have hlog := Real.log_le_log (by linarith) h2
      rw [Real.log_rpow hm_pos] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (by positivity : (0 : ℝ) < (n : ℝ)).le)
      linarith
    have htend_hi : Filter.Tendsto
        (fun n : ℕ => (-p) * ((n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam)))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_inv_mul_log_normMinDens hq hq5 hW hlam).const_mul (-p)
      simpa [h0] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi hlo hhi
  · intro hall
    have htend := tendsto_inv_mul_limsup_log_negMomentMean hq hq5 hW hlam
    have hzero : Filter.Tendsto
        (fun p : ℝ => p⁻¹ * Filter.limsup
          (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (negMomentMean q n (by omega) lam p)) Filter.atTop)
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun p hp => ?_⟩)
      dsimp only
      rw [(hall p (by linarith)).limsup_eq, mul_zero]
    have heq := tendsto_nhds_unique htend hzero
    linarith

/-! ## Section 4 — Wall 4 Sharp (`W4-Sharp`, Quantitative Dark-Band Cold-Point Wall) -/

/-- Exact Stirling-free upper bound on `C(K + n, n)` via `geomEntropy`:
for `1 ≤ n`, `1 ≤ K`, setting `ρ₁ = n / (K + n) ∈ (0, 1)`,
`(Nat.choose (K + n) n : ℝ) ≤ Real.exp ((n : ℝ) * geomEntropy ρ₁)`. -/
theorem choose_add_le_exp_geomEntropy {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) :
    (Nat.choose (K + n) n : ℝ) ≤
      Real.exp ((n : ℝ) * geomEntropy ((n : ℝ) / ((K + n : ℕ) : ℝ))) := by
  set ρ₁ : ℝ := (n : ℝ) / ((K + n : ℕ) : ℝ)
  have hKn_pos : (0 : ℝ) < ((K + n : ℕ) : ℝ) := by positivity
  have hρ1_pos : 0 < ρ₁ := div_pos (by positivity) hKn_pos
  have hρ1_lt1 : ρ₁ < 1 := (div_lt_one hKn_pos).mpr (by exact_mod_cast (show n < K + n by omega))
  have h1ρ1 : 1 - ρ₁ = (K : ℝ) / ((K + n : ℕ) : ℝ) := by
    dsimp only [ρ₁]
    have hcast : ((K + n : ℕ) : ℝ) = (K : ℝ) + (n : ℝ) := by push_cast; rfl
    field_simp [hKn_pos.ne']; linarith
  -- Single binomial term `C(K + n, n) * ρ₁^n * (1 - ρ₁)^K ≤ (ρ₁ + (1 - ρ₁))^(K + n) = 1`.
  have hterm_le : (Nat.choose (K + n) n : ℝ) * ρ₁ ^ n * (1 - ρ₁) ^ K ≤ 1 := by
    have hsum1 : ∑ j ∈ Finset.range (K + n + 1),
        ρ₁ ^ j * (1 - ρ₁) ^ (K + n - j) * (Nat.choose (K + n) j : ℝ) = 1 := by
      rw [← add_pow, add_sub_cancel, one_pow]
    have hsingle := Finset.single_le_sum
      (f := fun j => ρ₁ ^ j * (1 - ρ₁) ^ (K + n - j) * (Nat.choose (K + n) j : ℝ))
      (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg hρ1_pos.le _) (pow_nonneg (by linarith) _))
        (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by omega : n < K + n + 1))
    rw [hsum1, show K + n - n = K by omega] at hsingle
    linarith
  have hprod_pos : 0 < ρ₁ ^ n * (1 - ρ₁) ^ K := mul_pos (pow_pos hρ1_pos n) (pow_pos (by linarith) K)
  have hle_inv : (Nat.choose (K + n) n : ℝ) ≤ (ρ₁ ^ n * (1 - ρ₁) ^ K)⁻¹ := by
    have h1 : (Nat.choose (K + n) n : ℝ) * (ρ₁ ^ n * (1 - ρ₁) ^ K) ≤ 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hprod_pos.le)
    rwa [mul_assoc, mul_inv_cancel₀ hprod_pos.ne', mul_one, one_mul] at h2
  have hexp_eq : (ρ₁ ^ n * (1 - ρ₁) ^ K)⁻¹ = Real.exp ((n : ℝ) * geomEntropy ρ₁) := by
    have harg : (n : ℝ) * geomEntropy ρ₁ = -((n : ℝ) * Real.log ρ₁ + (K : ℝ) * Real.log (1 - ρ₁)) := by
      unfold geomEntropy
      have hK_eq : (K : ℝ) = (n : ℝ) * ((1 - ρ₁) / ρ₁) := by
        rw [h1ρ1]; dsimp only [ρ₁]; field_simp [hKn_pos.ne', (show (n : ℝ) ≠ 0 by positivity)]
      rw [hK_eq]
      field_simp [hρ1_pos.ne']; ring
    rw [harg, Real.exp_neg, Real.exp_add,
      show (n : ℝ) * Real.log ρ₁ = Real.log (ρ₁ ^ n) by rw [Real.log_pow],
      show (K : ℝ) * Real.log (1 - ρ₁) = Real.log ((1 - ρ₁) ^ K) by rw [Real.log_pow],
      Real.exp_log (pow_pos hρ1_pos n), Real.exp_log (pow_pos (by linarith) K)]
  exact hle_inv.trans_eq hexp_eq

/-- Exact sum of `card (sumSliceFinset n s)` over `s ≤ K` equals `Nat.choose (K + n) n`. -/
lemma card_sumLeFinset {n K : ℕ} (hn : 1 ≤ n) :
    ((Fintype.piFinset (fun _ : Fin n => Finset.range (K + 1))).filter
      (fun w => ∑ i : Fin n, w i ≤ K)).card = Nat.choose (K + n) n := by
  set F : Finset (Fin n → ℕ) :=
    (Fintype.piFinset (fun _ : Fin n => Finset.range (K + 1))).filter (fun w => ∑ i : Fin n, w i ≤ K)
  have hbij : F.card = ((Finset.range (K + 1)).sigma (fun s => sumSliceFinset n s)).card := by
    refine Finset.card_bij (fun w _ => ⟨∑ i : Fin n, w i, w⟩) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      rw [Finset.mem_sigma, Finset.mem_range, mem_sumSliceFinset_iff]
      exact ⟨Nat.lt_succ_of_le hw.2, rfl⟩
    · intro w₁ _ w₂ _ h
      exact eq_of_heq (Sigma.ext_iff.mp h).2
    · intro ⟨s, w⟩ hw
      rw [Finset.mem_sigma, Finset.mem_range, mem_sumSliceFinset_iff] at hw
      refine ⟨w, ?_, by simp [hw.2]⟩
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => Finset.mem_range.mpr ?_, Nat.le_of_lt_succ (hw.2.symm ▸ hw.1)⟩
      have hle : w i ≤ ∑ j : Fin n, w j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact lt_of_le_of_lt (hle.trans_eq hw.2) hw.1
  rw [hbij, Finset.card_sigma]
  have hrew : ∑ s ∈ Finset.range (K + 1), (sumSliceFinset n s).card =
      ∑ s ∈ Finset.range (K + 1), Nat.choose (s + n - 1) (n - 1) :=
    Finset.sum_congr rfl fun s _ => card_sumSliceFinset n hn s
  rw [hrew]
  have hhockey : ∀ (m r : ℕ), ∑ s ∈ Finset.range (r + 1), Nat.choose (s + m) m = Nat.choose (r + m + 1) (m + 1) := by
    intro m r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, add_comm]
      have h1 : r + 1 + m = r + m + 1 := by omega
      have h2 : r + 1 + m + 1 = (r + m + 1) + 1 := by omega
      rw [h1]
      exact (Nat.choose_succ_succ (r + m + 1) m).symm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsimp : ∑ s ∈ Finset.range (K + 1), Nat.choose (s + (n' + 1) - 1) ((n' + 1) - 1) =
      ∑ s ∈ Finset.range (K + 1), Nat.choose (s + n') n' :=
    Finset.sum_congr rfl fun s _ => by congr 1
  rw [hsimp, hhockey n' K]
  rw [Nat.succ_eq_add_one, ← add_assoc]

/-- Exact geometric-sum Chernoff upper bound for `n` i.i.d. `Geom_0(ρ)` gaps:
for `0 < ρ₁ < ρ < 1` and `n, K : ℕ`,
`∑' w : Fin n → ℕ, (if K < ∑ i, w i then wordProbQ ρ (List.ofFn w) else 0) ≤ ((1 - ρ) / (1 - ρ₁)) ^ K * (ρ / ρ₁) ^ n`. -/
theorem geom_sum_tail_chernoff {n K : ℕ} {ρ ρ₁ : ℝ} (hρ1_0 : 0 < ρ₁) (hρ1_lt : ρ₁ < ρ)
    (hρ1 : ρ < 1) :
    (∑' w : Fin n → ℕ, if K < ∑ i : Fin n, w i then wordProbQ ρ (List.ofFn w) else 0) ≤
      ((1 - ρ) / (1 - ρ₁)) ^ K * (ρ / ρ₁) ^ n := by
  set t : ℝ := (1 - ρ₁) / (1 - ρ)
  have ht_gt1 : 1 < t := (one_lt_div (by linarith)).mpr (by linarith)
  have ht_pos : 0 < t := by linarith
  have h1ρt : (1 - ρ) * t = 1 - ρ₁ := by dsimp only [t]; field_simp [(show 1 - ρ ≠ 0 by linarith)]
  have hmgf : HasSum (fun w : Fin n → ℕ => wordProbQ ρ (List.ofFn w) * t ^ (∑ i : Fin n, w i))
      ((ρ / ρ₁) ^ n) := by
    have hrew : (fun w : Fin n → ℕ => wordProbQ ρ (List.ofFn w) * t ^ (∑ i : Fin n, w i)) =
        fun w => (ρ / ρ₁) ^ n * wordProbQ ρ₁ (List.ofFn w) := by
      funext w
      unfold wordProbQ
      rw [List.length_ofFn, List.sum_ofFn]
      have ht_pow : (1 - ρ) ^ (∑ i : Fin n, w i) * t ^ (∑ i : Fin n, w i) =
          (1 - ρ₁) ^ (∑ i : Fin n, w i) := by rw [← mul_pow, h1ρt]
      calc
        ρ ^ n * (1 - ρ) ^ (∑ i : Fin n, w i) * t ^ (∑ i : Fin n, w i)
          = ρ ^ n * ((1 - ρ) ^ (∑ i : Fin n, w i) * t ^ (∑ i : Fin n, w i)) := by ring
        _ = ρ ^ n * (1 - ρ₁) ^ (∑ i : Fin n, w i) := by rw [ht_pow]
        _ = (ρ / ρ₁) ^ n * (ρ₁ ^ n * (1 - ρ₁) ^ (∑ i : Fin n, w i)) := by
              rw [div_pow]; field_simp [(pow_pos hρ1_0 n).ne']
    rw [hrew]
    simpa using (hasSum_wordProbQ_ofFn hρ1_0 (lt_trans hρ1_lt hρ1) n).mul_left ((ρ / ρ₁) ^ n)
  have htail_le : ∀ w : Fin n → ℕ,
      (if K < ∑ i : Fin n, w i then wordProbQ ρ (List.ofFn w) else 0) ≤
        t⁻¹ ^ K * (wordProbQ ρ (List.ofFn w) * t ^ (∑ i : Fin n, w i)) := by
    intro w
    have hwp_nn := wordProbQ_nonneg (lt_trans hρ1_0 hρ1_lt).le hρ1.le (List.ofFn w)
    split_ifs with hgt
    · have hpow_ge : t ^ K ≤ t ^ (∑ i : Fin n, w i) :=
        pow_le_pow_right₀ ht_gt1.le (by omega)
      calc
        wordProbQ ρ (List.ofFn w)
          = t⁻¹ ^ K * (wordProbQ ρ (List.ofFn w) * t ^ K) := by
              rw [inv_pow]; field_simp [(pow_pos ht_pos K).ne']
        _ ≤ t⁻¹ ^ K * (wordProbQ ρ (List.ofFn w) * t ^ (∑ i : Fin n, w i)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_ge hwp_nn)
                (pow_nonneg (inv_nonneg.mpr ht_pos.le) K)
    · exact mul_nonneg (pow_nonneg (inv_nonneg.mpr ht_pos.le) K)
        (mul_nonneg hwp_nn (pow_nonneg ht_pos.le _))
  have hsumm_lhs : Summable (fun w : Fin n → ℕ =>
      if K < ∑ i : Fin n, w i then wordProbQ ρ (List.ofFn w) else 0) :=
    Summable.of_nonneg_of_le
      (fun w => by split_ifs <;> [exact wordProbQ_nonneg (lt_trans hρ1_0 hρ1_lt).le hρ1.le _; exact le_rfl])
      htail_le (hmgf.summable.mul_left _)
  have hle := hsumm_lhs.tsum_le_tsum htail_le (hmgf.summable.mul_left _)
  rw [tsum_mul_left, hmgf.tsum_eq] at hle
  have ht_inv : t⁻¹ = (1 - ρ) / (1 - ρ₁) := by dsimp only [t]; rw [inv_div]
  rwa [ht_inv] at hle

/-- Helper for Wall 4 Sharp: fixed tilting parameter `ρ₁ ∈ (rhoH q, ρ)` gives
`lambdaUnif q lam ≤ -ρ₁⁻¹ * binKL ρ₁ ρ`. -/
private lemma wall4_sharp_for_rho1 {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam ρ₁ : ℝ} (hlam : 1 < lam)
    (hρH_lt : rhoH (q : ℝ) < ρ₁) (hρ1_lt : ρ₁ < 1 - lam⁻¹) :
    lambdaUnif q (by omega) lam ≤ -ρ₁⁻¹ * binKL ρ₁ (1 - lam⁻¹) := by
  have : NeZero q := neZero_of_five_le hq5
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have hodd := prime_odd_of_three_le hq (by omega)
  let ρ : ℝ := 1 - lam⁻¹
  have hρ0 : 0 < ρ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  have hρ1 : ρ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam))
  have hρH_mem := rhoH_mem_Ioo hq4
  have hρH0 : 0 < rhoH (q : ℝ) := hρH_mem.1
  have hρH1 : rhoH (q : ℝ) < 1 := lt_trans hρH_mem.2 (by norm_num)
  have hρ1_0 : 0 < ρ₁ := lt_trans hρH0 hρH_lt
  have hρ1_1 : ρ₁ < 1 := lt_trans hρ1_lt hρ1
  have hgap : geomEntropy ρ₁ < Real.log (q : ℝ) := by
    rw [← geomEntropy_rhoH hq4]
    exact geomEntropy_strictAntiOn ⟨hρH0, hρH1⟩ ⟨hρ1_0, hρ1_1⟩ hρH_lt
  let δ : ℝ := Real.log (q : ℝ) - geomEntropy ρ₁
  have hδ_pos : 0 < δ := sub_pos.mpr hgap
  let k₁ : ℝ := (1 - ρ₁) / ρ₁
  have hk1_pos : 0 < k₁ := div_pos (by linarith) hρ1_0
  have hsmall_ev : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (Nat.choose (Nat.floor (k₁ * ((n + 1 : ℕ) : ℝ)) + (n + 1)) (n + 1) : ℝ) ≤ (q : ℝ) ^ n ∧
      1 ≤ Nat.floor (k₁ * ((n + 1 : ℕ) : ℝ)) := by
    have htend0 : Filter.Tendsto (fun n : ℕ => 2 * (q : ℝ) * Real.exp (-δ * ((n + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 := Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -δ < 0)
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
      simpa using h1.const_mul (2 * (q : ℝ))
    rcases Metric.tendsto_atTop.mp htend0 1 zero_lt_one with ⟨N1, hN1⟩
    refine Filter.eventually_atTop.mpr ⟨max N1 (Nat.ceil (2 / k₁) + 1), fun n hn => ?_⟩
    have hK_ge1 : 1 ≤ Nat.floor (k₁ * ((n + 1 : ℕ) : ℝ)) := by
      have hle : Nat.ceil (2 / k₁) ≤ n := le_trans (by omega : Nat.ceil (2 / k₁) ≤ max N1 (Nat.ceil (2 / k₁) + 1)) hn
      have hle_r : ((Nat.ceil (2 / k₁) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      have h1 : 2 ≤ k₁ * (n : ℝ) := by
        have := (div_le_iff₀ hk1_pos).mp ((Nat.le_ceil _).trans hle_r); linarith
      have h2 : ((1 : ℕ) : ℝ) ≤ k₁ * ((n + 1 : ℕ) : ℝ) := by
        push_cast; linarith [hk1_pos]
      exact Nat.le_floor h2
    let K : ℕ := Nat.floor (k₁ * ((n + 1 : ℕ) : ℝ))
    have hK_le : (K : ℝ) ≤ k₁ * ((n + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
    let ρ_K : ℝ := ((n + 1 : ℕ) : ℝ) / ((K + (n + 1) : ℕ) : ℝ)
    have hKn_pos : (0 : ℝ) < ((K + (n + 1) : ℕ) : ℝ) := by positivity
    have hρK_pos : 0 < ρ_K := div_pos (by positivity) hKn_pos
    have hρK_lt1 : ρ_K < 1 := (div_lt_one hKn_pos).mpr (by exact_mod_cast (show n + 1 < K + (n + 1) by omega))
    have hρK_ge : ρ₁ ≤ ρ_K := by
      dsimp only [ρ_K]
      rw [le_div_iff₀ hKn_pos]
      have hcast : ((K + (n + 1) : ℕ) : ℝ) = (K : ℝ) + ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast, mul_add]
      have h1 : ρ₁ * (K : ℝ) ≤ (1 - ρ₁) * ((n + 1 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hK_le hρ1_0.le
        rwa [show ρ₁ * (k₁ * ((n + 1 : ℕ) : ℝ)) = (1 - ρ₁) * ((n + 1 : ℕ) : ℝ) by
          dsimp only [k₁]; field_simp [hρ1_0.ne']] at this
      linarith
    have hent_le : geomEntropy ρ_K ≤ geomEntropy ρ₁ :=
      geomEntropy_strictAntiOn.antitoneOn ⟨hρ1_0, hρ1_1⟩ ⟨hρK_pos, hρK_lt1⟩ hρK_ge
    have hcho_le : (Nat.choose (K + (n + 1)) (n + 1) : ℝ) ≤
        Real.exp (((n + 1 : ℕ) : ℝ) * geomEntropy ρ₁) :=
      (choose_add_le_exp_geomEntropy (Nat.succ_pos n) hK_ge1).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hent_le (by positivity)))
    have hdist := hN1 n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
    have h2_le : 2 * Real.exp (((n + 1 : ℕ) : ℝ) * geomEntropy ρ₁) ≤ (q : ℝ) ^ n := by
      have hqpow : (q : ℝ) ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * Real.log (q : ℝ)) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      have hrew : 2 * Real.exp (((n + 1 : ℕ) : ℝ) * geomEntropy ρ₁) =
          (2 * (q : ℝ) * Real.exp (-δ * ((n + 1 : ℕ) : ℝ))) * (q : ℝ) ^ n := by
        have hqn : (q : ℝ) * (q : ℝ) ^ n = (q : ℝ) ^ (n + 1) := (pow_succ' (q : ℝ) n).symm
        calc
          2 * Real.exp (((n + 1 : ℕ) : ℝ) * geomEntropy ρ₁)
            = 2 * Real.exp (-δ * ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * Real.log (q : ℝ)) := by
                congr 2; dsimp only [δ]; ring
          _ = 2 * (Real.exp (-δ * ((n + 1 : ℕ) : ℝ)) * (q : ℝ) ^ (n + 1)) := by
                rw [Real.exp_add, ← hqpow]
          _ = 2 * (Real.exp (-δ * ((n + 1 : ℕ) : ℝ)) * ((q : ℝ) * (q : ℝ) ^ n)) := by rw [hqn]
          _ = _ := by ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_right hdist.le (by positivity)).trans (by linarith)
    exact ⟨(mul_le_mul_of_nonneg_left hcho_le (by norm_num)).trans h2_le, hK_ge1⟩
  have hmin_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) lam) ≤
        ((n + 1 : ℕ) : ℝ) / (n : ℝ) * (-ρ₁⁻¹ * binKL ρ₁ ρ) +
          (n : ℝ)⁻¹ * Real.log (2 * (C1_q q lam)⁻¹ * ((1 - ρ₁) / (1 - ρ))) := by
    filter_upwards [hsmall_ev, Filter.eventually_ge_atTop 1] with n ⟨hsmall, hK_ge1⟩ hn1
    let K : ℕ := Nat.floor (k₁ * ((n + 1 : ℕ) : ℝ))
    let F_le : Finset (Fin (n + 1) → ℕ) :=
      (Fintype.piFinset (fun _ : Fin (n + 1) => Finset.range (K + 1))).filter
        (fun w => ∑ i : Fin (n + 1), w i ≤ K)
    have hcard_Fle : F_le.card = Nat.choose (K + (n + 1)) (n + 1) := card_sumLeFinset (Nat.succ_pos n)
    let hitY : Finset (ZMod (q ^ (n + 1))) :=
      F_le.image (fun w => castZModPow (by simp) (invWordZMod q (List.ofFn w) 0 0))
    have : NeZero (q ^ (n + 1)) := neZero_pow_of_five_le hq5 (n + 1)
    let resEmb : Fin (q ^ n) → ZMod (q ^ (n + 1)) := fun i => ((resQ q (n + 1) i : ℕ) : ZMod (q ^ (n + 1)))
    have hres_inj : Function.Injective resEmb := by
      intro i j hij
      have hv := congrArg ZMod.val hij
      dsimp only [resEmb] at hv
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (resQ_lt (by omega) (Nat.succ_pos n) i),
        Nat.mod_eq_of_lt (resQ_lt (by omega) (Nat.succ_pos n) j)] at hv
      unfold resQ at hv
      apply Fin.ext; have := hq.pos; nlinarith
    let goodI : Finset (Fin (q ^ n)) := Finset.univ.filter (fun i => resEmb i ∉ hitY)
    have hbad_le : (Finset.univ.filter (fun i : Fin (q ^ n) => resEmb i ∈ hitY)).card ≤ hitY.card := by
      have hsub : (Finset.univ.filter (fun i : Fin (q ^ n) => resEmb i ∈ hitY)).image resEmb ⊆ hitY := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
      calc
        (Finset.univ.filter (fun i : Fin (q ^ n) => resEmb i ∈ hitY)).card
          = ((Finset.univ.filter (fun i : Fin (q ^ n) => resEmb i ∈ hitY)).image resEmb).card :=
              (Finset.card_image_of_injective _ hres_inj).symm
        _ ≤ hitY.card := Finset.card_le_card hsub
    have hgood_card : (q : ℝ) ^ n / 2 ≤ (goodI.card : ℝ) := by
      have hcomp : goodI.card + (Finset.univ.filter (fun i : Fin (q ^ n) => resEmb i ∈ hitY)).card = q ^ n := by
        have hcf := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (q ^ n))))
          (p := fun i => resEmb i ∈ hitY)
        rw [Finset.card_univ, Fintype.card_fin] at hcf
        rw [add_comm]
        exact hcf
      have hhit_le : (hitY.card : ℝ) ≤ (F_le.card : ℝ) := by exact_mod_cast Finset.card_image_le
      have hbad_r : ((Finset.univ.filter (fun i : Fin (q ^ n) => resEmb i ∈ hitY)).card : ℝ) ≤
          (q : ℝ) ^ n / 2 := by
        have h1 : ((Finset.univ.filter (fun i : Fin (q ^ n) => resEmb i ∈ hitY)).card : ℝ) ≤ (hitY.card : ℝ) := by
          exact_mod_cast hbad_le
        rw [hcard_Fle] at hhit_le
        linarith
      have hcomp_r : (goodI.card : ℝ) +
          ((Finset.univ.filter (fun i : Fin (q ^ n) => resEmb i ∈ hitY)).card : ℝ) = (q : ℝ) ^ n := by
        exact_mod_cast hcomp
      linarith
    let S_gt : Set (Fin (n + 1) → ℕ) := {w | K < ∑ j : Fin (n + 1), w j}
    have hgood_eq : ∀ i ∈ goodI,
        (q : ℝ) * tiltedDensity_q q (n + 1) (n + 1) (by omega) (Nat.succ_pos n) lam i =
          piRestrict q ρ (n + 1) S_gt (resEmb i) := by
      intro i hi
      have hnot : resEmb i ∉ hitY := (Finset.mem_filter.mp hi).2
      rw [← ringDensityQ_resQ hq hq5 hW (Nat.succ_pos n) hlam i,
        ← piRestrict_univ hodd (by omega) hρ0 hρ1 (n + 1) (resEmb i)]
      unfold piRestrict syracuseTransferRestrictZMod
      congr 1; funext w
      by_cases hw : K < ∑ j : Fin (n + 1), w j
      · have hmem : w ∈ S_gt := hw
        simp only [Set.mem_univ, hmem, ↓reduceIte]
      · have hnot_mem : w ∉ S_gt := hw
        simp only [Set.mem_univ, hnot_mem, ↓reduceIte]
        have hw_mem : w ∈ F_le := by
          rw [Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun j => Finset.mem_range.mpr ?_, Nat.le_of_not_lt hw⟩
          have hle := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        unfold wordLenTransportZMod wordTransportZMod
        have hnone : wordStepZMod q (List.ofFn w) 0
            (castZModPow (by simp) (castZModPow (Nat.zero_add (n + 1)).symm (resEmb i))) = none := by
          cases hs : wordStepZMod q (List.ofFn w) 0
              (castZModPow (by simp) (castZModPow (Nat.zero_add (n + 1)).symm (resEmb i))) with
          | none => rfl
          | some z =>
            have : Subsingleton (ZMod (q ^ 0)) := subsingleton_zmod_pow_zero q
            have hz : z = 0 := Subsingleton.elim z 0
            rw [hz] at hs
            have hy := (wordStepZMod_eq_some_invWord_iff hodd (by omega) (List.ofFn w) 0 _ 0).mp hs
            have heq_res : resEmb i = castZModPow (by simp) (invWordZMod q (List.ofFn w) 0 0) := by
              apply ZMod.val_injective
              have hv := congrArg ZMod.val hy
              simpa [val_castZModPow] using hv
            exact absurd (heq_res ▸ Finset.mem_image.mpr ⟨w, hw_mem, rfl⟩) hnot
        rw [hnone]; simp [Option.elim']
    have hsum_gt : ∑ y : ZMod (q ^ (n + 1)), piRestrict q ρ (n + 1) S_gt y =
        (q : ℝ) ^ (n + 1) * ∑' w : Fin (n + 1) → ℕ, if K < ∑ j : Fin (n + 1), w j then
          wordProbQ ρ (List.ofFn w) else 0 := by
      unfold piRestrict syracuseTransferRestrictZMod
      rw [← Summable.tsum_finsetSum (fun y _ => summable_wordLenTransportZMod_restrict hρ0 hρ1 (n + 1) 0 S_gt (fun _ => 1) _),
        ← tsum_mul_left]
      congr 1; funext w
      by_cases hw : K < ∑ j : Fin (n + 1), w j
      · have hmem : w ∈ S_gt := hw
        simp only [hmem, hw, ↓reduceIte]
        have hmean := ringMeanQ_wordTransportZMod (q := q) hodd (by omega) ρ (List.ofFn w) 0 (fun _ => 1)
        have hmean0 : ringMeanQ q 0 (fun _ : ZMod (q ^ 0) => (1 : ℝ)) = 1 := by
          unfold ringMeanQ
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, pow_zero, nsmul_eq_mul,
            Nat.cast_one, mul_one, div_one]
        rw [hmean0, mul_one] at hmean
        unfold ringMeanQ at hmean
        have hqpos : (0 : ℝ) < (q : ℝ) ^ (0 + (List.ofFn w).length) := by positivity
        have hsum_eq := (div_eq_iff hqpos.ne').mp hmean
        have hlen : n + 1 = 0 + (List.ofFn w).length := by simp
        have : NeZero (q ^ (0 + (List.ofFn w).length)) := neZero_pow_of_five_le hq5 _
        have hbij_y : ∑ y : ZMod (q ^ (n + 1)),
            wordLenTransportZMod q ρ (n + 1) 0 w (fun _ => 1) (castZModPow (Nat.zero_add (n + 1)).symm y) =
          ∑ z : ZMod (q ^ (0 + (List.ofFn w).length)), wordTransportZMod q ρ (List.ofFn w) 0 (fun _ => 1) z := by
          refine Finset.sum_bij (fun y _ => castZModPow hlen y)
            (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ h => by apply ZMod.val_injective; simpa [val_castZModPow] using congrArg ZMod.val h)
            (fun z _ => ⟨castZModPow hlen.symm z, Finset.mem_univ _, by
              apply ZMod.val_injective; rw [val_castZModPow, val_castZModPow]⟩)
            (fun y _ => by unfold wordLenTransportZMod; congr 1; rw [castZModPow_comp])
        rw [hbij_y, hsum_eq]
        simp only [List.length_ofFn, zero_add]; ring
      · have hnot_mem : w ∉ S_gt := hw
        simp only [hnot_mem, hw, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    have hmin_le_tail :
        minTiltedDensity_q q (n + 1) (by omega) (Nat.succ_pos n) lam ≤
          2 * ((1 - ρ) / (1 - ρ₁)) ^ K * (ρ / ρ₁) ^ (n + 1) := by
      have h1 : (goodI.card : ℝ) * ((q : ℝ) * minTiltedDensity_q q (n + 1) (by omega) (Nat.succ_pos n) lam) ≤
          ∑ i ∈ goodI, piRestrict q ρ (n + 1) S_gt (resEmb i) := by
        calc
          (goodI.card : ℝ) * ((q : ℝ) * minTiltedDensity_q q (n + 1) (by omega) (Nat.succ_pos n) lam)
            = ∑ _i ∈ goodI, (q : ℝ) * minTiltedDensity_q q (n + 1) (by omega) (Nat.succ_pos n) lam := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ goodI, (q : ℝ) * tiltedDensity_q q (n + 1) (n + 1) (by omega) (Nat.succ_pos n) lam i :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
                  (minTiltedDensity_q_le (by omega) (Nat.succ_pos n) lam i) (by positivity)
          _ = ∑ i ∈ goodI, piRestrict q ρ (n + 1) S_gt (resEmb i) :=
                Finset.sum_congr rfl hgood_eq
      have h2 : ∑ i ∈ goodI, piRestrict q ρ (n + 1) S_gt (resEmb i) ≤
          ∑ y : ZMod (q ^ (n + 1)), piRestrict q ρ (n + 1) S_gt y := by
        rw [← Finset.sum_image (fun i _ j _ h => hres_inj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun y _ _ => piRestrict_nonneg hρ0.le hρ1.le (n + 1) S_gt y
      have h3 := (h1.trans h2).trans_eq hsum_gt
      have h4 : (q : ℝ) ^ (n + 1) / 2 * minTiltedDensity_q q (n + 1) (by omega) (Nat.succ_pos n) lam ≤
          (q : ℝ) ^ (n + 1) * (((1 - ρ) / (1 - ρ₁)) ^ K * (ρ / ρ₁) ^ (n + 1)) := by
        have hlhs : (q : ℝ) ^ (n + 1) / 2 * minTiltedDensity_q q (n + 1) (by omega) (Nat.succ_pos n) lam ≤
            (goodI.card : ℝ) * ((q : ℝ) * minTiltedDensity_q q (n + 1) (by omega) (Nat.succ_pos n) lam) := by
          have hpow : (q : ℝ) ^ (n + 1) / 2 = ((q : ℝ) ^ n / 2) * (q : ℝ) := by rw [pow_succ]; ring
          rw [hpow, mul_assoc]
          exact mul_le_mul_of_nonneg_right hgood_card
            (mul_nonneg (by positivity) (minTiltedDensity_q_pos hq hq5 hW (Nat.succ_pos n) hlam).le)
        exact (hlhs.trans h3).trans (mul_le_mul_of_nonneg_left
          (geom_sum_tail_chernoff hρ1_0 hρ1_lt hρ1) (by positivity))
      have hqn1 : (0 : ℝ) < (q : ℝ) ^ (n + 1) := by positivity
      have h5 := le_of_mul_le_mul_left (by linarith :
        (q : ℝ) ^ (n + 1) * (minTiltedDensity_q q (n + 1) (by omega) (Nat.succ_pos n) lam / 2) ≤
        (q : ℝ) ^ (n + 1) * (((1 - ρ) / (1 - ρ₁)) ^ K * (ρ / ρ₁) ^ (n + 1))) hqn1
      linarith
    have hK_gt : k₁ * ((n + 1 : ℕ) : ℝ) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
    have hbase_lt1 : (1 - ρ) / (1 - ρ₁) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hbase_pos : 0 < (1 - ρ) / (1 - ρ₁) := div_pos (by linarith) (by linarith)
    have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
    have hnorm_le : normMinDens q n (by omega) lam ≤
        (2 * (C1_q q lam)⁻¹ * ((1 - ρ₁) / (1 - ρ))) *
          Real.exp (((n + 1 : ℕ) : ℝ) * (-ρ₁⁻¹ * binKL ρ₁ ρ)) := by
      unfold normMinDens
      have h1 := mul_le_mul_of_nonneg_left hmin_le_tail (inv_nonneg.mpr hC1.le)
      have hpow_le : ((1 - ρ) / (1 - ρ₁)) ^ K ≤
          ((1 - ρ₁) / (1 - ρ)) * Real.exp ((k₁ * ((n + 1 : ℕ) : ℝ)) * Real.log ((1 - ρ) / (1 - ρ₁))) := by
        have hlog_neg : Real.log ((1 - ρ) / (1 - ρ₁)) < 0 := Real.log_neg hbase_pos hbase_lt1
        rw [show ((1 - ρ) / (1 - ρ₁)) ^ K = Real.exp ((K : ℝ) * Real.log ((1 - ρ) / (1 - ρ₁))) by
          rw [← Real.log_pow, Real.exp_log (pow_pos hbase_pos K)],
          show ((1 - ρ₁) / (1 - ρ)) = Real.exp (-Real.log ((1 - ρ) / (1 - ρ₁))) by
            rw [← Real.log_inv, inv_div, Real.exp_log (div_pos (by linarith) (by linarith))],
          ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonpos_right hK_gt.le hlog_neg.le
        linarith
      have hexp_kl : Real.exp ((k₁ * ((n + 1 : ℕ) : ℝ)) * Real.log ((1 - ρ) / (1 - ρ₁))) *
          (ρ / ρ₁) ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * (-ρ₁⁻¹ * binKL ρ₁ ρ)) := by
        rw [show (ρ / ρ₁) ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * Real.log (ρ / ρ₁)) by
          rw [← Real.log_pow, Real.exp_log (pow_pos (div_pos hρ0 hρ1_0) _)], ← Real.exp_add]
        congr 1
        have hlog1 : Real.log (ρ / ρ₁) = -Real.log (ρ₁ / ρ) := by rw [← Real.log_inv, inv_div]
        have hlog2 : Real.log ((1 - ρ) / (1 - ρ₁)) = -Real.log ((1 - ρ₁) / (1 - ρ)) := by
          rw [← Real.log_inv, inv_div]
        unfold binKL; rw [hlog1, hlog2]; dsimp only [k₁]; field_simp [hρ1_0.ne']; ring
      have hstep2 : (C1_q q lam)⁻¹ * (2 * ((1 - ρ) / (1 - ρ₁)) ^ K * (ρ / ρ₁) ^ (n + 1)) ≤
          (2 * (C1_q q lam)⁻¹ * ((1 - ρ₁) / (1 - ρ))) *
            Real.exp (((n + 1 : ℕ) : ℝ) * (-ρ₁⁻¹ * binKL ρ₁ ρ)) := by
        rw [← hexp_kl]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ 2 * (C1_q q lam)⁻¹ by positivity))
          (pow_nonneg (div_nonneg hρ0.le hρ1_0.le) (n + 1))
        linarith
      exact h1.trans hstep2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog := Real.log_le_log (normMinDens_pos hq hq5 hW hlam) hnorm_le
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    rw [mul_add] at hmul
    have hdiv_eq : (n : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * (-ρ₁⁻¹ * binKL ρ₁ ρ)) =
        ((n + 1 : ℕ) : ℝ) / (n : ℝ) * (-ρ₁⁻¹ * binKL ρ₁ ρ) := by
      rw [div_eq_inv_mul, mul_assoc]
    linarith
  have htend_rhs : Filter.Tendsto
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ) * (-ρ₁⁻¹ * binKL ρ₁ ρ) +
        (n : ℝ)⁻¹ * Real.log (2 * (C1_q q lam)⁻¹ * ((1 - ρ₁) / (1 - ρ))))
      Filter.atTop (nhds (-ρ₁⁻¹ * binKL ρ₁ ρ)) := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
      have hrew : ∀ᶠ n : ℕ in Filter.atTop, ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + (n : ℝ)⁻¹ :=
        Filter.eventually_atTop.mpr ⟨1, fun n hn => by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          push_cast; field_simp [hn_pos.ne']⟩
      refine Filter.Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      have hadd : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + (n : ℝ)⁻¹) Filter.atTop (nhds ((1 : ℝ) + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using hadd
    have h2 : Filter.Tendsto
        (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (2 * (C1_q q lam)⁻¹ * ((1 - ρ₁) / (1 - ρ))))
        Filter.atTop (nhds 0) := by
      have hmul : Filter.Tendsto
          (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (2 * (C1_q q lam)⁻¹ * ((1 - ρ₁) / (1 - ρ))))
          Filter.atTop (nhds (0 * Real.log (2 * (C1_q q lam)⁻¹ * ((1 - ρ₁) / (1 - ρ))))) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const _
      simpa using hmul
    simpa using (h1.mul_const (-ρ₁⁻¹ * binKL ρ₁ ρ)).add h2
  exact le_of_tendsto_of_tendsto (tendsto_inv_mul_log_normMinDens hq hq5 hW hlam) htend_rhs hmin_ev

/-- **Wall 4 Sharp (`wall4_sharp_lambdaUnif_le_neg_cramer`):**
For every odd non-Wieferich prime `q ≥ 5` and every `lam > 1` in the subcritical-entropy regime
`rhoH q < 1 - lam⁻¹` (`H(Geom(ρ)) < log q`, strictly containing the dark band `(rhoH q, log_q 2)`),
`lambdaUnif q lam ≤ -(rhoH q)⁻¹ * binKL (rhoH q) (1 - lam⁻¹) < 0`. -/
theorem wall4_sharp_lambdaUnif_le_neg_cramer {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (hdark : rhoH (q : ℝ) < 1 - lam⁻¹) :
    lambdaUnif q (by omega) lam ≤ -(rhoH (q : ℝ))⁻¹ * binKL (rhoH (q : ℝ)) (1 - lam⁻¹) ∧
    -(rhoH (q : ℝ))⁻¹ * binKL (rhoH (q : ℝ)) (1 - lam⁻¹) < 0 := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  set ρ : ℝ := 1 - lam⁻¹
  have hρ0 : 0 < ρ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  have hρ1 : ρ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam))
  have hρH_mem := rhoH_mem_Ioo hq4
  have hρH0 : 0 < rhoH (q : ℝ) := hρH_mem.1
  have hρH1 : rhoH (q : ℝ) < 1 := lt_trans hρH_mem.2 (by norm_num)
  have hkl_pos : 0 < binKL (rhoH (q : ℝ)) ρ := by
    have hlt1 : Real.log (ρ / rhoH (q : ℝ)) < ρ / rhoH (q : ℝ) - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hρ0 hρH0) (by
        intro h; have := (div_eq_one_iff_eq hρH0.ne').mp h; linarith)
    have hlt2 : Real.log ((1 - ρ) / (1 - rhoH (q : ℝ))) ≤ (1 - ρ) / (1 - rhoH (q : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have h1 := mul_lt_mul_of_pos_left hlt1 hρH0
    have h2 := mul_le_mul_of_nonneg_left hlt2 (by linarith : 0 ≤ 1 - rhoH (q : ℝ))
    have hsum_zero : rhoH (q : ℝ) * (ρ / rhoH (q : ℝ) - 1) +
        (1 - rhoH (q : ℝ)) * ((1 - ρ) / (1 - rhoH (q : ℝ)) - 1) = 0 := by
      field_simp [hρH0.ne', (show 1 - rhoH (q : ℝ) ≠ 0 by linarith)]; ring
    have hlog1 : Real.log (rhoH (q : ℝ) / ρ) = -Real.log (ρ / rhoH (q : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    have hlog2 : Real.log ((1 - rhoH (q : ℝ)) / (1 - ρ)) = -Real.log ((1 - ρ) / (1 - rhoH (q : ℝ))) := by
      rw [← Real.log_inv, inv_div]
    unfold binKL
    rw [hlog1, hlog2]
    linarith
  refine ⟨?_, by have := mul_pos (inv_pos.mpr hρH0) hkl_pos; linarith⟩
  have hcont : ContinuousAt (fun u : ℝ => -u⁻¹ * binKL u ρ) (rhoH (q : ℝ)) := by
    unfold binKL
    refine ContinuousAt.mul (ContinuousAt.neg (continuousAt_inv₀ hρH0.ne')) ?_
    refine ContinuousAt.add ?_ ?_
    · have hc1 : ContinuousAt (fun u : ℝ => Real.log (u / ρ)) (rhoH (q : ℝ)) :=
        ContinuousAt.comp (f := fun u : ℝ => u / ρ) (g := Real.log)
          (Real.continuousAt_log (div_pos hρH0 hρ0).ne') (continuousAt_id.div_const ρ)
      exact continuousAt_id.mul hc1
    · have hc2 : ContinuousAt (fun u : ℝ => Real.log ((1 - u) / (1 - ρ))) (rhoH (q : ℝ)) :=
        ContinuousAt.comp (f := fun u : ℝ => (1 - u) / (1 - ρ)) (g := Real.log)
          (Real.continuousAt_log (div_pos (by linarith) (by linarith)).ne')
          ((continuousAt_const.sub continuousAt_id).div_const (1 - ρ))
      exact (continuousAt_const.sub continuousAt_id).mul hc2
  have hseq_tend : Filter.Tendsto (fun m : ℕ => rhoH (q : ℝ) + (ρ - rhoH (q : ℝ)) / ((m + 2 : ℕ) : ℝ))
      Filter.atTop (nhds (rhoH (q : ℝ))) := by
    have h0 : Filter.Tendsto (fun m : ℕ => (ρ - rhoH (q : ℝ)) / ((m + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have hmul : Filter.Tendsto
          (fun m : ℕ => (ρ - rhoH (q : ℝ)) * (((m + 2 : ℕ) : ℝ))⁻¹)
          Filter.atTop (nhds ((ρ - rhoH (q : ℝ)) * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)))
      simpa [div_eq_mul_inv] using hmul
    simpa using tendsto_const_nhds.add h0
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (hcont.tendsto.comp hseq_tend)
    (Filter.Eventually.of_forall fun m => ?_)
  have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
  have hlt1 : (ρ - rhoH (q : ℝ)) / ((m + 2 : ℕ) : ℝ) < ρ - rhoH (q : ℝ) :=
    div_lt_self (by linarith) (by linarith)
  exact wall4_sharp_for_rho1 hq hq5 hW hlam
    (by linarith [div_pos (show 0 < ρ - rhoH (q : ℝ) by linarith) (by linarith : (0 : ℝ) < ((m + 2 : ℕ) : ℝ))])
    (by linarith)

/-! ## Section 5 — Wall 10 (`W10-NoSubsolutionAtCrit`) & `DenseOrEmptyColdSet` -/

/-- Iterative application of `baseTransferStep` from level `k` to level `k + r`. -/
def baseTransferIter (q : ℕ) (hq : 3 ≤ q) (lam : ℝ) (k : ℕ) :
    (r : ℕ) → (Fin (q ^ k) → ℝ) → (Fin (q ^ (k + r)) → ℝ)
  | 0, u => u
  | r + 1, u => baseTransferStep q (k + r) hq lam (baseTransferIter q hq lam k r u)

/-- Exact injectivity of `tauQOfExp` on active residues with exponent `e`. -/
lemma tauQOfExp_inj_on_active {q k : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 2 ≤ k)
    (e : Fin (dq q)) {i₁ i₂ : Fin (q ^ (k - 1))}
    (h1 : branchExpQ q i₁.val = some e) (h2 : branchExpQ q i₂.val = some e)
    (heq : tauQOfExp q k hq3 hk e.val i₁ = tauQOfExp q k hq3 hk e.val i₂) :
    i₁ = i₂ := by
  have hr1 := resQ_tauQOfExp hq hq3 hk h1
  have hr2 := resQ_tauQOfExp hq hq3 hk h2
  rw [heq] at hr1
  have hmod : (2 ^ e.val * (2 * i₁.val + 1)) % q ^ (k - 1) =
      (2 ^ e.val * (2 * i₂.val + 1)) % q ^ (k - 1) := hr1.symm.trans hr2
  have hodd := prime_odd_of_three_le hq hq3
  have : NeZero (q ^ (k - 1)) := ⟨pow_ne_zero _ (by omega)⟩
  have hz : ((2 : ZMod (q ^ (k - 1))) ^ e.val) * (2 * (i₁.val : ZMod (q ^ (k - 1))) + 1) =
      ((2 : ZMod (q ^ (k - 1))) ^ e.val) * (2 * (i₂.val : ZMod (q ^ (k - 1))) + 1) := by
    have hc : (((2 ^ e.val * (2 * i₁.val + 1) : ℕ) : ZMod (q ^ (k - 1)))) =
        (((2 ^ e.val * (2 * i₂.val + 1) : ℕ) : ZMod (q ^ (k - 1)))) := by
      rw [ZMod.natCast_eq_natCast_iff']; exact hmod
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using hc
  have hu2 : IsUnit (2 : ZMod (q ^ (k - 1))) := isUnit_two_zmod hodd (k - 1)
  have hcancel1 := (hu2.pow e.val).mul_left_cancel hz
  have hcancel2 : (2 : ZMod (q ^ (k - 1))) * (i₁.val : ZMod (q ^ (k - 1))) =
      (2 : ZMod (q ^ (k - 1))) * (i₂.val : ZMod (q ^ (k - 1))) := by
    have := congrArg (· - 1) hcancel1; simpa using this
  have hcancel3 := hu2.mul_left_cancel hcancel2
  have hv := congrArg ZMod.val hcancel3
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hv
  exact Fin.ext hv

/-- Exact fiber-sum identity for `baseTransferStep`:
for every `k, r : ℕ`, `u : Fin (q ^ (k + r)) → ℝ`, and `a : Fin (q ^ (r + 1))`,
`q^{-k} ∑_{projToQ y = a} (baseTransferStep (k + r) u y)` equals `baseTransferStep r (fiberAvg_k u) a`. -/
lemma baseTransferStep_fiber_avg {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (k r : ℕ) (u : Fin (q ^ (k + r)) → ℝ) (a : Fin (q ^ (r + 1))) :
    let favg : Fin (q ^ r) → ℝ := fun b =>
      ((q : ℝ) ^ k)⁻¹ * ∑ z ∈ Finset.univ.filter (fun z : Fin (q ^ (k + r)) =>
        projToQ q (k + r + 1) (r + 1) (by omega) z = b), u z
    ((q : ℝ) ^ k)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + r + 1)) =>
      projToQ q (k + r + 2) (r + 2) (by omega) y = a), baseTransferStep q (k + r) (by omega) lam u y =
      baseTransferStep q r (by omega) lam favg a := by
  intro favg
  have hphi_pos : 0 < phiBalance (q : ℝ) lam := phiBalance_pos_of_one_lt (by positivity) hlam
  rcases inv_dq_mem_Ioo hq (by omega) hlam with ⟨hr0, hr1⟩
  set sp : ℝ := (lam ^ dq q)⁻¹
  -- Define `v(a') := q^{-k} ∑_{projToQ y = a'} baseTransferStep (k + r) u y` on `Fin (q^(r + 1))`.
  let v : Fin (q ^ (r + 1)) → ℝ := fun a' =>
    ((q : ℝ) ^ k)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + r + 1)) =>
      projToQ q (k + r + 2) (r + 2) (by omega) y = a'),
        F_KL_q q (k + r + 2) (by omega) (by omega) lam
          (fun j => u (projQ q (k + r + 2) (by omega) (by omega) j)) y
  -- Prove `v` satisfies the EXACT level-`(r + 2)` shift identity `(I - sp * S) v = f_KL_q (r + 2) (favg ∘ projQ)`!
  have hshift_comm : ∀ y : Fin (q ^ (k + r + 1)),
      projToQ q (k + r + 2) (r + 2) (by omega) (shiftQ q (k + r + 2) (by omega) (by omega) y) =
        shiftQ q (r + 2) (by omega) (by omega) (projToQ q (k + r + 2) (r + 2) (by omega) y) := by
    intro y
    have hres := resQ_shiftQ hq (by omega) (k := k + r + 2) (by omega) y
    have hres2 := resQ_shiftQ hq (by omega) (k := r + 2) (by omega) (projToQ q (k + r + 2) (r + 2) (by omega) y)
    have hproj_res : ∀ z : Fin (q ^ (k + r + 1)),
        resQ q (r + 2) (projToQ q (k + r + 2) (r + 2) (by omega) z) = resQ q (k + r + 2) z % q ^ (r + 2) := by
      intro z
      unfold resQ projToQ
      change q * (z.val % q ^ (r + 1)) + (q + 1) / 2 = (q * z.val + (q + 1) / 2) % (q ^ (r + 2))
      have hdm := Nat.div_add_mod z.val (q ^ (r + 1))
      have hqpow : q ^ (r + 2) = q * q ^ (r + 1) := by rw [pow_succ']
      have hlt : q * (z.val % q ^ (r + 1)) + (q + 1) / 2 < q * q ^ (r + 1) := by
        have h1 : z.val % q ^ (r + 1) + 1 ≤ q ^ (r + 1) := Nat.mod_lt _ (Nat.pow_pos hq.pos)
        have h2 : (q + 1) / 2 < q := halfMod_lt (by omega)
        nlinarith
      rw [hqpow]
      calc
        q * (z.val % q ^ (r + 1)) + (q + 1) / 2
          = (q * (z.val % q ^ (r + 1)) + (q + 1) / 2) % (q * q ^ (r + 1)) := (Nat.mod_eq_of_lt hlt).symm
        _ = (q * (z.val % q ^ (r + 1)) + (q + 1) / 2 + (q * q ^ (r + 1)) * (z.val / q ^ (r + 1))) %
              (q * q ^ (r + 1)) := (Nat.add_mul_mod_self_left _ _ _).symm
        _ = (q * (q ^ (r + 1) * (z.val / q ^ (r + 1)) + z.val % q ^ (r + 1)) + (q + 1) / 2) %
              (q * q ^ (r + 1)) := by congr 1; ring
        _ = (q * z.val + (q + 1) / 2) % (q * q ^ (r + 1)) := by rw [hdm]
    have hres_eq : resQ q (r + 2) (projToQ q (k + r + 2) (r + 2) (by omega)
        (shiftQ q (k + r + 2) (by omega) (by omega) y)) =
        resQ q (r + 2) (shiftQ q (r + 2) (by omega) (by omega) (projToQ q (k + r + 2) (r + 2) (by omega) y)) := by
      rw [hproj_res, hres, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow q (by omega)), hres2, hproj_res,
        Nat.mul_mod_mod]
    unfold resQ at hres_eq
    apply Fin.ext; have := hq.pos; nlinarith
  have hdenK : 1 - sp ^ (q ^ (k + r + 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico hr0.le hr1 (Nat.pow_pos hq.pos))
  have hdenR : 1 - sp ^ (q ^ (r + 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico hr0.le hr1 (Nat.pow_pos hq.pos))
  have hv_shift : ∀ a' : Fin (q ^ (r + 1)),
      v a' - sp * v (shiftQ q (r + 2) (by omega) (by omega) a') =
        f_KL_q q (r + 2) (by omega) (by omega) lam
          (fun j => favg (projQ q (r + 2) (by omega) (by omega) j)) a' := by
    intro a'
    -- Rewrite `v (shiftQ a')` by reindexing the fiber via the bijection `shiftQ`!
    have hv_sh : v (shiftQ q (r + 2) (by omega) (by omega) a') =
        ((q : ℝ) ^ k)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + r + 1)) =>
          projToQ q (k + r + 2) (r + 2) (by omega) y = a'),
            F_KL_q q (k + r + 2) (by omega) (by omega) lam
              (fun j => u (projQ q (k + r + 2) (by omega) (by omega) j))
              (shiftQ q (k + r + 2) (by omega) (by omega) y) := by
      dsimp only [v]; congr 1
      symm
      refine Finset.sum_bij (fun y _ => shiftQ q (k + r + 2) (by omega) (by omega) y) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨Finset.mem_univ _, by rw [hshift_comm, hy.2]⟩
      · intro y₁ _ y₂ _ h; exact (shiftQ_bijective hq hq5 hW (k := k + r + 2) (by omega)).1 h
      · intro z hz
        rw [Finset.mem_filter] at hz
        rcases (shiftQ_bijective hq hq5 hW (k := k + r + 2) (by omega)).2 z with ⟨y, hy_eq⟩
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hy_eq⟩
        rw [← hy_eq, hshift_comm] at hz
        exact (shiftQ_bijective hq hq5 hW (k := r + 2) (by omega)).1 hz.2
    rw [hv_sh]
    dsimp only [v]
    rw [show ((q : ℝ) ^ k)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + r + 1)) =>
            projToQ q (k + r + 2) (r + 2) (by omega) y = a'),
          F_KL_q q (k + r + 2) (by omega) (by omega) lam
            (fun j => u (projQ q (k + r + 2) (by omega) (by omega) j)) y -
        sp * (((q : ℝ) ^ k)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + r + 1)) =>
            projToQ q (k + r + 2) (r + 2) (by omega) y = a'),
          F_KL_q q (k + r + 2) (by omega) (by omega) lam
            (fun j => u (projQ q (k + r + 2) (by omega) (by omega) j))
            (shiftQ q (k + r + 2) (by omega) (by omega) y)) =
        ((q : ℝ) ^ k)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + r + 1)) =>
            projToQ q (k + r + 2) (r + 2) (by omega) y = a'),
          (F_KL_q q (k + r + 2) (by omega) (by omega) lam
              (fun j => u (projQ q (k + r + 2) (by omega) (by omega) j)) y -
            sp * F_KL_q q (k + r + 2) (by omega) (by omega) lam
              (fun j => u (projQ q (k + r + 2) (by omega) (by omega) j))
              (shiftQ q (k + r + 2) (by omega) (by omega) y)) by
      rw [← mul_assoc, mul_comm sp, mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]]
    have hstep_y : ∀ y : Fin (q ^ (k + r + 1)),
        F_KL_q q (k + r + 2) (by omega) (by omega) lam
            (fun j => u (projQ q (k + r + 2) (by omega) (by omega) j)) y -
          sp * F_KL_q q (k + r + 2) (by omega) (by omega) lam
            (fun j => u (projQ q (k + r + 2) (by omega) (by omega) j))
            (shiftQ q (k + r + 2) (by omega) (by omega) y) =
          f_KL_q q (k + r + 2) (by omega) (by omega) lam
            (fun j => u (projQ q (k + r + 2) (by omega) (by omega) j)) y := fun y =>
      spineInv_q_shift_identity hq hq5 hW (k := k + r + 2) (by omega) hdenK _ y
    simp_rw [hstep_y]
    unfold f_KL_q
    have hbr_fib : ∀ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + r + 1)) =>
        projToQ q (k + r + 2) (r + 2) (by omega) y = a'),
        branchExpQ q y.val = branchExpQ q a'.val := by
      intro y hy
      rw [Finset.mem_filter] at hy
      have hmod : y.val % q = a'.val % q := by
        have hv := congrArg Fin.val hy.2
        change y.val % q ^ (r + 1) = a'.val at hv
        rw [← hv, Nat.mod_mod_of_dvd _ ⟨q ^ r, by rw [pow_succ']⟩]
      unfold branchExpQ cosetExpQ
      have h2mod : (2 * y.val + 1) % q = (2 * a'.val + 1) % q := by
        rw [Nat.add_mod, Nat.mul_mod, hmod, ← Nat.mul_mod, ← Nat.add_mod]
      have hiff : ∀ e : Fin (dq q), (2 ^ (e.val + 1) * (2 * y.val + 1)) % q = 1 ↔
          (2 ^ (e.val + 1) * (2 * a'.val + 1)) % q = 1 := fun e => by
        rw [Nat.mul_mod (2 ^ (e.val + 1)) (2 * y.val + 1),
          Nat.mul_mod (2 ^ (e.val + 1)) (2 * a'.val + 1), h2mod]
      split_ifs with h1 h2 h2
      · congr 1
        exact cosetExpQ_unique hq (by omega) ((hiff _).mp (Classical.choose_spec h1))
          (Classical.choose_spec h2)
      · exfalso; rcases h1 with ⟨e, he⟩; exact h2 ⟨e, (hiff e).mp he⟩
      · exfalso; rcases h2 with ⟨e, he⟩; exact h1 ⟨e, (hiff e).mpr he⟩
      · rfl
    cases hba : branchExpQ q a'.val with
    | none =>
      dsimp only
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y hy => by rw [hbr_fib y hy, hba])
    | some e =>
      dsimp only
      rw [fiberMin_q_lift_const_all (by omega) favg]
      have hsome_y : ∀ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + r + 1)) =>
          projToQ q (k + r + 2) (r + 2) (by omega) y = a'),
          branchExpQ q y.val = some e := fun y hy => (hbr_fib y hy).trans hba
      -- `tauQOfExp e` bijects the `q^k`-element fiber over `a'` onto the `q^k`-element fiber over `tauQOfExp e a'`!
      set fibA : Finset (Fin (q ^ (k + r + 1))) :=
        Finset.univ.filter (fun y => projToQ q (k + r + 2) (r + 2) (by omega) y = a')
      set fibT : Finset (Fin (q ^ (k + r))) :=
        Finset.univ.filter (fun z => projToQ q (k + r + 1) (r + 1) (by omega) z =
          tauQOfExp q (r + 2) (by omega) (by omega) e.val a')
      have hmaps : ∀ y ∈ fibA, tauQOfExp q (k + r + 2) (by omega) (by omega) e.val y ∈ fibT := by
        intro y hy
        have hsy := hsome_y y hy
        rw [Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hr1 : resQ q (k + r + 1) (tauQOfExp q (k + r + 2) (by omega) (by omega) e.val y) =
            (2 ^ e.val * (2 * y.val + 1)) % q ^ (k + r + 1) :=
          resQ_tauQOfExp hq (by omega) (k := k + r + 2) (by omega) hsy
        have hr2 : resQ q (r + 1) (tauQOfExp q (r + 2) (by omega) (by omega) e.val a') =
            (2 ^ e.val * (2 * a'.val + 1)) % q ^ (r + 1) :=
          resQ_tauQOfExp hq (by omega) (k := r + 2) (by omega) hba
        have hy_mod : y.val % q ^ (r + 1) = a'.val := congrArg Fin.val hy.2
        have hres_eq : resQ q (r + 1)
            (projToQ q (k + r + 1) (r + 1) (by omega) (tauQOfExp q (k + r + 2) (by omega) (by omega) e.val y)) =
            resQ q (r + 1) (tauQOfExp q (r + 2) (by omega) (by omega) e.val a') := by
          have hproj_res : ∀ z : Fin (q ^ (k + r)),
              resQ q (r + 1) (projToQ q (k + r + 1) (r + 1) (by omega) z) = resQ q (k + r + 1) z % q ^ (r + 1) := by
            intro z; unfold resQ projToQ
            change q * (z.val % q ^ r) + (q + 1) / 2 = (q * z.val + (q + 1) / 2) % q ^ (r + 1)
            have hdm := Nat.div_add_mod z.val (q ^ r)
            have hqpow : q ^ (r + 1) = q * q ^ r := by rw [pow_succ']
            have hlt : q * (z.val % q ^ r) + (q + 1) / 2 < q * q ^ r := by
              have h1 : z.val % q ^ r + 1 ≤ q ^ r := Nat.mod_lt _ (Nat.pow_pos hq.pos)
              have h2 : (q + 1) / 2 < q := halfMod_lt (by omega)
              nlinarith
            rw [hqpow]
            calc
              q * (z.val % q ^ r) + (q + 1) / 2
                = (q * (z.val % q ^ r) + (q + 1) / 2) % (q * q ^ r) := (Nat.mod_eq_of_lt hlt).symm
              _ = (q * (z.val % q ^ r) + (q + 1) / 2 + (q * q ^ r) * (z.val / q ^ r)) % (q * q ^ r) :=
                    (Nat.add_mul_mod_self_left _ _ _).symm
              _ = (q * (q ^ r * (z.val / q ^ r) + z.val % q ^ r) + (q + 1) / 2) % (q * q ^ r) := by
                    congr 1; ring
              _ = (q * z.val + (q + 1) / 2) % (q * q ^ r) := by rw [hdm]
          rw [hproj_res, hr1, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow q (by omega)), hr2]
          rw [Nat.mul_mod (2 ^ e.val) (2 * y.val + 1), Nat.add_mod (2 * y.val) 1,
            Nat.mul_mod 2 y.val, hy_mod, Nat.mul_mod (2 ^ e.val) (2 * a'.val + 1),
            Nat.add_mod (2 * a'.val) 1, Nat.mul_mod 2 a'.val, Nat.mod_eq_of_lt a'.isLt]
        unfold resQ at hres_eq
        apply Fin.ext; have := hq.pos; nlinarith
      have hcard_fib : ∀ (m : ℕ) (b : Fin (q ^ m)),
          (Finset.univ.filter (fun z : Fin (q ^ (k + m)) =>
            projToQ q (k + m + 1) (m + 1) (by omega) z = b)).card = q ^ k := by
        intro m b
        have hbij : (Finset.univ.filter (fun z : Fin (q ^ (k + m)) =>
            projToQ q (k + m + 1) (m + 1) (by omega) z = b)).card = (Finset.univ : Finset (Fin (q ^ k))).card := by
          refine Finset.card_bij (fun z _ => ⟨z.val / q ^ m, by
            rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hq.pos), ← pow_add]; exact z.isLt⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun z₁ hz₁ z₂ hz₂ h => by
              rw [Finset.mem_filter] at hz₁ hz₂
              have hm1 : z₁.val % q ^ m = b.val := congrArg Fin.val hz₁.2
              have hm2 : z₂.val % q ^ m = b.val := congrArg Fin.val hz₂.2
              have hd : z₁.val / q ^ m = z₂.val / q ^ m := congrArg Fin.val h
              apply Fin.ext
              have h1 := (Nat.div_add_mod z₁.val (q ^ m)).symm
              have h2 := (Nat.div_add_mod z₂.val (q ^ m)).symm
              rw [h1, h2, hd, hm1, hm2])
            (fun t _ => by
              let z : Fin (q ^ (k + m)) := ⟨b.val + q ^ m * t.val, by
                have h1 : q ^ m * (t.val + 1) ≤ q ^ m * q ^ k := Nat.mul_le_mul_left _ t.isLt
                have h2 : q ^ m * q ^ k = q ^ (k + m) := by rw [← pow_add, add_comm]
                have := b.isLt; nlinarith⟩
              refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · apply Fin.ext; change (b.val + q ^ m * t.val) % q ^ m = b.val
                rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
              · apply Fin.ext; change (b.val + q ^ m * t.val) / q ^ m = t.val
                rw [Nat.add_mul_div_left _ _ (Nat.pow_pos hq.pos), Nat.div_eq_of_lt b.isLt, zero_add])
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      have hcard_eq : fibA.card = fibT.card := by
        have h1 : fibA.card = q ^ k := hcard_fib (r + 1) a'
        have h2 : fibT.card = q ^ k := hcard_fib r (tauQOfExp q (r + 2) (by omega) (by omega) e.val a')
        exact h1.trans h2.symm
      have hinj_fib : ∀ y₁ ∈ fibA, ∀ y₂ ∈ fibA,
          tauQOfExp q (k + r + 2) (by omega) (by omega) e.val y₁ =
            tauQOfExp q (k + r + 2) (by omega) (by omega) e.val y₂ → y₁ = y₂ := by
        intro y₁ hy₁ y₂ hy₂ heq
        exact tauQOfExp_inj_on_active hq (by omega) (by omega) e (hsome_y y₁ hy₁) (hsome_y y₂ hy₂) heq
      have himg_eq : fibA.image (tauQOfExp q (k + r + 2) (by omega) (by omega) e.val) = fibT := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact hmaps y hy
        · rw [Finset.card_image_of_injOn (fun y₁ hy₁ y₂ hy₂ h => hinj_fib y₁ hy₁ y₂ hy₂ h), hcard_eq]
      have hsum_eq :
          ∑ y ∈ fibA,
            (match branchExpQ q y.val with
              | some e' => lam ^ (alphaQ q - ((e'.val : ℝ) + 1)) *
                  fiberMin_q q (k + r + 2) (by omega) (by omega)
                    (fun j => u (projQ q (k + r + 2) (by omega) (by omega) j))
                    (tauQOfExp q (k + r + 2) (by omega) (by omega) e'.val y)
              | none => 0) =
          lam ^ (alphaQ q - ((e.val : ℝ) + 1)) * ∑ z ∈ fibT, u z := by
        have hrew : ∑ y ∈ fibA,
            (match branchExpQ q y.val with
              | some e' => lam ^ (alphaQ q - ((e'.val : ℝ) + 1)) *
                  fiberMin_q q (k + r + 2) (by omega) (by omega)
                    (fun j => u (projQ q (k + r + 2) (by omega) (by omega) j))
                    (tauQOfExp q (k + r + 2) (by omega) (by omega) e'.val y)
              | none => 0) =
            ∑ y ∈ fibA, lam ^ (alphaQ q - ((e.val : ℝ) + 1)) *
              u (tauQOfExp q (k + r + 2) (by omega) (by omega) e.val y) :=
          Finset.sum_congr rfl fun y hy => by
            rw [hsome_y y hy]
            dsimp only
            rw [fiberMin_q_lift_const_all (n := k + r) (by omega) u]
        rw [hrew, ← Finset.mul_sum]
        congr 1
        rw [← himg_eq]
        exact (Finset.sum_image (f := u) (g := tauQOfExp q (k + r + 2) (by omega) (by omega) e.val)
          (fun y₁ hy₁ y₂ hy₂ h => hinj_fib y₁ hy₁ y₂ hy₂ h)).symm
      change ((q : ℝ) ^ k)⁻¹ * ∑ y ∈ fibA,
          (match branchExpQ q y.val with
            | some e' => lam ^ (alphaQ q - ((e'.val : ℝ) + 1)) *
                fiberMin_q q (k + r + 2) (by omega) (by omega)
                  (fun j => u (projQ q (k + r + 2) (by omega) (by omega) j))
                  (tauQOfExp q (k + r + 2) (by omega) (by omega) e'.val y)
            | none => 0) = lam ^ (alphaQ q - ((e.val : ℝ) + 1)) * favg _
      rw [hsum_eq]
      dsimp only [favg, fibT]
      ring
  -- Invert `(I - sp * S)` on `Fin (q^(r + 1))` using `spineInv_q_self_sub_shift`!
  have hv_eq : v a = F_KL_q q (r + 2) (by omega) (by omega) lam
      (fun j => favg (projQ q (r + 2) (by omega) (by omega) j)) a := by
    have hinv := spineInv_q_self_sub_shift hq hq5 hW (k := r + 2) (by omega) hdenR v a
    rw [← hinv]
    unfold F_KL_q spineInv_q
    congr 1
    refine Finset.sum_congr rfl fun t _ => by dsimp only; rw [hv_shift]
  unfold baseTransferStep
  rw [← hv_eq]
  dsimp only [v]
  rw [← Finset.mul_sum]
  ring

/-- **Exact Finite-Level Cylinder-Mean Identity (`baseTransferIter_cylinder_mean`):**
For every `k, r : ℕ`, `u : Fin (q^k) → ℝ`, and `a : Fin (q^r)`:
`q^{-k} ∑_{projToQ y = a} (baseTransferIter k r u y) = normTiltedDens q r lam a * baseMeanQ q (k + 1) u`. -/
theorem baseTransferIter_cylinder_mean {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (k r : ℕ) (u : Fin (q ^ k) → ℝ) (a : Fin (q ^ r)) :
    ((q : ℝ) ^ k)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + r)) =>
      projToQ q (k + r + 1) (r + 1) (by omega) y = a), baseTransferIter q (by omega) lam k r u y =
      normTiltedDens q r (by omega) lam a * baseMeanQ q (k + 1) u := by
  induction r with
  | zero =>
    have hfilt : Finset.univ.filter (fun y : Fin (q ^ (k + 0)) =>
        projToQ q (k + 0 + 1) 1 (by omega) y = a) = Finset.univ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      apply Fin.ext
      have h1 : (projToQ q (k + 0 + 1) 1 (by omega) y).val < 1 := by
        simpa [pow_zero] using (projToQ q (k + 0 + 1) 1 (by omega) y).isLt
      have h2 : a.val < 1 := by simpa [pow_zero] using a.isLt
      omega
    rw [hfilt]
    have h1 : normTiltedDens q 0 (by omega) lam a = 1 := by
      unfold normTiltedDens
      rw [tiltedDensity_q_one_eq_C1, inv_mul_cancel₀ (C1_q_pos hq (by omega) hlam).ne']
    rw [h1, one_mul]
    unfold baseTransferIter baseMeanQ
    simp only [Nat.add_sub_cancel, div_eq_inv_mul]
    rfl
  | succ r ih =>
    change ((q : ℝ) ^ k)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + r + 1)) =>
      projToQ q (k + r + 2) (r + 2) (by omega) y = a),
        baseTransferStep q (k + r) (by omega) lam (baseTransferIter q (by omega) lam k r u) y = _
    rw [baseTransferStep_fiber_avg hq hq5 hW hlam k r (baseTransferIter q (by omega) lam k r u) a]
    have hfun : (fun b : Fin (q ^ r) =>
        ((q : ℝ) ^ k)⁻¹ * ∑ z ∈ Finset.univ.filter (fun z : Fin (q ^ (k + r)) =>
          projToQ q (k + r + 1) (r + 1) (by omega) z = b), baseTransferIter q (by omega) lam k r u z) =
        fun b => baseMeanQ q (k + 1) u * normTiltedDens q r (by omega) lam b := by
      funext b; rw [ih b, mul_comm]
    rw [hfun]
    have hsmul_all : ∀ (c : ℝ) (v : Fin (q ^ r) → ℝ) (i : Fin (q ^ (r + 1))),
        baseTransferStep q r (by omega) lam (fun b => c * v b) i =
          c * baseTransferStep q r (by omega) lam v i := by
      intro c v i
      have hf_smul : ∀ x : Fin (q ^ (r + 1)),
          f_KL_q q (r + 2) (by omega) (by omega) lam (fun j => c * v (projQ q (r + 2) (by omega) (by omega) j)) x =
            c * f_KL_q q (r + 2) (by omega) (by omega) lam (fun j => v (projQ q (r + 2) (by omega) (by omega) j)) x := by
        intro x
        unfold f_KL_q
        cases branchExpQ q x.val with
        | none => ring
        | some e =>
          dsimp only
          rw [fiberMin_q_lift_const_all (n := r) (by omega) (fun b => c * v b),
            fiberMin_q_lift_const_all (n := r) (by omega) v]
          ring
      unfold baseTransferStep F_KL_q spineInv_q
      dsimp only
      have hsum : ∑ t : Fin (q ^ (r + 2 - 1)),
          ((lam ^ dq q)⁻¹) ^ t.val *
            f_KL_q q (r + 2) (by omega) (by omega) lam (fun j => c * v (projQ q (r + 2) (by omega) (by omega) j))
              ((shiftQ q (r + 2) (by omega) (by omega))^[t.val] i) =
          c * ∑ t : Fin (q ^ (r + 2 - 1)),
            ((lam ^ dq q)⁻¹) ^ t.val *
              f_KL_q q (r + 2) (by omega) (by omega) lam (fun j => v (projQ q (r + 2) (by omega) (by omega) j))
                ((shiftQ q (r + 2) (by omega) (by omega))^[t.val] i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hf_smul]; ring
      rw [hsum]; ring
    rw [hsmul_all]
    have hstep := baseTransferStep_normTiltedDens hq hq5 hW hlam (n := r) (m := r) le_rfl a
    have hfun2 : (fun b : Fin (q ^ r) => normTiltedDens q r (by omega) lam (projToQ q (r + 1) (r + 1) (by omega) b)) =
        normTiltedDens q r (by omega) lam := funext fun b => by rw [projToQ_self]
    rw [hfun2, projToQ_self] at hstep
    rw [hstep, mul_comm]

/-- Mean preservation of `baseTransferStep`: `baseMeanQ q (k + 2) (baseTransferStep k u) = baseMeanQ q (k + 1) u`. -/
lemma baseMeanQ_baseTransferStep {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (k : ℕ) (u : Fin (q ^ k) → ℝ) :
    baseMeanQ q (k + 2) (baseTransferStep q k (by omega) lam u) = baseMeanQ q (k + 1) u := by
  have hfib := fun a : Fin (q ^ 1) => baseTransferIter_cylinder_mean hq hq5 hW hlam k 1 u a
  have hsum_all : ∑ y : Fin (q ^ (k + 1)), baseTransferStep q k (by omega) lam u y =
      ∑ a : Fin (q ^ 1), ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + 1)) =>
        projToQ q (k + 2) 2 (by omega) y = a), baseTransferStep q k (by omega) lam u y := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun y : Fin (q ^ (k + 1)) => projToQ q (k + 2) 2 (by omega) y)
      (fun _ _ => Finset.mem_univ _)]
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := by positivity
  have hinner : ∀ a : Fin (q ^ 1),
      ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + 1)) =>
        projToQ q (k + 2) 2 (by omega) y = a), baseTransferStep q k (by omega) lam u y =
        (q : ℝ) ^ k * (normTiltedDens q 1 (by omega) lam a * baseMeanQ q (k + 1) u) := by
    intro a
    have ha := hfib a
    change ((q : ℝ) ^ k)⁻¹ * _ = _ at ha
    have hmul := congrArg (fun x => (q : ℝ) ^ k * x) ha
    rwa [← mul_assoc, mul_inv_cancel₀ hqk_pos.ne', one_mul] at hmul
  unfold baseMeanQ
  change (∑ y : Fin (q ^ (k + 1)), baseTransferStep q k (by omega) lam u y) / (q : ℝ) ^ (k + 1) =
    (∑ b : Fin (q ^ k), u b) / (q : ℝ) ^ k
  rw [hsum_all, Finset.sum_congr rfl (fun a _ => hinner a), ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum_d1 : ∑ a : Fin (q ^ 1), normTiltedDens q 1 (by omega) lam a = (q : ℝ) := by
    unfold normTiltedDens
    rw [← Finset.mul_sum, tiltedDensity_q_sum hq hq5 hW (k := 2) (by omega) hlam]
    have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
    simp only [show 2 - 1 = 1 by rfl, pow_one]
    field_simp [hC1.ne']
  rw [hsum_d1, pow_succ]
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  unfold baseMeanQ
  change (q : ℝ) ^ k * ((q : ℝ) * ((∑ b : Fin (q ^ k), u b) / (q : ℝ) ^ k)) / ((q : ℝ) ^ k * (q : ℝ)) =
    (∑ b : Fin (q ^ k), u b) / (q : ℝ) ^ k
  field_simp [hqk_pos.ne', hqpos.ne']

/-- Lifting by `projQ` preserves `baseMeanQ`: `baseMeanQ (k + 2) (u ∘ projQ) = baseMeanQ (k + 1) u`. -/
lemma baseMeanQ_comp_projQ {q k : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (u : Fin (q ^ k) → ℝ) :
    baseMeanQ q (k + 2) (fun i => u (projQ q (k + 2) hq3 (by omega) i)) =
      baseMeanQ q (k + 1) u := by
  have hsum : ∑ i : Fin (q ^ (k + 1)), u (projQ q (k + 2) hq3 (by omega) i) =
      (q : ℝ) * ∑ b : Fin (q ^ k), u b := by
    have hfib : ∑ i : Fin (q ^ (k + 1)), u (projQ q (k + 2) hq3 (by omega) i) =
        ∑ b : Fin (q ^ k), ∑ j : Fin q, u (projQ q (k + 2) hq3 (by omega) (liftQ q (k + 2) hq3 (by omega) b j)) := by
      symm
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => liftQ q (k + 2) hq3 (by omega) p.1 p.2)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro p₁ _ p₂ _ heq
        have h1 := congrArg (projQ q (k + 2) hq3 (by omega)) heq
        have h2 := congrArg (fiberIdxQ q (k + 2) hq3 (by omega)) heq
        rw [projQ_liftQ hq3 (k := k + 2) (by omega), projQ_liftQ hq3 (k := k + 2) (by omega)] at h1
        have hf : ∀ p : Fin (q ^ k) × Fin q,
            fiberIdxQ q (k + 2) hq3 (by omega) (liftQ q (k + 2) hq3 (by omega) p.1 p.2) = p.2 := fun p => by
          unfold fiberIdxQ liftQ; apply Fin.ext; dsimp only
          change (p.1.val + p.2.val * q ^ k) / q ^ k = p.2.val
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hq.pos), Nat.div_eq_of_lt p.1.isLt, zero_add]
        rw [hf p₁, hf p₂] at h2
        exact Prod.ext h1 h2
      · intro i _
        exact ⟨(projQ q (k + 2) hq3 (by omega) i, fiberIdxQ q (k + 2) hq3 (by omega) i),
          Finset.mem_univ _, liftQ_projQ_fiberIdxQ hq3 (k := k + 2) (by omega) i⟩
    rw [hfib]
    have hrew : ∀ b : Fin (q ^ k), ∑ j : Fin q,
        u (projQ q (k + 2) hq3 (by omega) (liftQ q (k + 2) hq3 (by omega) b j)) = (q : ℝ) * u b := fun b => by
      have h1 : ∀ j : Fin q,
          u (projQ q (k + 2) hq3 (by omega) (liftQ q (k + 2) hq3 (by omega) b j)) = u b := fun j => by
        rw [projQ_liftQ hq3 (k := k + 2) (by omega)]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hrew, ← Finset.mul_sum]
  unfold baseMeanQ
  change (∑ i : Fin (q ^ (k + 1)), u (projQ q (k + 2) hq3 (by omega) i)) / (q : ℝ) ^ (k + 1) =
    (∑ b : Fin (q ^ k), u b) / (q : ℝ) ^ k
  rw [hsum, pow_succ']
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := by positivity
  field_simp [hqpos.ne', hqk_pos.ne']

private lemma exists_pow_gt_of_one_lt' {B : ℝ} (M : ℝ) (hB : 1 < B) : ∃ r : ℕ, M < B ^ r := by
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hB).eventually_gt_atTop M)
  exact ⟨r, hr r le_rfl⟩

/-- **Wall 10a (`wall10_no_bounded_subsolution`):**
For every odd non-Wieferich prime `q ≥ 5` and every `lam > 1` with `1 < q * (1 - lam⁻¹)`
(including `lam = lamCrit q`), any nonneg finite-level subsolution `u : Fin (q^k) → ℝ` satisfying
`∀ i, u (projQ i) ≤ baseTransferStep k u i` must be identically zero (`u = 0`). -/
theorem wall10_no_bounded_subsolution {q k : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (hqρ : 1 < (q : ℝ) * (1 - lam⁻¹))
    (u : Fin (q ^ k) → ℝ) (hu_nn : ∀ b, 0 ≤ u b)
    (hsub : ∀ i : Fin (q ^ (k + 1)), u (projQ q (k + 2) (by omega) (by omega) i) ≤
      baseTransferStep q k (by omega) lam u i) :
    u = 0 := by
  have heq1 : ∀ i : Fin (q ^ (k + 1)),
      baseTransferStep q k (by omega) lam u i = u (projQ q (k + 2) (by omega) (by omega) i) := by
    have hsum_diff : ∑ i : Fin (q ^ (k + 1)),
        (baseTransferStep q k (by omega) lam u i - u (projQ q (k + 2) (by omega) (by omega) i)) = 0 := by
      have hm := baseMeanQ_baseTransferStep hq hq5 hW hlam k u
      rw [← baseMeanQ_comp_projQ hq (by omega) u] at hm
      unfold baseMeanQ at hm
      have hqk1 : (0 : ℝ) < (q : ℝ) ^ (k + 1) := by positivity
      change (∑ i : Fin (q ^ (k + 1)), baseTransferStep q k (by omega) lam u i) / (q : ℝ) ^ (k + 1) =
        (∑ i : Fin (q ^ (k + 1)), u (projQ q (k + 2) (by omega) (by omega) i)) / (q : ℝ) ^ (k + 1) at hm
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact (div_left_inj₀ hqk1.ne').mp hm
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hsub i))).mp hsum_diff
    intro i; linarith [hzero i (Finset.mem_univ i)]
  -- By induction on `r`, `baseTransferIter k r u y = u (projToQ y) ≤ M` for all `y : Fin (q^(k + r))`!
  set M : ℝ := (Finset.univ : Finset (Fin (q ^ k))).sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pow_pos hq.pos⟩⟩) u
  have hiter_eq : ∀ (r : ℕ) (y : Fin (q ^ (k + r))),
      baseTransferIter q (by omega) lam k r u y =
        u (projToQ q (k + r + 1) (k + 1) (by omega) y) := by
    intro r
    induction r with
    | zero =>
      intro y; simp [baseTransferIter, projToQ_self]
    | succ r ih =>
      intro y
      have hfun : baseTransferIter q (by omega) lam k r u =
          fun b => u (projToQ q (k + r + 1) (k + 1) (by omega) b) := funext ih
      calc
        baseTransferIter q (by omega) lam k (r + 1) u y
          = baseTransferStep q (k + r) (by omega) lam
              (fun b => u (projToQ q (k + r + 1) (k + 1) (by omega) b)) y := by
                change baseTransferStep q (k + r) (by omega) lam (baseTransferIter q (by omega) lam k r u) y = _
                rw [hfun]; rfl
        _ = baseTransferStep q k (by omega) lam u (projToQ q (k + r + 2) (k + 2) (by omega) y) :=
              baseTransferStep_lift_eq hq hq5 hW hlam (L := k) r u y
        _ = u (projQ q (k + 2) (by omega) (by omega) (projToQ q (k + r + 2) (k + 2) (by omega) y)) := heq1 _
        _ = u (projToQ q (k + (r + 1) + 1) (k + 1) (by omega) y) := by
              congr 1; apply Fin.ext
              change (y.val % q ^ (k + 1)) % q ^ k = y.val % q ^ k
              exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow q (Nat.le_succ k))
  -- Apply `baseTransferIter_cylinder_mean` on `a = fixedSpike_q q (r + 1)` + `W3` (`linf_spike_exponential_blowup`).
  have hmean_zero : baseMeanQ q (k + 1) u = 0 := by
    have hmean_nn : 0 ≤ baseMeanQ q (k + 1) u := by
      unfold baseMeanQ
      exact div_nonneg (Finset.sum_nonneg fun b _ => hu_nn b) (by positivity)
    by_contra hne
    have hmean_pos : 0 < baseMeanQ q (k + 1) u := lt_of_le_of_ne hmean_nn (Ne.symm hne)
    set B : ℝ := (q : ℝ) * (1 - lam⁻¹)
    have hB_gt : 1 < B := hqρ
    obtain ⟨r, hr⟩ := exists_pow_gt_of_one_lt' (M / baseMeanQ q (k + 1) u + 1) hB_gt
    set a : Fin (q ^ r) := fixedSpike_q q (r + 1) (by omega)
    have hcyl := baseTransferIter_cylinder_mean hq hq5 hW hlam k r u a
    have hcard : (Finset.univ.filter (fun y : Fin (q ^ (k + r)) =>
        projToQ q (k + r + 1) (r + 1) (by omega) y = a)).card = q ^ k := by
      have hcard_eq : (Finset.univ.filter (fun y : Fin (q ^ (k + r)) =>
          projToQ q (k + r + 1) (r + 1) (by omega) y = a)).card =
          (Finset.univ : Finset (Fin (q ^ k))).card := by
        refine Finset.card_bij (fun y _ => ⟨y.val / q ^ r, by
            have hy : y.val < q ^ r * q ^ k := by rw [mul_comm, ← pow_add]; exact y.isLt
            exact Nat.div_lt_of_lt_mul hy⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro y₁ hy₁ y₂ hy₂ hdiv
          have h1 : y₁.val % q ^ r = a.val := congrArg Fin.val (Finset.mem_filter.mp hy₁).2
          have h2 : y₂.val % q ^ r = a.val := congrArg Fin.val (Finset.mem_filter.mp hy₂).2
          have hd : y₁.val / q ^ r = y₂.val / q ^ r := congrArg Fin.val hdiv
          apply Fin.ext
          have e1 := (Nat.div_add_mod y₁.val (q ^ r)).symm
          have e2 := (Nat.div_add_mod y₂.val (q ^ r)).symm
          rw [e1, e2, hd, h1, h2]
        · intro j _
          refine ⟨⟨a.val + q ^ r * j.val, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hlt : a.val + q ^ r * j.val < q ^ r * (j.val + 1) := by
              have h1 := Nat.add_lt_add_right a.isLt (q ^ r * j.val); linarith
            calc a.val + q ^ r * j.val < q ^ r * (j.val + 1) := hlt
              _ ≤ q ^ r * q ^ k := Nat.mul_le_mul_left _ j.isLt
              _ = q ^ (k + r) := by rw [pow_add, mul_comm]
          · apply Fin.ext; change (a.val + q ^ r * j.val) % q ^ r = a.val
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
          · apply Fin.ext; dsimp only
            rw [Nat.add_mul_div_left _ _ (Nat.pow_pos hq.pos), Nat.div_eq_of_lt a.isLt, zero_add]
      rw [hcard_eq, Finset.card_univ, Fintype.card_fin]
    have hsum_le : ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + r)) =>
        projToQ q (k + r + 1) (r + 1) (by omega) y = a),
        baseTransferIter q (by omega) lam k r u y ≤ (q : ℝ) ^ k * M := by
      calc ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + r)) =>
            projToQ q (k + r + 1) (r + 1) (by omega) y = a),
            baseTransferIter q (by omega) lam k r u y
          ≤ ∑ _y ∈ Finset.univ.filter (fun y : Fin (q ^ (k + r)) =>
            projToQ q (k + r + 1) (r + 1) (by omega) y = a), M := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [hiter_eq r y]
              exact Finset.le_sup' u (Finset.mem_univ _)
        _ = (q : ℝ) ^ k * M := by rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow]
    have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := by positivity
    have hle_M : normTiltedDens q r (by omega) lam a * baseMeanQ q (k + 1) u ≤ M := by
      rw [← hcyl]
      have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hqk_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hqk_pos.ne', one_mul] at h1
    have hspike : B ^ r ≤ normTiltedDens q r (by omega) lam a := by
      have hW3 := linf_spike_exponential_blowup hq hq5 hW hlam (r + 1) (Nat.succ_pos r)
      simp only [Nat.add_sub_cancel] at hW3
      have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
      unfold normTiltedDens
      have hmul := mul_le_mul_of_nonneg_left hW3 (inv_nonneg.mpr hC1.le)
      have hlhs : (C1_q q lam)⁻¹ * (B ^ r * C1_q q lam) = B ^ r := by field_simp [hC1.ne']
      linarith
    have hprod_le : B ^ r * baseMeanQ q (k + 1) u ≤ M :=
      (mul_le_mul_of_nonneg_right hspike hmean_nn).trans hle_M
    have hdiv_le : B ^ r ≤ M / baseMeanQ q (k + 1) u := (le_div_iff₀ hmean_pos).mpr hprod_le
    linarith
  have hsum_zero : ∑ b : Fin (q ^ k), u b = 0 := by
    unfold baseMeanQ at hmean_zero
    simp only [Nat.add_sub_cancel] at hmean_zero
    have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := by positivity
    exact (div_eq_zero_iff.mp hmean_zero).resolve_right hqk_pos.ne'
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hu_nn b)).mp hsum_zero
  funext b; exact hall b (Finset.mem_univ b)

/-- Clipped cone iteration `R_0^k(1)` on `Fin (q^k)`:
`clippedIter 0 = 1`, `clippedIter (k + 1) i = min 1 (baseTransferStep k (clippedIter k) i)`. -/
def clippedIter (q : ℕ) (hq : 3 ≤ q) (lam : ℝ) : (k : ℕ) → Fin (q ^ k) → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun i => min 1 (baseTransferStep q k hq lam (clippedIter q hq lam k) i)

lemma baseTransferStep_zero {q n : ℕ} (hq : 3 ≤ q) (lam : ℝ) (i : Fin (q ^ (n + 1))) :
    baseTransferStep q n hq lam (fun _ => 0) i = 0 := by
  have h := baseTransferStep_smul_nonneg hq lam (le_refl (0 : ℝ)) (fun _ : Fin (q ^ n) => (0 : ℝ)) i
  simpa using h

lemma clippedIter_nonneg {q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) {lam : ℝ} (hlam : 1 < lam) :
    ∀ (k : ℕ) (i : Fin (q ^ k)), 0 ≤ clippedIter q hq3 lam k i
  | 0, _ => zero_le_one
  | k + 1, i => by
    refine le_min zero_le_one ?_
    have h0 := baseTransferStep_zero hq3 lam i
    rw [← h0]
    exact baseTransferStep_mono hq hq3 hlam (clippedIter_nonneg hq hq3 hlam k) i

lemma clippedIter_le_one {q : ℕ} (hq3 : 3 ≤ q) (lam : ℝ) :
    ∀ (k : ℕ) (i : Fin (q ^ k)), clippedIter q hq3 lam k i ≤ 1
  | 0, _ => le_refl 1
  | _ + 1, _ => min_le_left _ _

lemma clippedIter_antitone {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    ∀ (k : ℕ) (i : Fin (q ^ (k + 1))),
      clippedIter q (by omega) lam (k + 1) i ≤
        clippedIter q (by omega) lam k (projQ q (k + 2) (by omega) (by omega) i)
  | 0, i => clippedIter_le_one (by omega) lam 1 i
  | k + 1, i => by
    change min 1 (baseTransferStep q (k + 1) (by omega) lam (clippedIter q (by omega) lam (k + 1)) i) ≤
      min 1 (baseTransferStep q k (by omega) lam (clippedIter q (by omega) lam k)
        (projQ q (k + 3) (by omega) (by omega) i))
    refine min_le_min_left 1 ?_
    have ih := clippedIter_antitone hq hq5 hW hlam k
    have hmono := baseTransferStep_mono hq (by omega) hlam ih i
    have hlift := baseTransferStep_lift_eq hq hq5 hW hlam (L := k) 1 (clippedIter q (by omega) lam k) i
    have hproj1 : (fun b : Fin (q ^ (k + 1)) =>
        clippedIter q (by omega) lam k (projQ q (k + 2) (by omega) (by omega) b)) =
        (fun b : Fin (q ^ (k + 1)) =>
        clippedIter q (by omega) lam k (projToQ q (k + 1 + 1) (k + 1) (by omega) b)) := by
      funext b; rfl
    rwa [hproj1, hlift] at hmono

lemma clippedIter_le_baseTransferIter {q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    {lam : ℝ} (hlam : 1 < lam) (k : ℕ) :
    ∀ (r : ℕ) (y : Fin (q ^ (k + r))),
      clippedIter q hq3 lam (k + r) y ≤
        baseTransferIter q hq3 lam k r (clippedIter q hq3 lam k) y
  | 0, y => le_refl _
  | r + 1, y => by
    change min 1 (baseTransferStep q (k + r) hq3 lam (clippedIter q hq3 lam (k + r)) y) ≤
      baseTransferStep q (k + r) hq3 lam (baseTransferIter q hq3 lam k r (clippedIter q hq3 lam k)) y
    exact (min_le_right _ _).trans
      (baseTransferStep_mono hq hq3 hlam (clippedIter_le_baseTransferIter hq hq3 hlam k r) y)

lemma baseMeanQ_baseTransferIter {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (k : ℕ) (r : ℕ) (u : Fin (q ^ k) → ℝ) :
    baseMeanQ q (k + r + 1) (baseTransferIter q (by omega) lam k r u) =
      baseMeanQ q (k + 1) u := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change baseMeanQ q (k + r + 2)
      (baseTransferStep q (k + r) (by omega) lam (baseTransferIter q (by omega) lam k r u)) = _
    rw [baseMeanQ_baseTransferStep hq hq5 hW hlam (k + r), ih]

/-- **Wall 10b (`wall10_clippedIter_mean_tendsto_zero`):**
For every odd non-Wieferich prime `q ≥ 5` and every `lam > 1` with `1 < q * (1 - lam⁻¹)`,
the Haar mean of the clipped cone iteration `R_0^k(1)` converges to `0` as `k → ∞`. -/
theorem wall10_clippedIter_mean_tendsto_zero {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (hqρ : 1 < (q : ℝ) * (1 - lam⁻¹)) :
    Filter.Tendsto
      (fun k : ℕ => baseMeanQ q (k + 1) (clippedIter q (by omega) lam k))
      Filter.atTop (nhds 0) := by
  let a : ℕ → ℝ := fun k => baseMeanQ q (k + 1) (clippedIter q (by omega) lam k)
  have ha_nn : ∀ k, 0 ≤ a k := fun k => by
    unfold a baseMeanQ
    exact div_nonneg (Finset.sum_nonneg fun i _ => clippedIter_nonneg hq (by omega) hlam k i)
      (by positivity)
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun k => by
    dsimp only [a]
    rw [← baseMeanQ_comp_projQ hq (by omega) (clippedIter q (by omega) lam k)]
    unfold baseMeanQ
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => clippedIter_antitone hq hq5 hW hlam k i) (by positivity)
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨k, rfl⟩; exact ha_nn k⟩
  set L : ℝ := ⨅ k, a k
  have htendL : Filter.Tendsto a Filter.atTop (nhds L) := tendsto_atTop_ciInf ha_anti hbdd
  have hL_nn : 0 ≤ L := le_ciInf ha_nn
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
    set B : ℝ := (q : ℝ) * (1 - lam⁻¹)
    obtain ⟨r, hr⟩ := exists_pow_gt_of_one_lt' (2 / L) hqρ
    have hBrL : 2 < B ^ r * L := (div_lt_iff₀ hL_pos).mp hr
    set c : Fin (q ^ r) := fixedSpike_q q (r + 1) (by omega)
    -- For every `k : ℕ`, `((q : ℝ) ^ r)⁻¹ ≤ a k - a (k + r)`.
    have hgap : ∀ k : ℕ, ((q : ℝ) ^ r)⁻¹ ≤ a k - a (k + r) := by
      intro k
      let g : Fin (q ^ (k + r)) → ℝ := fun y =>
        baseTransferIter q (by omega) lam k r (clippedIter q (by omega) lam k) y -
          clippedIter q (by omega) lam (k + r) y
      have hg_nn : ∀ y, 0 ≤ g y := fun y =>
        sub_nonneg.mpr (clippedIter_le_baseTransferIter hq (by omega) hlam k r y)
      let S := Finset.univ.filter (fun y : Fin (q ^ (k + r)) =>
        projToQ q (k + r + 1) (r + 1) (by omega) y = c)
      have hcard : S.card = q ^ k := by
        have hcard_eq : S.card = (Finset.univ : Finset (Fin (q ^ k))).card := by
          refine Finset.card_bij (fun y _ => ⟨y.val / q ^ r, by
              have hy : y.val < q ^ r * q ^ k := by rw [mul_comm, ← pow_add]; exact y.isLt
              exact Nat.div_lt_of_lt_mul hy⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro y₁ hy₁ y₂ hy₂ hdiv
            have h1 : y₁.val % q ^ r = c.val := congrArg Fin.val (Finset.mem_filter.mp hy₁).2
            have h2 : y₂.val % q ^ r = c.val := congrArg Fin.val (Finset.mem_filter.mp hy₂).2
            have hd : y₁.val / q ^ r = y₂.val / q ^ r := congrArg Fin.val hdiv
            apply Fin.ext
            have e1 := (Nat.div_add_mod y₁.val (q ^ r)).symm
            have e2 := (Nat.div_add_mod y₂.val (q ^ r)).symm
            rw [e1, e2, hd, h1, h2]
          · intro j _
            refine ⟨⟨c.val + q ^ r * j.val, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have hlt : c.val + q ^ r * j.val < q ^ r * (j.val + 1) := by
                have h1 := Nat.add_lt_add_right c.isLt (q ^ r * j.val); linarith
              calc c.val + q ^ r * j.val < q ^ r * (j.val + 1) := hlt
                _ ≤ q ^ r * q ^ k := Nat.mul_le_mul_left _ j.isLt
                _ = q ^ (k + r) := by rw [pow_add, mul_comm]
            · apply Fin.ext; change (c.val + q ^ r * j.val) % q ^ r = c.val
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
            · apply Fin.ext; dsimp only
              rw [Nat.add_mul_div_left _ _ (Nat.pow_pos hq.pos), Nat.div_eq_of_lt c.isLt, zero_add]
        rw [hcard_eq, Finset.card_univ, Fintype.card_fin]
      have hcyl := baseTransferIter_cylinder_mean hq hq5 hW hlam k r (clippedIter q (by omega) lam k) c
      have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := by positivity
      have hqr_pos : (0 : ℝ) < (q : ℝ) ^ r := by positivity
      have hqkr_pos : (0 : ℝ) < (q : ℝ) ^ (k + r) := by positivity
      have hsum_T : ∑ y ∈ S, baseTransferIter q (by omega) lam k r (clippedIter q (by omega) lam k) y =
          (q : ℝ) ^ k * (normTiltedDens q r (by omega) lam c * a k) := by
        have hmul := congrArg (fun x => (q : ℝ) ^ k * x) hcyl
        rwa [← mul_assoc, mul_inv_cancel₀ hqk_pos.ne', one_mul] at hmul
      have hsum_clip : ∑ y ∈ S, clippedIter q (by omega) lam (k + r) y ≤ (q : ℝ) ^ k := by
        calc ∑ y ∈ S, clippedIter q (by omega) lam (k + r) y
            ≤ ∑ _y ∈ S, (1 : ℝ) := Finset.sum_le_sum fun y _ => clippedIter_le_one (by omega) lam _ y
          _ = (q : ℝ) ^ k := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_pow]
      have hspike : B ^ r ≤ normTiltedDens q r (by omega) lam c := by
        have hW3 := linf_spike_exponential_blowup hq hq5 hW hlam (r + 1) (Nat.succ_pos r)
        simp only [Nat.add_sub_cancel] at hW3
        have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
        unfold normTiltedDens
        have hmul := mul_le_mul_of_nonneg_left hW3 (inv_nonneg.mpr hC1.le)
        have hlhs : (C1_q q lam)⁻¹ * (B ^ r * C1_q q lam) = B ^ r := by field_simp [hC1.ne']
        linarith
      have hL_le_ak : L ≤ a k := ciInf_le hbdd k
      have hprod_gt : 2 < normTiltedDens q r (by omega) lam c * a k :=
        lt_of_lt_of_le hBrL (mul_le_mul hspike hL_le_ak hL_nn
          (normTiltedDens_pos hq hq5 hW hlam c).le)
      have hsum_S_ge : (q : ℝ) ^ k ≤ ∑ y ∈ S, g y := by
        have h1 : ∑ y ∈ S, g y =
            ∑ y ∈ S, baseTransferIter q (by omega) lam k r (clippedIter q (by omega) lam k) y -
              ∑ y ∈ S, clippedIter q (by omega) lam (k + r) y := Finset.sum_sub_distrib _ _
        rw [h1, hsum_T]
        nlinarith
      have hsum_all_ge : (q : ℝ) ^ k ≤ ∑ y : Fin (q ^ (k + r)), g y :=
        hsum_S_ge.trans (Finset.sum_le_univ_sum_of_nonneg hg_nn)
      have hsum_all_eq : ∑ y : Fin (q ^ (k + r)), g y = (q : ℝ) ^ (k + r) * (a k - a (k + r)) := by
        have h1 : ∑ y : Fin (q ^ (k + r)), g y =
            ∑ y : Fin (q ^ (k + r)),
              baseTransferIter q (by omega) lam k r (clippedIter q (by omega) lam k) y -
            ∑ y : Fin (q ^ (k + r)), clippedIter q (by omega) lam (k + r) y := Finset.sum_sub_distrib _ _
        have hT_mean := baseMeanQ_baseTransferIter hq hq5 hW hlam k r (clippedIter q (by omega) lam k)
        unfold a baseMeanQ at hT_mean ⊢
        change (∑ y : Fin (q ^ (k + r)), baseTransferIter q (by omega) lam k r (clippedIter q (by omega) lam k) y) /
            (q : ℝ) ^ (k + r) =
            (∑ b : Fin (q ^ k), clippedIter q (by omega) lam k b) / (q : ℝ) ^ k at hT_mean
        have hsum1 : ∑ y : Fin (q ^ (k + r)),
            baseTransferIter q (by omega) lam k r (clippedIter q (by omega) lam k) y =
            (q : ℝ) ^ (k + r) * ((∑ b : Fin (q ^ k), clippedIter q (by omega) lam k b) / (q : ℝ) ^ k) := by
          have := (div_eq_iff hqkr_pos.ne').mp hT_mean; linarith
        change ∑ y : Fin (q ^ (k + r)), g y =
          (q : ℝ) ^ (k + r) *
            ((∑ b : Fin (q ^ k), clippedIter q (by omega) lam k b) / (q : ℝ) ^ k -
             (∑ y : Fin (q ^ (k + r)), clippedIter q (by omega) lam (k + r) y) / (q : ℝ) ^ (k + r))
        rw [h1, hsum1]
        field_simp [hqkr_pos.ne']
      rw [hsum_all_eq, pow_add] at hsum_all_ge
      have hdiv := mul_le_mul_of_nonneg_left hsum_all_ge (inv_nonneg.mpr (mul_pos hqk_pos hqr_pos).le)
      have hlhs : ((q : ℝ) ^ k * (q : ℝ) ^ r)⁻¹ * (q : ℝ) ^ k = ((q : ℝ) ^ r)⁻¹ := by
        field_simp [hqk_pos.ne', hqr_pos.ne']
      have hrhs : ((q : ℝ) ^ k * (q : ℝ) ^ r)⁻¹ * ((q : ℝ) ^ k * (q : ℝ) ^ r * (a k - a (k + r))) =
          a k - a (k + r) := by
        field_simp [hqk_pos.ne', hqr_pos.ne']
      linarith
    have htend_diff : Filter.Tendsto (fun k : ℕ => a k - a (k + r)) Filter.atTop (nhds 0) := by
      have hshift : Filter.Tendsto (fun k : ℕ => a (k + r)) Filter.atTop (nhds L) :=
        htendL.comp (Filter.tendsto_add_atTop_nat r)
      simpa [sub_self] using htendL.sub hshift
    have hle0 : ((q : ℝ) ^ r)⁻¹ ≤ 0 :=
      ge_of_tendsto htend_diff (Filter.Eventually.of_forall hgap)
    have hpos : (0 : ℝ) < ((q : ℝ) ^ r)⁻¹ := by positivity
    linarith
  rwa [hL_zero] at htendL

/-! ## Section 6 — Topological `0-1` Dichotomy (`DenseOrEmptyColdSet`) -/

/-- Projective odometer shift `shiftZAdic : ZAdic q → ZAdic q`, induced by the single-cycle
levelwise shift `shiftQ` (`2^{d_q}` multiplication on odd `q`-adic residues). -/
def shiftZAdic (q : ℕ) (hq : 3 ≤ q) (x : ZAdic q) : ZAdic q :=
  ⟨fun n => match n with
    | 0 => 0
    | m + 1 =>
      have : NeZero (q ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by omega)⟩
      ((shiftQ q (m + 2) hq (by omega) ⟨(x.1 (m + 1)).val, (x.1 (m + 1)).val_lt⟩).val : ZMod (q ^ (m + 1))),
   fun n => by
     cases n with
     | zero =>
       have : Subsingleton (ZMod (q ^ 0)) := subsingleton_zmod_pow_zero q
       exact Subsingleton.elim _ _
     | succ m =>
       have : NeZero (q ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by omega)⟩
       have : NeZero (q ^ (m + 2)) := ⟨pow_ne_zero (m + 2) (by omega)⟩
       dsimp only
       rw [map_natCast]
       have hx_compat : projQ q (m + 3) hq (by omega)
           ⟨(x.1 (m + 2)).val, (x.1 (m + 2)).val_lt⟩ =
           ⟨(x.1 (m + 1)).val, (x.1 (m + 1)).val_lt⟩ := by
         apply Fin.ext
         have hcast : ZMod.castHom (pow_dvd_pow q (Nat.le_succ (m + 1))) (ZMod (q ^ (m + 1))) (x.1 (m + 2)) =
             x.1 (m + 1) := x.2 (m + 1)
         have heq_cast : ZMod.castHom (pow_dvd_pow q (Nat.le_succ (m + 1))) (ZMod (q ^ (m + 1))) (x.1 (m + 2)) =
             ((x.1 (m + 2)).val : ZMod (q ^ (m + 1))) := by
           conv_lhs => rw [← ZMod.natCast_zmod_val (x.1 (m + 2))]
           rw [map_natCast]
         have hval := congrArg ZMod.val (heq_cast.symm.trans hcast)
         rw [ZMod.val_natCast] at hval
         exact hval
       have hcomm := projQ_shiftQ (q := q) (k := m + 3) hq (by omega)
         ⟨(x.1 (m + 2)).val, (x.1 (m + 2)).val_lt⟩
       rw [hx_compat] at hcomm
       have hmod : (shiftQ q (m + 3) hq (by omega) ⟨(x.1 (m + 2)).val, (x.1 (m + 2)).val_lt⟩).val % q ^ (m + 1) =
           (shiftQ q (m + 2) hq (by omega) ⟨(x.1 (m + 1)).val, (x.1 (m + 1)).val_lt⟩).val :=
         congrArg Fin.val hcomm
       apply ZMod.val_injective
       rw [ZMod.val_natCast, ZMod.val_natCast, hmod,
         Nat.mod_eq_of_lt (by simp)]⟩

lemma shiftZAdic_coord {q : ℕ} (hq : 3 ≤ q) (x : ZAdic q) (m : ℕ) :
    ∀ t : ℕ,
      have : NeZero (q ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by omega)⟩
      ((shiftZAdic q hq)^[t] x).1 (m + 1) =
        (((shiftQ q (m + 2) hq (by omega))^[t]
          ⟨(x.1 (m + 1)).val, (x.1 (m + 1)).val_lt⟩).val : ZMod (q ^ (m + 1))) := by
  have : NeZero (q ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by omega)⟩
  intro t
  induction t with
  | zero =>
    simp
  | succ t ih =>
    dsimp only
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change ((shiftQ q (m + 2) hq (by omega)
      ⟨(((shiftZAdic q hq)^[t] x).1 (m + 1)).val, (((shiftZAdic q hq)^[t] x).1 (m + 1)).val_lt⟩).val :
        ZMod (q ^ (m + 1))) = _
    congr 2
    congr 1
    apply Fin.ext
    have hlt : ((shiftQ q (m + 2) hq (by omega))^[t] ⟨(x.1 (m + 1)).val, (x.1 (m + 1)).val_lt⟩).val < q ^ (m + 1) :=
      ((shiftQ q (m + 2) hq (by omega))^[t] ⟨(x.1 (m + 1)).val, (x.1 (m + 1)).val_lt⟩).isLt
    change (((shiftZAdic q hq)^[t] x).1 (m + 1)).val = _
    rw [ih, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Every forward `shiftZAdic`-orbit is dense in `ZAdic q` (topological minimality of the
non-Wieferich `2^{d_q}`-odometer). -/
theorem dense_shiftZAdic_orbit {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (x : ZAdic q) :
    Dense (Set.range fun t : ℕ => (shiftZAdic q (by omega))^[t] x) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨y, hy⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (qBase_inv_lt_one q)
  cases r with
  | zero =>
    refine ⟨x, ?_, ⟨0, rfl⟩⟩
    apply hball
    show dist x y < ε
    have h0 : x.1 0 = y.1 0 := by
      have : Subsingleton (ZMod (q ^ 0)) := subsingleton_zmod_pow_zero q
      exact Subsingleton.elim _ _
    exact lt_of_le_of_lt ((val_eq_iff_dist_le x y 0).mp h0) hr
  | succ m =>
    have : NeZero (q ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by omega)⟩
    obtain ⟨t, _, ht⟩ := shiftQ_orbit_surj hq hq5 hW (k := m + 2) (by omega)
      ⟨(x.1 (m + 1)).val, (x.1 (m + 1)).val_lt⟩ ⟨(y.1 (m + 1)).val, (y.1 (m + 1)).val_lt⟩
    refine ⟨(shiftZAdic q (by omega))^[t] x, ?_, ⟨t, rfl⟩⟩
    apply hball
    show dist ((shiftZAdic q (by omega))^[t] x) y < ε
    have hcoord : ((shiftZAdic q (by omega))^[t] x).1 (m + 1) = y.1 (m + 1) := by
      rw [shiftZAdic_coord (by omega) x m t, ht, ZMod.natCast_zmod_val]
    exact lt_of_le_of_lt ((val_eq_iff_dist_le _ y (m + 1)).mp hcoord) hr

/-- General topological `0-1` dichotomy: any `shiftZAdic`-forward-invariant subset of `ZAdic q`
is either empty or dense in `ZAdic q`. -/
theorem empty_or_dense_of_shiftZAdic_invariant {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {S : Set (ZAdic q)}
    (hinv : ∀ x ∈ S, shiftZAdic q (by omega) x ∈ S) :
    S = ∅ ∨ Dense S := by
  by_cases hne : S = ∅
  · exact Or.inl hne
  · right
    rcases Set.ne_empty_iff_nonempty.mp hne with ⟨x, hx⟩
    have hsub : (Set.range fun t : ℕ => (shiftZAdic q (by omega))^[t] x) ⊆ S := by
      rintro _ ⟨t, rfl⟩
      dsimp only
      induction t with
      | zero => exact hx
      | succ t ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
    exact (dense_shiftZAdic_orbit hq hq5 hW x).mono hsub

lemma normDensZAdic_shiftZAdic_le {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (n : ℕ) (hn : 1 ≤ n) (x : ZAdic q) :
    normDensZAdic q n (by omega) lam (shiftZAdic q (by omega) x) ≤
      lam ^ dq q * normDensZAdic q n (by omega) lam x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change normDensZAdic q (m + 1) (by omega) lam (shiftZAdic q (by omega) x) ≤
    lam ^ dq q * normDensZAdic q (m + 1) (by omega) lam x
  have : NeZero (q ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by omega)⟩
  set i : Fin (q ^ (m + 1)) := ⟨(x.1 (m + 1)).val, (x.1 (m + 1)).val_lt⟩
  have hshift_eq : (⟨((shiftZAdic q (by omega) x).1 (m + 1)).val,
      ((shiftZAdic q (by omega) x).1 (m + 1)).val_lt⟩ : Fin (q ^ (m + 1))) =
      shiftQ q (m + 2) (by omega) (by omega) i := by
    apply Fin.ext
    change (((shiftQ q (m + 2) (by omega) (by omega) i).val : ZMod (q ^ (m + 1))).val) = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simp)]
  have hcongr_m : tiltedDensity_q q (m + 2) (m + 2 - 1) (by omega) (by omega) lam =
      tiltedDensity_q q (m + 2) (m + 1) (by omega) (by omega) lam :=
    funext fun z => tiltedDensity_q_congr_m (by omega) (by omega) (by omega) (by omega) lam z
  have hrel := F_KL_q_tilted_level_eq hq hq5 hW (k := m + 2) (m := m + 2)
    (by omega) (by omega) le_rfl hlam i
  have hrel_s := F_KL_q_tilted_level_eq hq hq5 hW (k := m + 2) (m := m + 2)
    (by omega) (by omega) le_rfl hlam (shiftQ q (m + 2) (by omega) (by omega) i)
  rw [hcongr_m] at hrel hrel_s
  rcases inv_dq_mem_Ioo hq (by omega) hlam with ⟨hr0, hr1⟩
  have hden : 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (m + 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico hr0.le hr1 (Nat.pow_pos hq.pos))
  have hshift_id := spineInv_q_shift_identity hq hq5 hW (k := m + 2) (by omega) hden
    (f_KL_q q (m + 2) (by omega) (by omega) lam
      (tiltedDensity_q q (m + 2) (m + 1) (by omega) (by omega) lam)) i
  have hphi_pos : 0 < phiBalance (q : ℝ) lam := phiBalance_pos_of_one_lt (by positivity) hlam
  have hf_nn : 0 ≤ f_KL_q q (m + 2) (by omega) (by omega) lam
      (tiltedDensity_q q (m + 2) (m + 1) (by omega) (by omega) lam) i := by
    unfold f_KL_q
    cases branchExpQ q i.val with
    | none => exact le_refl 0
    | some e =>
      dsimp only
      refine mul_nonneg (Real.rpow_nonneg (by linarith) _) ?_
      refine le_fiberMin_q (by omega) (k := m + 2) (by omega) _ _ fun j => ?_
      exact (tiltedDensity_q_pos hq hq5 hW (by omega) hlam _).le
  have h1 : (lam ^ dq q)⁻¹ * F_KL_q q (m + 2) (by omega) (by omega) lam
      (tiltedDensity_q q (m + 2) (m + 1) (by omega) (by omega) lam)
      (shiftQ q (m + 2) (by omega) (by omega) i) ≤
      F_KL_q q (m + 2) (by omega) (by omega) lam
        (tiltedDensity_q q (m + 2) (m + 1) (by omega) (by omega) lam) i := by
    unfold F_KL_q; linarith
  rw [hrel, hrel_s] at h1
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  have hlam_pow_pos : 0 < lam ^ dq q := pow_pos (by linarith) _
  have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos hlam_pow_pos (mul_pos hphi_pos (inv_pos.mpr hC1))).le
  unfold normDensZAdic normTiltedDens
  dsimp only
  rw [hshift_eq]
  have hlhs : lam ^ dq q * (phiBalance (q : ℝ) lam * (C1_q q lam)⁻¹) *
      ((lam ^ dq q)⁻¹ * ((phiBalance (q : ℝ) lam)⁻¹ *
        tiltedDensity_q q (m + 2) (m + 2) (by omega) (Nat.succ_pos (m + 1)) lam
          (shiftQ q (m + 2) (by omega) (by omega) i))) =
      (C1_q q lam)⁻¹ * tiltedDensity_q q (m + 2) (m + 2) (by omega) (Nat.succ_pos (m + 1)) lam
        (shiftQ q (m + 2) (by omega) (by omega) i) := by
    field_simp [hlam_pow_pos.ne', hphi_pos.ne', hC1.ne']
  have hrhs : lam ^ dq q * (phiBalance (q : ℝ) lam * (C1_q q lam)⁻¹) *
      ((phiBalance (q : ℝ) lam)⁻¹ *
        tiltedDensity_q q (m + 2) (m + 2) (by omega) (Nat.succ_pos (m + 1)) lam i) =
      lam ^ dq q * ((C1_q q lam)⁻¹ *
        tiltedDensity_q q (m + 2) (m + 2) (by omega) (Nat.succ_pos (m + 1)) lam i) := by
    field_simp [hlam_pow_pos.ne', hphi_pos.ne', hC1.ne']
  linarith

/-- Cold-point set at threshold `γ` (`limsup_n n⁻¹ log (normDensZAdic n x) ≤ γ`). -/
def coldSet (q : ℕ) (hq : 3 ≤ q) (lam γ : ℝ) : Set (ZAdic q) :=
  {x : ZAdic q |
    Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n hq lam x)) Filter.atTop ≤ γ}

/-- Strict cold-point set at threshold `γ` (`limsup_n n⁻¹ log (normDensZAdic n x) < γ`). -/
def coldSetLt (q : ℕ) (hq : 3 ≤ q) (lam γ : ℝ) : Set (ZAdic q) :=
  {x : ZAdic q |
    Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n hq lam x)) Filter.atTop < γ}

/-- `liminf` cold-point set at threshold `γ` (`liminf_n n⁻¹ log (normDensZAdic n x) ≤ γ`). -/
def coldSetLiminf (q : ℕ) (hq : 3 ≤ q) (lam γ : ℝ) : Set (ZAdic q) :=
  {x : ZAdic q |
    Filter.liminf (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n hq lam x)) Filter.atTop ≤ γ}

lemma limsup_normDensZAdic_shiftZAdic_le {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) (x : ZAdic q) :
    Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam (shiftZAdic q (by omega) x))) Filter.atTop ≤
      Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) Filter.atTop := by
  have hle : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam (shiftZAdic q (by omega) x)) ≤
        (n : ℝ)⁻¹ * Real.log (lam ^ dq q) +
          (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x) := by
    intro n hn
    have hlog := Real.log_le_log (normDensZAdic_pos hq hq5 hW hlam _)
      (normDensZAdic_shiftZAdic_le hq hq5 hW hlam n hn x)
    rw [Real.log_mul (pow_pos (by linarith) _).ne' (normDensZAdic_pos hq hq5 hW hlam x).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
    linarith
  rcases normDensZAdic_seq_bounds hq hq5 hW hlam x with ⟨_, hhi_x⟩
  rcases normDensZAdic_seq_bounds hq hq5 hW hlam (shiftZAdic q (by omega) x) with ⟨hlo_s, _⟩
  have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (lam ^ dq q)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log (lam ^ dq q))
  have hbd_s_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam (shiftZAdic q (by omega) x))) :=
    ⟨Real.log (normMinDens q 1 (by omega) lam), Filter.eventually_atTop.mpr ⟨1, hlo_s⟩⟩
  have hbd_x_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) :=
    ⟨Real.log (q : ℝ), Filter.eventually_atTop.mpr ⟨1, hhi_x⟩⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev_e : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ)⁻¹ * Real.log (lam ^ dq q) < ε / 2 :=
    (Metric.tendsto_atTop.mp h0 (ε / 2) (by linarith)).elim fun N hN =>
      Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        have := hN n hn; rw [Real.dist_eq, sub_zero, abs_lt] at this; exact this.2⟩
  have hev_x : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x) <
        Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) Filter.atTop + ε / 2 :=
    Filter.eventually_lt_of_limsup_lt (by linarith) hbd_x_above
  refine Filter.limsup_le_of_le hbd_s_below.isCoboundedUnder_le ?_
  filter_upwards [Filter.eventually_atTop.mpr ⟨1, hle⟩, hev_e, hev_x] with n h1 h2 h3
  linarith

lemma liminf_normDensZAdic_shiftZAdic_le {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) (x : ZAdic q) :
    Filter.liminf (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam (shiftZAdic q (by omega) x))) Filter.atTop ≤
      Filter.liminf (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) Filter.atTop := by
  have hle : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam (shiftZAdic q (by omega) x)) ≤
        (n : ℝ)⁻¹ * Real.log (lam ^ dq q) +
          (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x) := by
    intro n hn
    have hlog := Real.log_le_log (normDensZAdic_pos hq hq5 hW hlam _)
      (normDensZAdic_shiftZAdic_le hq hq5 hW hlam n hn x)
    rw [Real.log_mul (pow_pos (by linarith) _).ne' (normDensZAdic_pos hq hq5 hW hlam x).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
    linarith
  rcases normDensZAdic_seq_bounds hq hq5 hW hlam x with ⟨_, hhi_x⟩
  rcases normDensZAdic_seq_bounds hq hq5 hW hlam (shiftZAdic q (by omega) x) with ⟨hlo_s, _⟩
  have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (lam ^ dq q)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log (lam ^ dq q))
  have hbd_s_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam (shiftZAdic q (by omega) x))) :=
    ⟨Real.log (normMinDens q 1 (by omega) lam), Filter.eventually_atTop.mpr ⟨1, hlo_s⟩⟩
  have hbd_x_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) :=
    ⟨Real.log (q : ℝ), Filter.eventually_atTop.mpr ⟨1, hhi_x⟩⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev_e : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ)⁻¹ * Real.log (lam ^ dq q) < ε / 2 :=
    (Metric.tendsto_atTop.mp h0 (ε / 2) (by linarith)).elim fun N hN =>
      Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        have := hN n hn; rw [Real.dist_eq, sub_zero, abs_lt] at this; exact this.2⟩
  have hfreq_x : ∃ᶠ n : ℕ in Filter.atTop,
      (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x) <
        Filter.liminf (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (normDensZAdic q n (by omega) lam x)) Filter.atTop + ε / 2 :=
    Filter.frequently_lt_of_liminf_lt hbd_x_above.isCoboundedUnder_ge (by linarith)
  refine Filter.liminf_le_of_frequently_le ?_ hbd_s_below
  have hev_both := (Filter.eventually_atTop.mpr ⟨1, hle⟩).and hev_e
  refine (hfreq_x.and_eventually hev_both).mono fun n ⟨h3, h1, h2⟩ => ?_
  linarith

/-- **Topological `0-1` Dichotomy (`coldSet_empty_or_dense`):**
For every odd non-Wieferich prime `q ≥ 5`, every `lam > 1`, and every threshold `γ : ℝ`,
the cold-point set `coldSet q lam γ` is either empty or dense in `ZAdic q`. -/
theorem coldSet_empty_or_dense {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) (γ : ℝ) :
    coldSet q (by omega) lam γ = ∅ ∨ Dense (coldSet q (by omega) lam γ) :=
  empty_or_dense_of_shiftZAdic_invariant hq hq5 hW fun x hx =>
    (limsup_normDensZAdic_shiftZAdic_le hq hq5 hW hlam x).trans hx

/-- Strict-inequality topological `0-1` dichotomy: `coldSetLt q lam γ` is either empty or dense. -/
theorem coldSetLt_empty_or_dense {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) (γ : ℝ) :
    coldSetLt q (by omega) lam γ = ∅ ∨ Dense (coldSetLt q (by omega) lam γ) :=
  empty_or_dense_of_shiftZAdic_invariant hq hq5 hW fun x hx =>
    lt_of_le_of_lt (limsup_normDensZAdic_shiftZAdic_le hq hq5 hW hlam x) hx

/-- `liminf` topological `0-1` dichotomy: `coldSetLiminf q lam γ` is either empty or dense. -/
theorem coldSetLiminf_empty_or_dense {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) (γ : ℝ) :
    coldSetLiminf q (by omega) lam γ = ∅ ∨ Dense (coldSetLiminf q (by omega) lam γ) :=
  empty_or_dense_of_shiftZAdic_invariant hq hq5 hW fun x hx =>
    (liminf_normDensZAdic_shiftZAdic_le hq hq5 hW hlam x).trans hx

end CollatzAnalytic
