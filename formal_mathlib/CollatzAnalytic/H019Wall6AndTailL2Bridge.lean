module

public import CollatzAnalytic.H014FourierShells
public import CollatzAnalytic.H018EntropicPhaseAndDarkBand
public import CollatzAnalytic.H018SparseWordKernelAndCoreWitness
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# H019 — Wall #6 Archimedean-Cut `L²` Obstruction, Supercritical Left-Prefix Ballot Tail `L²` Bridge & `L1MixingQ`

This module formalizes all three analytical pillars (`W6`, `T1`, `T2`) of Hypothesis `H019`:

1. **Pillar `W6` (Wall #6 — Unconditional Archimedean-Cut `L²` Obstruction for `ρ ≠ 1/2`):**
   - For every integer `q ≥ 3`, every `ρ ∈ (0, 1) \ {1/2}`, and Archimedean stopping cut
     `l_n = ⌊n * log q / log 2⌋₊`, proves exponential blowup of the raw stopping-time diagonal
     `q^n * (ρ^2 + (1 - ρ)^2)^(l_n) → +∞`.
   - Proves the zero-loophole AEP arbitrary-truncation lower bound: for ANY mass floor `δ > 0`,
     ANY `0 < ε < log 2 - h₂(ρ)`, eventually for large `n`, EVERY subset `E ⊆ (Fin l_n → Bool)`
     of Bernoulli(`ρ`) mass `≥ δ` and EVERY residue map `φ : (Fin l_n → Bool) → ZMod (q^n)` obeys
     `q^n * ∑ y, (ν_E y)^2 ≥ (δ / 2) * exp(l_n * (log 2 - h₂(ρ) - ε))`, together with the exact
     fixed-length word corollary (`wordGapSum v ≤ l_n`) and divergence against ANY sub-exponential
     Fourier decay envelope `C_F * exp(-c_F * (log n)^2)`.
2. **Pillar `T1` (`ballotTailQ`, Bernstein Rejection, Exponential Diagonal Decay & Exact Slice-DFT):**
   - Defines `wordGapSum`, `wordEvalZMod`, `ballotBand`, and finite `ballotTailQ ρ p C n`, proving
     exact alignment `wordStepZMod_eq_some_iff` with `H018`'s `wordStepZMod` / `invStepZMod`.
   - Reuses `H018`'s `geom_cumulant_quadratic_bound` to prove the exact Bernstein–Chernoff rejection
     bound `1 - ∑_{v ∈ ballotTailQ} P_ρ(v) ≤ 2 p * exp(-c_bal * (log n)^2)` across all left
     prefixes `1 ≤ t ≤ p` for every `n ≥ 2`.
   - Proves probability-normalized `tailProbW` / `tailProbSliceW` non-negativity domination,
     supercritical exponential diagonal decay `q^n * ∑_{v ∈ ballotTailQ} P_ρ(v)^2 → 0` for
     `log q / H(Geom(ρ)) < θ < 1`, and the exact slice-DFT convolution factorization on `ZMod (q^n)`.
3. **Pillar `T2` (`BiasedQuasipolyFourierDecayQ + TailCollisionL2Q → L1MixingQ` & KL Corollary):**
   - Defines `piFinHat`, `BiasedQuasipolyFourierDecayQ`, and `TailCollisionL2Q`.
   - Proves exact discrete Parseval on `ZMod (q^n)`, conditional-expectation Fourier projection,
     primitive `q`-adic valuation reduction, high-regime `⌈((1 + θ)/2) * n⌉ ≤ m ≤ n` full-ring
     `L¹` decay under `c_tail < 2 * c_F`, geometric telescoping + base-case absorption to all
     `1 ≤ m ≤ n`, construction of `L1MixingQ q _ lam A` for EVERY `A : ℝ`, and the master KL
     convergence corollary `tendsto_lambdaK_q_of_fourier_tailL2_and_sparseKernel`.
-/

noncomputable section

open scoped BigOperators Topology Classical
open Filter MeasureTheory

namespace CollatzAnalytic

open ZAdic

/-! ## Shared Word-Gap Algebra (`wordGapSum`) -/

/-- Total Syracuse gap sum `S(w) = ∑ (a_r + 1) = w.sum + w.length` of a word `w : List ℕ`. -/
def wordGapSum (w : List ℕ) : ℕ :=
  w.sum + w.length

@[simp] lemma wordGapSum_nil : wordGapSum [] = 0 := rfl

lemma wordGapSum_cons (a : ℕ) (w : List ℕ) :
    wordGapSum (a :: w) = a + 1 + wordGapSum w := by
  unfold wordGapSum
  simp only [List.sum_cons, List.length_cons]
  omega

lemma wordGapSum_append (u v : List ℕ) :
    wordGapSum (u ++ v) = wordGapSum u + wordGapSum v := by
  unfold wordGapSum
  simp only [List.sum_append, List.length_append]
  omega

/-- Elementary nonnegative sum-of-squares domination: `∑ i ∈ s, (f i)^2 ≤ (∑ i ∈ s, f i)^2`. -/
lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  calc
    ∑ i ∈ s, (f i) ^ 2
      = ∑ i ∈ s, f i * f i := Finset.sum_congr rfl fun i _ => sq (f i)
    _ ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)
    _ = (∑ i ∈ s, f i) * (∑ j ∈ s, f j) := (Finset.sum_mul s f _).symm
    _ = (∑ i ∈ s, f i) ^ 2 := (sq _).symm

/-! ## Pillar `W6` — Wall #6: Archimedean-Cut `L²` Obstruction (`ρ ≠ 1/2`) -/

/-- Archimedean stopping-time cut length `l_n = ⌊n * log q / log 2⌋₊`. -/
def archCutLen (q n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) * Real.log (q : ℝ) / Real.log 2)

/-- Number of `true` coordinates in a bit string `b : Fin l → Bool`. -/
def countTrue {l : ℕ} (b : Fin l → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin l => b i = true).card

/-- I.i.d. `Bernoulli(ρ)^⊗l` probability mass `ρ^{|b|} (1 - ρ)^{l - |b|}`. -/
def bernProb (ρ : ℝ) {l : ℕ} (b : Fin l → Bool) : ℝ :=
  ρ ^ countTrue b * (1 - ρ) ^ (l - countTrue b)

lemma countTrue_le {l : ℕ} (b : Fin l → Bool) : countTrue b ≤ l := by
  unfold countTrue
  calc
    (Finset.univ.filter fun i : Fin l => b i = true).card
      ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_filter_le _ _
    _ = l := by simp

lemma bernProb_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {l : ℕ} (b : Fin l → Bool) :
    0 ≤ bernProb ρ b :=
  mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg (by linarith) _)

lemma bernProb_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {l : ℕ} (b : Fin l → Bool) :
    0 < bernProb ρ b :=
  mul_pos (pow_pos hρ0 _) (pow_pos (by linarith) _)

/-- Exact coordinatewise product factorization of `bernProb`. -/
lemma bernProb_eq_prod (ρ : ℝ) {l : ℕ} (b : Fin l → Bool) :
    bernProb ρ b = ∏ i : Fin l, if b i then ρ else 1 - ρ := by
  have hpart : (∏ i : Fin l, if b i then ρ else 1 - ρ) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin l => b i = true), ρ) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin l => ¬ b i = true), (1 - ρ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin l => b i = true)
      (fun i : Fin l => if b i then ρ else 1 - ρ)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hbi : b i = true := (Finset.mem_filter.mp hi).2
      simp [hbi]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hbi : ¬ b i = true := (Finset.mem_filter.mp hi).2
      have hbf : b i = false := by cases h : b i <;> simp_all
      simp [hbf]
  rw [hpart, Finset.prod_const, Finset.prod_const]
  have hcompl : (Finset.univ.filter (fun i : Fin l => ¬ b i = true)).card = l - countTrue b := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin l)))
      (p := fun i : Fin l => b i = true)
    simp only [Finset.card_univ, Fintype.card_fin] at hadd
    unfold countTrue
    omega
  rw [hcompl]
  rfl

/-- Product-of-sums identity over `Fin l → Bool`. -/
lemma sum_prod_bool {l : ℕ} (g : Fin l → Bool → ℝ) :
    ∑ b : Fin l → Bool, ∏ i : Fin l, g i (b i) = ∏ i : Fin l, (g i true + g i false) := by
  have hpi : (Finset.univ : Finset (Fin l → Bool)) = Fintype.piFinset (fun _ : Fin l => Finset.univ) := by
    ext b; simp
  rw [hpi, ← Finset.prod_univ_sum (t := fun _ : Fin l => (Finset.univ : Finset Bool)) (f := g)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show (Finset.univ : Finset Bool) = {true, false} by decide]
  simp [add_comm]

lemma sum_bernProb (ρ : ℝ) (l : ℕ) :
    ∑ b : Fin l → Bool, bernProb ρ b = 1 := by
  simp_rw [bernProb_eq_prod]
  rw [sum_prod_bool (g := fun _ c => if c then ρ else 1 - ρ)]
  simp

lemma sum_bernProb_sq (ρ : ℝ) (l : ℕ) :
    ∑ b : Fin l → Bool, (bernProb ρ b) ^ 2 = (ρ ^ 2 + (1 - ρ) ^ 2) ^ l := by
  have hsq : ∀ b : Fin l → Bool,
      (bernProb ρ b) ^ 2 = ∏ i : Fin l, if b i then ρ ^ 2 else (1 - ρ) ^ 2 := by
    intro b
    rw [bernProb_eq_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases b i <;> simp
  simp_rw [hsq]
  rw [sum_prod_bool (g := fun _ c => if c then ρ ^ 2 else (1 - ρ) ^ 2)]
  simp

/-- **Pillar `W6` Part 1 (`wall6_raw_diagonal_blowup`):**
For every `q ≥ 3` and every `ρ ∈ (0, 1) \ {1/2}`, the raw Archimedean stopping-time `L²` diagonal
`q^n * (ρ^2 + (1 - ρ)^2)^(l_n)` diverges exponentially to `+∞`. -/
theorem wall6_raw_diagonal_blowup {q : ℕ} (hq : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hne : ρ ≠ 1 / 2) :
    Tendsto (fun n : ℕ => (q : ℝ) ^ n * (ρ ^ 2 + (1 - ρ) ^ 2) ^ (archCutLen q n)) atTop atTop := by
  set r : ℝ := ρ ^ 2 + (1 - ρ) ^ 2
  have h2r_gt1 : 1 < 2 * r := by
    have hsq : 0 < (ρ - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    dsimp only [r]
    nlinarith
  have hr_pos : 0 < r := by linarith
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    nlinarith
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hlog2r : 0 < Real.log (2 * r) := Real.log_pos h2r_gt1
  set c : ℝ := (Real.log (q : ℝ) / Real.log 2) * Real.log (2 * r)
  have hc_pos : 0 < c := mul_pos (div_pos hlogq hlog2) hlog2r
  have hlb : ∀ n : ℕ, Real.exp (c * (n : ℝ)) ≤ (q : ℝ) ^ n * r ^ (archCutLen q n) := by
    intro n
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hrhs_eq : (q : ℝ) ^ n * r ^ (archCutLen q n) =
        Real.exp ((n : ℝ) * Real.log (q : ℝ) + (archCutLen q n : ℝ) * Real.log r) := by
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul,
        Real.exp_log hq_pos, Real.exp_log hr_pos]
    rw [hrhs_eq]
    refine Real.exp_le_exp.mpr ?_
    have hfl : (archCutLen q n : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) / Real.log 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hlogq.le) hlog2.le)
    have hmul_logr : ((n : ℝ) * Real.log (q : ℝ) / Real.log 2) * Real.log r ≤
        (archCutLen q n : ℝ) * Real.log r :=
      mul_le_mul_of_nonpos_right hfl hlogr_neg.le
    have hlog2r_eq : Real.log (2 * r) = Real.log 2 + Real.log r :=
      Real.log_mul (by norm_num) hr_pos.ne'
    have hid : c * (n : ℝ) = (n : ℝ) * Real.log (q : ℝ) +
        ((n : ℝ) * Real.log (q : ℝ) / Real.log 2) * Real.log r := by
      dsimp only [c]
      rw [hlog2r_eq]
      field_simp [hlog2.ne']
    linarith
  have hexp_top : Tendsto (fun n : ℕ => Real.exp (c * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop)
  exact tendsto_atTop_mono hlb hexp_top

/-- Exact Bernoulli stopping-time form of `wall6_raw_diagonal_blowup`. -/
theorem wall6_raw_bern_diagonal_blowup {q : ℕ} (hq : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hne : ρ ≠ 1 / 2) :
    Tendsto (fun n : ℕ =>
      (q : ℝ) ^ n * ∑ b : Fin (archCutLen q n) → Bool, (bernProb ρ b) ^ 2) atTop atTop := by
  simpa only [sum_bernProb_sq] using wall6_raw_diagonal_blowup hq hρ0 hρ1 hne

/-- Exact variance of `countTrue` under `Bernoulli(ρ)^⊗l`: `E[(K - lρ)^2] = l ρ (1 - ρ)`. -/
lemma bernProb_variance (ρ : ℝ) (l : ℕ) :
    ∑ b : Fin l → Bool, bernProb ρ b * ((countTrue b : ℝ) - (l : ℝ) * ρ) ^ 2 =
      (l : ℝ) * ρ * (1 - ρ) := by
  let X : Fin l → Bool → ℝ := fun _ c => (if c then (1 : ℝ) else 0) - ρ
  have hdiff : ∀ b : Fin l → Bool,
      (countTrue b : ℝ) - (l : ℝ) * ρ = ∑ i : Fin l, X i (b i) := by
    intro b
    have hct : (countTrue b : ℝ) = ∑ i : Fin l, if b i then (1 : ℝ) else 0 := by
      unfold countTrue
      rw [Finset.sum_boole]
    rw [hct, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hexp_sq : ∀ b : Fin l → Bool,
      bernProb ρ b * ((countTrue b : ℝ) - (l : ℝ) * ρ) ^ 2 =
        ∑ i : Fin l, ∑ j : Fin l, bernProb ρ b * (X i (b i) * X j (b j)) := by
    intro b
    rw [hdiff b, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hexp_sq]
  rw [Finset.sum_comm]
  have hswap : ∀ i : Fin l,
      (∑ b : Fin l → Bool, ∑ j : Fin l, bernProb ρ b * (X i (b i) * X j (b j))) =
        ∑ j : Fin l, ∑ b : Fin l → Bool, bernProb ρ b * (X i (b i) * X j (b j)) :=
    fun _ => Finset.sum_comm
  simp_rw [hswap]
  have hpair : ∀ i j : Fin l,
      ∑ b : Fin l → Bool, bernProb ρ b * (X i (b i) * X j (b j)) =
        if i = j then ρ * (1 - ρ) else 0 := by
    intro i j
    let g : Fin l → Bool → ℝ := fun k c =>
      (if c then ρ else 1 - ρ) *
        (if k = i then X i c else 1) *
        (if k = j then X j c else 1)
    have hprod_eq : ∀ b : Fin l → Bool,
        bernProb ρ b * (X i (b i) * X j (b j)) = ∏ k : Fin l, g k (b k) := by
      intro b
      rw [bernProb_eq_prod]
      dsimp only [g]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hi : (∏ k : Fin l, if k = i then X i (b k) else 1) = X i (b i) := by
        rw [Finset.prod_ite_eq' Finset.univ i]; simp
      have hj : (∏ k : Fin l, if k = j then X j (b k) else 1) = X j (b j) := by
        rw [Finset.prod_ite_eq' Finset.univ j]; simp
      rw [hi, hj]
      ring
    simp_rw [hprod_eq]
    rw [sum_prod_bool]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      rw [Finset.prod_eq_single i]
      · dsimp only [g, X]; simp; ring
      · intro k _ hki
        dsimp only [g]; simp [hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right hij]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      dsimp only [g, X]
      simp [hij]
      ring
  simp_rw [hpair]
  have hinner : ∀ i : Fin l, (∑ j : Fin l, if i = j then ρ * (1 - ρ) else 0) = ρ * (1 - ρ) := by
    intro i
    rw [Finset.sum_ite_eq Finset.univ i]; simp
  simp_rw [hinner]
  simp [mul_assoc]

/-- Exact negative log-probability identity on `Fin l → Bool`. -/
lemma neg_log_bernProb {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {l : ℕ} (b : Fin l → Bool) :
    -Real.log (bernProb ρ b) =
      (l : ℝ) * binaryEntropy ρ +
        ((countTrue b : ℝ) - (l : ℝ) * ρ) * Real.log ((1 - ρ) / ρ) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hle : countTrue b ≤ l := countTrue_le b
  unfold bernProb binaryEntropy
  rw [Real.log_mul (pow_pos hρ0 _).ne' (pow_pos h1ρ _).ne',
    Real.log_pow, Real.log_pow, Real.log_div h1ρ.ne' hρ0.ne', Nat.cast_sub hle]
  ring

/-- AEP lower-typical set of bit strings `b : Fin l → Bool` with `P_ρ(b) ≥ exp(-l (h₂(ρ) + ε))`. -/
def typBool (ρ : ℝ) (l : ℕ) (ε : ℝ) : Finset (Fin l → Bool) :=
  Finset.univ.filter fun b : Fin l → Bool =>
    Real.exp (-(l : ℝ) * (binaryEntropy ρ + ε)) ≤ bernProb ρ b

/-- Chebyshev tail bound for the complement of `typBool`. -/
lemma sum_bernProb_not_typBool_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {l : ℕ} (hl : 1 ≤ l) {ε : ℝ} (hε : 0 < ε) :
    ∑ b ∈ Finset.univ \ typBool ρ l ε, bernProb ρ b ≤
      ρ * (1 - ρ) * (Real.log ((1 - ρ) / ρ)) ^ 2 / ((l : ℝ) * ε ^ 2) := by
  set L : ℝ := Real.log ((1 - ρ) / ρ)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hden_pos : 0 < ((l : ℝ) * ε) ^ 2 := by positivity
  have hpt : ∀ b ∈ Finset.univ \ typBool ρ l ε,
      bernProb ρ b ≤
        bernProb ρ b * (((countTrue b : ℝ) - (l : ℝ) * ρ) * L) ^ 2 / ((l : ℝ) * ε) ^ 2 := by
    intro b hb
    have hnot : b ∉ typBool ρ l ε := (Finset.mem_sdiff.mp hb).2
    have hlt : bernProb ρ b < Real.exp (-(l : ℝ) * (binaryEntropy ρ + ε)) := by
      by_contra hge
      push Not at hge
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hge⟩)
    have hlog_lt : Real.log (bernProb ρ b) < -(l : ℝ) * (binaryEntropy ρ + ε) := by
      have h := Real.log_lt_log (bernProb_pos hρ0 hρ1 b) hlt
      rwa [Real.log_exp] at h
    have hneg := neg_log_bernProb hρ0 hρ1 b
    have hdev : (l : ℝ) * ε < ((countTrue b : ℝ) - (l : ℝ) * ρ) * L := by
      dsimp only [L]
      linarith
    have hsq : ((l : ℝ) * ε) ^ 2 ≤ (((countTrue b : ℝ) - (l : ℝ) * ρ) * L) ^ 2 := by
      nlinarith [mul_pos hl_pos hε]
    rw [le_div_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left hsq (bernProb_nonneg hρ0.le hρ1.le b)
  calc
    ∑ b ∈ Finset.univ \ typBool ρ l ε, bernProb ρ b
      ≤ ∑ b ∈ Finset.univ \ typBool ρ l ε,
          bernProb ρ b * (((countTrue b : ℝ) - (l : ℝ) * ρ) * L) ^ 2 / ((l : ℝ) * ε) ^ 2 :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ b : Fin l → Bool,
          bernProb ρ b * (((countTrue b : ℝ) - (l : ℝ) * ρ) * L) ^ 2 / ((l : ℝ) * ε) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun b =>
          div_nonneg (mul_nonneg (bernProb_nonneg hρ0.le hρ1.le b) (sq_nonneg _)) hden_pos.le
    _ = (L ^ 2 / ((l : ℝ) * ε) ^ 2) *
          ∑ b : Fin l → Bool, bernProb ρ b * ((countTrue b : ℝ) - (l : ℝ) * ρ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_pow]
        ring
    _ = (L ^ 2 / ((l : ℝ) * ε) ^ 2) * ((l : ℝ) * ρ * (1 - ρ)) := by
        rw [bernProb_variance ρ l]
    _ = ρ * (1 - ρ) * L ^ 2 / ((l : ℝ) * ε ^ 2) := by
        field_simp [hl_pos.ne', hε.ne']

/-- Pushforward probability sub-mass `ν_E(y) = ∑_{b ∈ E, φ b = y} bernProb ρ b` on `ZMod M`. -/
def nuBool (ρ : ℝ) {l M : ℕ} (E : Finset (Fin l → Bool))
    (φ : (Fin l → Bool) → ZMod M) (y : ZMod M) : ℝ :=
  ∑ b ∈ E, if φ b = y then bernProb ρ b else 0

/-- **Pillar `W6` Part 2 (`wall6_arbitrary_truncation_l2_lower`):**
Zero-loophole AEP lower bound on `Fin (archCutLen q n) → Bool`: for every `q ≥ 3`,
`ρ ∈ (0, 1) \ {1/2}`, `δ > 0`, and `0 < ε < log 2 - h₂(ρ)`, eventually for large `n`,
EVERY subset `E` of mass `≥ δ` and EVERY residue map `φ : (Fin l_n → Bool) → ZMod (q^n)` obeys
`q^n * ∑ y, (ν_E y)^2 ≥ (δ / 2) * exp(l_n * (log 2 - h₂(ρ) - ε))`. -/
theorem wall6_arbitrary_truncation_l2_lower {q : ℕ} [NeZero q] (hq : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (_hne : ρ ≠ 1 / 2)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (_hε_lt : ε < Real.log 2 - binaryEntropy ρ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (E : Finset (Fin (archCutLen q n) → Bool)),
        δ ≤ ∑ b ∈ E, bernProb ρ b →
        ∀ (φ : (Fin (archCutLen q n) → Bool) → ZMod (q ^ n)),
          (δ / 2) * Real.exp ((archCutLen q n : ℝ) * (Real.log 2 - binaryEntropy ρ - ε)) ≤
            (q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (nuBool ρ E φ y) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hl_tend : Tendsto (fun n : ℕ => (archCutLen q n : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (q : ℝ) / Real.log 2 - 1) atTop atTop := by
      have hlin : Tendsto (fun n : ℕ => (Real.log (q : ℝ) / Real.log 2) * (n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (div_pos hlogq hlog2) tendsto_natCast_atTop_atTop
      have hsub := hlin.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
      refine hsub.congr fun n => ?_
      ring
    refine tendsto_atTop_mono (fun n => ?_) h1
    exact le_of_lt (Nat.sub_one_lt_floor _)
  set M_req : ℝ := max 1 (2 * (ρ * (1 - ρ) * (Real.log ((1 - ρ) / ρ)) ^ 2) / (δ * ε ^ 2))
  filter_upwards [hl_tend.eventually (eventually_ge_atTop M_req)] with n hn
  have hl1 : 1 ≤ archCutLen q n := by
    have : (1 : ℝ) ≤ (archCutLen q n : ℝ) := (le_max_left _ _).trans hn
    exact_mod_cast this
  have hl_pos : (0 : ℝ) < (archCutLen q n : ℝ) := by exact_mod_cast hl1
  have htail_le : ∑ b ∈ Finset.univ \ typBool ρ (archCutLen q n) ε, bernProb ρ b ≤ δ / 2 := by
    refine (sum_bernProb_not_typBool_le hρ0 hρ1 hl1 hε).trans ?_
    have hM2 : 2 * (ρ * (1 - ρ) * (Real.log ((1 - ρ) / ρ)) ^ 2) / (δ * ε ^ 2) ≤
        (archCutLen q n : ℝ) := (le_max_right _ _).trans hn
    have h1 : 2 * (ρ * (1 - ρ) * (Real.log ((1 - ρ) / ρ)) ^ 2) ≤
        (archCutLen q n : ℝ) * (δ * ε ^ 2) := by
      have := (div_le_iff₀ (by positivity : 0 < δ * ε ^ 2)).mp hM2
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  intro E hE φ
  set T : Finset (Fin (archCutLen q n) → Bool) := typBool ρ (archCutLen q n) ε
  -- Step 1: Typical subset `E ∩ T` keeps mass at least `δ / 2`.
  have hET_mass : δ / 2 ≤ ∑ b ∈ E ∩ T, bernProb ρ b := by
    have hsplit : ∑ b ∈ E, bernProb ρ b =
        (∑ b ∈ E ∩ T, bernProb ρ b) + (∑ b ∈ E \ T, bernProb ρ b) := by
      have hdisj : Disjoint (E ∩ T) (E \ T) := Finset.disjoint_left.mpr fun b h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hunion : (E ∩ T) ∪ (E \ T) = E := by
        ext b
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      rw [← Finset.sum_union hdisj, hunion]
    have hdiff_le : ∑ b ∈ E \ T, bernProb ρ b ≤ ∑ b ∈ Finset.univ \ T, bernProb ρ b :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.sdiff_subset_sdiff (Finset.subset_univ E) (Finset.Subset.refl T))
        (fun b _ _ => bernProb_nonneg hρ0.le hρ1.le b)
    linarith
  -- Step 2: Diagonal lower bound `∑ y, (ν_E y)^2 ≥ ∑ b ∈ E, (bernProb ρ b)^2`.
  have hdiag : ∑ b ∈ E, (bernProb ρ b) ^ 2 ≤ ∑ y : ZMod (q ^ n), (nuBool ρ E φ y) ^ 2 := by
    have hpt_y : ∀ y : ZMod (q ^ n),
        (∑ b ∈ E.filter (fun b => φ b = y), (bernProb ρ b) ^ 2) ≤ (nuBool ρ E φ y) ^ 2 := by
      intro y
      have hrew : nuBool ρ E φ y = ∑ b ∈ E.filter (fun b => φ b = y), bernProb ρ b := by
        unfold nuBool
        rw [Finset.sum_filter]
      rw [hrew]
      exact sum_sq_le_sq_sum _ _ fun b _ => bernProb_nonneg hρ0.le hρ1.le b
    calc
      ∑ b ∈ E, (bernProb ρ b) ^ 2
        = ∑ y : ZMod (q ^ n), ∑ b ∈ E.filter (fun b => φ b = y), (bernProb ρ b) ^ 2 :=
          (Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _) _).symm
      _ ≤ ∑ y : ZMod (q ^ n), (nuBool ρ E φ y) ^ 2 := Finset.sum_le_sum fun y _ => hpt_y y
  -- Step 3: Lower bound on `E ∩ T` using `bernProb ρ b ≥ exp(-l (h₂(ρ) + ε))`.
  have htyp_sq :
      (δ / 2) * Real.exp (-(archCutLen q n : ℝ) * (binaryEntropy ρ + ε)) ≤
        ∑ b ∈ E, (bernProb ρ b) ^ 2 := by
    calc
      (δ / 2) * Real.exp (-(archCutLen q n : ℝ) * (binaryEntropy ρ + ε))
        ≤ (∑ b ∈ E ∩ T, bernProb ρ b) * Real.exp (-(archCutLen q n : ℝ) * (binaryEntropy ρ + ε)) :=
          mul_le_mul_of_nonneg_right hET_mass (Real.exp_pos _).le
      _ = ∑ b ∈ E ∩ T, bernProb ρ b * Real.exp (-(archCutLen q n : ℝ) * (binaryEntropy ρ + ε)) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ b ∈ E ∩ T, (bernProb ρ b) ^ 2 := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hbT : Real.exp (-(archCutLen q n : ℝ) * (binaryEntropy ρ + ε)) ≤ bernProb ρ b :=
            (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
          rw [sq]
          exact mul_le_mul_of_nonneg_left hbT (bernProb_nonneg hρ0.le hρ1.le b)
      _ ≤ ∑ b ∈ E, (bernProb ρ b) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
            fun b _ _ => sq_nonneg _
  -- Step 4: Multiply by `q^n ≥ exp(l * log 2)`.
  have hqn_ge : Real.exp ((archCutLen q n : ℝ) * Real.log 2) ≤ (q : ℝ) ^ n := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hfl : (archCutLen q n : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) / Real.log 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hlogq.le) hlog2.le)
    have hmul : (archCutLen q n : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log (q : ℝ) :=
      (le_div_iff₀ hlog2).mp hfl
    calc
      Real.exp ((archCutLen q n : ℝ) * Real.log 2)
        ≤ Real.exp ((n : ℝ) * Real.log (q : ℝ)) := Real.exp_le_exp.mpr hmul
      _ = (q : ℝ) ^ n := by rw [Real.exp_natCast_mul, Real.exp_log hq_pos]
  calc
    (δ / 2) * Real.exp ((archCutLen q n : ℝ) * (Real.log 2 - binaryEntropy ρ - ε))
      = Real.exp ((archCutLen q n : ℝ) * Real.log 2) *
          ((δ / 2) * Real.exp (-(archCutLen q n : ℝ) * (binaryEntropy ρ + ε))) := by
        rw [← mul_assoc, mul_comm (Real.exp ((archCutLen q n : ℝ) * Real.log 2)) (δ / 2), mul_assoc,
          ← Real.exp_add]
        congr 2
        ring
    _ ≤ (q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (nuBool ρ E φ y) ^ 2 :=
        mul_le_mul hqn_ge (htyp_sq.trans hdiag)
          (mul_nonneg (by positivity) (Real.exp_pos _).le) (by positivity)

/-- Renewal indicator bit-list of a word `w = [a_0, ..., a_{p-1}]`:
each gap `a + 1` emits `a` `false` bits followed by one `true` bit. -/
def wordBits (w : List ℕ) : List Bool :=
  w.flatMap fun a => List.replicate a false ++ [true]

lemma wordBits_nil : wordBits [] = [] := rfl

lemma wordBits_cons (a : ℕ) (w : List ℕ) :
    wordBits (a :: w) = List.replicate a false ++ [true] ++ wordBits w := by
  simp [wordBits, List.append_assoc]

lemma wordBits_length (w : List ℕ) : (wordBits w).length = wordGapSum w := by
  induction w with
  | nil => simp [wordBits, wordGapSum]
  | cons a w ih =>
    rw [wordBits_cons, wordGapSum_cons, List.length_append, List.length_append,
      List.length_replicate, List.length_singleton, ih]

/-- Prefix-free injectivity of `wordBits` on fixed-length words: if two equal-length words agree
on all bit indices up to `min (wordGapSum w₁) (wordGapSum w₂)`, they are equal. -/
lemma eq_of_wordBits_agree :
    ∀ (w₁ w₂ : List ℕ), w₁.length = w₂.length →
      (∀ (k : ℕ) (h1 : k < (wordBits w₁).length) (h2 : k < (wordBits w₂).length),
        (wordBits w₁)[k] = (wordBits w₂)[k]) →
      w₁ = w₂
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | a₁ :: u₁, a₂ :: u₂, hlen, hagree => by
    have hulen : u₁.length = u₂.length := by simpa using hlen
    have hbit_self : ∀ (a : ℕ) (u : List ℕ),
        a < (wordBits (a :: u)).length := fun a u => by
      rw [wordBits_length, wordGapSum_cons]; omega
    have hbit_true : ∀ (a : ℕ) (u : List ℕ) (h : a < (wordBits (a :: u)).length),
        (wordBits (a :: u))[a] = true := fun a u h => by
      simp [wordBits_cons]
    have hbit_false : ∀ (a k : ℕ) (u : List ℕ) (hk : k < a)
        (h : k < (wordBits (a :: u)).length),
        (wordBits (a :: u))[k] = false := fun a k u hk h => by
      simp [wordBits_cons, hk]
    have ha : a₁ = a₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : a₁ < (wordBits (a₁ :: u₁)).length := hbit_self a₁ u₁
        have h2 : a₁ < (wordBits (a₂ :: u₂)).length := lt_trans hlt (hbit_self a₂ u₂)
        have heq := hagree a₁ h1 h2
        rw [hbit_true a₁ u₁ h1, hbit_false a₂ a₁ u₂ hlt h2] at heq
        simp at heq
      · have h1 : a₂ < (wordBits (a₁ :: u₁)).length := lt_trans hgt (hbit_self a₁ u₁)
        have h2 : a₂ < (wordBits (a₂ :: u₂)).length := hbit_self a₂ u₂
        have heq := hagree a₂ h1 h2
        rw [hbit_false a₁ a₂ u₁ hgt h1, hbit_true a₂ u₂ h2] at heq
        simp at heq
    subst ha
    congr 1
    refine eq_of_wordBits_agree u₁ u₂ hulen fun k h1 h2 => ?_
    have h1' : a₁ + 1 + k < (wordBits (a₁ :: u₁)).length := by
      rw [wordBits_length, wordGapSum_cons]; rw [wordBits_length] at h1; omega
    have h2' : a₁ + 1 + k < (wordBits (a₁ :: u₂)).length := by
      rw [wordBits_length, wordGapSum_cons]; rw [wordBits_length] at h2; omega
    have heq := hagree (a₁ + 1 + k) h1' h2'
    have hshift : ∀ (u : List ℕ) (hk : k < (wordBits u).length)
        (h : a₁ + 1 + k < (wordBits (a₁ :: u)).length),
        (wordBits (a₁ :: u))[a₁ + 1 + k] = (wordBits u)[k] := by
      intro u hk h
      have hlen_p : (List.replicate a₁ false ++ [true]).length = a₁ + 1 := by simp
      simp only [wordBits_cons]
      rw [List.getElem_append_right (by omega)]
      simp [hlen_p]
    rw [hshift u₁ h1 h1', hshift u₂ h2 h2'] at heq
    exact heq

/-- Renewal cylinder inside `Fin l → Bool` determined by the prefix `wordBits w`. -/
def wordCylinderBool (l : ℕ) (w : List ℕ) : Finset (Fin l → Bool) :=
  Fintype.piFinset fun i : Fin l =>
    if hi : i.val < (wordBits w).length then {(wordBits w)[i.val]} else Finset.univ

lemma mem_wordCylinderBool_iff {l : ℕ} {w : List ℕ} {b : Fin l → Bool} :
    b ∈ wordCylinderBool l w ↔
      ∀ (i : Fin l) (hi : i.val < (wordBits w).length), b i = (wordBits w)[i.val] := by
  unfold wordCylinderBool
  rw [Fintype.mem_piFinset]
  constructor
  · intro h i hi
    have hi' := h i
    simp only [hi, ↓reduceDIte, Finset.mem_singleton] at hi'
    exact hi'
  · intro h i
    by_cases hi : i.val < (wordBits w).length
    · simp [hi, h i hi]
    · simp [hi]

lemma wordCylinderBool_disjoint {l : ℕ} {w₁ w₂ : List ℕ}
    (hlen : w₁.length = w₂.length) (hw₁ : wordGapSum w₁ ≤ l) (_hw₂ : wordGapSum w₂ ≤ l)
    (hne : w₁ ≠ w₂) :
    Disjoint (wordCylinderBool l w₁) (wordCylinderBool l w₂) := by
  rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  apply hne
  refine eq_of_wordBits_agree w₁ w₂ hlen fun k h1 h2 => ?_
  have hkl : k < l := by
    rw [wordBits_length] at h1
    omega
  have hb1 := mem_wordCylinderBool_iff.mp hb₁ ⟨k, hkl⟩ h1
  have hb2 := mem_wordCylinderBool_iff.mp hb₂ ⟨k, hkl⟩ h2
  exact hb1.symm.trans hb2

lemma prod_wordBits_eq_wordProbQ (ρ : ℝ) (w : List ℕ) :
    (∏ i : Fin (wordBits w).length, if (wordBits w)[i.val] then ρ else 1 - ρ) = wordProbQ ρ w := by
  have hlist : ∀ L : List Bool,
      (∏ i : Fin L.length, if L[i.val] then ρ else 1 - ρ) =
        (L.map fun c => if c then ρ else 1 - ρ).prod := by
    intro L
    induction L with
    | nil => simp
    | cons c cs ih =>
      change (∏ i : Fin (cs.length + 1), if (c :: cs)[i.val] then ρ else 1 - ρ) = _
      rw [Fin.prod_univ_succ]
      change (if c = true then ρ else 1 - ρ) * (∏ i : Fin cs.length, if cs[i.val] then ρ else 1 - ρ) =
        (if c = true then ρ else 1 - ρ) * (List.map (fun c => if c = true then ρ else 1 - ρ) cs).prod
      rw [ih]
  rw [hlist]
  induction w with
  | nil => simp [wordBits, wordProbQ]
  | cons a w ih =>
    rw [wordBits_cons, List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.map_replicate, List.prod_replicate, List.map_singleton, List.prod_singleton, ih,
      wordProbQ_cons]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring

lemma sum_bernProb_wordCylinderBool (ρ : ℝ) {l : ℕ} {w : List ℕ} (hw : wordGapSum w ≤ l) :
    ∑ b ∈ wordCylinderBool l w, bernProb ρ b = wordProbQ ρ w := by
  simp_rw [bernProb_eq_prod]
  unfold wordCylinderBool
  rw [← Finset.prod_univ_sum (f := fun (_ : Fin l) (c : Bool) => if c then ρ else 1 - ρ)]
  have hlen : (wordBits w).length ≤ l := by rwa [wordBits_length]
  have hterm : ∀ i : Fin l,
      (∑ x ∈ (if hi : i.val < (wordBits w).length then {(wordBits w)[i.val]} else Finset.univ),
          if x then ρ else 1 - ρ) =
        if hi : i.val < (wordBits w).length then
          if (wordBits w)[i.val] then ρ else 1 - ρ
        else 1 := by
    intro i
    by_cases hi : i.val < (wordBits w).length
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      rw [show (Finset.univ : Finset Bool) = {true, false} by decide]
      simp
  simp_rw [hterm]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin l => i.val < (wordBits w).length)]
  have htail :
      ∏ i ∈ Finset.univ.filter (fun i : Fin l => ¬ i.val < (wordBits w).length),
        (if hi : i.val < (wordBits w).length then
          if (wordBits w)[i.val] then ρ else 1 - ρ
        else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hnot : ¬ i.val < (wordBits w).length := (Finset.mem_filter.mp hi).2
    simp [hnot]
  rw [htail, mul_one, ← prod_wordBits_eq_wordProbQ ρ w]
  refine Finset.prod_bij (fun (i : Fin l) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ h => Fin.ext (Fin.mk.inj h))
    (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hlen⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    (fun i hi => by
      have hlt : i.val < (wordBits w).length := (Finset.mem_filter.mp hi).2
      simp [hlt])

/-- Pushforward probability sub-mass `ν_E(y) = ∑_{v ∈ E, ψ v = y} wordProbQ ρ v` on `ZMod M`. -/
def nuWords (ρ : ℝ) {M : ℕ} (E : Finset (List ℕ)) (ψ : List ℕ → ZMod M) (y : ZMod M) : ℝ :=
  ∑ v ∈ E, if ψ v = y then wordProbQ ρ v else 0

/-- **Pillar `W6` Fixed-Length Word Corollary (`wall6_fixed_length_words_l2_lower`):**
Every fixed-length word subset `E ⊆ {v : List ℕ | v.length = p ∧ wordGapSum v ≤ l_n}` of mass
`≥ δ` under any residue map `ψ : List ℕ → ZMod (q^n)` obeys the identical exponential Wall #6
lower bound `(δ / 2) * exp(l_n * (log 2 - h₂(ρ) - ε))`. -/
theorem wall6_fixed_length_words_l2_lower {q : ℕ} [NeZero q] (hq : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hne : ρ ≠ 1 / 2)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε_lt : ε < Real.log 2 - binaryEntropy ρ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (p : ℕ) (E : Finset (List ℕ)),
        (∀ v ∈ E, v.length = p ∧ wordGapSum v ≤ archCutLen q n) →
        δ ≤ ∑ v ∈ E, wordProbQ ρ v →
        ∀ (ψ : List ℕ → ZMod (q ^ n)),
          (δ / 2) * Real.exp ((archCutLen q n : ℝ) * (Real.log 2 - binaryEntropy ρ - ε)) ≤
            (q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (nuWords ρ E ψ y) ^ 2 := by
  filter_upwards [wall6_arbitrary_truncation_l2_lower hq hρ0 hρ1 hne hδ hε hε_lt] with n hn
  intro p E hE_spec hE_mass ψ
  set l : ℕ := archCutLen q n
  let E_bool : Finset (Fin l → Bool) := E.biUnion (wordCylinderBool l)
  have hdisj : Set.PairwiseDisjoint (E : Set (List ℕ)) (wordCylinderBool l) := by
    intro v₁ hv₁ v₂ hv₂ hne_v
    exact wordCylinderBool_disjoint
      ((hE_spec v₁ hv₁).1.trans (hE_spec v₂ hv₂).1.symm)
      (hE_spec v₁ hv₁).2 (hE_spec v₂ hv₂).2 hne_v
  have hmass_eq : ∑ b ∈ E_bool, bernProb ρ b = ∑ v ∈ E, wordProbQ ρ v := by
    dsimp only [E_bool]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun v hv => sum_bernProb_wordCylinderBool ρ (hE_spec v hv).2
  classical
  let φ : (Fin l → Bool) → ZMod (q ^ n) := fun b =>
    if h : ∃ v ∈ E, b ∈ wordCylinderBool l v then ψ (Classical.choose h) else 0
  have hφ_on : ∀ v ∈ E, ∀ b ∈ wordCylinderBool l v, φ b = ψ v := by
    intro v hv b hb
    have hex : ∃ w ∈ E, b ∈ wordCylinderBool l w := ⟨v, hv, hb⟩
    dsimp only [φ]
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    by_cases heq : Classical.choose hex = v
    · rw [heq]
    · exfalso
      exact Finset.disjoint_left.mp (hdisj hspec.1 hv heq) hspec.2 hb
  have hnu_eq : ∀ y : ZMod (q ^ n), nuBool ρ E_bool φ y = nuWords ρ E ψ y := by
    intro y
    unfold nuBool nuWords
    dsimp only [E_bool]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hcongr : ∑ b ∈ wordCylinderBool l v, (if φ b = y then bernProb ρ b else 0) =
        ∑ b ∈ wordCylinderBool l v, (if ψ v = y then bernProb ρ b else 0) :=
      Finset.sum_congr rfl fun b hb => by rw [hφ_on v hv b hb]
    rw [hcongr]
    by_cases hvy : ψ v = y
    · simp only [hvy, ↓reduceIte]
      exact sum_bernProb_wordCylinderBool ρ (hE_spec v hv).2
    · simp [hvy]
  have hbase := hn E_bool (hmass_eq ▸ hE_mass) φ
  simpa only [hnu_eq] using hbase

/-- **Pillar `W6` Part 3 (`wall6_parseval_envelope_blowup`):**
Multiplying the square root of the Wall #6 exponential lower bound by ANY sub-exponential
Fourier decay envelope `C_F * exp(-c_F * (log n)^2)` diverges to `+∞`. -/
theorem wall6_parseval_envelope_blowup {q : ℕ} (hq : 3 ≤ q) {ρ : ℝ}
    (_hρ0 : 0 < ρ) (_hρ1 : ρ < 1) (_hne : ρ ≠ 1 / 2)
    {δ ε C_F c_F : ℝ} (hδ : 0 < δ) (_hε : 0 < ε) (hε_lt : ε < Real.log 2 - binaryEntropy ρ)
    (hCF : 0 < C_F) :
    Tendsto (fun n : ℕ =>
      Real.sqrt ((δ / 2) * Real.exp ((archCutLen q n : ℝ) * (Real.log 2 - binaryEntropy ρ - ε))) *
        (C_F * Real.exp (-c_F * (Real.log (n : ℝ)) ^ 2))) atTop atTop := by
  set κ : ℝ := Real.log 2 - binaryEntropy ρ - ε
  have hκ : 0 < κ := by dsimp only [κ]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  set a : ℝ := κ * Real.log (q : ℝ) / (2 * Real.log 2)
  have ha : 0 < a := by positivity
  have hlog2_div : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hlog2_nat : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    hlog2_div.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ => a - c_F * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) atTop (𝓝 a) := by
    have h1 := (tendsto_const_nhds (x := a)).sub (hlog2_nat.const_mul c_F)
    simpa [mul_zero, sub_zero] using h1
  have hexp_arg : Tendsto (fun n : ℕ =>
      (archCutLen q n : ℝ) * κ / 2 - c_F * (Real.log (n : ℝ)) ^ 2) atTop atTop := by
    have hlin : Tendsto (fun n : ℕ => (a / 2) * (n : ℝ) - κ / 2) atTop atTop :=
      (Tendsto.const_mul_atTop (half_pos ha) tendsto_natCast_atTop_atTop).atTop_add
        (tendsto_const_nhds (x := -(κ / 2)))
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [hratio.eventually (Ici_mem_nhds (half_lt_self ha)),
      eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hfl : (n : ℝ) * Real.log (q : ℝ) / Real.log 2 - 1 < (archCutLen q n : ℝ) :=
      Nat.sub_one_lt_floor _
    have h1 : a * (n : ℝ) - κ / 2 ≤ (archCutLen q n : ℝ) * κ / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hfl.le (half_pos hκ).le
      have hid : ((n : ℝ) * Real.log (q : ℝ) / Real.log 2 - 1) * (κ / 2) =
          a * (n : ℝ) - κ / 2 := by
        dsimp only [a]; field_simp [hlog2.ne']
      linarith
    have h2 : (a / 2) * (n : ℝ) ≤ a * (n : ℝ) - c_F * (Real.log (n : ℝ)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hn hn_pos.le
      have hid : (a - c_F * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) * (n : ℝ) =
          a * (n : ℝ) - c_F * (Real.log (n : ℝ)) ^ 2 := by
        field_simp [hn_pos.ne']
      linarith
    linarith
  have hconst_pos : 0 < Real.sqrt (δ / 2) * C_F := mul_pos (Real.sqrt_pos.mpr (half_pos hδ)) hCF
  have hmain : Tendsto (fun n : ℕ =>
      (Real.sqrt (δ / 2) * C_F) *
        Real.exp ((archCutLen q n : ℝ) * κ / 2 - c_F * (Real.log (n : ℝ)) ^ 2)) atTop atTop :=
    Tendsto.const_mul_atTop hconst_pos (Real.tendsto_exp_atTop.comp hexp_arg)
  refine hmain.congr fun n => ?_
  have hsq_exp : Real.sqrt (Real.exp ((archCutLen q n : ℝ) * (Real.log 2 - binaryEntropy ρ - ε))) =
      Real.exp ((archCutLen q n : ℝ) * (Real.log 2 - binaryEntropy ρ - ε) / 2) :=
    (Real.exp_half _).symm
  have hexp_split : Real.exp ((archCutLen q n : ℝ) * κ / 2 - c_F * (Real.log (n : ℝ)) ^ 2) =
      Real.exp ((archCutLen q n : ℝ) * (Real.log 2 - binaryEntropy ρ - ε) / 2) *
        Real.exp (-c_F * (Real.log (n : ℝ)) ^ 2) := by
    rw [← Real.exp_add]; congr 1; dsimp only [κ]; ring
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ δ / 2), hsq_exp, hexp_split]
  ring

/-- Combined Wall #6 Parseval obstruction: for ANY sequence of subsets `E_n ⊆ (Fin l_n → Bool)`
of mass `≥ δ` and ANY sequence of residue maps `φ_n`, multiplying the square root of the `L²`
tail energy by ANY sub-exponential Fourier decay envelope `C_F * exp(-c_F * (log n)^2)` diverges. -/
theorem wall6_arbitrary_truncation_parseval_blowup {q : ℕ} [NeZero q] (hq : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hne : ρ ≠ 1 / 2)
    {δ C_F c_F : ℝ} (hδ : 0 < δ) (hCF : 0 < C_F)
    (E : ∀ n : ℕ, Finset (Fin (archCutLen q n) → Bool))
    (hE : ∀ n : ℕ, δ ≤ ∑ b ∈ E n, bernProb ρ b)
    (φ : ∀ n : ℕ, (Fin (archCutLen q n) → Bool) → ZMod (q ^ n)) :
    Tendsto (fun n : ℕ =>
      Real.sqrt ((q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (nuBool ρ (E n) (φ n) y) ^ 2) *
        (C_F * Real.exp (-c_F * (Real.log (n : ℝ)) ^ 2))) atTop atTop := by
  have hgap : 0 < Real.log 2 - binaryEntropy ρ :=
    sub_pos.mpr (binaryEntropy_lt_log_two hρ0 hρ1 hne)
  set ε : ℝ := (Real.log 2 - binaryEntropy ρ) / 2
  have hε : 0 < ε := half_pos hgap
  have hε_lt : ε < Real.log 2 - binaryEntropy ρ := half_lt_self hgap
  have hblow := wall6_parseval_envelope_blowup hq hρ0 hρ1 hne hδ hε hε_lt hCF (c_F := c_F)
  refine tendsto_atTop_mono' atTop ?_ hblow
  filter_upwards [wall6_arbitrary_truncation_l2_lower hq hρ0 hρ1 hne hδ hε hε_lt] with n hn
  have hle := hn (E n) (hE n) (φ n)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle)
    (mul_nonneg hCF.le (Real.exp_pos _).le)

/-! ## Pillar `T1` — `wordEvalZMod`, `ballotTailQ`, Bernstein Rejection, Diagonal Decay & Slice-DFT -/

/-- Exact projection compatibility of `inv2Mod`: `projZMod q n m hmn (inv2Mod q n) = inv2Mod q m`. -/
lemma projZMod_inv2Mod {q n m : ℕ} (hq : Odd q) (hmn : m ≤ n) :
    projZMod q n m hmn (inv2Mod q n) = inv2Mod q m := by
  have h := congrArg (projZMod q n m hmn) (two_mul_inv2Mod hq n)
  simp only [map_mul, map_ofNat, map_one] at h
  calc
    projZMod q n m hmn (inv2Mod q n)
      = (inv2Mod q m * 2) * projZMod q n m hmn (inv2Mod q n) := by
        rw [inv2Mod_mul_two hq m, one_mul]
    _ = inv2Mod q m * (2 * projZMod q n m hmn (inv2Mod q n)) := by ring
    _ = inv2Mod q m := by rw [h, mul_one]

lemma projZMod_comp {q n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (x : ZMod (q ^ n)) :
    projZMod q m k hkm (projZMod q n m hmn x) = projZMod q n k (hkm.trans hmn) x := by
  unfold projZMod
  exact RingHom.congr_fun (ZMod.castHom_comp (Nat.pow_dvd_pow q hkm) (Nat.pow_dvd_pow q hmn)) x

lemma projZMod_self {q n : ℕ} (x : ZMod (q ^ n)) :
    projZMod q n n le_rfl x = x := by
  unfold projZMod
  exact RingHom.congr_fun (ZMod.castHom_self (n := q ^ n)) x

/-- Exact modular word evaluation `Φ_k(w) = ∑_{r=0}^{|w|-1} q^r * 2^{-S_{r+1}(w)} mod q^k`
aligned with `H018`'s `wordStepZMod` and `invStepZMod`. -/
def wordEvalZMod (q k : ℕ) : List ℕ → ZMod (q ^ k)
  | [] => 0
  | a :: w => (inv2Mod q k) ^ (a + 1) * (1 + (q : ZMod (q ^ k)) * wordEvalZMod q k w)

@[simp] lemma wordEvalZMod_nil (q k : ℕ) : wordEvalZMod q k [] = 0 := rfl

lemma wordEvalZMod_cons (q k : ℕ) (a : ℕ) (w : List ℕ) :
    wordEvalZMod q k (a :: w) =
      (inv2Mod q k) ^ (a + 1) * (1 + (q : ZMod (q ^ k)) * wordEvalZMod q k w) := rfl

lemma wordEvalZMod_eq_sum (q k : ℕ) (w : List ℕ) :
    wordEvalZMod q k w =
      ∑ r : Fin w.length,
        (q : ZMod (q ^ k)) ^ r.val * (inv2Mod q k) ^ wordGapSum (w.take (r.val + 1)) := by
  induction w with
  | nil => simp [wordEvalZMod]
  | cons a w ih =>
    change wordEvalZMod q k (a :: w) =
      ∑ r : Fin (w.length + 1),
        (q : ZMod (q ^ k)) ^ r.val * (inv2Mod q k) ^ wordGapSum ((a :: w).take (r.val + 1))
    rw [Fin.sum_univ_succ, wordEvalZMod_cons, ih]
    simp only [Fin.val_zero, pow_zero, one_mul, List.take_succ_cons, List.take_zero,
      wordGapSum_cons, wordGapSum_nil, add_zero, Fin.val_succ]
    have htail :
        (∑ i : Fin w.length,
          (q : ZMod (q ^ k)) ^ (i.val + 1) *
            (inv2Mod q k) ^ (a + 1 + wordGapSum (w.take (i.val + 1)))) =
        (inv2Mod q k) ^ (a + 1) * (q : ZMod (q ^ k)) *
          ∑ i : Fin w.length,
            (q : ZMod (q ^ k)) ^ i.val * (inv2Mod q k) ^ wordGapSum (w.take (i.val + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ, pow_add]
      ring
    rw [htail]
    ring

lemma wordEvalZMod_append (q k : ℕ) (v u : List ℕ) :
    wordEvalZMod q k (v ++ u) =
      wordEvalZMod q k v +
        (q : ZMod (q ^ k)) ^ v.length * (inv2Mod q k) ^ wordGapSum v * wordEvalZMod q k u := by
  induction v with
  | nil => simp [wordEvalZMod, wordGapSum]
  | cons a v ih =>
    simp only [List.cons_append, List.length_cons, wordEvalZMod_cons, wordGapSum_cons, ih]
    rw [pow_succ, pow_add]
    ring

lemma projZMod_wordEvalZMod {q n m : ℕ} (hq : Odd q) (hmn : m ≤ n) (w : List ℕ) :
    projZMod q n m hmn (wordEvalZMod q n w) = wordEvalZMod q m w := by
  induction w with
  | nil => simp [wordEvalZMod]
  | cons a w ih =>
    simp only [wordEvalZMod_cons, map_mul, map_pow, map_add, map_one, map_natCast,
      projZMod_inv2Mod hq hmn, ih]

lemma q_mul_val_projZMod {q r : ℕ} (hq : 1 ≤ q) (u : ZMod (q ^ (r + 1))) (y' : ZMod (q ^ r))
    (h : projZMod q (r + 1) r (Nat.le_succ r) u = y') :
    (q : ZMod (q ^ (r + 1))) * (y'.val : ZMod (q ^ (r + 1))) = (q : ZMod (q ^ (r + 1))) * u := by
  have : NeZero (q ^ (r + 1)) := neZero_pow_of_one_le hq (r + 1)
  have hy' : y'.val = u.val % q ^ r := by rw [← h, val_projZMod hq]
  have hdiv := Nat.div_add_mod u.val (q ^ r)
  have hpow : q ^ (r + 1) = q * q ^ r := pow_succ' q r
  have hnat : q * u.val = q * y'.val + (u.val / q ^ r) * q ^ (r + 1) := by
    calc
      q * u.val = q * (q ^ r * (u.val / q ^ r) + y'.val) := by rw [hy', hdiv]
      _ = q * y'.val + (u.val / q ^ r) * (q * q ^ r) := by ring
      _ = q * y'.val + (u.val / q ^ r) * q ^ (r + 1) := by rw [← hpow]
  have hcast := congrArg (fun t : ℕ => (t : ZMod (q ^ (r + 1)))) hnat
  simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self,
    mul_zero, add_zero] at hcast
  exact hcast.symm

/-- **Exact Alignment of `wordEvalZMod` with `H018`'s `wordStepZMod` (`wordStepZMod_eq_some_iff`):**
For every odd `q ≥ 3`, word `w : List ℕ`, base level `m`, `y : ZMod (q^(m + |w|))`, and
`z : ZMod (q^m)`, `wordStepZMod q w m y = some z` iff
`y = wordEvalZMod q (m + |w|) w + q^|w| * (inv2Mod q (m + |w|))^(S(w)) * (z.val : ZMod _)`. -/
theorem wordStepZMod_eq_some_iff {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (w : List ℕ) (m : ℕ)
    (y : ZMod (q ^ (m + w.length))) (z : ZMod (q ^ m)) :
    wordStepZMod q w m y = some z ↔
      y = wordEvalZMod q (m + w.length) w +
        (q : ZMod (q ^ (m + w.length))) ^ w.length *
          (inv2Mod q (m + w.length)) ^ wordGapSum w *
          (z.val : ZMod (q ^ (m + w.length))) := by
  induction w with
  | nil =>
    have : NeZero (q ^ m) := neZero_pow_of_one_le (by omega) m
    simp [wordStepZMod, wordEvalZMod, wordGapSum, eq_comm]
  | cons a w ih =>
    change (stepZMod q (m + w.length) a y).bind (wordStepZMod q w m) = some z ↔
      y = wordEvalZMod q (m + w.length + 1) (a :: w) +
        (q : ZMod (q ^ (m + w.length + 1))) ^ (w.length + 1) *
          (inv2Mod q (m + w.length + 1)) ^ wordGapSum (a :: w) *
          (z.val : ZMod (q ^ (m + w.length + 1)))
    rw [Option.bind_eq_some_iff]
    let u : ZMod (q ^ (m + w.length + 1)) :=
      wordEvalZMod q (m + w.length + 1) w +
        (q : ZMod (q ^ (m + w.length + 1))) ^ w.length *
          (inv2Mod q (m + w.length + 1)) ^ wordGapSum w *
          (z.val : ZMod (q ^ (m + w.length + 1)))
    have hproj_u : projZMod q (m + w.length + 1) (m + w.length) (Nat.le_succ _) u =
        wordEvalZMod q (m + w.length) w +
          (q : ZMod (q ^ (m + w.length))) ^ w.length *
            (inv2Mod q (m + w.length)) ^ wordGapSum w *
            (z.val : ZMod (q ^ (m + w.length))) := by
      dsimp only [u]
      simp only [map_add, map_mul, map_pow, map_natCast,
        projZMod_wordEvalZMod hq (Nat.le_succ _), projZMod_inv2Mod hq (Nat.le_succ _)]
    constructor
    · rintro ⟨y', hstep, hword⟩
      have hy : y = invStepZMod q (m + w.length) a y' := (stepZMod_eq_some_iff hq hq3 a y y').mp hstep
      have hy' := (ih y').mp hword
      have hqm := q_mul_val_projZMod (by omega : 1 ≤ q) u y' (hproj_u.trans hy'.symm)
      rw [hy]
      unfold invStepZMod
      push_cast
      rw [hqm]
      dsimp only [u]
      rw [wordEvalZMod_cons, wordGapSum_cons, pow_succ (q : ZMod (q ^ (m + w.length + 1))),
        pow_add (inv2Mod q (m + w.length + 1))]
      ring
    · intro hy
      let y' : ZMod (q ^ (m + w.length)) :=
        projZMod q (m + w.length + 1) (m + w.length) (Nat.le_succ _) u
      refine ⟨y', ?_, ?_⟩
      · rw [stepZMod_eq_some_iff hq hq3]
        unfold invStepZMod
        push_cast
        have hqm := q_mul_val_projZMod (by omega : 1 ≤ q) u y' rfl
        rw [hqm]
        dsimp only [u]
        rw [hy, wordEvalZMod_cons, wordGapSum_cons,
          pow_succ (q : ZMod (q ^ (m + w.length + 1))),
          pow_add (inv2Mod q (m + w.length + 1))]
        ring
      · exact (ih y').mpr hproj_u

/-- Left-prefix ballot half-width `Δ_n(t) = C (√t log n + (log n)^2)`. -/
def ballotBand (C : ℝ) (n t : ℕ) : ℝ :=
  C * (Real.sqrt (t : ℝ) * Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ 2)

lemma ballotBand_nonneg {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    0 ≤ ballotBand C n t := by
  unfold ballotBand
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  positivity

/-- Finite supercritical all-left-prefix ballot family `ballotTailQ ρ p C n`:
all words `w` of length `p` obeying `|S_t(w) - t / ρ| ≤ ballotBand C n t` for every `1 ≤ t ≤ p`. -/
def ballotTailQ (ρ : ℝ) (p : ℕ) (C : ℝ) (n : ℕ) : Finset (List ℕ) :=
  let maxGap : ℕ := Nat.ceil ((p : ℝ) / ρ + ballotBand C n p) + 1
  ((Fintype.piFinset fun _ : Fin p => Finset.range maxGap).image List.ofFn).filter
    (fun w => ∀ t ∈ Finset.Icc 1 p,
      |(wordGapSum (w.take t) : ℝ) - (t : ℝ) / ρ| ≤ ballotBand C n t)

lemma ballotTailQ_len {ρ : ℝ} {p : ℕ} {C : ℝ} {n : ℕ} {w : List ℕ}
    (hw : w ∈ ballotTailQ ρ p C n) : w.length = p := by
  simp only [ballotTailQ, Finset.mem_filter, Finset.mem_image] at hw
  rcases hw.1 with ⟨f, _, rfl⟩
  simp

lemma mem_ballotTailQ_iff {ρ : ℝ} {p : ℕ} {C : ℝ} {n : ℕ} {w : List ℕ} :
    w ∈ ballotTailQ ρ p C n ↔
      w.length = p ∧
      ∀ t ∈ Finset.Icc 1 p,
        |(wordGapSum (w.take t) : ℝ) - (t : ℝ) / ρ| ≤ ballotBand C n t := by
  constructor
  · intro hw
    have hlen := ballotTailQ_len hw
    simp only [ballotTailQ, Finset.mem_filter] at hw
    exact ⟨hlen, hw.2⟩
  · rintro ⟨hlen, hbal⟩
    simp only [ballotTailQ, Finset.mem_filter]
    refine ⟨?_, hbal⟩
    refine Finset.mem_image.mpr ⟨fun i : Fin p => w[i.val]'(by omega), ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
      have hp1 : 1 ≤ p := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
      have hp_mem : p ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hp1, le_rfl⟩
      have hbal_p := hbal p hp_mem
      have htake_p : w.take p = w := List.take_of_length_le (le_of_eq hlen)
      rw [htake_p] at hbal_p
      have hsum_le : (wordGapSum w : ℝ) ≤ (p : ℝ) / ρ + ballotBand C n p := by
        linarith [(abs_le.mp hbal_p).2]
      have hceil : (p : ℝ) / ρ + ballotBand C n p ≤
          (Nat.ceil ((p : ℝ) / ρ + ballotBand C n p) : ℝ) := Nat.le_ceil _
      have hi_le : w[i.val]'(by omega) ≤ w.sum :=
        List.le_sum_of_mem (List.getElem_mem (by omega))
      have hwi_lt : (w[i.val]'(by omega) : ℝ) <
          ((Nat.ceil ((p : ℝ) / ρ + ballotBand C n p) + 1 : ℕ) : ℝ) := by
        have h1 : (w[i.val]'(by omega) : ℝ) ≤ (wordGapSum w : ℝ) := by
          unfold wordGapSum
          exact_mod_cast (by omega : w[i.val]'(by omega) ≤ w.sum + w.length)
        push_cast
        linarith
      exact_mod_cast hwi_lt
    · refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
      simp

lemma ballotTailQ_sum_le_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (p : ℕ) (C : ℝ) (n : ℕ) :
    ∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v ≤ 1 := by
  let maxGap : ℕ := Nat.ceil ((p : ℝ) / ρ + ballotBand C n p) + 1
  have hsub : ballotTailQ ρ p C n ⊆
      (Fintype.piFinset fun _ : Fin p => Finset.range maxGap).image List.ofFn := by
    intro w hw
    simp only [ballotTailQ, Finset.mem_filter] at hw
    exact hw.1
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ =>
    wordProbQ_nonneg hρ0.le hρ1.le w).trans ?_
  rw [Finset.sum_image (fun f _ g _ h => List.ofFn_injective h)]
  have hterm : ∀ f : Fin p → ℕ,
      wordProbQ ρ (List.ofFn f) = ∏ i : Fin p, (ρ * (1 - ρ) ^ f i) := by
    intro f
    unfold wordProbQ
    rw [List.length_ofFn, List.sum_ofFn, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  rw [← Finset.prod_univ_sum (t := fun _ : Fin p => Finset.range maxGap)
    (f := fun (_ : Fin p) (a : ℕ) => ρ * (1 - ρ) ^ a), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hs : Summable (fun a : ℕ => ρ * (1 - ρ) ^ a) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left ρ
  have heach : ∑ a ∈ Finset.range maxGap, ρ * (1 - ρ) ^ a ≤ 1 :=
    (hs.sum_le_tsum (Finset.range maxGap) fun a _ =>
      mul_nonneg hρ0.le (pow_nonneg (by linarith) a)).trans_eq (tsum_geom_tilted_real hρ0 hρ1)
  exact pow_le_one₀ (Finset.sum_nonneg fun a _ => mul_nonneg hρ0.le (pow_nonneg (by linarith) a))
    heach

/-- Explicit Bernstein–Chernoff exponent
`c_bal(ρ, C) = min (ρ^2 * C^2 / 8) (log ((1 - ρ/2)/(1 - ρ)) * C / 2)`. -/
def ballotExponent (ρ C : ℝ) : ℝ :=
  min (ρ ^ 2 * C ^ 2 / 8) (Real.log ((1 - ρ / 2) / (1 - ρ)) * C / 2)

lemma ballotExponent_pos {ρ C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 < C) :
    0 < ballotExponent ρ C := by
  unfold ballotExponent
  have h1ρ : 0 < 1 - ρ := by linarith
  have hratio : 1 < (1 - ρ / 2) / (1 - ρ) := by rw [one_lt_div h1ρ]; linarith
  have hlog : 0 < Real.log ((1 - ρ / 2) / (1 - ρ)) := Real.log_pos hratio
  exact lt_min (by positivity) (by positivity)

/-- Heterogeneous product `HasSum` over `Fin p → ℕ`. -/
lemma hasSum_fin_pi_hetero :
    ∀ {p : ℕ} {f : Fin p → ℕ → ℝ} {s : Fin p → ℝ},
      (∀ i, HasSum (f i) (s i)) →
      HasSum (fun g : Fin p → ℕ => ∏ i : Fin p, f i (g i)) (∏ i : Fin p, s i)
  | 0, _, _, _ => by
    simp
  | p + 1, f, s, hf => by
    have ih := hasSum_fin_pi_hetero (f := fun i : Fin p => f i.succ)
      (s := fun i : Fin p => s i.succ) (fun i => hf i.succ)
    have hprod := (hf 0).mul ih
      (summable_mul_of_summable_norm (hf 0).summable.norm ih.summable.norm)
    rw [Fin.prod_univ_succ]
    let e : (ℕ × (Fin p → ℕ)) ≃ (Fin (p + 1) → ℕ) :=
      { toFun := fun q => Fin.cons q.1 q.2
        invFun := fun g => (g 0, Fin.tail g)
        left_inv := fun ⟨a, g⟩ => Prod.ext rfl (by ext i; simp [Fin.tail])
        right_inv := fun g => by ext i; exact Fin.cases rfl (fun _ => rfl) i }
    rw [← e.hasSum_iff]
    refine hprod.congr_fun fun ⟨a, g⟩ => ?_
    simp [e, Fin.prod_univ_succ]

lemma wordGapSum_take_ofFn {p : ℕ} (f : Fin p → ℕ) {t : ℕ} (ht : t ≤ p) :
    wordGapSum ((List.ofFn f).take t) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < t), (f i + 1) := by
  have htake_eq : (List.ofFn f).take t = List.ofFn (fun j : Fin t => f ⟨j.val, lt_of_lt_of_le j.isLt ht⟩) := by
    refine List.ext_getElem (by simp [Nat.min_eq_left ht]) fun k hk _ => ?_
    simp
  unfold wordGapSum
  rw [htake_eq, List.length_ofFn, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one]
  have hcard : (Finset.univ.filter (fun i : Fin p => i.val < t)).card = t := by
    have hbij : (Finset.univ.filter (fun i : Fin p => i.val < t)).card =
        (Finset.univ : Finset (Fin t)).card :=
      Finset.card_bij (fun (i : Fin p) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt ht⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    simpa using hbij
  rw [hcard]
  congr 1
  refine Finset.sum_bij (fun (j : Fin t) _ => (⟨j.val, lt_of_lt_of_le j.isLt ht⟩ : Fin p))
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ => rfl)

/-- **Pillar `T1` Part 1 (`ballotTailQ_bernstein_rejection`):**
Exact Bernstein–Chernoff rejection tail across all left prefixes `1 ≤ t ≤ p` (reusing `H018`'s
`geom_cumulant_quadratic_bound`), holding for every `n ≥ 2` and every `p : ℕ`. -/
theorem ballotTailQ_bernstein_rejection {ρ C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 < C)
    {n : ℕ} (hn : 2 ≤ n) (p : ℕ) :
    1 - ∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v ≤
      2 * (p : ℝ) * Real.exp (-ballotExponent ρ C * (Real.log (n : ℝ)) ^ 2) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set L : ℝ := Real.log (n : ℝ)
  set u_max : ℝ := Real.log ((1 - ρ / 2) / (1 - ρ))
  have hu_max : 0 < u_max := Real.log_pos (by rw [one_lt_div h1ρ]; linarith)
  have hsum_one : HasSum (fun a : ℕ => ρ * (1 - ρ) ^ a) 1 := by
    have hs : Summable (fun a : ℕ => ρ * (1 - ρ) ^ a) :=
      (summable_geometric_of_lt_one h1ρ.le (by linarith)).mul_left ρ
    simpa [tsum_geom_tilted_real hρ0 hρ1] using hs.hasSum
  have hsum_all : HasSum (fun f : Fin p → ℕ => ∏ i : Fin p, (ρ * (1 - ρ) ^ f i)) 1 := by
    simpa using hasSum_fin_pi hsum_one p
  let maxGap : ℕ := Nat.ceil ((p : ℝ) / ρ + ballotBand C n p) + 1
  let goodF : Finset (Fin p → ℕ) :=
    (Fintype.piFinset fun _ : Fin p => Finset.range maxGap).filter
      (fun f => ∀ t ∈ Finset.Icc 1 p,
        |(∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < t), ((f i : ℝ) + 1)) -
          (t : ℝ) / ρ| ≤ ballotBand C n t)
  have hgood_eq : ∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v =
      ∑ f ∈ goodF, ∏ i : Fin p, (ρ * (1 - ρ) ^ f i) := by
    have himg : ballotTailQ ρ p C n = goodF.image List.ofFn := by
      ext w
      unfold ballotTailQ
      simp only [Finset.mem_filter, Finset.mem_image, goodF]
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, hbal⟩
        refine ⟨f, ⟨hf, fun t ht => ?_⟩, rfl⟩
        have htp : t ≤ p := (Finset.mem_Icc.mp ht).2
        have hgap := hbal t ht
        rw [wordGapSum_take_ofFn f htp] at hgap
        simpa [Nat.cast_sum] using hgap
      · rintro ⟨f, ⟨hf, hbal⟩, rfl⟩
        refine ⟨⟨f, hf, rfl⟩, fun t ht => ?_⟩
        have htp : t ≤ p := (Finset.mem_Icc.mp ht).2
        rw [wordGapSum_take_ofFn f htp]
        simpa [Nat.cast_sum] using hbal t ht
    rw [himg, Finset.sum_image (fun f _ g _ h => List.ofFn_injective h)]
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold wordProbQ
    rw [List.length_ofFn, List.sum_ofFn, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  rw [hgood_eq]
  have hnot_good : ∀ f : Fin p → ℕ, f ∉ goodF →
      ∃ t ∈ Finset.Icc 1 p,
        ballotBand C n t <
          |(∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < t), ((f i : ℝ) + 1)) -
            (t : ℝ) / ρ| := by
    intro f hf
    by_contra hall
    push Not at hall
    apply hf
    simp only [goodF, Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hall⟩
    have hp1 : 1 ≤ p := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
    have hbal_p := hall p (Finset.mem_Icc.mpr ⟨hp1, le_rfl⟩)
    have hfilt_univ : Finset.univ.filter (fun j : Fin p => j.val < p) = Finset.univ := by
      ext j; simp
    rw [hfilt_univ] at hbal_p
    have hsum_le : ∑ j : Fin p, ((f j : ℝ) + 1) ≤ (p : ℝ) / ρ + ballotBand C n p := by
      linarith [(abs_le.mp hbal_p).2]
    have hi_le : (f i : ℝ) + 1 ≤ ∑ j : Fin p, ((f j : ℝ) + 1) :=
      Finset.single_le_sum (f := fun j : Fin p => (f j : ℝ) + 1)
        (fun j _ => by positivity) (Finset.mem_univ i)
    have hceil : (p : ℝ) / ρ + ballotBand C n p ≤
        (Nat.ceil ((p : ℝ) / ρ + ballotBand C n p) : ℝ) := Nat.le_ceil _
    have hltR : (f i : ℝ) < (maxGap : ℝ) := by
      dsimp only [maxGap]; push_cast; linarith
    exact_mod_cast hltR
  let u_of : ℕ → ℝ := fun t => min (ρ ^ 2 * C * L / (4 * Real.sqrt (t : ℝ))) u_max
  have hu_pos : ∀ t ∈ Finset.Icc 1 p, 0 < u_of t := fun t ht => by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hst : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ht1)
    exact lt_min (by positivity) hu_max
  have hu_le_max : ∀ t : ℕ, u_of t ≤ u_max := fun t => min_le_right _ _
  have hprefix_mgf : ∀ (t : ℕ), t ≤ p → ∀ s : ℝ, (1 - ρ) * Real.exp s ≤ 1 - ρ / 2 →
      HasSum (fun f : Fin p → ℕ =>
        (∏ i : Fin p, (ρ * (1 - ρ) ^ f i)) *
          Real.exp (s * ((∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < t),
            ((f i : ℝ) + 1)) - (t : ℝ) / ρ)))
        ((ρ * Real.exp s / (1 - (1 - ρ) * Real.exp s)) ^ t * Real.exp (-s * ((t : ℝ) / ρ))) := by
    intro t htp s hs_hi
    let gFun : Fin p → ℕ → ℝ := fun i a =>
      if i.val < t then ρ * (1 - ρ) ^ a * Real.exp (s * ((a : ℝ) + 1))
      else ρ * (1 - ρ) ^ a
    let sVal : Fin p → ℝ := fun i =>
      if i.val < t then ρ * Real.exp s / (1 - (1 - ρ) * Real.exp s) else 1
    have hgf : ∀ i : Fin p, HasSum (gFun i) (sVal i) := by
      intro i
      dsimp only [gFun, sVal]
      by_cases hi : i.val < t
      · simp only [hi, ↓reduceIte]
        exact hasSum_geom_mgf hρ0 hρ1 (by linarith)
      · simp only [hi, ↓reduceIte]
        exact hsum_one
    have hhet := (hasSum_fin_pi_hetero hgf).mul_right (Real.exp (-s * ((t : ℝ) / ρ)))
    have hprod_s : (∏ i : Fin p, sVal i) = (ρ * Real.exp s / (1 - (1 - ρ) * Real.exp s)) ^ t := by
      dsimp only [sVal]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      have hbij : (Finset.univ.filter (fun i : Fin p => i.val < t)).card =
          (Finset.univ : Finset (Fin t)).card :=
        Finset.card_bij (fun (i : Fin p) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt htp⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      simpa using hbij
    rw [hprod_s] at hhet
    refine hhet.congr_fun fun f => ?_
    have hprod_f :
        (∏ i : Fin p, gFun i (f i)) =
          (∏ i : Fin p, (ρ * (1 - ρ) ^ f i)) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin p => i.val < t),
              Real.exp (s * ((f i : ℝ) + 1)) := by
      have hsplit : ∀ i : Fin p,
          gFun i (f i) =
            (ρ * (1 - ρ) ^ f i) * (if i.val < t then Real.exp (s * ((f i : ℝ) + 1)) else 1) := by
        intro i; dsimp only [gFun]; split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
    rw [hprod_f, ← Real.exp_sum, mul_assoc, ← Real.exp_add]
    congr 2
    rw [← Finset.mul_sum]; ring
  have hterm_exp_le : ∀ t ∈ Finset.Icc 1 p, ∀ s : ℝ, |s| = u_of t →
      (1 - ρ) * Real.exp s ≤ 1 - ρ / 2 →
      Real.exp (-u_of t * ballotBand C n t) *
        ((ρ * Real.exp s / (1 - (1 - ρ) * Real.exp s)) ^ t * Real.exp (-s * ((t : ℝ) / ρ))) ≤
      Real.exp (-ballotExponent ρ C * L ^ 2) := by
    intro t ht s hs_abs hs_hi
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hst_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
    have hM_pos : 0 < ρ * Real.exp s / (1 - (1 - ρ) * Real.exp s) :=
      div_pos (mul_pos hρ0 (Real.exp_pos s)) (by linarith)
    have hpow_exp : (ρ * Real.exp s / (1 - (1 - ρ) * Real.exp s)) ^ t *
        Real.exp (-s * ((t : ℝ) / ρ)) =
        Real.exp ((t : ℝ) * (Real.log (ρ * Real.exp s / (1 - (1 - ρ) * Real.exp s)) - s / ρ)) := by
      rw [mul_sub, Real.exp_sub, Real.exp_natCast_mul, Real.exp_log hM_pos]
      rw [show Real.exp (-s * ((t : ℝ) / ρ)) = (Real.exp ((t : ℝ) * (s / ρ)))⁻¹ by
        rw [← Real.exp_neg]; congr 1; ring]
      rw [← div_eq_mul_inv]
    rw [hpow_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcum := geom_cumulant_quadratic_bound hρ0 hρ1 hs_hi
    rw [← sq_abs s, hs_abs] at hcum
    have h1 := mul_le_mul_of_nonneg_left hcum ht_pos.le
    -- Compare `-u * Δ + t * (2 / ρ^2) * u^2 ≤ -ballotExponent ρ C * L^2` in both branches of `min`.
    have hquad : -u_of t * ballotBand C n t + (t : ℝ) * ((2 / ρ ^ 2) * (u_of t) ^ 2) ≤
        -ballotExponent ρ C * L ^ 2 := by
      have hsq_t : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) := Real.sq_sqrt ht_pos.le
      by_cases hcase : ρ ^ 2 * C * L / (4 * Real.sqrt (t : ℝ)) ≤ u_max
      · have hu_eq : u_of t = ρ ^ 2 * C * L / (4 * Real.sqrt (t : ℝ)) := min_eq_left hcase
        have hband_ge : C * (Real.sqrt (t : ℝ) * L) ≤ ballotBand C n t := by
          unfold ballotBand
          have : 0 ≤ C * L ^ 2 := by positivity
          nlinarith
        have hmul1 : u_of t * (C * (Real.sqrt (t : ℝ) * L)) ≤ u_of t * ballotBand C n t :=
          mul_le_mul_of_nonneg_left hband_ge (hu_pos t ht).le
        have hid1 : u_of t * (C * (Real.sqrt (t : ℝ) * L)) = (ρ ^ 2 * C ^ 2 / 4) * L ^ 2 := by
          rw [hu_eq]; field_simp [hst_pos.ne']
        have hid2 : (t : ℝ) * ((2 / ρ ^ 2) * (u_of t) ^ 2) = (ρ ^ 2 * C ^ 2 / 8) * L ^ 2 := by
          rw [hu_eq, div_pow, mul_pow (4 : ℝ) (Real.sqrt (t : ℝ)) 2, hsq_t]
          field_simp [hρ0.ne', ht_pos.ne']
          ring
        have hmin : ballotExponent ρ C ≤ ρ ^ 2 * C ^ 2 / 8 := min_le_left _ _
        nlinarith [sq_nonneg L]
      · push Not at hcase
        have hu_eq : u_of t = u_max := min_eq_right hcase.le
        have hbound_quad : (t : ℝ) * ((2 / ρ ^ 2) * u_max ^ 2) ≤
            (1 / 2) * u_max * C * Real.sqrt (t : ℝ) * L := by
          have hmul := mul_le_mul_of_nonneg_left hcase.le
            (show 0 ≤ (t : ℝ) * (2 / ρ ^ 2) * u_max by positivity)
          have ht_div : (t : ℝ) / Real.sqrt (t : ℝ) = Real.sqrt (t : ℝ) := by
            rw [div_eq_iff hst_pos.ne', Real.mul_self_sqrt ht_pos.le]
          have hrhs : (t : ℝ) * (2 / ρ ^ 2) * u_max * (ρ ^ 2 * C * L / (4 * Real.sqrt (t : ℝ))) =
              (1 / 2) * u_max * C * Real.sqrt (t : ℝ) * L := by
            calc
              (t : ℝ) * (2 / ρ ^ 2) * u_max * (ρ ^ 2 * C * L / (4 * Real.sqrt (t : ℝ)))
                = (1 / 2) * u_max * C * ((t : ℝ) / Real.sqrt (t : ℝ)) * L := by
                  field_simp [hρ0.ne', hst_pos.ne']
                  ring
              _ = (1 / 2) * u_max * C * Real.sqrt (t : ℝ) * L := by rw [ht_div]
          linarith
        have hband_eq : u_max * ballotBand C n t =
            u_max * C * Real.sqrt (t : ℝ) * L + u_max * C * L ^ 2 := by
          unfold ballotBand; ring
        have hmin : ballotExponent ρ C ≤ u_max * C / 2 := min_le_right _ _
        have hpos_term : 0 ≤ (1 / 2) * u_max * C * Real.sqrt (t : ℝ) * L := by positivity
        have hpos_half : 0 ≤ (u_max * C / 2) * L ^ 2 := by positivity
        rw [hu_eq]
        nlinarith [sq_nonneg L]
    linarith
  have hcompl_sum : HasSum (fun f : Fin p → ℕ =>
      if f ∈ goodF then (0 : ℝ) else ∏ i : Fin p, (ρ * (1 - ρ) ^ f i))
      (1 - ∑ f ∈ goodF, ∏ i : Fin p, (ρ * (1 - ρ) ^ f i)) := by
    have hfin_good : HasSum (fun f : Fin p → ℕ =>
        if f ∈ goodF then ∏ i : Fin p, (ρ * (1 - ρ) ^ f i) else 0)
        (∑ f ∈ goodF, ∏ i : Fin p, (ρ * (1 - ρ) ^ f i)) := by
      have h : HasSum (fun f : Fin p → ℕ => if f ∈ goodF then ∏ i : Fin p, (ρ * (1 - ρ) ^ f i) else 0)
          (∑ f ∈ goodF, if f ∈ goodF then ∏ i : Fin p, (ρ * (1 - ρ) ^ f i) else 0) :=
        hasSum_sum_of_ne_finset_zero (fun f hf => by simp [hf])
      have hsum_eq : ∑ f ∈ goodF, (if f ∈ goodF then ∏ i : Fin p, (ρ * (1 - ρ) ^ f i) else 0) =
          ∑ f ∈ goodF, ∏ i : Fin p, (ρ * (1 - ρ) ^ f i) :=
        Finset.sum_congr rfl fun f hf => by simp [hf]
      rwa [hsum_eq] at h
    convert hsum_all.sub hfin_good using 1
    ext f; split_ifs <;> ring
  let rhsTerm : ℕ → (Fin p → ℕ) → ℝ := fun t f =>
    Real.exp (-u_of t * ballotBand C n t) *
      ((∏ i : Fin p, (ρ * (1 - ρ) ^ f i)) *
          Real.exp (u_of t * ((∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < t),
            ((f i : ℝ) + 1)) - (t : ℝ) / ρ)) +
        (∏ i : Fin p, (ρ * (1 - ρ) ^ f i)) *
          Real.exp ((-u_of t) * ((∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < t),
            ((f i : ℝ) + 1)) - (t : ℝ) / ρ)))
  have hterm_hasSum : ∀ t ∈ Finset.Icc 1 p,
      ∃ S_t : ℝ, HasSum (rhsTerm t) S_t ∧ S_t ≤ 2 * Real.exp (-ballotExponent ρ C * L ^ 2) := by
    intro t ht
    have htp : t ≤ p := (Finset.mem_Icc.mp ht).2
    have hu_exp_hi : (1 - ρ) * Real.exp (u_of t) ≤ 1 - ρ / 2 := by
      have h1 := Real.exp_le_exp.mpr (hu_le_max t)
      dsimp only [u_max] at h1
      rw [Real.exp_log (div_pos (by linarith) h1ρ)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h1ρ.le
      rwa [mul_div_cancel₀ _ h1ρ.ne'] at h2
    have hneg_exp_hi : (1 - ρ) * Real.exp (-u_of t) ≤ 1 - ρ / 2 := by
      have h1 : Real.exp (-u_of t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu_pos t ht])
      have h2 := mul_le_mul_of_nonneg_left h1 h1ρ.le
      linarith
    have hp_sum := hprefix_mgf t htp (u_of t) hu_exp_hi
    have hn_sum := hprefix_mgf t htp (-u_of t) hneg_exp_hi
    have htot := (hp_sum.add hn_sum).mul_left (Real.exp (-u_of t * ballotBand C n t))
    refine ⟨_, htot, ?_⟩
    rw [mul_add]
    have h1 := hterm_exp_le t ht (u_of t) (abs_of_pos (hu_pos t ht)) hu_exp_hi
    have h2 := hterm_exp_le t ht (-u_of t) (by rw [abs_neg, abs_of_pos (hu_pos t ht)]) hneg_exp_hi
    linarith
  choose S_t hS_hasSum hS_le using hterm_hasSum
  have hrhs_hasSum : HasSum (fun f : Fin p → ℕ => ∑ t ∈ Finset.Icc 1 p, rhsTerm t f)
      (∑ t ∈ Finset.Icc 1 p, if ht : t ∈ Finset.Icc 1 p then S_t t ht else 0) := by
    have h1 : HasSum (fun f : Fin p → ℕ =>
        ∑ t ∈ Finset.Icc 1 p, if ht : t ∈ Finset.Icc 1 p then rhsTerm t f else 0)
        (∑ t ∈ Finset.Icc 1 p, if ht : t ∈ Finset.Icc 1 p then S_t t ht else 0) :=
      hasSum_sum fun t ht => by
        simp only [ht, ↓reduceDIte]
        exact hS_hasSum t ht
    refine h1.congr_fun fun f => Finset.sum_congr rfl fun t ht => by simp [ht]
  have hpt : ∀ f : Fin p → ℕ,
      (if f ∈ goodF then (0 : ℝ) else ∏ i : Fin p, (ρ * (1 - ρ) ^ f i)) ≤
        ∑ t ∈ Finset.Icc 1 p, rhsTerm t f := by
    intro f
    have hPf : 0 ≤ ∏ i : Fin p, (ρ * (1 - ρ) ^ f i) :=
      Finset.prod_nonneg fun i _ => mul_nonneg hρ0.le (pow_nonneg h1ρ.le _)
    have hrhs_nn : ∀ t ∈ Finset.Icc 1 p, 0 ≤ rhsTerm t f := fun t _ => by
      dsimp only [rhsTerm]; positivity
    split_ifs with hfg
    · exact Finset.sum_nonneg hrhs_nn
    · rcases hnot_good f hfg with ⟨t, ht, hgt⟩
      refine le_trans ?_ (Finset.single_le_sum hrhs_nn ht)
      dsimp only [rhsTerm]
      rcases lt_abs.mp hgt with hpos | hneg
      · have h1 : 1 ≤ Real.exp (-u_of t * ballotBand C n t) *
            Real.exp (u_of t * ((∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < t),
              ((f i : ℝ) + 1)) - (t : ℝ) / ρ)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith [hu_pos t ht])
        have h2 : 0 ≤ Real.exp (-u_of t * ballotBand C n t) *
            ((∏ i : Fin p, (ρ * (1 - ρ) ^ f i)) *
              Real.exp ((-u_of t) * ((∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < t),
                ((f i : ℝ) + 1)) - (t : ℝ) / ρ))) := by positivity
        nlinarith
      · have h1 : 1 ≤ Real.exp (-u_of t * ballotBand C n t) *
            Real.exp ((-u_of t) * ((∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < t),
              ((f i : ℝ) + 1)) - (t : ℝ) / ρ)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith [hu_pos t ht])
        have h2 : 0 ≤ Real.exp (-u_of t * ballotBand C n t) *
            ((∏ i : Fin p, (ρ * (1 - ρ) ^ f i)) *
              Real.exp (u_of t * ((∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < t),
                ((f i : ℝ) + 1)) - (t : ℝ) / ρ))) := by positivity
        nlinarith
  have hle_tot := hasSum_le hpt hcompl_sum hrhs_hasSum
  refine hle_tot.trans ?_
  calc
    (∑ t ∈ Finset.Icc 1 p, if ht : t ∈ Finset.Icc 1 p then S_t t ht else 0)
      ≤ ∑ _t ∈ Finset.Icc 1 p, 2 * Real.exp (-ballotExponent ρ C * L ^ 2) := by
        refine Finset.sum_le_sum fun t ht => ?_
        simp only [ht, ↓reduceDIte]
        exact hS_le t ht
    _ = ((Finset.Icc 1 p).card : ℝ) * (2 * Real.exp (-ballotExponent ρ C * L ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (p : ℝ) * Real.exp (-ballotExponent ρ C * L ^ 2) := by
        rw [Nat.card_Icc]
        have : p + 1 - 1 = p := by omega
        rw [this]
        ring

/-- Finite set of active total gap sums `A = wordGapSum v` attained by `ballotTailQ ρ p C n`. -/
def ballotSumBand (ρ : ℝ) (p : ℕ) (C : ℝ) (n : ℕ) : Finset ℕ :=
  if p = 0 then {0}
  else (Finset.range (Nat.ceil ((p : ℝ) / ρ + ballotBand C n p) + 1)).filter
    (fun A : ℕ => |(A : ℝ) - (p : ℝ) / ρ| ≤ ballotBand C n p)

lemma wordGapSum_mem_ballotSumBand {ρ : ℝ} {p : ℕ} {C : ℝ} {n : ℕ} {v : List ℕ}
    (hv : v ∈ ballotTailQ ρ p C n) : wordGapSum v ∈ ballotSumBand ρ p C n := by
  have ⟨hlen, hbal⟩ := mem_ballotTailQ_iff.mp hv
  unfold ballotSumBand
  by_cases hp : p = 0
  · subst hp
    have hnil : v = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp
  · rw [ite_eq_right hp, Finset.mem_filter, Finset.mem_range]
    have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
    have hbal_p := hbal p (Finset.mem_Icc.mpr ⟨hp1, le_rfl⟩)
    rw [List.take_of_length_le (le_of_eq hlen)] at hbal_p
    refine ⟨?_, hbal_p⟩
    have hsum_le : (wordGapSum v : ℝ) ≤ (p : ℝ) / ρ + ballotBand C n p := by
      linarith [(abs_le.mp hbal_p).2]
    have hceil : (p : ℝ) / ρ + ballotBand C n p ≤
        (Nat.ceil ((p : ℝ) / ρ + ballotBand C n p) : ℝ) := Nat.le_ceil _
    have hlt : (wordGapSum v : ℝ) < ((Nat.ceil ((p : ℝ) / ρ + ballotBand C n p) + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hlt

lemma card_ballotSumBand_le {ρ : ℝ} {p : ℕ} {C : ℝ} {n : ℕ} (hC : 0 ≤ C) (hn : 1 ≤ n) :
    ((ballotSumBand ρ p C n).card : ℝ) ≤ 2 * ballotBand C n p + 1 := by
  unfold ballotSumBand
  by_cases hp : p = 0
  · rw [ite_eq_left hp]
    simp only [Finset.card_singleton, Nat.cast_one]
    linarith [ballotBand_nonneg hC hn p]
  · rw [ite_eq_right hp]
    set S : Finset ℕ := (Finset.range (Nat.ceil ((p : ℝ) / ρ + ballotBand C n p) + 1)).filter
      (fun A : ℕ => |(A : ℝ) - (p : ℝ) / ρ| ≤ ballotBand C n p)
    by_cases hne : S.Nonempty
    · let a_min : ℕ := S.min' hne
      let a_max : ℕ := S.max' hne
      have hsub : S ⊆ Finset.Icc a_min a_max := fun a ha =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le S a ha, Finset.le_max' S a ha⟩
      have hle_card : S.card ≤ a_max + 1 - a_min := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      have hmin_le_max : a_min ≤ a_max := Finset.min'_le S a_max (Finset.max'_mem S hne)
      have hmin_b : |(a_min : ℝ) - (p : ℝ) / ρ| ≤ ballotBand C n p :=
        (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
      have hmax_b : |(a_max : ℝ) - (p : ℝ) / ρ| ≤ ballotBand C n p :=
        (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
      have hcardR : (S.card : ℝ) ≤ (a_max : ℝ) - (a_min : ℝ) + 1 := by
        have h1 : (S.card : ℝ) ≤ ((a_max + 1 - a_min : ℕ) : ℝ) := Nat.cast_le.mpr hle_card
        rw [Nat.cast_sub (by omega : a_min ≤ a_max + 1), Nat.cast_add, Nat.cast_one] at h1
        linarith
      linarith [(abs_le.mp hmin_b).1, (abs_le.mp hmax_b).2]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      linarith [ballotBand_nonneg hC hn p]

/-- Total-gap-sum slice of the probability-normalized tail pushforward on `ZMod (q^n)`. -/
def tailProbSliceW (q : ℕ) (ρ : ℝ) (p : ℕ) (C : ℝ) (n A : ℕ) (y : ZMod (q ^ n)) : ℝ :=
  ∑ v ∈ ballotTailQ ρ p C n,
    if wordGapSum v = A ∧ wordEvalZMod q n v = y then wordProbQ ρ v else 0

/-- Probability-normalized tail pushforward `ν_p(y) = ∑_{v ∈ ballotTailQ, Φ_n(v) = y} P_ρ(v)` on
`ZMod (q^n)` (summing to `≤ 1` over `ZMod (q^n)`). -/
def tailProbW (q : ℕ) (ρ : ℝ) (p : ℕ) (C : ℝ) (n : ℕ) (y : ZMod (q ^ n)) : ℝ :=
  ∑ v ∈ ballotTailQ ρ p C n, if wordEvalZMod q n v = y then wordProbQ ρ v else 0

lemma tailProbSliceW_nonneg {q : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (p : ℕ) (C : ℝ) (n A : ℕ) (y : ZMod (q ^ n)) :
    0 ≤ tailProbSliceW q ρ p C n A y :=
  Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact wordProbQ_nonneg hρ0 hρ1 v
    · exact le_rfl

lemma tailProbW_nonneg {q : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (p : ℕ) (C : ℝ) (n : ℕ) (y : ZMod (q ^ n)) :
    0 ≤ tailProbW q ρ p C n y :=
  Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact wordProbQ_nonneg hρ0 hρ1 v
    · exact le_rfl

lemma tailProbW_eq_sum_slice (q : ℕ) (ρ : ℝ) (p : ℕ) (C : ℝ) (n : ℕ) (y : ZMod (q ^ n)) :
    tailProbW q ρ p C n y = ∑ A ∈ ballotSumBand ρ p C n, tailProbSliceW q ρ p C n A y := by
  unfold tailProbW tailProbSliceW
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hmem : wordGapSum v ∈ ballotSumBand ρ p C n := wordGapSum_mem_ballotSumBand hv
  rw [Finset.sum_eq_single (wordGapSum v)]
  · simp
  · intro A _ hne
    have : ¬ (wordGapSum v = A ∧ wordEvalZMod q n v = y) := fun h => hne h.1.symm
    simp [this]
  · intro hnot; exact absurd hmem hnot

lemma sum_tailProbW_eq (q : ℕ) [NeZero q] (ρ : ℝ) (p : ℕ) (C : ℝ) (n : ℕ) :
    ∑ y : ZMod (q ^ n), tailProbW q ρ p C n y = ∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v := by
  unfold tailProbW
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (wordEvalZMod q n v)]
  simp

lemma sum_tailProbW_le_one (q : ℕ) [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (p : ℕ) (C : ℝ) (n : ℕ) :
    ∑ y : ZMod (q ^ n), tailProbW q ρ p C n y ≤ 1 := by
  rw [sum_tailProbW_eq]
  exact ballotTailQ_sum_le_one hρ0 hρ1 p C n

/-- **Pillar `T1` Non-Negativity Domination (`sum_tailProbSliceW_sq_le`):**
`∑ A ∈ ballotSumBand ρ p C n, (tailProbSliceW ... A y)^2 ≤ (tailProbW ... y)^2`. -/
theorem sum_tailProbSliceW_sq_le (q : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (p : ℕ) (C : ℝ) (n : ℕ) (y : ZMod (q ^ n)) :
    ∑ A ∈ ballotSumBand ρ p C n, (tailProbSliceW q ρ p C n A y) ^ 2 ≤
      (tailProbW q ρ p C n y) ^ 2 := by
  rw [tailProbW_eq_sum_slice]
  exact sum_sq_le_sq_sum _ _ fun A _ => tailProbSliceW_nonneg hρ0 hρ1 p C n A y

/-- Pointwise diagonal `L²` upper bound on `ballotTailQ`. -/
lemma ballotTailQ_diag_l2_le {q : ℕ} (hq : 3 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {p : ℕ} (hp : 1 ≤ p) (C : ℝ) (n : ℕ) :
    (q : ℝ) ^ n * ∑ v ∈ ballotTailQ ρ p C n, (wordProbQ ρ v) ^ 2 ≤
      Real.exp ((n : ℝ) * Real.log (q : ℝ) - (p : ℝ) * geomEntropy ρ +
        |Real.log (1 - ρ)| * ballotBand C n p) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hlog1ρ_neg : Real.log (1 - ρ) < 0 := Real.log_neg h1ρ (by linarith)
  have habs_log : |Real.log (1 - ρ)| = -Real.log (1 - ρ) := abs_of_neg hlog1ρ_neg
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hword_le : ∀ v ∈ ballotTailQ ρ p C n,
      wordProbQ ρ v ≤ Real.exp (-(p : ℝ) * geomEntropy ρ + |Real.log (1 - ρ)| * ballotBand C n p) := by
    intro v hv
    have ⟨hlen, hbal⟩ := mem_ballotTailQ_iff.mp hv
    have hbal_p := hbal p (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩)
    rw [List.take_of_length_le (le_of_eq hlen)] at hbal_p
    have hw_pos : 0 < wordProbQ ρ v := mul_pos (pow_pos hρ0 _) (pow_pos h1ρ _)
    rw [← Real.exp_log hw_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog_w : Real.log (wordProbQ ρ v) =
        -(p : ℝ) * geomEntropy ρ +
          ((wordGapSum v : ℝ) - (p : ℝ) / ρ) * Real.log (1 - ρ) := by
      unfold wordProbQ geomEntropy wordGapSum
      rw [hlen, Real.log_mul (pow_pos hρ0 _).ne' (pow_pos h1ρ _).ne',
        Real.log_pow, Real.log_pow, Nat.cast_add]
      field_simp [hρ0.ne']
      ring
    rw [hlog_w, habs_log]
    have hlow : -ballotBand C n p ≤ (wordGapSum v : ℝ) - (p : ℝ) / ρ := (abs_le.mp hbal_p).1
    nlinarith
  have hsum_sq : ∑ v ∈ ballotTailQ ρ p C n, (wordProbQ ρ v) ^ 2 ≤
      Real.exp (-(p : ℝ) * geomEntropy ρ + |Real.log (1 - ρ)| * ballotBand C n p) := by
    calc
      ∑ v ∈ ballotTailQ ρ p C n, (wordProbQ ρ v) ^ 2
        = ∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v * wordProbQ ρ v :=
          Finset.sum_congr rfl fun _ _ => sq _
      _ ≤ ∑ v ∈ ballotTailQ ρ p C n,
            wordProbQ ρ v *
              Real.exp (-(p : ℝ) * geomEntropy ρ + |Real.log (1 - ρ)| * ballotBand C n p) :=
          Finset.sum_le_sum fun v hv =>
            mul_le_mul_of_nonneg_left (hword_le v hv) (wordProbQ_nonneg hρ0.le hρ1.le v)
      _ = (∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v) *
            Real.exp (-(p : ℝ) * geomEntropy ρ + |Real.log (1 - ρ)| * ballotBand C n p) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * Real.exp (-(p : ℝ) * geomEntropy ρ + |Real.log (1 - ρ)| * ballotBand C n p) :=
          mul_le_mul_of_nonneg_right (ballotTailQ_sum_le_one hρ0 hρ1 p C n) (Real.exp_pos _).le
      _ = Real.exp (-(p : ℝ) * geomEntropy ρ + |Real.log (1 - ρ)| * ballotBand C n p) := one_mul _
  have hqn_eq : (q : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (q : ℝ)) := by
    rw [Real.exp_natCast_mul, Real.exp_log hq_pos]
  calc
    (q : ℝ) ^ n * ∑ v ∈ ballotTailQ ρ p C n, (wordProbQ ρ v) ^ 2
      ≤ Real.exp ((n : ℝ) * Real.log (q : ℝ)) *
          Real.exp (-(p : ℝ) * geomEntropy ρ + |Real.log (1 - ρ)| * ballotBand C n p) := by
        rw [← hqn_eq]
        exact mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    _ = Real.exp ((n : ℝ) * Real.log (q : ℝ) - (p : ℝ) * geomEntropy ρ +
          |Real.log (1 - ρ)| * ballotBand C n p) := by
        rw [← Real.exp_add]; congr 1; ring

/-- **Pillar `T1` Part 2 (`tendsto_ballotTailQ_diag_l2_zero`):**
For every `q ≥ 3`, `ρ ∈ (0, 1)`, supercritical cut ratio `log q / H(Geom(ρ)) < θ < 1`, and
`C > 0`, the ballot-tail diagonal `L²` contribution decays exponentially to `0`. -/
theorem tendsto_ballotTailQ_diag_l2_zero {q : ℕ} (hq : 3 ≤ q) {ρ θ C : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hθ_lo : Real.log (q : ℝ) / geomEntropy ρ < θ) (hθ_hi : θ < 1) (hC : 0 < C) :
    Tendsto (fun n : ℕ =>
      (q : ℝ) ^ n * ∑ v ∈ ballotTailQ ρ (Nat.floor (θ * (n : ℝ))) C n, (wordProbQ ρ v) ^ 2)
      atTop (𝓝 0) := by
  have hH_pos : 0 < geomEntropy ρ := geomEntropy_pos hρ0 hρ1
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hθ_pos : 0 < θ := lt_trans (div_pos hlogq hH_pos) hθ_lo
  set γ : ℝ := θ * geomEntropy ρ - Real.log (q : ℝ)
  have hγ : 0 < γ := by
    have := (div_lt_iff₀ hH_pos).mp hθ_lo
    dsimp only [γ]; linarith
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog2_div : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hsqrt_log : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun n : ℕ => 2 * (Real.log (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ)))
        atTop (𝓝 0) := by
      have hsq_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
          |>.congr fun n => (Real.sqrt_eq_rpow (n : ℝ)).symm
      simpa [mul_zero] using (hlog_div.comp hsq_top).const_mul (2 : ℝ)
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc
      2 * (Real.log (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ))
        = 2 * ((Real.log (n : ℝ) / 2) / Real.sqrt (n : ℝ)) := by rw [Real.log_sqrt hn_pos.le]
      _ = Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by ring
      _ = Real.sqrt (n : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
          rw [div_eq_div_iff hsn_pos.ne' hn_pos.ne']
          calc
            Real.log (n : ℝ) * (n : ℝ)
              = Real.log (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
            _ = Real.sqrt (n : ℝ) * Real.log (n : ℝ) * Real.sqrt (n : ℝ) := by ring
  have herr_zero : Tendsto (fun n : ℕ =>
      |Real.log (1 - ρ)| * C *
        (Real.sqrt (n : ℝ) * Real.log (n : ℝ) / (n : ℝ) + (Real.log (n : ℝ)) ^ 2 / (n : ℝ)))
      atTop (𝓝 0) := by
    have h2 := hlog2_div.comp tendsto_natCast_atTop_atTop
    simpa [add_zero, mul_zero] using (hsqrt_log.add h2).const_mul (|Real.log (1 - ρ)| * C)
  have hexp_neg : Tendsto (fun n : ℕ =>
      Real.exp (-(γ / 2) * (n : ℝ) + geomEntropy ρ)) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ => -(γ / 2) * (n : ℝ) + geomEntropy ρ) atTop atBot := by
      have h1 : Tendsto (fun n : ℕ => -((γ / 2) * (n : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (half_pos hγ) tendsto_natCast_atTop_atTop)
      have h2 := h1.atBot_add (tendsto_const_nhds (x := geomEntropy ρ))
      refine h2.congr fun n => ?_; ring
    exact Real.tendsto_exp_atBot.comp harg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_neg
    (Eventually.of_forall fun n => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (1 / θ) + 1),
    herr_zero.eventually (Iic_mem_nhds (half_pos hγ))] with n hn herr
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hp1 : 1 ≤ Nat.floor (θ * (n : ℝ)) := by
    have h1 : 1 / θ < (n : ℝ) := by
      have hceil : 1 / θ ≤ (Nat.ceil (1 / θ) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (1 / θ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / θ) < n)
      linarith
    have h2 : 1 ≤ θ * (n : ℝ) := by
      have := (div_lt_iff₀ hθ_pos).mp h1
      linarith
    exact Nat.le_floor (by simpa using h2)
  refine (ballotTailQ_diag_l2_le hq hρ0 hρ1 hp1 C n).trans ?_
  refine Real.exp_le_exp.mpr ?_
  have hfl_lo : θ * (n : ℝ) - 1 < (Nat.floor (θ * (n : ℝ)) : ℝ) := Nat.sub_one_lt_floor _
  have hfl_hi : (Nat.floor (θ * (n : ℝ)) : ℝ) ≤ (n : ℝ) := by
    have h1 : (Nat.floor (θ * (n : ℝ)) : ℝ) ≤ θ * (n : ℝ) :=
      Nat.floor_le (mul_nonneg hθ_pos.le hn_pos.le)
    nlinarith
  have hband_le : ballotBand C n (Nat.floor (θ * (n : ℝ))) ≤
      C * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ 2) := by
    unfold ballotBand
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hsq_le : Real.sqrt (Nat.floor (θ * (n : ℝ)) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt hfl_hi
    have hmul_sq : Real.sqrt (Nat.floor (θ * (n : ℝ)) : ℝ) * Real.log (n : ℝ) ≤
        Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hsq_le hlog_nn
    nlinarith
  have herr_mul : |Real.log (1 - ρ)| * C *
      (Real.sqrt (n : ℝ) * Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ 2) ≤ (γ / 2) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right herr hn_pos.le
    have hid : |Real.log (1 - ρ)| * C *
        (Real.sqrt (n : ℝ) * Real.log (n : ℝ) / (n : ℝ) + (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) *
        (n : ℝ) =
        |Real.log (1 - ρ)| * C *
          (Real.sqrt (n : ℝ) * Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ 2) := by
      field_simp [hn_pos.ne']
    linarith
  have habs_nn : 0 ≤ |Real.log (1 - ρ)| := abs_nonneg _
  have h1 : |Real.log (1 - ρ)| * ballotBand C n (Nat.floor (θ * (n : ℝ))) ≤ (γ / 2) * (n : ℝ) := by
    nlinarith
  have h2 : (n : ℝ) * Real.log (q : ℝ) - (Nat.floor (θ * (n : ℝ)) : ℝ) * geomEntropy ρ ≤
      -γ * (n : ℝ) + geomEntropy ρ := by
    dsimp only [γ]; nlinarith
  linarith

/-! ### Exact Slice-DFT Convolution Factorization on `ZMod (q^n)` -/

/-- Normalized discrete Fourier transform on `ZMod (q^n)`:
`ringHat q n D ξ = (1 / q^n) ∑ y, D y * eChar (q^n) (ξ * y)`. -/
def ringHat (q n : ℕ) (D : ZMod (q ^ n) → ℝ) (ξ : ZMod (q ^ n)) : ℂ :=
  if h : 1 ≤ q then
    letI : NeZero (q ^ n) := neZero_pow_of_one_le h n
    ((q : ℂ) ^ n)⁻¹ * ∑ y : ZMod (q ^ n), (D y : ℂ) * eChar (q ^ n) (ξ * y)
  else 0

/-- Tilted finite-level Syracuse Fourier transform matching `Wave 252`'s `syrHatBiased`:
`piFinHat q ρ L ξ = ∑ y : ZMod (q^L), piFinTilted q ρ L y * eChar (q^L) (ξ * y)`. -/
def piFinHat (q : ℕ) (ρ : ℝ) (L : ℕ) (ξ : ZMod (q ^ L)) : ℂ :=
  if h : 1 ≤ q then
    letI : NeZero (q ^ L) := neZero_pow_of_one_le h L
    ∑ y : ZMod (q ^ L), (piFinTilted q ρ L y : ℂ) * eChar (q ^ L) (ξ * y)
  else 0

/-- Unnormalized DFT of the `A`-slice of `tailProbW` on `ZMod (q^n)`. -/
def tailSliceHat (q : ℕ) (ρ : ℝ) (p : ℕ) (C : ℝ) (n A : ℕ) (ξ : ZMod (q ^ n)) : ℂ :=
  if h : 1 ≤ q then
    letI : NeZero (q ^ n) := neZero_pow_of_one_le h n
    ∑ y : ZMod (q ^ n), (tailProbSliceW q ρ p C n A y : ℂ) * eChar (q ^ n) (ξ * y)
  else 0

/-- Good-tail transported density `D_good = familyTransportZMod (ballotTailQ) (ringDensityQ j)`
cast cleanly onto `ZMod (q^n)` for `p + j = n`. -/
def goodDensityZMod (q : ℕ) (ρ : ℝ) (p j n : ℕ) (hpn : p + j = n) (C : ℝ)
    (y : ZMod (q ^ n)) : ℝ :=
  familyTransportZMod q ρ (ballotTailQ ρ p C n) p j (ringDensityQ q ρ j)
    (castZModPow (by omega : n = j + p) y)

lemma ringHat_eq {q : ℕ} (hq : 1 ≤ q) (n : ℕ) [NeZero (q ^ n)]
    (D : ZMod (q ^ n) → ℝ) (ξ : ZMod (q ^ n)) :
    ringHat q n D ξ = ((q : ℂ) ^ n)⁻¹ * ∑ y : ZMod (q ^ n), (D y : ℂ) * eChar (q ^ n) (ξ * y) := by
  unfold ringHat
  rw [dite_eq_left hq]

lemma piFinHat_eq {q : ℕ} (hq : 1 ≤ q) (ρ : ℝ) (L : ℕ) [NeZero (q ^ L)] (ξ : ZMod (q ^ L)) :
    piFinHat q ρ L ξ = ∑ y : ZMod (q ^ L), (piFinTilted q ρ L y : ℂ) * eChar (q ^ L) (ξ * y) := by
  unfold piFinHat
  rw [dite_eq_left hq]

lemma tailSliceHat_eq {q : ℕ} (hq : 1 ≤ q) (ρ : ℝ) (p : ℕ) (C : ℝ) (n A : ℕ) [NeZero (q ^ n)]
    (ξ : ZMod (q ^ n)) :
    tailSliceHat q ρ p C n A ξ =
      ∑ y : ZMod (q ^ n), (tailProbSliceW q ρ p C n A y : ℂ) * eChar (q ^ n) (ξ * y) := by
  unfold tailSliceHat
  rw [dite_eq_left hq]

lemma ringHat_ringDensityQ {q : ℕ} (hq : 1 ≤ q) (ρ : ℝ) (L : ℕ) (ξ : ZMod (q ^ L)) :
    ringHat q L (ringDensityQ q ρ L) ξ = piFinHat q ρ L ξ := by
  have : NeZero (q ^ L) := neZero_pow_of_one_le hq L
  rw [ringHat_eq hq L, piFinHat_eq hq ρ L]
  have hqL : (q : ℂ) ^ L ≠ 0 := pow_ne_zero L (Nat.cast_ne_zero.mpr (by omega))
  have hpull : ∑ y : ZMod (q ^ L), (ringDensityQ q ρ L y : ℂ) * eChar (q ^ L) (ξ * y) =
      (q : ℂ) ^ L * ∑ y : ZMod (q ^ L), (piFinTilted q ρ L y : ℂ) * eChar (q ^ L) (ξ * y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold ringDensityQ
    push_cast
    ring
  rw [hpull, ← mul_assoc, inv_mul_cancel₀ hqL, one_mul]

lemma ringHat_comp_castZModPow {q n₁ n₂ : ℕ} (h : n₁ = n₂)
    (D : ZMod (q ^ n₂) → ℝ) (ξ : ZMod (q ^ n₁)) :
    ringHat q n₁ (fun y => D (castZModPow h y)) ξ = ringHat q n₂ D (castZModPow h ξ) := by
  subst h
  simp

/-- Multi-step character reduction `eChar (q^(j+p)) (q^p * x) = eChar (q^j) (projZMod x)`. -/
lemma eChar_mul_q_pow {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    ∀ (p : ℕ) (x : ZMod (q ^ (j + p))),
      eChar (q ^ (j + p)) ((q : ZMod (q ^ (j + p))) ^ p * x) =
        eChar (q ^ j) (projZMod q (j + p) j (Nat.le_add_right j p) x)
  | 0, x => by
    simp [projZMod_self]
  | p + 1, x => by
    have : NeZero q := neZero_of_one_le hq
    have : NeZero (q ^ (j + p)) := neZero_pow_of_one_le hq (j + p)
    have : NeZero (q ^ (j + p + 1)) := neZero_pow_of_one_le hq (j + p + 1)
    have hmul : (q : ZMod (q ^ (j + p + 1))) ^ (p + 1) * x =
        (q : ZMod (q ^ (j + p + 1))) * ((q : ZMod (q ^ (j + p + 1))) ^ p * x) := by
      rw [pow_succ (q : ZMod (q ^ (j + p + 1))) p]; ring
    change eChar (q ^ (j + p + 1)) ((q : ZMod (q ^ (j + p + 1))) ^ (p + 1) * x) =
      eChar (q ^ j) (projZMod q (j + p + 1) j (Nat.le_add_right j (p + 1)) x)
    rw [hmul, eChar_mul_q]
    have hcast : ZMod.castHom (pow_dvd_pow q (Nat.le_succ (j + p))) (ZMod (q ^ (j + p)))
        ((q : ZMod (q ^ (j + p + 1))) ^ p * x) =
        (q : ZMod (q ^ (j + p))) ^ p * projZMod q (j + p + 1) (j + p) (Nat.le_succ _) x := by
      rw [map_mul, map_pow, map_natCast]
      rfl
    rw [hcast, eChar_mul_q_pow hq j p, projZMod_comp]

/-- General finite-family DFT convolution identity on `ZMod (q^(j + p))`. -/
lemma ringHat_familyTransportZMod {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (ρ : ℝ)
    (s : Finset (List ℕ)) (p j : ℕ) (hlen : ∀ v ∈ s, v.length = p)
    (g : ZMod (q ^ j) → ℝ) (ξ : ZMod (q ^ (j + p))) :
    ringHat q (j + p) (familyTransportZMod q ρ s p j g) ξ =
      ∑ v ∈ s, (wordProbQ ρ v : ℂ) * eChar (q ^ (j + p)) (ξ * wordEvalZMod q (j + p) v) *
        ringHat q j g (projZMod q (j + p) j (Nat.le_add_right j p) ξ *
          (inv2Mod q j) ^ wordGapSum v) := by
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ j) := neZero_pow_of_one_le (by omega) j
  have : NeZero (q ^ (j + p)) := neZero_pow_of_one_le (by omega) (j + p)
  have hqj_ne : (q : ℂ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.mpr (by omega))
  have hqp_ne : (q : ℂ) ^ p ≠ 0 := pow_ne_zero p (Nat.cast_ne_zero.mpr (by omega))
  rw [ringHat_eq (by omega) (j + p)]
  have hexpand :
      ∑ y : ZMod (q ^ (j + p)), (familyTransportZMod q ρ s p j g y : ℂ) * eChar (q ^ (j + p)) (ξ * y) =
        ∑ v ∈ s, (q : ℂ) ^ p * (wordProbQ ρ v : ℂ) *
          ∑ y : ZMod (q ^ (j + p)),
            ((Option.elim' (0 : ℝ) g (if hv : v.length = p then
              wordStepZMod q v j (castZModPow (by rw [hv]) y) else none) : ℝ) : ℂ) *
              eChar (q ^ (j + p)) (ξ * y) := by
    have h1 : ∀ y : ZMod (q ^ (j + p)),
        (familyTransportZMod q ρ s p j g y : ℂ) * eChar (q ^ (j + p)) (ξ * y) =
          ∑ v ∈ s, (q : ℂ) ^ p * (wordProbQ ρ v : ℂ) *
            (((Option.elim' (0 : ℝ) g (if hv : v.length = p then
              wordStepZMod q v j (castZModPow (by rw [hv]) y) else none) : ℝ) : ℂ) *
              eChar (q ^ (j + p)) (ξ * y)) := by
      intro y
      unfold familyTransportZMod
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvp : v.length = p := hlen v hv
      simp only [hvp, ↓reduceDIte]
      unfold wordTransportZMod
      have hpow_v : (q : ℝ) ^ v.length = (q : ℝ) ^ p := by rw [hvp]
      rw [hpow_v]
      push_cast
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum]
  rw [hexpand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvp : v.length = p := hlen v hv
  -- Evaluate the inner `∑ y` via `wordStepZMod_eq_some_iff`.
  let yOf : ZMod (q ^ j) → ZMod (q ^ (j + p)) := fun z =>
    wordEvalZMod q (j + p) v +
      (q : ZMod (q ^ (j + p))) ^ p * (inv2Mod q (j + p)) ^ wordGapSum v *
        (z.val : ZMod (q ^ (j + p)))
  have hiff : ∀ (y : ZMod (q ^ (j + p))) (z : ZMod (q ^ j)),
      wordStepZMod q v j (castZModPow (by rw [hvp]) y) = some z ↔ y = yOf z := by
    intro y z
    have h0 := wordStepZMod_eq_some_iff hq hq3 v j (castZModPow (by rw [hvp]) y) z
    rw [h0]
    subst hvp
    simp only [castZModPow_rfl, yOf]
  have hinner :
      ∑ y : ZMod (q ^ (j + p)),
          ((Option.elim' (0 : ℝ) g (if hv' : v.length = p then
            wordStepZMod q v j (castZModPow (by rw [hv']) y) else none) : ℝ) : ℂ) *
            eChar (q ^ (j + p)) (ξ * y) =
        ∑ z : ZMod (q ^ j), (g z : ℂ) * eChar (q ^ (j + p)) (ξ * yOf z) := by
    have hpt : ∀ y : ZMod (q ^ (j + p)),
        ((Option.elim' (0 : ℝ) g (if hv' : v.length = p then
          wordStepZMod q v j (castZModPow (by rw [hv']) y) else none) : ℝ) : ℂ) *
          eChar (q ^ (j + p)) (ξ * y) =
        ∑ z : ZMod (q ^ j), if y = yOf z then (g z : ℂ) * eChar (q ^ (j + p)) (ξ * yOf z) else 0 := by
      intro y
      simp only [hvp, ↓reduceDIte]
      cases hs : wordStepZMod q v j (castZModPow (by rw [hvp]) y) with
      | none =>
        simp only [Option.elim'_none, Complex.ofReal_zero, zero_mul]
        symm
        refine Finset.sum_eq_zero fun z _ => ?_
        have hne : y ≠ yOf z := fun heq => by
          have := (hiff y z).mpr heq
          rw [hs] at this; simp at this
        simp [hne]
      | some z₀ =>
        simp only [Option.elim'_some]
        have hy_eq : y = yOf z₀ := (hiff y z₀).mp hs
        have huniq : ∀ z : ZMod (q ^ j), y = yOf z ↔ z = z₀ := fun z => by
          rw [← hiff y z, hs, Option.some.injEq, eq_comm]
        simp_rw [huniq]
        rw [Finset.sum_ite_eq' Finset.univ z₀]
        simp [hy_eq]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ (yOf z)]
    simp
  rw [hinner]
  have hechar_split : ∀ z : ZMod (q ^ j),
      eChar (q ^ (j + p)) (ξ * yOf z) =
        eChar (q ^ (j + p)) (ξ * wordEvalZMod q (j + p) v) *
          eChar (q ^ j) ((projZMod q (j + p) j (Nat.le_add_right j p) ξ *
            (inv2Mod q j) ^ wordGapSum v) * z) := by
    intro z
    dsimp only [yOf]
    have hmul : ξ * (wordEvalZMod q (j + p) v +
        (q : ZMod (q ^ (j + p))) ^ p * (inv2Mod q (j + p)) ^ wordGapSum v *
          (z.val : ZMod (q ^ (j + p)))) =
        ξ * wordEvalZMod q (j + p) v +
          (q : ZMod (q ^ (j + p))) ^ p *
            (ξ * (inv2Mod q (j + p)) ^ wordGapSum v * (z.val : ZMod (q ^ (j + p)))) := by ring
    rw [hmul, eChar_add, eChar_mul_q_pow (by omega) j p]
    congr 2
    simp only [map_mul, map_pow, map_natCast, projZMod_inv2Mod hq (Nat.le_add_right j p),
      ZMod.natCast_zmod_val]
  simp_rw [hechar_split]
  have hsum_z :
      (∑ z : ZMod (q ^ j),
          (g z : ℂ) * (eChar (q ^ (j + p)) (ξ * wordEvalZMod q (j + p) v) *
            eChar (q ^ j) ((projZMod q (j + p) j (Nat.le_add_right j p) ξ *
              (inv2Mod q j) ^ wordGapSum v) * z))) =
        eChar (q ^ (j + p)) (ξ * wordEvalZMod q (j + p) v) *
          ∑ z : ZMod (q ^ j),
            (g z : ℂ) * eChar (q ^ j) ((projZMod q (j + p) j (Nat.le_add_right j p) ξ *
              (inv2Mod q j) ^ wordGapSum v) * z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hsum_z, ringHat_eq (by omega) j, pow_add]
  field_simp [hqj_ne, hqp_ne]

/-- **Pillar `T1` Part 3 (`ringHat_goodDensityZMod`):**
Exact Slice-DFT convolution factorization on `ZMod (q^n)`:
`ringHat q n (goodDensityZMod ...) ξ = ∑ A ∈ ballotSumBand, tailSliceHat ... A ξ * piFinHat q ρ j (proj ξ * inv2Mod^A)`. -/
theorem ringHat_goodDensityZMod {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (ρ : ℝ)
    {p j n : ℕ} (hpn : p + j = n) (C : ℝ) (ξ : ZMod (q ^ n)) :
    ringHat q n (goodDensityZMod q ρ p j n hpn C) ξ =
      ∑ A ∈ ballotSumBand ρ p C n,
        tailSliceHat q ρ p C n A ξ *
          piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ A) := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
  have hnj : n = j + p := by omega
  have h1 : ringHat q n (goodDensityZMod q ρ p j n hpn C) ξ =
      ringHat q (j + p)
        (familyTransportZMod q ρ (ballotTailQ ρ p C n) p j (ringDensityQ q ρ j))
        (castZModPow hnj ξ) :=
    ringHat_comp_castZModPow hnj _ ξ
  rw [h1, ringHat_familyTransportZMod hq hq3 ρ (ballotTailQ ρ p C n) p j
    (fun _ hv => ballotTailQ_len hv) (ringDensityQ q ρ j) (castZModPow hnj ξ)]
  have hproj_cast :
      projZMod q (j + p) j (Nat.le_add_right j p) (castZModPow hnj ξ) =
        projZMod q n j (by omega) ξ :=
    projZMod_castZModPow hnj (Nat.le_add_right j p) ξ
  have hval_echar : ∀ v : List ℕ,
      eChar (q ^ (j + p)) (castZModPow hnj ξ * wordEvalZMod q (j + p) v) =
        eChar (q ^ n) (ξ * wordEvalZMod q n v) := by
    intro v
    have hrew : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (a : ZMod (q ^ m₁)),
        eChar (q ^ m₂) (castZModPow hm a * wordEvalZMod q m₂ v) =
          eChar (q ^ m₁) (a * wordEvalZMod q m₁ v) := by
      intro m₁ m₂ hm a; subst hm; simp
    exact hrew n (j + p) hnj ξ
  have hstep1 :
      (∑ v ∈ ballotTailQ ρ p C n,
          (wordProbQ ρ v : ℂ) * eChar (q ^ (j + p)) (castZModPow hnj ξ * wordEvalZMod q (j + p) v) *
            ringHat q j (ringDensityQ q ρ j)
              (projZMod q (j + p) j (Nat.le_add_right j p) (castZModPow hnj ξ) *
                (inv2Mod q j) ^ wordGapSum v)) =
      ∑ v ∈ ballotTailQ ρ p C n,
          (wordProbQ ρ v : ℂ) * eChar (q ^ n) (ξ * wordEvalZMod q n v) *
            piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ wordGapSum v) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hval_echar v, hproj_cast, ringHat_ringDensityQ (by omega) ρ j]
  rw [hstep1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := wordGapSum) (t := ballotSumBand ρ p C n)
    (fun v hv => wordGapSum_mem_ballotSumBand hv)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [tailSliceHat_eq (by omega) ρ p C n A ξ]
  have hslice_eq :
      ∑ y : ZMod (q ^ n), (tailProbSliceW q ρ p C n A y : ℂ) * eChar (q ^ n) (ξ * y) =
        ∑ v ∈ (ballotTailQ ρ p C n).filter (fun v => wordGapSum v = A),
          (wordProbQ ρ v : ℂ) * eChar (q ^ n) (ξ * wordEvalZMod q n v) := by
    unfold tailProbSliceW
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hA : wordGapSum v = A
    · rw [ite_eq_left hA]
      have hterm : ∀ y : ZMod (q ^ n),
          ((if wordGapSum v = A ∧ wordEvalZMod q n v = y then wordProbQ ρ v else 0 : ℝ) : ℂ) *
            eChar (q ^ n) (ξ * y) =
          if wordEvalZMod q n v = y then (wordProbQ ρ v : ℂ) * eChar (q ^ n) (ξ * y) else 0 := by
        intro y; split_ifs <;> simp_all
      simp_rw [hterm]
      rw [Finset.sum_ite_eq Finset.univ (wordEvalZMod q n v)]
      simp
    · rw [ite_eq_right hA]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hA]
  rw [hslice_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [(Finset.mem_filter.mp hv).2]

/-! ## Pillar `T2` — `BiasedQuasipolyFourierDecayQ + TailCollisionL2Q → L1MixingQ` & KL Corollary -/

/-- **Interface 1 (`BiasedQuasipolyFourierDecayQ`):**
Uniform quasi-polynomial Fourier decay on primitive modes `¬ q ∣ ξ.val` of `ZMod (q^L)`
(matched 1-to-1 to Tier-2 kernel-audited `Wave 252`). -/
structure BiasedQuasipolyFourierDecayQ (q : ℕ) (ρ : ℝ) where
  C_F : ℝ
  C_F_pos : 0 < C_F
  c_F : ℝ
  c_F_pos : 0 < c_F
  decay : ∀ (L : ℕ), 1 ≤ L → ∀ (ξ : ZMod (q ^ L)), ¬ q ∣ ξ.val →
    ‖piFinHat q ρ L ξ‖ ≤ C_F * Real.exp (-c_F * (Real.log (L : ℝ)) ^ 2)

/-- **Interface 2 (`TailCollisionL2Q`):**
Probability-normalized `L²` collision energy bound for the supercritical left-prefix ballot tail
`tailProbW q ρ ⌊θ * n⌋₊ C n` on `ZMod (q^n)`. -/
structure TailCollisionL2Q (q : ℕ) (ρ θ C : ℝ) where
  C_tail : ℝ
  C_tail_nonneg : 0 ≤ C_tail
  c_tail : ℝ
  c_tail_nonneg : 0 ≤ c_tail
  N0 : ℕ
  l2_le : ∀ (n : ℕ) [NeZero (q ^ n)], N0 ≤ n →
    (q : ℝ) ^ n * ∑ y : ZMod (q ^ n),
        (tailProbW q ρ (Nat.floor (θ * (n : ℝ))) C n y) ^ 2 ≤
      C_tail * Real.exp (c_tail * (Real.log (n : ℝ)) ^ 2)

/-! ### Exact Discrete Parseval & Conditional-Expectation Fourier Projection on `ZMod (q^n)` -/

/-- Exact unnormalized discrete Parseval identity on `ZMod (q^n)`. -/
theorem parseval_unnormHat {q : ℕ} (_hq : 1 ≤ q) (n : ℕ) [NeZero (q ^ n)]
    (f : ZMod (q ^ n) → ℝ) :
    ∑ ξ : ZMod (q ^ n), ‖∑ y : ZMod (q ^ n), (f y : ℂ) * eChar (q ^ n) (ξ * y)‖ ^ 2 =
      (q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (f y) ^ 2 := by
  symm
  have hC : (((q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (f y) ^ 2 : ℝ) : ℂ) =
      ((∑ ξ : ZMod (q ^ n), ‖∑ y : ZMod (q ^ n), (f y : ℂ) * eChar (q ^ n) (ξ * y)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ ξ : ZMod (q ^ n),
        (‖∑ y : ZMod (q ^ n), (f y : ℂ) * eChar (q ^ n) (ξ * y)‖ : ℂ) ^ 2 =
          (∑ y : ZMod (q ^ n), (f y : ℂ) * eChar (q ^ n) (ξ * y)) *
            starRingEnd ℂ (∑ y : ZMod (q ^ n), (f y : ℂ) * eChar (q ^ n) (ξ * y)) := fun ξ =>
      (Complex.mul_conj' _).symm
    simp_rw [hnorm, map_sum, map_mul, Complex.conj_ofReal, star_eChar]
    calc
      (q : ℂ) ^ n * ∑ y : ZMod (q ^ n), (f y : ℂ) ^ 2
        = ∑ y : ZMod (q ^ n), ∑ z : ZMod (q ^ n),
            (f y : ℂ) * (f z : ℂ) * (if y - z = 0 then ((q ^ n : ℕ) : ℂ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hinner : ∑ z : ZMod (q ^ n),
              (f y : ℂ) * (f z : ℂ) * (if y - z = 0 then ((q ^ n : ℕ) : ℂ) else 0) =
              (f y : ℂ) * (f y : ℂ) * ((q ^ n : ℕ) : ℂ) := by
            rw [Finset.sum_eq_single y]
            · simp
            · intro z _ hzy
              rw [ite_eq_right (sub_ne_zero.mpr hzy.symm), mul_zero]
            · intro hy; exact absurd (Finset.mem_univ y) hy
          rw [hinner]
          push_cast
          ring
      _ = ∑ y : ZMod (q ^ n), ∑ z : ZMod (q ^ n),
            (f y : ℂ) * (f z : ℂ) * ∑ ξ : ZMod (q ^ n), eChar (q ^ n) ((y - z) * ξ) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          rw [sum_eChar_mul (y - z)]
      _ = ∑ ξ : ZMod (q ^ n),
            (∑ y : ZMod (q ^ n), (f y : ℂ) * eChar (q ^ n) (ξ * y)) *
            (∑ z : ZMod (q ^ n), (f z : ℂ) * eChar (q ^ n) (-(ξ * z))) := by
          have hrhs : ∀ ξ : ZMod (q ^ n),
              (∑ y : ZMod (q ^ n), (f y : ℂ) * eChar (q ^ n) (ξ * y)) *
              (∑ z : ZMod (q ^ n), (f z : ℂ) * eChar (q ^ n) (-(ξ * z))) =
              ∑ y : ZMod (q ^ n), ∑ z : ZMod (q ^ n),
                (f y : ℂ) * (f z : ℂ) * eChar (q ^ n) ((y - z) * ξ) := by
            intro ξ
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hec : eChar (q ^ n) ((y - z) * ξ) =
                eChar (q ^ n) (ξ * y) * eChar (q ^ n) (-(ξ * z)) := by
              rw [← eChar_add]; congr 1; ring
            rw [hec]; ring
          simp_rw [hrhs]
          conv_lhs =>
            arg 2; ext y
            arg 2; ext z
            rw [Finset.mul_sum]
          conv_lhs =>
            arg 2; ext y
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
  exact Complex.ofReal_injective hC

/-- Exact normalized discrete Parseval identity for `ringHat` on `ZMod (q^n)`. -/
theorem parseval_ringHat {q : ℕ} [NeZero q] (hq : 1 ≤ q) (n : ℕ) (h : ZMod (q ^ n) → ℝ) :
    ringMeanQ q n (fun y => (h y) ^ 2) = ∑ ξ : ZMod (q ^ n), ‖ringHat q n h ξ‖ ^ 2 := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le hq n
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hterm : ∀ ξ : ZMod (q ^ n),
      ‖ringHat q n h ξ‖ ^ 2 =
        (((q : ℝ) ^ n) ^ 2)⁻¹ * ‖∑ y : ZMod (q ^ n), (h y : ℂ) * eChar (q ^ n) (ξ * y)‖ ^ 2 := by
    intro ξ
    rw [ringHat_eq hq n, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow, inv_pow]
  simp_rw [hterm]
  rw [← Finset.mul_sum, parseval_unnormHat hq n h]
  unfold ringMeanQ
  field_simp [hqn_pos.ne']

/-- Cauchy–Schwarz `L¹ ≤ L²` bound for `ringMeanQ`. -/
lemma ringMeanQ_abs_le_sqrt_sq {q : ℕ} [NeZero q] (hq : 1 ≤ q) (n : ℕ) (h : ZMod (q ^ n) → ℝ) :
    ringMeanQ q n (fun y => |h y|) ≤ Real.sqrt (ringMeanQ q n (fun y => (h y) ^ 2)) := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le hq n
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hnn : 0 ≤ ringMeanQ q n (fun y => |h y|) := by
    unfold ringMeanQ
    exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hqn_pos.le
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (q ^ n)))
    (fun _ => (1 : ℝ)) (fun y => |h y|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  unfold ringMeanQ
  rw [div_pow, div_le_div_iff₀ (pow_pos hqn_pos 2) hqn_pos]
  have hcast : ((q ^ n : ℕ) : ℝ) = (q : ℝ) ^ n := by push_cast; rfl
  rw [hcast] at hcs
  nlinarith

lemma projZMod_zadic_compat {q : ℕ} (x : ZAdic q) {m n : ℕ} (hmn : m ≤ n) :
    projZMod q n m hmn (x.1 n) = x.1 m := by
  induction hmn with
  | refl => exact projZMod_self (x.1 m)
  | @step k hmk ih =>
    have h1 : projZMod q (k + 1) m (Nat.le_succ_of_le hmk) (x.1 (k + 1)) =
        projZMod q k m hmk (projZMod q (k + 1) k (Nat.le_succ k) (x.1 (k + 1))) :=
      (projZMod_comp hmk (Nat.le_succ k) (x.1 (k + 1))).symm
    rw [h1, show projZMod q (k + 1) k (Nat.le_succ k) (x.1 (k + 1)) = x.1 k from x.compat k, ih]

/-- Exact multi-level projective consistency of `piFinTilted`. -/
theorem piFinTilted_consistent_le {q : ℕ} [NeZero q] (hq : 1 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m n : ℕ} (hmn : m ≤ n) (a : ZMod (q ^ m)) :
    ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = a),
        piFinTilted q ρ n y = piFinTilted q ρ m a := by
  have := isProbabilityMeasure_piInfTilted q hρ0 hρ1
  have : NeZero (q ^ n) := neZero_pow_of_one_le hq n
  unfold piFinTilted
  rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top (piInfTilted q ρ) _)]
  congr 1
  set s := Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = a)
  have hunion : cylinder q m a = ⋃ y ∈ s, cylinder q n y := by
    ext x
    simp only [ZAdic.mem_cylinder, Set.mem_iUnion, s, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨x.1 n, ?_, rfl⟩
      rw [projZMod_zadic_compat x hmn, hx]
    · rintro ⟨y, hy, hxy⟩
      rw [← projZMod_zadic_compat x hmn, hxy, hy]
  rw [hunion, measure_biUnion_finset]
  · intro y₁ _ y₂ _ hne
    change Disjoint (cylinder q n y₁) (cylinder q n y₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  · intro y _
    exact measurableSet_cylinder q n y

lemma piFinHat_mul_q {q : ℕ} (hq : 1 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (r : ℕ) (b : ZMod (q ^ (r + 1))) :
    piFinHat q ρ (r + 1) ((q : ZMod (q ^ (r + 1))) * b) =
      piFinHat q ρ r (projZMod q (r + 1) r (Nat.le_succ r) b) := by
  have : NeZero q := neZero_of_one_le hq
  have : NeZero (q ^ r) := neZero_pow_of_one_le hq r
  have : NeZero (q ^ (r + 1)) := neZero_pow_of_one_le hq (r + 1)
  rw [piFinHat_eq hq ρ (r + 1), piFinHat_eq hq ρ r]
  have hterm : ∀ y : ZMod (q ^ (r + 1)),
      eChar (q ^ (r + 1)) (((q : ZMod (q ^ (r + 1))) * b) * y) =
        eChar (q ^ r) (projZMod q (r + 1) r (Nat.le_succ r) b *
          projZMod q (r + 1) r (Nat.le_succ r) y) := by
    intro y
    rw [mul_assoc, eChar_mul_q (b * y), map_mul]
    rfl
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := projZMod q (r + 1) r (Nat.le_succ r))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hcongr : ∑ y ∈ Finset.univ.filter (fun y => projZMod q (r + 1) r (Nat.le_succ r) y = z),
      (piFinTilted q ρ (r + 1) y : ℂ) *
        eChar (q ^ r) (projZMod q (r + 1) r (Nat.le_succ r) b *
          projZMod q (r + 1) r (Nat.le_succ r) y) =
      (∑ y ∈ Finset.univ.filter (fun y => projZMod q (r + 1) r (Nat.le_succ r) y = z),
        (piFinTilted q ρ (r + 1) y : ℂ)) *
        eChar (q ^ r) (projZMod q (r + 1) r (Nat.le_succ r) b * z) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.mp hy).2]
  rw [hcongr, ← Complex.ofReal_sum, piFinTilted_consistent_le hq hρ0 hρ1 (Nat.le_succ r) z]

lemma piFinHat_mul_q_pow {q : ℕ} (hq : 1 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) :
    ∀ (v : ℕ) (b : ZMod (q ^ (L + v))),
      piFinHat q ρ (L + v) ((q : ZMod (q ^ (L + v))) ^ v * b) =
        piFinHat q ρ L (projZMod q (L + v) L (Nat.le_add_right L v) b)
  | 0, b => by simp [projZMod_self]
  | v + 1, b => by
    have hmul : (q : ZMod (q ^ (L + v + 1))) ^ (v + 1) * b =
        (q : ZMod (q ^ (L + v + 1))) * ((q : ZMod (q ^ (L + v + 1))) ^ v * b) := by
      rw [pow_succ (q : ZMod (q ^ (L + v + 1))) v]; ring
    change piFinHat q ρ (L + v + 1) ((q : ZMod (q ^ (L + v + 1))) ^ (v + 1) * b) =
      piFinHat q ρ L (projZMod q (L + v + 1) L (Nat.le_add_right L (v + 1)) b)
    rw [hmul, piFinHat_mul_q hq hρ0 hρ1 (L + v)]
    have hcast : projZMod q (L + v + 1) (L + v) (Nat.le_succ (L + v))
        ((q : ZMod (q ^ (L + v + 1))) ^ v * b) =
        (q : ZMod (q ^ (L + v))) ^ v * projZMod q (L + v + 1) (L + v) (Nat.le_succ (L + v)) b := by
      rw [map_mul, map_pow, map_natCast]
    rw [hcast, piFinHat_mul_q_pow hq hρ0 hρ1 L v, projZMod_comp]

lemma piFinHat_castZModPow {q L₁ L₂ : ℕ} (h : L₁ = L₂) (ρ : ℝ) (ξ : ZMod (q ^ L₁)) :
    piFinHat q ρ L₁ ξ = piFinHat q ρ L₂ (castZModPow h ξ) := by
  subst h; simp

/-- Explicit parameterization of the `projZMod q n m` fiber above `a : ZMod (q^m)` by
`k : ZMod (q^(n - m))`: `fiberLift q n m a k = a.val + q^m * k.val mod q^n`. -/
def fiberLift (q n m : ℕ) (a : ZMod (q ^ m)) (k : ZMod (q ^ (n - m))) : ZMod (q ^ n) :=
  (a.val : ZMod (q ^ n)) + (q : ZMod (q ^ n)) ^ m * (k.val : ZMod (q ^ n))

lemma sum_projZMod_fiber {q n m : ℕ} (hq : 1 ≤ q) (hmn : m ≤ n) [NeZero (q ^ n)]
    [NeZero (q ^ (n - m))] {α : Type*} [AddCommMonoid α]
    (a : ZMod (q ^ m)) (F : ZMod (q ^ n) → α) :
    ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = a), F y =
      ∑ k : ZMod (q ^ (n - m)), F (fiberLift q n m a k) := by
  have : NeZero (q ^ m) := neZero_pow_of_one_le hq m
  have hqm_pos : 0 < q ^ m := Nat.pow_pos (by omega)
  have hpow_split : q ^ m * q ^ (n - m) = q ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  have hlift_lt : ∀ k : ZMod (q ^ (n - m)), a.val + q ^ m * k.val < q ^ n := by
    intro k
    have ha : a.val < q ^ m := a.val_lt
    have hk : k.val < q ^ (n - m) := k.val_lt
    have h1 : q ^ m * (k.val + 1) ≤ q ^ m * q ^ (n - m) := Nat.mul_le_mul_left _ hk
    have h2 : q ^ m * k.val + q ^ m ≤ q ^ n := by rw [← hpow_split]; linarith
    omega
  have hlift_val : ∀ k : ZMod (q ^ (n - m)), (fiberLift q n m a k).val = a.val + q ^ m * k.val := by
    intro k
    have hcast : fiberLift q n m a k = ((a.val + q ^ m * k.val : ℕ) : ZMod (q ^ n)) := by
      unfold fiberLift; push_cast; rfl
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlift_lt k)]
  refine Finset.sum_bij'
    (fun y _ => ((y.val / q ^ m : ℕ) : ZMod (q ^ (n - m))))
    (fun k _ => fiberLift q n m a k)
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold fiberLift
    simp only [map_add, map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val]
    have hzero : (q : ZMod (q ^ m)) ^ m = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hzero, zero_mul, add_zero]
  · intro y hy
    have hpy : projZMod q n m hmn y = a := (Finset.mem_filter.mp hy).2
    have haval : a.val = y.val % q ^ m := by rw [← hpy, val_projZMod hq hmn]
    have hdiv_lt : y.val / q ^ m < q ^ (n - m) := by
      have hy_lt : y.val < q ^ m * q ^ (n - m) := by rw [hpow_split]; exact y.val_lt
      exact (Nat.div_lt_iff_lt_mul hqm_pos).mpr (by linarith)
    have hqval : (((y.val / q ^ m : ℕ) : ZMod (q ^ (n - m))).val) = y.val / q ^ m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    apply ZMod.val_injective
    rw [hlift_val, hqval, haval]
    have hdm := Nat.div_add_mod y.val (q ^ m)
    omega
  · intro k _
    rw [hlift_val, add_comm, Nat.mul_add_div hqm_pos, Nat.div_eq_of_lt a.val_lt, add_zero,
      ZMod.natCast_zmod_val]
  · intro y hy
    have hpy : projZMod q n m hmn y = a := (Finset.mem_filter.mp hy).2
    have haval : a.val = y.val % q ^ m := by rw [← hpy, val_projZMod hq hmn]
    have hdiv_lt : y.val / q ^ m < q ^ (n - m) := by
      have hy_lt : y.val < q ^ m * q ^ (n - m) := by rw [hpow_split]; exact y.val_lt
      exact (Nat.div_lt_iff_lt_mul hqm_pos).mpr (by linarith)
    have hqval : (((y.val / q ^ m : ℕ) : ZMod (q ^ (n - m))).val) = y.val / q ^ m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    congr 1
    apply ZMod.val_injective
    rw [hlift_val, hqval, haval]
    have hdm := Nat.div_add_mod y.val (q ^ m)
    omega

lemma ringMeanQ_comp_proj {q n m : ℕ} [NeZero q] (hq : 1 ≤ q) (hmn : m ≤ n)
    (g : ZMod (q ^ m) → ℝ) :
    ringMeanQ q n (fun y => g (projZMod q n m hmn y)) = ringMeanQ q m g := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le hq n
  have : NeZero (q ^ m) := neZero_pow_of_one_le hq m
  have : NeZero (q ^ (n - m)) := neZero_pow_of_one_le hq (n - m)
  unfold ringMeanQ
  rw [← Finset.sum_fiberwise_of_maps_to (g := projZMod q n m hmn) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ a : ZMod (q ^ m),
      ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = a),
          g (projZMod q n m hmn y) = (q : ℝ) ^ (n - m) * g a := by
    intro a
    have hcongr : ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = a),
        g (projZMod q n m hmn y) =
        ∑ _y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = a), g a :=
      Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
    rw [hcongr, sum_projZMod_fiber hq hmn a (fun _ => g a), Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    push_cast
    rfl
  simp_rw [hfib]
  rw [← Finset.mul_sum]
  have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (n - m) * (q : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  have hqnm : (q : ℝ) ^ (n - m) ≠ 0 := by positivity
  have hqm : (q : ℝ) ^ m ≠ 0 := by positivity
  rw [hpow]
  field_simp [hqnm, hqm]

/-- Conditional expectation `E_m[h]` of `h : ZMod (q^n) → ℝ` with respect to `projZMod q n m`. -/
def condExpZMod (q n m : ℕ) (hmn : m ≤ n) (h : ZMod (q ^ n) → ℝ) (y : ZMod (q ^ n)) : ℝ :=
  if hq : 1 ≤ q then
    letI : NeZero (q ^ n) := neZero_pow_of_one_le hq n
    ((q : ℝ) ^ (n - m))⁻¹ *
      ∑ y' ∈ Finset.univ.filter (fun y' : ZMod (q ^ n) =>
        projZMod q n m hmn y' = projZMod q n m hmn y), h y'
  else 0

lemma condExpZMod_eq {q n m : ℕ} (hq : 1 ≤ q) (hmn : m ≤ n) [NeZero (q ^ n)]
    (h : ZMod (q ^ n) → ℝ) (y : ZMod (q ^ n)) :
    condExpZMod q n m hmn h y =
      ((q : ℝ) ^ (n - m))⁻¹ *
        ∑ y' ∈ Finset.univ.filter (fun y' : ZMod (q ^ n) =>
          projZMod q n m hmn y' = projZMod q n m hmn y), h y' := by
  unfold condExpZMod
  rw [dite_eq_left hq]

lemma condExpZMod_ringDensityQ {q n m : ℕ} (hq : 1 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hmn : m ≤ n) (y : ZMod (q ^ n)) :
    condExpZMod q n m hmn (ringDensityQ q ρ n) y =
      ringDensityQ q ρ m (projZMod q n m hmn y) := by
  have : NeZero q := neZero_of_one_le hq
  have : NeZero (q ^ n) := neZero_pow_of_one_le hq n
  rw [condExpZMod_eq hq hmn]
  unfold ringDensityQ
  rw [← Finset.mul_sum, piFinTilted_consistent_le hq hρ0 hρ1 hmn (projZMod q n m hmn y)]
  have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (n - m) * (q : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  have hqnm : (q : ℝ) ^ (n - m) ≠ 0 := by positivity
  rw [hpow]
  field_simp [hqnm]

lemma ringMeanQ_abs_condExpZMod_le {q n m : ℕ} [NeZero q] (hq : 1 ≤ q) (hmn : m ≤ n)
    (h : ZMod (q ^ n) → ℝ) :
    ringMeanQ q n (fun y => |condExpZMod q n m hmn h y|) ≤ ringMeanQ q n (fun y => |h y|) := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le hq n
  have : NeZero (q ^ m) := neZero_pow_of_one_le hq m
  have : NeZero (q ^ (n - m)) := neZero_pow_of_one_le hq (n - m)
  have hqnm_pos : (0 : ℝ) < (q : ℝ) ^ (n - m) := by positivity
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  unfold ringMeanQ
  refine div_le_div_of_nonneg_right ?_ hqn_pos.le
  rw [← Finset.sum_fiberwise_of_maps_to (g := projZMod q n m hmn) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  conv_rhs =>
    rw [← Finset.sum_fiberwise_of_maps_to (g := projZMod q n m hmn) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun a _ => ?_
  have hconst : ∀ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = a),
      |condExpZMod q n m hmn h y| ≤
        ((q : ℝ) ^ (n - m))⁻¹ *
          ∑ y' ∈ Finset.univ.filter (fun y' : ZMod (q ^ n) => projZMod q n m hmn y' = a), |h y'| := by
    intro y hy
    have hpy : projZMod q n m hmn y = a := (Finset.mem_filter.mp hy).2
    rw [condExpZMod_eq hq hmn, hpy, abs_mul, abs_of_pos (inv_pos.mpr hqnm_pos)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hqnm_pos.le)
  calc
    ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = a),
        |condExpZMod q n m hmn h y|
      ≤ ∑ _y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = a),
          (((q : ℝ) ^ (n - m))⁻¹ *
            ∑ y' ∈ Finset.univ.filter (fun y' : ZMod (q ^ n) => projZMod q n m hmn y' = a), |h y'|) :=
        Finset.sum_le_sum hconst
    _ = ((q : ℝ) ^ (n - m)) *
          (((q : ℝ) ^ (n - m))⁻¹ *
            ∑ y' ∈ Finset.univ.filter (fun y' : ZMod (q ^ n) => projZMod q n m hmn y' = a), |h y'|) := by
        rw [sum_projZMod_fiber hq hmn a, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        push_cast; rfl
    _ = ∑ y' ∈ Finset.univ.filter (fun y' : ZMod (q ^ n) => projZMod q n m hmn y' = a), |h y'| := by
        rw [← mul_assoc, mul_inv_cancel₀ hqnm_pos.ne', one_mul]

/-- Exact Fourier projection of conditional expectation: modes with `q^(n - m) ∣ ξ.val` cancel
identically in `h - E_m[h]`, while all other modes pass through unchanged. -/
theorem ringHat_sub_condExpZMod {q n m : ℕ} (hq : 1 ≤ q) (hmn : m ≤ n)
    (h : ZMod (q ^ n) → ℝ) (ξ : ZMod (q ^ n)) :
    ringHat q n (fun y => h y - condExpZMod q n m hmn h y) ξ =
      if q ^ (n - m) ∣ ξ.val then 0 else ringHat q n h ξ := by
  have : NeZero q := neZero_of_one_le hq
  have : NeZero (q ^ n) := neZero_pow_of_one_le hq n
  have : NeZero (q ^ m) := neZero_pow_of_one_le hq m
  have : NeZero (q ^ (n - m)) := neZero_pow_of_one_le hq (n - m)
  have hsub_lin : ringHat q n (fun y => h y - condExpZMod q n m hmn h y) ξ =
      ringHat q n h ξ - ringHat q n (condExpZMod q n m hmn h) ξ := by
    rw [ringHat_eq hq n, ringHat_eq hq n, ringHat_eq hq n, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ => by push_cast; ring
  rw [hsub_lin]
  -- Compute `ringHat q n (condExpZMod q n m hmn h) ξ`.
  have hnm_add : n - m + m = n := Nat.sub_add_cancel hmn
  have hechar_lift : ∀ (a : ZMod (q ^ m)) (k : ZMod (q ^ (n - m))),
      eChar (q ^ n) (ξ * fiberLift q n m a k) =
        eChar (q ^ n) (ξ * (a.val : ZMod (q ^ n))) *
          eChar (q ^ (n - m)) (projZMod q n (n - m) (Nat.sub_le n m) ξ * k) := by
    intro a k
    unfold fiberLift
    rw [mul_add, eChar_add]
    congr 1
    have hcast : ∀ (n' : ℕ) (hn' : n - m + m = n') (x : ZMod (q ^ n')),
        eChar (q ^ n') (x * ((q : ZMod (q ^ n')) ^ m * (k.val : ZMod (q ^ n')))) =
          eChar (q ^ (n - m)) (projZMod q n' (n - m) (by omega) x * k) := by
      intro n' hn' x
      subst hn'
      have hmul : x * ((q : ZMod (q ^ (n - m + m))) ^ m * (k.val : ZMod (q ^ (n - m + m)))) =
          (q : ZMod (q ^ (n - m + m))) ^ m * (x * (k.val : ZMod (q ^ (n - m + m)))) := by ring
      rw [hmul, eChar_mul_q_pow hq (n - m) m]
      congr 1
      simp only [map_mul, map_natCast, ZMod.natCast_zmod_val]
    exact hcast n hnm_add ξ
  have hdvd_iff : projZMod q n (n - m) (Nat.sub_le n m) ξ = 0 ↔ q ^ (n - m) ∣ ξ.val := by
    constructor
    · intro h0
      have hv : (projZMod q n (n - m) (Nat.sub_le n m) ξ).val = 0 := by
        rw [h0, ZMod.val_zero]
      rw [val_projZMod hq (Nat.sub_le n m)] at hv
      exact Nat.dvd_of_mod_eq_zero hv
    · intro hdvd
      apply ZMod.val_injective
      rw [val_projZMod hq (Nat.sub_le n m), Nat.mod_eq_zero_of_dvd hdvd, ZMod.val_zero]
  have hcond_hat : ringHat q n (condExpZMod q n m hmn h) ξ =
      if q ^ (n - m) ∣ ξ.val then ringHat q n h ξ else 0 := by
    rw [ringHat_eq hq n]
    rw [← Finset.sum_fiberwise_of_maps_to (g := projZMod q n m hmn) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hfib_sum : ∀ a : ZMod (q ^ m),
        ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = a),
            (condExpZMod q n m hmn h y : ℂ) * eChar (q ^ n) (ξ * y) =
        (((q : ℂ) ^ (n - m))⁻¹ *
          ∑ y' ∈ Finset.univ.filter (fun y' : ZMod (q ^ n) => projZMod q n m hmn y' = a),
            (h y' : ℂ)) *
          (eChar (q ^ n) (ξ * (a.val : ZMod (q ^ n))) *
            if projZMod q n (n - m) (Nat.sub_le n m) ξ = 0 then ((q ^ (n - m) : ℕ) : ℂ) else 0) := by
      intro a
      have hcongr : ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = a),
          (condExpZMod q n m hmn h y : ℂ) * eChar (q ^ n) (ξ * y) =
          (((q : ℂ) ^ (n - m))⁻¹ *
            ∑ y' ∈ Finset.univ.filter (fun y' : ZMod (q ^ n) => projZMod q n m hmn y' = a),
              (h y' : ℂ)) *
            ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = a),
              eChar (q ^ n) (ξ * y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hpy : projZMod q n m hmn y = a := (Finset.mem_filter.mp hy).2
        rw [condExpZMod_eq hq hmn, hpy]
        push_cast
        rfl
      rw [hcongr, sum_projZMod_fiber hq hmn a (fun y => eChar (q ^ n) (ξ * y))]
      simp_rw [hechar_lift a]
      rw [← Finset.mul_sum, sum_eChar_mul]
    simp_rw [hfib_sum]
    by_cases hdvd : q ^ (n - m) ∣ ξ.val
    · have hp0 : projZMod q n (n - m) (Nat.sub_le n m) ξ = 0 := hdvd_iff.mpr hdvd
      rw [ite_eq_left hdvd, ringHat_eq hq n]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (g := projZMod q n m hmn) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ite_eq_left hp0]
      have hqnm_ne : (q : ℂ) ^ (n - m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      have hcancel : (((q : ℂ) ^ (n - m))⁻¹ *
          ∑ y' ∈ Finset.univ.filter (fun y' : ZMod (q ^ n) => projZMod q n m hmn y' = a),
            (h y' : ℂ)) * (eChar (q ^ n) (ξ * (a.val : ZMod (q ^ n))) * ((q ^ (n - m) : ℕ) : ℂ)) =
          (∑ y' ∈ Finset.univ.filter (fun y' : ZMod (q ^ n) => projZMod q n m hmn y' = a),
            (h y' : ℂ)) * eChar (q ^ n) (ξ * (a.val : ZMod (q ^ n))) := by
        push_cast
        field_simp [hqnm_ne]
      rw [hcancel, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y' hy' => ?_
      have hpy' : projZMod q n m hmn y' = a := (Finset.mem_filter.mp hy').2
      -- On the fiber above `a`, `eChar (q^n) (ξ * y') = eChar (q^n) (ξ * a.val)` since `q^(n-m) ∣ ξ.val`.
      have hqm_pos : 0 < q ^ m := Nat.pow_pos (by omega)
      have hpow_split : q ^ m * q ^ (n - m) = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
      have hdiv_lt : y'.val / q ^ m < q ^ (n - m) := by
        have hy_lt : y'.val < q ^ m * q ^ (n - m) := by rw [hpow_split]; exact y'.val_lt
        exact (Nat.div_lt_iff_lt_mul hqm_pos).mpr (by linarith)
      let k : ZMod (q ^ (n - m)) := ((y'.val / q ^ m : ℕ) : ZMod (q ^ (n - m)))
      have hy'_lift : y' = fiberLift q n m a k := by
        apply ZMod.val_injective
        have haval : a.val = y'.val % q ^ m := by rw [← hpy', val_projZMod hq hmn]
        have hkval : k.val = y'.val / q ^ m := by
          dsimp only [k]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
        have hlt_l : a.val + q ^ m * k.val < q ^ n := by
          have hdm := Nat.div_add_mod y'.val (q ^ m)
          rw [haval, hkval]; linarith [y'.val_lt]
        have hcast : fiberLift q n m a k = ((a.val + q ^ m * k.val : ℕ) : ZMod (q ^ n)) := by
          unfold fiberLift; push_cast; rfl
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_l, haval, hkval]
        have hdm := Nat.div_add_mod y'.val (q ^ m)
        omega
      rw [hy'_lift, hechar_lift a k, hp0, zero_mul, eChar_zero, mul_one]
    · have hp_ne : projZMod q n (n - m) (Nat.sub_le n m) ξ ≠ 0 := fun h0 => hdvd (hdvd_iff.mp h0)
      rw [ite_eq_right hdvd]
      simp [hp_ne]
  rw [hcond_hat]
  split_ifs <;> ring

/-- Primitive `q`-adic valuation reduction: for every mode `ξ : ZMod (q^n)` with
`¬ q^(n - m) ∣ ξ.val` and `p + j = n`, `p < m ≤ n`, `BiasedQuasipolyFourierDecayQ` gives a
uniform bound `C_F * exp(-c_F * (log (m - p + 1))^2)` across ALL total gap sums `A : ℕ`. -/
lemma norm_piFinHat_of_not_dvd_pow {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hF : BiasedQuasipolyFourierDecayQ q ρ)
    {p j m n : ℕ} (hpn : p + j = n) (hpm : p < m) (hmn : m ≤ n)
    (ξ : ZMod (q ^ n)) (hndvd : ¬ q ^ (n - m) ∣ ξ.val) (A : ℕ) :
    ‖piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ A)‖ ≤
      hF.C_F * Real.exp (-hF.c_F * (Real.log ((m - p + 1 : ℕ) : ℝ)) ^ 2) := by
  have : NeZero q := neZero_of_one_le (by omega)
  have hmltn : m < n := by
    by_contra hge
    have heq : m = n := by omega
    subst heq
    exact hndvd (by simp)
  set S_div : Finset ℕ := (Finset.range (n - m)).filter (fun k => q ^ k ∣ ξ.val)
  have h0_mem : 0 ∈ S_div := by
    simp only [S_div, Finset.mem_filter, Finset.mem_range, pow_zero, one_dvd, and_true]
    omega
  have hS_ne : S_div.Nonempty := ⟨0, h0_mem⟩
  let v : ℕ := S_div.max' hS_ne
  have hv_mem : v ∈ S_div := Finset.max'_mem S_div hS_ne
  have hv_lt : v < n - m := Finset.mem_range.mp (Finset.mem_filter.mp hv_mem).1
  have hv_dvd : q ^ v ∣ ξ.val := (Finset.mem_filter.mp hv_mem).2
  have hv_not_succ : ¬ q ^ (v + 1) ∣ ξ.val := by
    intro hsucc
    by_cases htop : v + 1 = n - m
    · rw [htop] at hsucc; exact hndvd hsucc
    · have hmem1 : v + 1 ∈ S_div := by
        simp only [S_div, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hsucc⟩
      have hle := Finset.le_max' S_div (v + 1) hmem1
      omega
  set L : ℕ := j - v
  have hL_ge : m - p + 1 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hj_eq : j = L + v := by omega
  rcases hv_dvd with ⟨r, hr⟩
  have hq_not_r : ¬ q ∣ r := by
    intro ⟨t, ht⟩
    apply hv_not_succ
    refine ⟨t, ?_⟩
    rw [hr, ht, pow_succ]
    ring
  let ζ : ZMod (q ^ L) := (r : ZMod (q ^ L)) * (inv2Mod q L) ^ A
  have hpi_eq : piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ A) =
      piFinHat q ρ L ζ := by
    rw [piFinHat_castZModPow hj_eq ρ]
    have harg : castZModPow hj_eq (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ A) =
        (q : ZMod (q ^ (L + v))) ^ v *
          ((r : ZMod (q ^ (L + v))) * (inv2Mod q (L + v)) ^ A) := by
      have hproj_val : projZMod q n j (by omega) ξ = (ξ.val : ZMod (q ^ j)) := by
        have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
        rw [← map_natCast (projZMod q n j (by omega)), ZMod.natCast_zmod_val]
      have hinv_cast : castZModPow hj_eq (inv2Mod q j) = inv2Mod q (L + v) := by
        have haux : ∀ (a b : ℕ) (hab : a = b), castZModPow hab (inv2Mod q a) = inv2Mod q b := by
          intro a b hab; subst hab; simp
        exact haux j (L + v) hj_eq
      rw [hproj_val, hr, map_mul, map_pow, map_natCast, hinv_cast]
      push_cast
      ring
    rw [harg, piFinHat_mul_q_pow (by omega) hρ0 hρ1 L v]
    congr 1
    simp only [map_mul, map_pow, map_natCast, projZMod_inv2Mod hq (Nat.le_add_right L v), ζ]
  have hprim : ¬ q ∣ ζ.val := by
    intro hqζ
    have : NeZero (q ^ L) := neZero_pow_of_one_le (by omega) L
    have h2ζ : ((2 ^ A * ζ.val : ℕ) : ZMod (q ^ L)) = (r : ZMod (q ^ L)) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      dsimp only [ζ]
      calc
        (2 : ZMod (q ^ L)) ^ A * ((r : ZMod (q ^ L)) * (inv2Mod q L) ^ A)
          = (r : ZMod (q ^ L)) * ((2 : ZMod (q ^ L)) * inv2Mod q L) ^ A := by rw [mul_pow]; ring
        _ = (r : ZMod (q ^ L)) := by rw [two_mul_inv2Mod hq L, one_pow, mul_one]
    have hmod_eq : (2 ^ A * ζ.val) % q ^ L = r % q ^ L := by
      have h := congrArg ZMod.val h2ζ
      rwa [ZMod.val_natCast, ZMod.val_natCast] at h
    have hq_dvd_pow : q ∣ q ^ L := by
      have := Nat.pow_dvd_pow q hL1
      simpa only [pow_one] using this
    have hmod_q : (2 ^ A * ζ.val) % q = r % q := by
      rw [← Nat.mod_mod_of_dvd (2 ^ A * ζ.val) hq_dvd_pow, hmod_eq,
        Nat.mod_mod_of_dvd r hq_dvd_pow]
    have hq_dvd_2ζ : q ∣ 2 ^ A * ζ.val := dvd_mul_of_dvd_right hqζ (2 ^ A)
    rw [Nat.mod_eq_zero_of_dvd hq_dvd_2ζ] at hmod_q
    exact hq_not_r (Nat.dvd_of_mod_eq_zero hmod_q.symm)
  rw [hpi_eq]
  refine (hF.decay L hL1 ζ hprim).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hF.C_F_pos.le
  have h1_le : (1 : ℝ) ≤ ((m - p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - p + 1)
  have hle_L : ((m - p + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hlog_nn : 0 ≤ Real.log ((m - p + 1 : ℕ) : ℝ) := Real.log_nonneg h1_le
  have hlog_le : Real.log ((m - p + 1 : ℕ) : ℝ) ≤ Real.log (L : ℝ) :=
    Real.log_le_log (by positivity) hle_L
  have hsq_le : (Real.log ((m - p + 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.log (L : ℝ)) ^ 2 := by nlinarith
  nlinarith [hF.c_F_pos]

/-! ### High-Regime Full-Ring `L¹` Decay, Geometric Telescoping & Master Bridges -/

/-- Trivial universal `L¹` oscillation cap `osc(m, n) ≤ 2` for all `m ≤ n`. -/
lemma ringMeanQ_abs_diff_le_two {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m n : ℕ} (hmn : m ≤ n) :
    ringMeanQ q n (fun y =>
        |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤ 2 := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
  have hnn : ∀ k (z : ZMod (q ^ k)), 0 ≤ ringDensityQ q ρ k z := fun _ _ =>
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hpt : ∀ y : ZMod (q ^ n),
      |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)| ≤
        ringDensityQ q ρ n y + ringDensityQ q ρ m (projZMod q n m hmn y) := fun y => by
    have h1 := abs_sub (ringDensityQ q ρ n y) (ringDensityQ q ρ m (projZMod q n m hmn y))
    rw [abs_of_nonneg (hnn n y), abs_of_nonneg (hnn m _)] at h1
    exact h1
  calc
    ringMeanQ q n (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|)
      ≤ ringMeanQ q n (fun y => ringDensityQ q ρ n y + ringDensityQ q ρ m (projZMod q n m hmn y)) := by
        unfold ringMeanQ
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hpt y) (by positivity)
    _ = ringMeanQ q n (ringDensityQ q ρ n) +
          ringMeanQ q n (fun y => ringDensityQ q ρ m (projZMod q n m hmn y)) := ringMeanQ_add _ _
    _ = 1 + 1 := by
        rw [ringMeanQ_ringDensityQ hq hq3 hρ0 hρ1 n, ringMeanQ_comp_proj (by omega) hmn,
          ringMeanQ_ringDensityQ hq hq3 hρ0 hρ1 m]
    _ = 2 := by norm_num

/-- **High-Regime Full-Ring `L¹` Decay (`high_regime_ringMeanQ_decay`):**
Under `BiasedQuasipolyFourierDecayQ` (`C_F, c_F`) and `TailCollisionL2Q` (`C_tail, c_tail`)
with coupling inequality `c_tail < 2 * c_F`, for every `0 < c₁ < min (c_F - c_tail / 2) c_bal`,
there exists `C₁ > 0` such that for ALL `n ≥ 1` and ALL `⌈((1 + θ)/2) * n⌉₊ ≤ m ≤ n`,
`ringMeanQ q n (|D_n - D_m ∘ proj|) ≤ C₁ * exp(-c₁ * (log n)^2)`. -/
theorem high_regime_ringMeanQ_decay {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {ρ θ C : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C)
    (hF : BiasedQuasipolyFourierDecayQ q ρ) (hT : TailCollisionL2Q q ρ θ C)
    {c₁ : ℝ} (hc₁_pos : 0 < c₁) (hc₁_F : c₁ < hF.c_F - hT.c_tail / 2)
    (hc₁_bal : c₁ < ballotExponent ρ C) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (n m : ℕ), 1 ≤ n → Nat.ceil (((1 + θ) / 2) * (n : ℝ)) ≤ m → (hmn : m ≤ n) →
        ringMeanQ q n (fun y =>
          |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
          C₁ * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
  set α : ℝ := (1 + θ) / 2
  set β : ℝ := (1 - θ) / 2
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hβ_lt1 : β < 1 := by dsimp only [β]; linarith
  set B : ℝ := -Real.log β
  have hB_pos : 0 < B := by dsimp only [B]; linarith [Real.log_neg hβ_pos hβ_lt1]
  set γ₁ : ℝ := (hF.c_F - hT.c_tail / 2) - c₁
  have hγ₁ : 0 < γ₁ := by dsimp only [γ₁]; linarith
  set γ₂ : ℝ := ballotExponent ρ C - c₁
  have hγ₂ : 0 < γ₂ := by dsimp only [γ₂]; linarith
  set L_req : ℝ := max B (max ((1 + 2 * hF.c_F * B) / γ₁) (1 / γ₂))
  set N_hi : ℕ := max (max hT.N0 2) (max (Nat.ceil (1 / β) + 1) (Nat.ceil (Real.exp L_req) + 1))
  set C_asym : ℝ := 4 + Real.sqrt (4 * C + 1) * hF.C_F * Real.sqrt hT.C_tail
  have hC_asym_pos : 0 < C_asym := by
    have : 0 ≤ Real.sqrt (4 * C + 1) * hF.C_F * Real.sqrt hT.C_tail :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hF.C_F_pos.le) (Real.sqrt_nonneg _)
    dsimp only [C_asym]; linarith
  set C₁ : ℝ := max C_asym (2 * Real.exp (c₁ * (Real.log (N_hi : ℝ)) ^ 2))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hC_asym_pos (le_max_left _ _)
  refine ⟨C₁, hC₁_pos, fun n m hn1 hm_hi hmn => ?_⟩
  have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
  -- Finite low-`n` absorption (`1 ≤ n < N_hi`) via universal cap `≤ 2`.
  by_cases hn_big : N_hi ≤ n
  · have hn_N0 : hT.N0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_big
    have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_big
    have hn_beta : Nat.ceil (1 / β) + 1 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_big
    have hn_exp : Nat.ceil (Real.exp L_req) + 1 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_big
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogn_ge : L_req ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp L_req ≤ (n : ℝ) := by
        have hceil : Real.exp L_req ≤ (Nat.ceil (Real.exp L_req) : ℝ) := Nat.le_ceil _
        have hlt : (Nat.ceil (Real.exp L_req) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp L_req) ≤ n)
        linarith
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos L_req) h1
    set p : ℕ := Nat.floor (θ * (n : ℝ))
    have hp_le_real : (p : ℝ) ≤ θ * (n : ℝ) := Nat.floor_le (mul_nonneg hθ0.le hn_pos.le)
    have hm_ge_real : α * (n : ℝ) ≤ (m : ℝ) := by
      have h1 : α * (n : ℝ) ≤ (Nat.ceil (α * (n : ℝ)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (α * (n : ℝ)) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_hi
      linarith
    have hmp_real : β * (n : ℝ) ≤ (m : ℝ) - (p : ℝ) := by
      dsimp only [α, β] at hm_ge_real ⊢; linarith
    have hpm : p < m := by
      have : (p : ℝ) < (m : ℝ) := by nlinarith
      exact_mod_cast this
    have hp_le_n : p ≤ n := le_trans hpm.le hmn
    set j : ℕ := n - p
    have hpn : p + j = n := Nat.add_sub_of_le hp_le_n
    let D_good : ZMod (q ^ n) → ℝ := goodDensityZMod q ρ p j n hpn C
    have hD_good_le : ∀ y : ZMod (q ^ n), D_good y ≤ ringDensityQ q ρ n y := fun y => by
      dsimp only [D_good, goodDensityZMod]
      have hle := familyTransportZMod_le_ringDensityQ hq hq3 hρ0 hρ1
        (ballotTailQ ρ p C n) p j (fun _ hv => ballotTailQ_len hv)
        (castZModPow (by omega : n = j + p) y)
      rwa [← ringDensityQ_castZModPow ρ (by omega : n = j + p) y] at hle
    -- Step 1: Split `|D_n - D_m ∘ proj| ≤ (D_n - D_good) + |D_good - E_m[D_good]| + |E_m[D_good - D_n]|`.
    have hsplit : ringMeanQ q n (fun y =>
        |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
        2 * (1 - ∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v) +
          ringMeanQ q n (fun y => |D_good y - condExpZMod q n m hmn D_good y|) := by
      have htri : ∀ y : ZMod (q ^ n),
          |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)| ≤
            (ringDensityQ q ρ n y - D_good y) +
              |D_good y - condExpZMod q n m hmn D_good y| +
              |condExpZMod q n m hmn (fun z => ringDensityQ q ρ n z - D_good z) y| := by
        intro y
        have hcond_eq : ringDensityQ q ρ m (projZMod q n m hmn y) =
            condExpZMod q n m hmn (ringDensityQ q ρ n) y :=
          (condExpZMod_ringDensityQ (by omega) hρ0 hρ1 hmn y).symm
        have hcond_sub : condExpZMod q n m hmn (ringDensityQ q ρ n) y -
            condExpZMod q n m hmn D_good y =
            condExpZMod q n m hmn (fun z => ringDensityQ q ρ n z - D_good z) y := by
          rw [condExpZMod_eq (by omega) hmn, condExpZMod_eq (by omega) hmn,
            condExpZMod_eq (by omega) hmn, ← mul_sub, ← Finset.sum_sub_distrib]
        have hdecomp : ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y) =
            (ringDensityQ q ρ n y - D_good y) +
              (D_good y - condExpZMod q n m hmn D_good y) -
              condExpZMod q n m hmn (fun z => ringDensityQ q ρ n z - D_good z) y := by
          rw [hcond_eq, ← hcond_sub]; ring
        have h1 := abs_sub ((ringDensityQ q ρ n y - D_good y) +
          (D_good y - condExpZMod q n m hmn D_good y))
          (condExpZMod q n m hmn (fun z => ringDensityQ q ρ n z - D_good z) y)
        have h2 := abs_add_le (ringDensityQ q ρ n y - D_good y)
          (D_good y - condExpZMod q n m hmn D_good y)
        rw [abs_of_nonneg (sub_nonneg.mpr (hD_good_le y))] at h2
        rw [hdecomp]
        linarith
      have hmean_le : ringMeanQ q n (fun y =>
          |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
          ringMeanQ q n (fun y => ringDensityQ q ρ n y - D_good y) +
            ringMeanQ q n (fun y => |D_good y - condExpZMod q n m hmn D_good y|) +
            ringMeanQ q n (fun y => |condExpZMod q n m hmn (fun z => ringDensityQ q ρ n z - D_good z) y|) := by
        rw [← ringMeanQ_add, ← ringMeanQ_add]
        unfold ringMeanQ
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => htri y) (by positivity)
      have hcond_contr := ringMeanQ_abs_condExpZMod_le (by omega) hmn
        (fun z => ringDensityQ q ρ n z - D_good z)
      have habs_eq : ringMeanQ q n (fun z => |ringDensityQ q ρ n z - D_good z|) =
          ringMeanQ q n (fun z => ringDensityQ q ρ n z - D_good z) := by
        unfold ringMeanQ
        congr 1
        refine Finset.sum_congr rfl fun z _ => abs_of_nonneg (sub_nonneg.mpr (hD_good_le z))
      have hrej_eq : ringMeanQ q n (fun z => ringDensityQ q ρ n z - D_good z) =
          1 - ∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v := by
        rw [ringMeanQ_sub, ringMeanQ_ringDensityQ hq hq3 hρ0 hρ1 n]
        have hDg_mean : ringMeanQ q n D_good = ∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v := by
          have hcast_mean : ∀ (n₁ n₂ : ℕ) (hn12 : n₁ = n₂) (f : ZMod (q ^ n₂) → ℝ),
              ringMeanQ q n₁ (fun y => f (castZModPow hn12 y)) = ringMeanQ q n₂ f := by
            intro n₁ n₂ hn12 f; subst hn12; simp
          change ringMeanQ q n (fun y =>
            familyTransportZMod q ρ (ballotTailQ ρ p C n) p j (ringDensityQ q ρ j)
              (castZModPow (by omega : n = j + p) y)) = _
          rw [hcast_mean n (j + p) (by omega),
            ringMeanQ_familyTransportZMod hq hq3 ρ (ballotTailQ ρ p C n) p j
              (fun _ hv => ballotTailQ_len hv) (ringDensityQ q ρ j),
            ringMeanQ_ringDensityQ hq hq3 hρ0 hρ1 j, mul_one]
        rw [hDg_mean]
      linarith
    -- Step 2: Bound the Bernstein rejection term `2 * (1 - mass) ≤ 4 * exp(-c₁ * (log n)^2)`.
    have hrej_bound : 2 * (1 - ∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v) ≤
        4 * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
      have h1 := ballotTailQ_bernstein_rejection hρ0 hρ1 hC hn2 p
      have hp_le_nR : (p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hp_le_n
      have hlog_ge2 : 1 / γ₂ ≤ Real.log (n : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogn_ge
      have hexp_le : (n : ℝ) * Real.exp (-ballotExponent ρ C * (Real.log (n : ℝ)) ^ 2) ≤
          Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
        have hγ2_mul : 1 ≤ γ₂ * Real.log (n : ℝ) := by
          have h := (div_le_iff₀ hγ₂).mp hlog_ge2
          linarith
        have hmul_log : Real.log (n : ℝ) ≤ γ₂ * (Real.log (n : ℝ)) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hγ2_mul hlogn_pos.le
          linarith [sq (Real.log (n : ℝ))]
        calc
          (n : ℝ) * Real.exp (-ballotExponent ρ C * (Real.log (n : ℝ)) ^ 2)
            = Real.exp (Real.log (n : ℝ)) * Real.exp (-ballotExponent ρ C * (Real.log (n : ℝ)) ^ 2) := by
              rw [Real.exp_log hn_pos]
          _ = Real.exp (Real.log (n : ℝ) + -ballotExponent ρ C * (Real.log (n : ℝ)) ^ 2) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
              refine Real.exp_le_exp.mpr ?_
              dsimp only [γ₂] at hmul_log
              linarith
      calc
        2 * (1 - ∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v)
          ≤ 2 * (2 * (p : ℝ) * Real.exp (-ballotExponent ρ C * (Real.log (n : ℝ)) ^ 2)) := by
            linarith
        _ ≤ 4 * ((n : ℝ) * Real.exp (-ballotExponent ρ C * (Real.log (n : ℝ)) ^ 2)) := by
            have : 0 ≤ Real.exp (-ballotExponent ρ C * (Real.log (n : ℝ)) ^ 2) := (Real.exp_pos _).le
            nlinarith
        _ ≤ 4 * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by linarith
    -- Step 3: Bound `ringMeanQ (|D_good - E_m[D_good]|)` via Parseval + Slice-DFT + Cauchy–Schwarz.
    set E_F : ℝ := hF.C_F * Real.exp (-hF.c_F * (Real.log ((m - p + 1 : ℕ) : ℝ)) ^ 2)
    have hEF_nn : 0 ≤ E_F := mul_nonneg hF.C_F_pos.le (Real.exp_pos _).le
    have hl2_bound :
        ringMeanQ q n (fun y => (D_good y - condExpZMod q n m hmn D_good y) ^ 2) ≤
          ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
            ((q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (tailProbW q ρ p C n y) ^ 2) := by
      rw [parseval_ringHat (by omega) n]
      have hmode : ∀ ξ : ZMod (q ^ n),
          ‖ringHat q n (fun y => D_good y - condExpZMod q n m hmn D_good y) ξ‖ ^ 2 ≤
            ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
              ∑ A ∈ ballotSumBand ρ p C n, ‖tailSliceHat q ρ p C n A ξ‖ ^ 2 := by
        intro ξ
        rw [ringHat_sub_condExpZMod (by omega) hmn D_good ξ]
        by_cases hdvd : q ^ (n - m) ∣ ξ.val
        · rw [ite_eq_left hdvd, norm_zero, zero_pow (by norm_num)]
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · rw [ite_eq_right hdvd]
          dsimp only [D_good]
          rw [ringHat_goodDensityZMod hq hq3 ρ hpn C ξ]
          have htri_sum :
              ‖∑ A ∈ ballotSumBand ρ p C n,
                  tailSliceHat q ρ p C n A ξ *
                    piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ A)‖ ≤
                ∑ A ∈ ballotSumBand ρ p C n, ‖tailSliceHat q ρ p C n A ξ‖ * E_F := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (norm_piFinHat_of_not_dvd_pow hq hq3 hρ0 hρ1 hF hpn hpm hmn ξ hdvd A)
              (norm_nonneg _)
          have hsq1 :
              ‖∑ A ∈ ballotSumBand ρ p C n,
                  tailSliceHat q ρ p C n A ξ *
                    piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ A)‖ ^ 2 ≤
                (∑ A ∈ ballotSumBand ρ p C n, ‖tailSliceHat q ρ p C n A ξ‖ * E_F) ^ 2 := by
            have h1 : 0 ≤ ‖∑ A ∈ ballotSumBand ρ p C n,
                tailSliceHat q ρ p C n A ξ *
                  piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ A)‖ := norm_nonneg _
            nlinarith
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (ballotSumBand ρ p C n)
            (fun _ => (1 : ℝ)) (fun A => ‖tailSliceHat q ρ p C n A ξ‖ * E_F)
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
          have hpull : ∑ A ∈ ballotSumBand ρ p C n, (‖tailSliceHat q ρ p C n A ξ‖ * E_F) ^ 2 =
              E_F ^ 2 * ∑ A ∈ ballotSumBand ρ p C n, ‖tailSliceHat q ρ p C n A ξ‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => by ring
          rw [hpull] at hcs
          linarith [hsq1, hcs]
      calc
        ∑ ξ : ZMod (q ^ n), ‖ringHat q n (fun y => D_good y - condExpZMod q n m hmn D_good y) ξ‖ ^ 2
          ≤ ∑ ξ : ZMod (q ^ n),
              ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
                ∑ A ∈ ballotSumBand ρ p C n, ‖tailSliceHat q ρ p C n A ξ‖ ^ 2 :=
            Finset.sum_le_sum fun ξ _ => hmode ξ
        _ = ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
              ∑ A ∈ ballotSumBand ρ p C n, ∑ ξ : ZMod (q ^ n), ‖tailSliceHat q ρ p C n A ξ‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
              ∑ A ∈ ballotSumBand ρ p C n,
                (q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (tailProbSliceW q ρ p C n A y) ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun A _ => ?_
            simp_rw [tailSliceHat_eq (q := q) (by omega) ρ p C n A]
            exact parseval_unnormHat (q := q) (by omega) n (tailProbSliceW q ρ p C n A)
        _ = ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
              ((q : ℝ) ^ n * ∑ y : ZMod (q ^ n),
                ∑ A ∈ ballotSumBand ρ p C n, (tailProbSliceW q ρ p C n A y) ^ 2) := by
            congr 1
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
              ((q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (tailProbW q ρ p C n y) ^ 2) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun y _ => sum_tailProbSliceW_sq_le q hρ0.le hρ1.le p C n y)
                (by positivity))
              (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    -- Step 4: Bound each factor of the square root against `exp(-c₁ * (log n)^2)`.
    have hcard_le : ((ballotSumBand ρ p C n).card : ℝ) ≤ (4 * C + 1) * (n : ℝ) ^ 2 := by
      have h1 := card_ballotSumBand_le (ρ := ρ) (p := p) hC.le hn1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hn_pos]
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1R
      have hsq_p_le : Real.sqrt (p : ℝ) ≤ (n : ℝ) := by
        have hp_le_n2 : (p : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hp_le : (p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hp_le_n
          have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hn1R hn_pos.le
            simpa [sq] using this
          exact hp_le.trans hn_le_n2
        calc
          Real.sqrt (p : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hp_le_n2
          _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
      have hband_le : ballotBand C n p ≤ 2 * C * (n : ℝ) ^ 2 := by
        unfold ballotBand
        have hm1 : Real.sqrt (p : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 :=
          (mul_le_mul hsq_p_le hlog_le_n hlog_nn hn_pos.le).trans_eq (sq _).symm
        have hm2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog_le_n 2
        have hmulC := mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) hC.le
        linarith
      linarith
    have hEF_le : E_F ≤ hF.C_F * Real.exp (-hF.c_F * (Real.log (n : ℝ)) ^ 2 +
        2 * hF.c_F * B * Real.log (n : ℝ)) := by
      dsimp only [E_F]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hF.C_F_pos.le
      have hmp1_ge : β * (n : ℝ) ≤ ((m - p + 1 : ℕ) : ℝ) := by
        have hsub : ((m - p : ℕ) : ℝ) = (m : ℝ) - (p : ℝ) := Nat.cast_sub hpm.le
        push_cast
        linarith [hmp_real, hsub]
      have hlog_ge : Real.log (n : ℝ) - B ≤ Real.log ((m - p + 1 : ℕ) : ℝ) := by
        have h1 : Real.log (β * (n : ℝ)) ≤ Real.log ((m - p + 1 : ℕ) : ℝ) :=
          Real.log_le_log (mul_pos hβ_pos hn_pos) hmp1_ge
        rw [Real.log_mul hβ_pos.ne' hn_pos.ne'] at h1
        dsimp only [B]; linarith
      have hlog_diff_nn : 0 ≤ Real.log (n : ℝ) - B := by
        linarith [le_trans (le_max_left B _) hlogn_ge]
      have hsq_ge : (Real.log (n : ℝ) - B) ^ 2 ≤ (Real.log ((m - p + 1 : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog_diff_nn hlog_ge 2
      have hmul_cF := mul_le_mul_of_nonneg_left hsq_ge hF.c_F_pos.le
      have hB2_nn : 0 ≤ hF.c_F * B ^ 2 := mul_nonneg hF.c_F_pos.le (sq_nonneg B)
      linarith
    have hT_le := hT.l2_le n hn_N0
    have hl1_good : ringMeanQ q n (fun y => |D_good y - condExpZMod q n m hmn D_good y|) ≤
        (Real.sqrt (4 * C + 1) * hF.C_F * Real.sqrt hT.C_tail) *
          Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
      refine (ringMeanQ_abs_le_sqrt_sq (by omega) n _).trans ?_
      refine (Real.sqrt_le_sqrt hl2_bound).trans ?_
      have hprod_le :
          ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
              ((q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (tailProbW q ρ p C n y) ^ 2) ≤
            ((4 * C + 1) * (n : ℝ) ^ 2) * E_F ^ 2 *
              (hT.C_tail * Real.exp (hT.c_tail * (Real.log (n : ℝ)) ^ 2)) := by
        have h1 : ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 ≤
            ((4 * C + 1) * (n : ℝ) ^ 2) * E_F ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (sq_nonneg E_F)
        exact mul_le_mul h1 hT_le
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (mul_nonneg (by positivity) (sq_nonneg E_F))
      refine (Real.sqrt_le_sqrt hprod_le).trans ?_
      rw [Real.sqrt_mul (mul_nonneg (by positivity) (sq_nonneg E_F)),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (4 * C + 1) * (n : ℝ) ^ 2),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * C + 1),
        Real.sqrt_sq hn_pos.le, Real.sqrt_sq hEF_nn,
        Real.sqrt_mul hT.C_tail_nonneg, ← Real.exp_half]
      have hcomb : (n : ℝ) * E_F * Real.exp (hT.c_tail * (Real.log (n : ℝ)) ^ 2 / 2) ≤
          hF.C_F * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hEF_le hn_pos.le)
          (Real.exp_pos (hT.c_tail * (Real.log (n : ℝ)) ^ 2 / 2)).le
        refine h1.trans ?_
        have hlhs_eq : (n : ℝ) * (hF.C_F * Real.exp (-hF.c_F * (Real.log (n : ℝ)) ^ 2 +
            2 * hF.c_F * B * Real.log (n : ℝ))) *
            Real.exp (hT.c_tail * (Real.log (n : ℝ)) ^ 2 / 2) =
            hF.C_F * Real.exp (Real.log (n : ℝ) +
              (-hF.c_F * (Real.log (n : ℝ)) ^ 2 + 2 * hF.c_F * B * Real.log (n : ℝ)) +
              hT.c_tail * (Real.log (n : ℝ)) ^ 2 / 2) := by
          conv_rhs =>
            rw [Real.exp_add, Real.exp_add, Real.exp_log hn_pos]
          ring
        rw [hlhs_eq]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hF.C_F_pos.le
        have hlog_ge1 : (1 + 2 * hF.c_F * B) / γ₁ ≤ Real.log (n : ℝ) :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogn_ge
        have hγ1_mul : 1 + 2 * hF.c_F * B ≤ γ₁ * Real.log (n : ℝ) := by
          have h := (div_le_iff₀ hγ₁).mp hlog_ge1
          linarith
        have hmul_log : (1 + 2 * hF.c_F * B) * Real.log (n : ℝ) ≤ γ₁ * (Real.log (n : ℝ)) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hγ1_mul hlogn_pos.le
          linarith [sq (Real.log (n : ℝ))]
        dsimp only [γ₁] at hmul_log
        linarith
      have hfac_nn : 0 ≤ Real.sqrt (4 * C + 1) * Real.sqrt hT.C_tail :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hcomb hfac_nn
      linarith
    have hle_asym : ringMeanQ q n (fun y =>
        |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
        C_asym * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
      dsimp only [C_asym]; linarith
    exact hle_asym.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · push Not at hn_big
    refine (ringMeanQ_abs_diff_le_two hq hq3 hρ0 hρ1 hmn).trans ?_
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (N_hi : ℝ) :=
      Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hn_big.le)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (N_hi : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have hexp_ge : 1 ≤ Real.exp (c₁ * (Real.log (N_hi : ℝ)) ^ 2) *
        Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
      rw [← Real.exp_add]
      have hmul := mul_le_mul_of_nonneg_left hsq_le hc₁_pos.le
      exact Real.one_le_exp (by linarith)
    have hC1_ge : 2 * Real.exp (c₁ * (Real.log (N_hi : ℝ)) ^ 2) ≤ C₁ := le_max_right _ _
    calc
      (2 : ℝ) ≤ 2 * (Real.exp (c₁ * (Real.log (N_hi : ℝ)) ^ 2) *
          Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2)) := by linarith
      _ = (2 * Real.exp (c₁ * (Real.log (N_hi : ℝ)) ^ 2)) *
          Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by ring
      _ ≤ C₁ * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hC1_ge (Real.exp_pos _).le

/-- **All-Scale Quasi-Polynomial Full-Ring `L¹` Mixing (`all_scale_ringMeanQ_quasipoly_decay`):**
Geometric telescoping + base-case absorption upgrades `high_regime_ringMeanQ_decay` from
`⌈((1 + θ)/2) * n⌉₊ ≤ m ≤ n` to ALL `1 ≤ m ≤ n`. -/
theorem all_scale_ringMeanQ_quasipoly_decay {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ θ C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C)
    (hF : BiasedQuasipolyFourierDecayQ q ρ) (hT : TailCollisionL2Q q ρ θ C)
    (h_couple : hT.c_tail < 2 * hF.c_F) :
    ∃ (C₂ c₁ : ℝ), 0 < C₂ ∧ 0 < c₁ ∧
      ∀ (m n : ℕ), 1 ≤ m → (hmn : m ≤ n) →
        ringMeanQ q n (fun y =>
          |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
          C₂ * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) := by
  have hbal_pos : 0 < ballotExponent ρ C := ballotExponent_pos hρ0 hρ1 hC
  have hF_gap : 0 < hF.c_F - hT.c_tail / 2 := by linarith
  set c₁ : ℝ := (1 / 2) * min (hF.c_F - hT.c_tail / 2) (ballotExponent ρ C)
  have hc₁_pos : 0 < c₁ := mul_pos (by norm_num) (lt_min hF_gap hbal_pos)
  have hc₁_F : c₁ < hF.c_F - hT.c_tail / 2 := by
    have : min (hF.c_F - hT.c_tail / 2) (ballotExponent ρ C) ≤ hF.c_F - hT.c_tail / 2 := min_le_left _ _
    dsimp only [c₁]; linarith
  have hc₁_bal : c₁ < ballotExponent ρ C := by
    have : min (hF.c_F - hT.c_tail / 2) (ballotExponent ρ C) ≤ ballotExponent ρ C := min_le_right _ _
    dsimp only [c₁]; linarith
  rcases high_regime_ringMeanQ_decay hq hq3 hρ0 hρ1 hθ0 hθ1 hC hF hT
    hc₁_pos hc₁_F hc₁_bal with ⟨C₁, hC₁_pos, hhi⟩
  set α : ℝ := (1 + θ) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt1 : α < 1 := by dsimp only [α]; linarith
  set β : ℝ := (1 + α) / 2
  have hα_lt_β : α < β := by dsimp only [β]; linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_lt1 : β < 1 := by dsimp only [β]; linarith
  set r : ℝ := β⁻¹
  have hr_gt1 : 1 < r := one_lt_inv_iff₀.mpr ⟨hβ_pos, hβ_lt1⟩
  set r₀ : ℝ := (1 + r) / 2
  have hr₀_gt1 : 1 < r₀ := by dsimp only [r₀]; linarith
  have hr₀_lt_r : r₀ < r := by dsimp only [r₀]; linarith
  set q_geo : ℝ := Real.exp (-c₁ * (Real.log r₀) ^ 2)
  have hlogr₀_pos : 0 < Real.log r₀ := Real.log_pos hr₀_gt1
  have hq_lt1 : q_geo < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hlogr₀_pos])
  have h1q_pos : 0 < 1 - q_geo := by linarith
  set B_const : ℝ := C₁ / (1 - q_geo)
  have hB_pos : 0 < B_const := div_pos hC₁_pos h1q_pos
  set M₁ : ℕ := max 2 (max (Nat.ceil (1 / (r - r₀)) + 1) (Nat.ceil (1 / (r₀ - 1)) + 1))
  let stepUp : ℕ → ℕ := fun k => Nat.floor (r * (k : ℝ))
  have hstep_ceil : ∀ (k l : ℕ), l ≤ stepUp k → Nat.ceil (α * (l : ℝ)) ≤ k := by
    intro k l hl
    refine Nat.ceil_le.mpr ?_
    have hlR : (l : ℝ) ≤ (stepUp k : ℝ) := Nat.cast_le.mpr hl
    have hfl : (stepUp k : ℝ) ≤ r * (k : ℝ) := Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg k))
    have hαr : α * r ≤ 1 := by
      dsimp only [r]
      rw [← div_eq_mul_inv, div_le_one hβ_pos]
      exact hα_lt_β.le
    calc
      α * (l : ℝ) ≤ α * (r * (k : ℝ)) := mul_le_mul_of_nonneg_left (hlR.trans hfl) hα_pos.le
      _ = (α * r) * (k : ℝ) := by ring
      _ ≤ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right hαr (Nat.cast_nonneg k)
      _ = (k : ℝ) := one_mul _
  have hstep_grow : ∀ k : ℕ, M₁ ≤ k → r₀ * (k : ℝ) ≤ (stepUp k : ℝ) ∧ k < stepUp k := by
    intro k hk
    have hk_rr0 : 1 / (r - r₀) < (k : ℝ) := by
      have h1 : 1 / (r - r₀) ≤ (Nat.ceil (1 / (r - r₀)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (1 / (r - r₀)) < k := by
        have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk; omega
      have h2R : (Nat.ceil (1 / (r - r₀)) : ℝ) < (k : ℝ) := Nat.cast_lt.mpr h2
      linarith
    have hk_r01 : 1 / (r₀ - 1) < (k : ℝ) := by
      have h1 : 1 / (r₀ - 1) ≤ (Nat.ceil (1 / (r₀ - 1)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (1 / (r₀ - 1)) < k := by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk; omega
      have h2R : (Nat.ceil (1 / (r₀ - 1)) : ℝ) < (k : ℝ) := Nat.cast_lt.mpr h2
      linarith
    have hfl : r * (k : ℝ) - 1 < (stepUp k : ℝ) := Nat.sub_one_lt_floor _
    have h1 : 1 < (r - r₀) * (k : ℝ) := by
      have h := (div_lt_iff₀ (show 0 < r - r₀ by linarith)).mp hk_rr0
      linarith
    have h2 : 1 < (r₀ - 1) * (k : ℝ) := by
      have h := (div_lt_iff₀ (show 0 < r₀ - 1 by linarith)).mp hk_r01
      linarith
    refine ⟨by linarith, ?_⟩
    have : (k : ℝ) < (stepUp k : ℝ) := by linarith
    exact_mod_cast this
  -- Strong induction on `d = n - m` for `M₁ ≤ m ≤ n`.
  have htele : ∀ (d m n : ℕ), n - m = d → M₁ ≤ m → (hmn : m ≤ n) →
      ringMeanQ q n (fun y =>
          |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
        B_const * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro m n hdiff hm_M1 hmn
      have hm1 : 1 ≤ m := by have := le_trans (le_max_left _ _) hm_M1; omega
      have hn1 : 1 ≤ n := hm1.trans hmn
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      by_cases hshort : n ≤ stepUp m
      · have hceil := hstep_ceil m n hshort
        have hosc := hhi n m hn1 hceil hmn
        have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log hm_pos (Nat.cast_le.mpr hmn)
        have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
        have hsq_le : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
        have hexp_le : Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) ≤
            Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
        have hC1_le_B : C₁ ≤ B_const := by
          dsimp only [B_const]
          rw [le_div_iff₀ h1q_pos]
          have hq_nn : 0 ≤ q_geo := Real.exp_pos _ |>.le
          nlinarith
        calc
          ringMeanQ q n (fun y =>
              |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|)
            ≤ C₁ * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := hosc
          _ ≤ B_const * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) :=
              mul_le_mul hC1_le_B hexp_le (Real.exp_pos _).le hB_pos.le
      · push Not at hshort
        set k : ℕ := stepUp m
        rcases hstep_grow m hm_M1 with ⟨hk_r0, hm_lt_k⟩
        have hmk : m ≤ k := hm_lt_k.le
        have hkn : k ≤ n := hshort.le
        have hk1 : 1 ≤ k := hm1.trans hmk
        have hk_M1 : M₁ ≤ k := hm_M1.trans hmk
        -- Triangle inequality `osc(m, n) ≤ osc(k, n) + osc(m, k)`.
        have htri : ringMeanQ q n (fun y =>
            |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
            ringMeanQ q n (fun y =>
              |ringDensityQ q ρ n y - ringDensityQ q ρ k (projZMod q n k hkn y)|) +
            ringMeanQ q k (fun z =>
              |ringDensityQ q ρ k z - ringDensityQ q ρ m (projZMod q k m hmk z)|) := by
          rw [← ringMeanQ_comp_proj (q := q) (n := n) (m := k) (by omega) hkn
            (fun z => |ringDensityQ q ρ k z - ringDensityQ q ρ m (projZMod q k m hmk z)|),
            ← ringMeanQ_add]
          unfold ringMeanQ
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (by positivity)
          rw [projZMod_comp hmk hkn y]
          exact abs_sub_le _ _ _
        have hstep1 : ringMeanQ q k (fun z =>
            |ringDensityQ q ρ k z - ringDensityQ q ρ m (projZMod q k m hmk z)|) ≤
            C₁ * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) := by
          have h1 := hhi k m hk1 (hstep_ceil m k le_rfl) hmk
          have hlog_le : Real.log (m : ℝ) ≤ Real.log (k : ℝ) :=
            Real.log_le_log hm_pos (Nat.cast_le.mpr hmk)
          have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
          have hsq_le : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC₁_pos.le)
        have hstep2 : ringMeanQ q n (fun y =>
            |ringDensityQ q ρ n y - ringDensityQ q ρ k (projZMod q n k hkn y)|) ≤
            B_const * Real.exp (-c₁ * (Real.log (k : ℝ)) ^ 2) :=
          ih (n - k) (by omega) k n rfl hk_M1 hkn
        have hlogk_ge : Real.log (m : ℝ) + Real.log r₀ ≤ Real.log (k : ℝ) := by
          have h1 := Real.log_le_log (mul_pos (by linarith) hm_pos) hk_r0
          rw [Real.log_mul (by linarith) hm_pos.ne'] at h1
          linarith
        have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
        have hsq_k : (Real.log (m : ℝ)) ^ 2 + (Real.log r₀) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 := by
          have h1 : (Real.log (m : ℝ) + Real.log r₀) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith
          nlinarith
        have hexp_k : Real.exp (-c₁ * (Real.log (k : ℝ)) ^ 2) ≤
            q_geo * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) := by
          dsimp only [q_geo]
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hC1_eq : C₁ = (1 - q_geo) * B_const := by
          dsimp only [B_const]; field_simp [h1q_pos.ne']
        have h2' : B_const * Real.exp (-c₁ * (Real.log (k : ℝ)) ^ 2) ≤
            q_geo * (B_const * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2)) := by
          have := mul_le_mul_of_nonneg_left hexp_k hB_pos.le
          linarith
        rw [hC1_eq] at hstep1
        linarith
  -- Absorb finite base case `1 ≤ m < M₁` via universal cap `≤ 2`.
  set C₂ : ℝ := max B_const (2 * Real.exp (c₁ * (Real.log (M₁ : ℝ)) ^ 2))
  refine ⟨C₂, c₁, lt_of_lt_of_le hB_pos (le_max_left _ _), hc₁_pos, fun m n hm1 hmn => ?_⟩
  by_cases hm_big : M₁ ≤ m
  · exact (htele (n - m) m n rfl hm_big hmn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · push Not at hm_big
    refine (ringMeanQ_abs_diff_le_two hq hq3 hρ0 hρ1 hmn).trans ?_
    have hlog_le : Real.log (m : ℝ) ≤ Real.log (M₁ : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hm_big.le)
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have hsq_le : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (M₁ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogm_nn hlog_le 2
    have hexp_ge : 1 ≤ Real.exp (c₁ * (Real.log (M₁ : ℝ)) ^ 2) *
        Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) := by
      rw [← Real.exp_add]
      have hmul := mul_le_mul_of_nonneg_left hsq_le hc₁_pos.le
      exact Real.one_le_exp (by linarith)
    have hC2_ge : 2 * Real.exp (c₁ * (Real.log (M₁ : ℝ)) ^ 2) ≤ C₂ := le_max_right _ _
    calc
      (2 : ℝ) ≤ 2 * (Real.exp (c₁ * (Real.log (M₁ : ℝ)) ^ 2) *
          Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2)) := by linarith
      _ = (2 * Real.exp (c₁ * (Real.log (M₁ : ℝ)) ^ 2)) *
          Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) := by ring
      _ ≤ C₂ * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hC2_ge (Real.exp_pos _).le

/-- Anti-vacuity witness: for every prime `q ≥ 5` and every KL tilt `λ ∈ (1, λ_crit(q))`,
the supercritical cut-ratio interval `(log q / H(Geom(1 - λ⁻¹)), 1)` is strictly nonempty. -/
lemma supercritical_theta_nonempty {q : ℕ} (hq5 : 5 ≤ q) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ))) :
    0 < Real.log (q : ℝ) / geomEntropy (1 - lam⁻¹) ∧
      Real.log (q : ℝ) / geomEntropy (1 - lam⁻¹) < 1 := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have hρ0 : 0 < 1 - lam⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam.1)
  have hρ1 : 1 - lam⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam.1))
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam.1
  have hρ_lt_crit : 1 - lam⁻¹ < rhoCrit (q : ℝ) := by
    rw [rhoCrit_eq_one_sub_inv_lamCrit]
    have hinv : (lamCrit (q : ℝ))⁻¹ < lam⁻¹ := inv_strictAnti₀ hlam_pos hlam.2
    linarith
  have hcrit_lt_H : rhoCrit (q : ℝ) < rhoH (q : ℝ) := (four_threshold_chain hq4).2.1
  have hH_gt : Real.log (q : ℝ) < geomEntropy (1 - lam⁻¹) :=
    log_lt_geomEntropy_of_lt_rhoH hq4 hρ0 (lt_trans hρ_lt_crit hcrit_lt_H)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hH_pos : 0 < geomEntropy (1 - lam⁻¹) := geomEntropy_pos hρ0 hρ1
  exact ⟨div_pos hlogq hH_pos, (div_lt_one hH_pos).mpr hH_gt⟩

/-- **Pillar `T2` Master Theorem 1 (`l1MixingQ_of_fourierDecay_and_tailCollisionL2Q`):**
For every odd non-Wieferich prime `q ≥ 5`, every tilt `λ > 1` (`ρ = 1 - λ⁻¹`), every `θ ∈ (0, 1)`,
every `C > 0`, and any `BiasedQuasipolyFourierDecayQ q ρ` + `TailCollisionL2Q q ρ θ C` obeying the
coupling inequality `hT.c_tail < 2 * hF.c_F`, constructs `L1MixingQ q (by omega) lam A` for EVERY
polynomial exponent `A : ℝ`! -/
theorem l1MixingQ_of_fourierDecay_and_tailCollisionL2Q {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {lam θ C : ℝ} (hlam : 1 < lam) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C)
    (hF : BiasedQuasipolyFourierDecayQ q (1 - lam⁻¹))
    (hT : TailCollisionL2Q q (1 - lam⁻¹) θ C)
    (h_couple : hT.c_tail < 2 * hF.c_F) (A : ℝ) :
    Nonempty (L1MixingQ q (by omega) lam A) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hodd : Odd q := prime_odd_of_three_le hq (by omega)
  have hρ0 : 0 < 1 - lam⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  have hρ1 : 1 - lam⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam))
  have hC1_pos : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  rcases all_scale_ringMeanQ_quasipoly_decay hodd (by omega) hρ0 hρ1 hθ0 hθ1 hC hF hT h_couple
    with ⟨C₂, c₁, hC₂_pos, hc₁_pos, hosc⟩
  set C_mix : ℝ := C1_q q lam * C₂ * Real.exp (A ^ 2 / (4 * c₁))
  refine ⟨{
    C := C_mix
    C_nonneg := by positivity
    osc_le := fun m n hm hmn => by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hbridge := ringMeanQ_abs_diff_eq hq hq5 hW hm hmn hlam
      have hbase_eq : baseMeanQ q n (fun i =>
          |tiltedDensity_q q n n (by omega) (by omega) lam i -
            tiltedDensity_q q m m (by omega) hm lam (projToQ q n m (by omega) i)|) =
          C1_q q lam * ringMeanQ q n (fun y =>
            |ringDensityQ q (1 - lam⁻¹) n y -
              ringDensityQ q (1 - lam⁻¹) m (projZMod q n m hmn y)|) := by
        rw [hbridge, ← mul_assoc, mul_inv_cancel₀ hC1_pos.ne', one_mul]
      rw [hbase_eq]
      have h1 : C1_q q lam * ringMeanQ q n (fun y =>
          |ringDensityQ q (1 - lam⁻¹) n y -
            ringDensityQ q (1 - lam⁻¹) m (projZMod q n m hmn y)|) ≤
          C1_q q lam * (C₂ * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hosc m n hm hmn) hC1_pos.le
      refine h1.trans ?_
      -- Complete the square: `A * log m - c₁ * (log m)^2 ≤ A^2 / (4 * c₁)` for EVERY `A : ℝ`!
      have hsq : A * Real.log (m : ℝ) - c₁ * (Real.log (m : ℝ)) ^ 2 ≤ A ^ 2 / (4 * c₁) := by
        have hnn : 0 ≤ c₁ * (Real.log (m : ℝ) - A / (2 * c₁)) ^ 2 :=
          mul_nonneg hc₁_pos.le (sq_nonneg _)
        have hid : A ^ 2 / (4 * c₁) - (A * Real.log (m : ℝ) - c₁ * (Real.log (m : ℝ)) ^ 2) =
            c₁ * (Real.log (m : ℝ) - A / (2 * c₁)) ^ 2 := by
          field_simp [hc₁_pos.ne']; ring
        linarith
      have hexp_le : Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) * (m : ℝ) ^ A ≤
          Real.exp (A ^ 2 / (4 * c₁)) := by
        rw [Real.rpow_def_of_pos hm_pos, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hmA_pos : 0 < (m : ℝ) ^ A := Real.rpow_pos_of_pos hm_pos A
      have hdiv_le : Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) ≤
          Real.exp (A ^ 2 / (4 * c₁)) / (m : ℝ) ^ A := (le_div_iff₀ hmA_pos).mpr hexp_le
      dsimp only [C_mix]
      have hmul := mul_le_mul_of_nonneg_left hdiv_le (mul_pos hC1_pos hC₂_pos).le
      linarith [show C1_q q lam * C₂ * (Real.exp (A ^ 2 / (4 * c₁)) / (m : ℝ) ^ A) =
        C1_q q lam * C₂ * Real.exp (A ^ 2 / (4 * c₁)) / (m : ℝ) ^ A by ring]
  }⟩

/-- **Pillar `T2` Master Theorem 2 (`tendsto_lambdaK_q_of_fourier_tailL2_and_sparseKernel`):**
Wiring `l1MixingQ_of_fourierDecay_and_tailCollisionL2Q` directly into `H018`'s
`tendsto_lambdaK_q_of_sparseWordKernelQ_and_l1MixingQ` proves unconditional generalized
Krasikov–Lagarias convergence `lambdaK_q q k → lamCrit q` from
`(BiasedQuasipolyFourierDecayQ, TailCollisionL2Q, SparseWordKernelQ)`. -/
theorem tendsto_lambdaK_q_of_fourier_tailL2_and_sparseKernel
    {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (h_fourier_tail : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      ∃ (θ C : ℝ) (hF : BiasedQuasipolyFourierDecayQ q (1 - lam⁻¹))
        (hT : TailCollisionL2Q q (1 - lam⁻¹) θ C),
        Real.log (q : ℝ) / geomEntropy (1 - lam⁻¹) < θ ∧ θ < 1 ∧ 0 < C ∧
        hT.c_tail < 2 * hF.c_F)
    (h_kernel : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      ∃ S : ℕ, 4 ≤ S ∧ ∀ b₀ : ℕ, 4 * S ≤ b₀ →
        Nonempty (SparseWordKernelQ q lam S b₀)) :
    Tendsto (fun k : ℕ => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      atTop (nhds (lamCrit (q : ℝ))) := by
  refine tendsto_lambdaK_q_of_sparseWordKernelQ_and_l1MixingQ hq hq5 hW ?_
  intro lam hlam
  rcases h_fourier_tail lam hlam with ⟨θ, C, hF, hT, hθ_lo, hθ_hi, hC, h_couple⟩
  rcases h_kernel lam hlam with ⟨S, hS, hK_all⟩
  have hθ0 : 0 < θ := lt_trans (supercritical_theta_nonempty hq5 hlam).1 hθ_lo
  refine ⟨S, hS, fun b₀ hb₀ => ?_⟩
  rcases hK_all b₀ hb₀ with ⟨hK⟩
  refine ⟨hK, hK.κ + 1, by linarith, ?_⟩
  exact l1MixingQ_of_fourierDecay_and_tailCollisionL2Q hq hq5 hW hlam.1 hθ0 hθ_hi hC hF hT
    h_couple (hK.κ + 1)

end CollatzAnalytic
