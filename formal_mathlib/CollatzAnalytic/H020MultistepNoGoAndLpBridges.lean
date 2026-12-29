module

public import CollatzAnalytic.H019Wall6AndTailL2Bridge
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-!
# H020 — Universal Multi-Step Intra-Shell `L^p` No-Go Theorem (`W7`), Output-Trimmed `L^p` Fourier Bridge (`T2-Lp`), and Hölder-Interpolated `L^p_z` Kernel Weakening (`S3-Lp`)

This module formalizes all three consolidated analytical pillars of Hypothesis `H020`:

1. **Pillar `W7` (Wall #7 — Universal Multi-Step Intra-Shell `L^p` No-Go Theorem):**
   - For every odd integer `q ≥ 3` (including every odd prime `q ≥ 5`, with no non-Wieferich
     hypothesis required), every tilt `ρ ∈ (0, 1)`, every fixed step count `m ≥ 1`, and every
     exponent `1 < p < ∞`, defines the exact `m`-step tilted Syracuse density transfer operator
     `syracuseTransferZMod q ρ m n : (ZMod (q^n) → ℝ) → (ZMod (q^(n+m)) → ℝ)` and proves exact
     invariance on the zero-conditional-expectation intra-shell subspace `IsIntraShell q n`
     (equivalent via Plancherel to the primitive Fourier shell `S_n` when `p = 2`) as well as
     exact stationarity `syracuseTransferZMod q ρ m n (ringDensityQ q ρ n) = ringDensityQ q ρ (n+m)`.
   - Proves the universal finite-level `L^p` upper bound
     `ringLpNorm q (n + m) p (P_m g) ≤ ringLpNorm q m p (ringDensityQ q ρ m) * ringLpNorm q n p g`
     for all `n ≥ 1`, `m ≥ 1`, `1 ≤ p`, and every `g : ZMod (q^n) → ℝ`.
   - Constructs an explicit Baumslag–Solitar `BS(1, 2)` Følner family in exact natural/modular
     arithmetic paired with the real mean-zero `⟨2⟩`-invariant top-digit wave `q · 1_{t=0} - 1`
     to prove the matching asymptotic lower bound on `IsIntraShell q n`, yielding the exact limit
     `lim_{n → ∞} intraShellOpNorm q ρ m n p = ringLpNorm q m p (ringDensityQ q ρ m)`.
   - Proves the universal floor
     `1 < (q / orderOf (2 : ZMod q)) ^ (1 - p⁻¹) ≤ ringLpNorm q 1 p (ringDensityQ q ρ 1) ≤ ringLpNorm q m p (ringDensityQ q ρ m)`,
     permanently ruling out fixed-`m` multi-step intra-shell operator-norm contraction for all
     odd `q ≥ 3`, all `ρ ∈ (0, 1)`, all `m ≥ 1`, and all `1 < p < ∞`.
2. **Pillar `T2-Lp` (Output-Trimmed `L^p` Bridge `BiasedQuasipolyFourierDecayQ + TailCollisionLpQ → L1MixingQ`):**
   - Defines `TailCollisionLpQ q ρ θ C p` (`1 < p ≤ 2`) on `H019`'s `tailProbW`, proves it is
     strictly weaker than `TailCollisionL2Q`, proves supercritical exponential `L^p` diagonal
     decay, and closes the output-trimmed `L^p` Parseval bridge under coupling
     `c_tail < 2 * (p - 1) * c_F` to construct `L1MixingQ q _ lam A` for every `A : ℝ` and
     generalized Krasikov–Lagarias convergence `lambdaK_q q k → lamCrit q` (eliminating `E1`
     `α_2(5) > 1` from the `q = 5` bridge).
3. **Pillar `S3-Lp` (One-Sided `LowerCoreWitnessQ` & Hölder-Interpolated `L^p_z` Kernel Weakening):**
   - Formalizes `LowerCoreWitnessQ` (one-sided telescoping sufficient for `IsPersistentCylinder`
     and `lambdaK_q q k → lamCrit q`), defines `SparseWordKernelLpQ` (strictly weaker than
     `SparseWordKernelQ`) and `DensityLpQ`, and proves `CoreWitnessQ` and KL convergence whenever
     `p⁻¹ + s⁻¹ < 1`.
-/

noncomputable section

open scoped BigOperators Topology Classical
open Finset Filter Topology Set

namespace CollatzAnalytic

open ZAdic

private lemma neZero_of_one_le {q : ℕ} (hq : 1 ≤ q) : NeZero q := ⟨by omega⟩

private lemma neZero_pow_of_one_le {q : ℕ} (hq : 1 ≤ q) (k : ℕ) : NeZero (q ^ k) :=
  ⟨pow_ne_zero k (by omega)⟩

private lemma ringMeanQ_castZModPow {q n₁ n₂ : ℕ} [NeZero q] (h : n₁ = n₂)
    (f : ZMod (q ^ n₂) → ℝ) :
    ringMeanQ q n₁ (fun y => f (castZModPow h y)) = ringMeanQ q n₂ f := by
  subst h; simp [castZModPow_rfl]

private lemma castZModPow_wordEvalZMod {q n₁ n₂ : ℕ} (h : n₁ = n₂) (w : List ℕ) :
    castZModPow h (wordEvalZMod q n₁ w) = wordEvalZMod q n₂ w := by
  subst h; simp [castZModPow_rfl]

private lemma castZModPow_inv2Mod {q n₁ n₂ : ℕ} (h : n₁ = n₂) :
    castZModPow h (inv2Mod q n₁) = inv2Mod q n₂ := by
  subst h; simp [castZModPow_rfl]

private lemma zmod_pow_zero_eq_zero {q : ℕ} (z : ZMod (q ^ 0)) : z = 0 := by
  have : Subsingleton (ZMod (q ^ 0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim z 0

private lemma wordStepZMod_eq_of_nil {q n : ℕ} (w : List ℕ) (hw : w = [])
    (y : ZMod (q ^ (n + w.length))) :
    wordStepZMod q w n y = some (castZModPow (by rw [hw]; simp) y) := by
  subst hw; simp [wordStepZMod, castZModPow_rfl]

private def finConsEquiv (m : ℕ) : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, fun i => w i.succ)
  left_inv := fun ⟨_, _⟩ => by ext <;> simp
  right_inv w := by funext i; refine Fin.cases ?_ ?_ i <;> simp

/-- Finite box of length-`m` words with every entry `≤ M`. -/
def boxWords (m M : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun _ : Fin m => Finset.range (M + 1))

/-! ## Section 0 — Discrete Haar-Normalized `L^p` Infrastructure on `ZMod (q^k)` -/

/-- Haar-normalized `p`-th moment `q^{-k} ∑_{y : ZMod (q^k)} |g y|^p`. -/
def ringLpPow (q k : ℕ) [NeZero q] (p : ℝ) (g : ZMod (q ^ k) → ℝ) : ℝ :=
  ringMeanQ q k (fun y => |g y| ^ p)

/-- Haar-normalized discrete `L^p` norm `(q^{-k} ∑_{y : ZMod (q^k)} |g y|^p)^{1/p}`. -/
def ringLpNorm (q k : ℕ) [NeZero q] (p : ℝ) (g : ZMod (q ^ k) → ℝ) : ℝ :=
  (ringLpPow q k p g) ^ p⁻¹

lemma ringLpPow_nonneg {q k : ℕ} [NeZero q] (p : ℝ) (g : ZMod (q ^ k) → ℝ) :
    0 ≤ ringLpPow q k p g := by
  unfold ringLpPow ringMeanQ
  exact div_nonneg (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (abs_nonneg _) p) (by positivity)

lemma ringLpNorm_nonneg {q k : ℕ} [NeZero q] (p : ℝ) (g : ZMod (q ^ k) → ℝ) :
    0 ≤ ringLpNorm q k p g :=
  Real.rpow_nonneg (ringLpPow_nonneg p g) _

lemma ringLpNorm_rpow_eq {q k : ℕ} [NeZero q] {p : ℝ} (hp : 0 < p) (g : ZMod (q ^ k) → ℝ) :
    (ringLpNorm q k p g) ^ p = ringLpPow q k p g := by
  unfold ringLpNorm
  rw [← Real.rpow_mul (ringLpPow_nonneg p g), inv_mul_cancel₀ hp.ne', Real.rpow_one]

lemma ringLpNorm_two_sq {q k : ℕ} [NeZero q] (g : ZMod (q ^ k) → ℝ) :
    (ringLpNorm q k 2 g) ^ 2 = ringMeanQ q k (fun y => (g y) ^ 2) := by
  have h1 : (ringLpNorm q k 2 g) ^ (2 : ℝ) = ringLpPow q k 2 g :=
    ringLpNorm_rpow_eq (by norm_num) g
  rw [show (ringLpNorm q k 2 g) ^ 2 = (ringLpNorm q k 2 g) ^ (2 : ℝ) by norm_cast, h1]
  unfold ringLpPow ringMeanQ
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [show |g y| ^ (2 : ℝ) = |g y| ^ (2 : ℕ) by norm_cast, sq_abs]

lemma ringLpPow_pos_of_exists_ne_zero {q k : ℕ} [NeZero q] (hq : 1 ≤ q) {p : ℝ} (_hp : 0 < p)
    {g : ZMod (q ^ k) → ℝ} (hne : ∃ y, g y ≠ 0) :
    0 < ringLpPow q k p g := by
  have : NeZero (q ^ k) := neZero_pow_of_one_le hq k
  rcases hne with ⟨y₀, hy₀⟩
  unfold ringLpPow ringMeanQ
  refine div_pos ?_ (by positivity)
  have hterm : 0 < |g y₀| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hy₀) p
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun y _ => Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ y₀))

lemma ringLpNorm_pos_of_exists_ne_zero {q k : ℕ} [NeZero q] (hq : 1 ≤ q) {p : ℝ} (hp : 0 < p)
    {g : ZMod (q ^ k) → ℝ} (hne : ∃ y, g y ≠ 0) :
    0 < ringLpNorm q k p g :=
  Real.rpow_pos_of_pos (ringLpPow_pos_of_exists_ne_zero hq hp hne) _

lemma ringLpNorm_le_of_le {q k : ℕ} [NeZero q] {p : ℝ} (hp : 0 < p)
    {f g : ZMod (q ^ k) → ℝ} (h : ∀ y, |f y| ≤ |g y|) :
    ringLpNorm q k p f ≤ ringLpNorm q k p g := by
  unfold ringLpNorm ringLpPow ringMeanQ
  refine Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity))
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => Real.rpow_le_rpow (abs_nonneg _) (h y) hp.le) (by positivity))
    (inv_nonneg.mpr hp.le)

lemma ringLpNorm_le_const {q k : ℕ} [NeZero q] (hq : 1 ≤ q) {p : ℝ} (hp : 0 < p)
    {g : ZMod (q ^ k) → ℝ} {K : ℝ} (hK : 0 ≤ K) (hle : ∀ y, |g y| ≤ K) :
    ringLpNorm q k p g ≤ K := by
  have : NeZero (q ^ k) := neZero_pow_of_one_le hq k
  have hpow : ringLpPow q k p g ≤ K ^ p := by
    unfold ringLpPow ringMeanQ
    have hsum : ∑ y : ZMod (q ^ k), |g y| ^ p ≤ (q : ℝ) ^ k * K ^ p := by
      calc
        ∑ y : ZMod (q ^ k), |g y| ^ p
          ≤ ∑ _y : ZMod (q ^ k), K ^ p :=
            Finset.sum_le_sum fun y _ => Real.rpow_le_rpow (abs_nonneg _) (hle y) hp.le
        _ = (q : ℝ) ^ k * K ^ p := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ k)).mpr (by linarith)
  calc
    ringLpNorm q k p g = (ringLpPow q k p g) ^ p⁻¹ := rfl
    _ ≤ (K ^ p) ^ p⁻¹ := Real.rpow_le_rpow (ringLpPow_nonneg p g) hpow (inv_nonneg.mpr hp.le)
    _ = K := by rw [← Real.rpow_mul hK, mul_inv_cancel₀ hp.ne', Real.rpow_one]

lemma ringLpNorm_comp_proj {q n m : ℕ} [NeZero q] (hq : 1 ≤ q) (hmn : m ≤ n) (p : ℝ)
    (g : ZMod (q ^ m) → ℝ) :
    ringLpNorm q n p (fun y => g (projZMod q n m hmn y)) = ringLpNorm q m p g := by
  unfold ringLpNorm ringLpPow
  rw [ringMeanQ_comp_proj hq hmn (fun z => |g z| ^ p)]

/-- Discrete Minkowski triangle inequality for `ringLpNorm` (`1 ≤ p`). -/
lemma ringLpNorm_add_le {q k : ℕ} [NeZero q] (hq : 1 ≤ q) {p : ℝ} (hp : 1 ≤ p)
    (f g : ZMod (q ^ k) → ℝ) :
    ringLpNorm q k p (fun y => f y + g y) ≤ ringLpNorm q k p f + ringLpNorm q k p g := by
  have : NeZero (q ^ k) := neZero_pow_of_one_le hq k
  have hqk : (0 : ℝ) < (q : ℝ) ^ k := by positivity
  have hden : 0 < ((q : ℝ) ^ k) ^ (1 / p) := Real.rpow_pos_of_pos hqk _
  have hrewrite : ∀ h : ZMod (q ^ k) → ℝ,
      ringLpNorm q k p h = (∑ y : ZMod (q ^ k), |h y| ^ p) ^ (1 / p) / ((q : ℝ) ^ k) ^ (1 / p) := by
    intro h
    unfold ringLpNorm ringLpPow ringMeanQ
    rw [← one_div, Real.div_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hqk.le]
  rw [hrewrite, hrewrite, hrewrite, ← add_div]
  exact div_le_div_of_nonneg_right (Real.Lp_add_le Finset.univ f g hp) hden.le

lemma ringLpNorm_sub_ge {q k : ℕ} [NeZero q] (hq : 1 ≤ q) {p : ℝ} (hp : 1 ≤ p)
    (f g : ZMod (q ^ k) → ℝ) :
    ringLpNorm q k p f - ringLpNorm q k p g ≤ ringLpNorm q k p (fun y => f y + g y) := by
  have hneg : ringLpNorm q k p (fun y => -g y) = ringLpNorm q k p g := by
    unfold ringLpNorm ringLpPow ringMeanQ
    congr 1; congr 1
    refine Finset.sum_congr rfl fun y _ => by dsimp only; rw [abs_neg]
  have htri := ringLpNorm_add_le hq hp (fun y => f y + g y) (fun y => -g y)
  have hsimp : (fun y => f y + g y + -g y) = f := by funext y; ring
  rw [hsimp, hneg] at htri
  linarith

/-- Weighted finite Jensen / Hölder inequality without division by `∑ w`:
for `w i ≥ 0`, `a i ≥ 0`, `1 ≤ p`, `(∑ w i * a i)^p ≤ (∑ w i)^(p - 1) * (∑ w i * (a i)^p)`. -/
lemma sum_mul_rpow_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, w i * a i) ^ p ≤
      (∑ i ∈ s, w i) ^ (p - 1) * ∑ i ∈ s, w i * (a i) ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp
  · have hp0 : 0 < p := by linarith
    set p' : ℝ := p / (p - 1)
    have hp'_gt1 : 1 < p' := by
      dsimp only [p']
      rw [one_lt_div (by linarith : 0 < p - 1)]
      linarith
    have hp'_pos : 0 < p' := by linarith
    have hconj : p'.HolderConjugate p := by
      refine Real.holderConjugate_iff.mpr ⟨hp'_gt1, ?_⟩
      dsimp only [p']
      field_simp [hp0.ne', (show p - 1 ≠ 0 by linarith)]
      ring
    let f : ι → ℝ := fun i => (w i) ^ (1 / p')
    let g : ι → ℝ := fun i => (w i) ^ (1 / p) * a i
    have hfg : ∀ i ∈ s, w i * a i = f i * g i := fun i hi => by
      dsimp only [f, g]
      have hsum_exp : 1 / p' + 1 / p = 1 := by
        simpa [one_div] using hconj.inv_add_inv_eq_one
      rw [← mul_assoc, ← Real.rpow_add' (hw i hi) (by rw [hsum_exp]; norm_num), hsum_exp, Real.rpow_one]
    have hfp : ∀ i ∈ s, |f i| ^ p' = w i := fun i hi => by
      dsimp only [f]
      rw [abs_of_nonneg (Real.rpow_nonneg (hw i hi) _), ← Real.rpow_mul (hw i hi),
        one_div_mul_cancel hp'_pos.ne', Real.rpow_one]
    have hgp : ∀ i ∈ s, |g i| ^ p = w i * (a i) ^ p := fun i hi => by
      dsimp only [g]
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw i hi) _) (ha i hi)),
        Real.mul_rpow (Real.rpow_nonneg (hw i hi) _) (ha i hi), ← Real.rpow_mul (hw i hi),
        one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hhol := Real.inner_le_Lp_mul_Lq s f g hconj
    rw [← Finset.sum_congr rfl hfg, Finset.sum_congr rfl hfp, Finset.sum_congr rfl hgp] at hhol
    have hsum_wa_nn : 0 ≤ ∑ i ∈ s, w i * a i := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (ha i hi)
    have hsum_w_nn : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
    have hsum_wap_nn : 0 ≤ ∑ i ∈ s, w i * (a i) ^ p :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (ha i hi) p)
    have hpow := Real.rpow_le_rpow hsum_wa_nn hhol hp0.le
    rw [Real.mul_rpow (Real.rpow_nonneg hsum_w_nn _) (Real.rpow_nonneg hsum_wap_nn _),
      ← Real.rpow_mul hsum_w_nn, ← Real.rpow_mul hsum_wap_nn] at hpow
    have hexp1 : 1 / p' * p = p - 1 := by
      dsimp only [p']
      field_simp [hp0.ne', (show p - 1 ≠ 0 by linarith)]
    have hexp2 : 1 / p * p = 1 := one_div_mul_cancel hp0.ne'
    rw [hexp1, hexp2, Real.rpow_one] at hpow
    exact hpow

/-- Discrete Hölder inequality on `ringMeanQ`. -/
lemma ringMeanQ_mul_le_ringLpNorm {q k : ℕ} [NeZero q] (hq : 1 ≤ q) {p p' : ℝ}
    (hconj : p.HolderConjugate p') (f g : ZMod (q ^ k) → ℝ) :
    ringMeanQ q k (fun y => f y * g y) ≤ ringLpNorm q k p f * ringLpNorm q k p' g := by
  have : NeZero (q ^ k) := neZero_pow_of_one_le hq k
  have hqk : (0 : ℝ) < (q : ℝ) ^ k := by positivity
  have hhol := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (ZMod (q ^ k))) f g hconj
  have hden : ((q : ℝ) ^ k) ^ (1 / p) * ((q : ℝ) ^ k) ^ (1 / p') = (q : ℝ) ^ k := by
    rw [← Real.rpow_add hqk]
    have h1 : 1 / p + 1 / p' = 1 := by simpa [one_div] using hconj.inv_add_inv_eq_one
    rw [h1, Real.rpow_one]
  unfold ringLpNorm ringLpPow ringMeanQ
  rw [← one_div, ← one_div,
    Real.div_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hqk.le,
    Real.div_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hqk.le,
    div_mul_div_comm, hden]
  exact div_le_div_of_nonneg_right hhol hqk.le

/-- `L^1`–`L^s` Hölder interpolation on `ZMod (q^k)`: for `1 < r < s`, letting
`θ = (1 - r⁻¹) / (1 - s⁻¹) ∈ (0, 1)`, `‖h‖_{L^r} ≤ (ringMeanQ |h|)^{1-θ} * ‖h‖_{L^s}^θ`. -/
lemma ringLpNorm_interp_l1_ls {q k : ℕ} [NeZero q] (hq : 1 ≤ q) {r s : ℝ}
    (hr1 : 1 < r) (hrs : r < s) (h : ZMod (q ^ k) → ℝ) :
    let θ : ℝ := (1 - r⁻¹) / (1 - s⁻¹)
    ringLpNorm q k r h ≤
      (ringMeanQ q k (fun y => |h y|)) ^ (1 - θ) * (ringLpNorm q k s h) ^ θ := by
  intro θ
  have hr0 : 0 < r := by linarith
  have hs1 : 1 < s := lt_trans hr1 hrs
  have hs0 : 0 < s := by linarith
  have hinv_lt : s⁻¹ < r⁻¹ := inv_strictAnti₀ hr0 hrs
  have h1s_pos : 0 < 1 - s⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hs1)
  have h1r_pos : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr1)
  have hθ_pos : 0 < θ := div_pos h1r_pos h1s_pos
  have hθ_lt1 : θ < 1 := (div_lt_one h1s_pos).mpr (by linarith)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hr_comb : (1 - θ) + θ / s = r⁻¹ := by
    dsimp only [θ]
    field_simp [h1s_pos.ne', hs0.ne', hr0.ne']
    ring
  set a : ℝ := (r * (1 - θ))⁻¹
  set b : ℝ := s / (r * θ)
  have ha_gt1 : 1 < a := by
    dsimp only [a]
    refine one_lt_inv_iff₀.mpr ⟨mul_pos hr0 h1θ_pos, ?_⟩
    have h1 : r * (1 - θ) < r * ((1 - θ) + θ / s) := by
      have : 0 < θ / s := div_pos hθ_pos hs0
      nlinarith
    rw [hr_comb, mul_inv_cancel₀ hr0.ne'] at h1
    exact h1
  have hab_conj : a.HolderConjugate b := by
    refine Real.holderConjugate_iff.mpr ⟨ha_gt1, ?_⟩
    dsimp only [a, b]
    rw [inv_inv, inv_div]
    calc
      r * (1 - θ) + r * θ / s = r * ((1 - θ) + θ / s) := by ring
      _ = r * r⁻¹ := by rw [hr_comb]
      _ = 1 := mul_inv_cancel₀ hr0.ne'
  have hpt : ∀ y : ZMod (q ^ k), |h y| ^ r = |h y| ^ (r * (1 - θ)) * |h y| ^ (r * θ) := fun y => by
    rw [← Real.rpow_add' (abs_nonneg _) (by nlinarith : r * (1 - θ) + r * θ ≠ 0)]
    congr 1; ring
  have hmean_hol := ringMeanQ_mul_le_ringLpNorm hq hab_conj
    (fun y => |h y| ^ (r * (1 - θ))) (fun y => |h y| ^ (r * θ))
  have hLHS : ringLpPow q k r h =
      ringMeanQ q k (fun y => |h y| ^ (r * (1 - θ)) * |h y| ^ (r * θ)) := by
    unfold ringLpPow ringMeanQ
    congr 1; exact Finset.sum_congr rfl fun y _ => hpt y
  have hF1 : ringLpNorm q k a (fun y => |h y| ^ (r * (1 - θ))) =
      (ringMeanQ q k (fun y => |h y|)) ^ (r * (1 - θ)) := by
    unfold ringLpNorm ringLpPow
    have hpow_eq : (fun y : ZMod (q ^ k) => |(|h y| ^ (r * (1 - θ)))| ^ a) = fun y => |h y| := by
      funext y
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
      dsimp only [a]
      rw [mul_inv_cancel₀ (mul_pos hr0 h1θ_pos).ne', Real.rpow_one]
    rw [hpow_eq]
    dsimp only [a]
    rw [inv_inv]
  have hF2 : ringLpNorm q k b (fun y => |h y| ^ (r * θ)) =
      (ringLpPow q k s h) ^ (r * θ / s) := by
    unfold ringLpNorm ringLpPow
    have hpow_eq : (fun y : ZMod (q ^ k) => |(|h y| ^ (r * θ))| ^ b) = fun y => |h y| ^ s := by
      funext y
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
      dsimp only [b]
      rw [mul_div_cancel₀ _ (mul_pos hr0 hθ_pos).ne']
    rw [hpow_eq]
    dsimp only [b]
    rw [inv_div]
  rw [← hLHS, hF1, hF2] at hmean_hol
  have hL1_nn : 0 ≤ ringMeanQ q k (fun y => |h y|) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have hLp_nn : 0 ≤ ringLpPow q k s h := ringLpPow_nonneg s h
  have hpow := Real.rpow_le_rpow (ringLpPow_nonneg r h) hmean_hol (inv_nonneg.mpr hr0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hL1_nn _) (Real.rpow_nonneg hLp_nn _),
    ← Real.rpow_mul hL1_nn, ← Real.rpow_mul hLp_nn] at hpow
  have he1 : r * (1 - θ) * r⁻¹ = 1 - θ := by field_simp [hr0.ne']
  have he2 : r * θ / s * r⁻¹ = s⁻¹ * θ := by field_simp [hr0.ne', hs0.ne']
  rw [he1, he2, Real.rpow_mul hLp_nn] at hpow
  exact hpow

/-- Conditional expectation contracts `ringLpPow` for every `1 ≤ p`. -/
lemma ringLpPow_condExpZMod_le {q n m : ℕ} [NeZero q] (hq : 1 ≤ q) (hmn : m ≤ n) {p : ℝ}
    (hp : 1 ≤ p) (h : ZMod (q ^ n) → ℝ) :
    ringLpPow q n p (condExpZMod q n m hmn h) ≤ ringLpPow q n p h := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le hq n
  have : NeZero (q ^ m) := neZero_pow_of_one_le hq m
  have : NeZero (q ^ (n - m)) := neZero_pow_of_one_le hq (n - m)
  have hqnm_pos : (0 : ℝ) < (q : ℝ) ^ (n - m) := by positivity
  have hpt : ∀ a : ZMod (q ^ m),
      ∑ k : ZMod (q ^ (n - m)), |condExpZMod q n m hmn h (fiberLift q n m a k)| ^ p ≤
        ∑ k : ZMod (q ^ (n - m)), |h (fiberLift q n m a k)| ^ p := by
    intro a
    have hconst : ∀ k : ZMod (q ^ (n - m)),
        condExpZMod q n m hmn h (fiberLift q n m a k) =
          ((q : ℝ) ^ (n - m))⁻¹ * ∑ j : ZMod (q ^ (n - m)), h (fiberLift q n m a j) := by
      intro k
      rw [condExpZMod_eq hq hmn]
      have hproj : projZMod q n m hmn (fiberLift q n m a k) = a := by
        unfold fiberLift
        simp only [map_add, map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val]
        have hzero : (q : ZMod (q ^ m)) ^ m = 0 := by
          rw [← Nat.cast_pow, ZMod.natCast_self]
        rw [hzero, zero_mul, add_zero]
      rw [hproj, sum_projZMod_fiber hq hmn a h]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
    have habs : |((q : ℝ) ^ (n - m))⁻¹ * ∑ j : ZMod (q ^ (n - m)), h (fiberLift q n m a j)| ≤
        ∑ j : ZMod (q ^ (n - m)), ((q : ℝ) ^ (n - m))⁻¹ * |h (fiberLift q n m a j)| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hqnm_pos), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hqnm_pos.le)
    have hjen := sum_mul_rpow_le (Finset.univ : Finset (ZMod (q ^ (n - m))))
      (fun _ => ((q : ℝ) ^ (n - m))⁻¹) (fun j => |h (fiberLift q n m a j)|)
      (fun _ _ => inv_nonneg.mpr hqnm_pos.le) (fun _ _ => abs_nonneg _) hp
    have hsum_w : (∑ _j : ZMod (q ^ (n - m)), ((q : ℝ) ^ (n - m))⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
        mul_inv_cancel₀ hqnm_pos.ne']
    rw [hsum_w, Real.one_rpow, one_mul] at hjen
    have hpow := (Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)).trans hjen
    rw [← Finset.mul_sum] at hpow
    calc
      (q : ℝ) ^ (n - m) *
          |((q : ℝ) ^ (n - m))⁻¹ * ∑ j : ZMod (q ^ (n - m)), h (fiberLift q n m a j)| ^ p
        ≤ (q : ℝ) ^ (n - m) *
            (((q : ℝ) ^ (n - m))⁻¹ * ∑ j : ZMod (q ^ (n - m)), |h (fiberLift q n m a j)| ^ p) :=
          mul_le_mul_of_nonneg_left hpow hqnm_pos.le
      _ = ∑ j : ZMod (q ^ (n - m)), |h (fiberLift q n m a j)| ^ p := by
          rw [← mul_assoc, mul_inv_cancel₀ hqnm_pos.ne', one_mul]
  have hfib_sum : ∀ F : ZMod (q ^ n) → ℝ,
      ∑ y : ZMod (q ^ n), F y =
        ∑ a : ZMod (q ^ m), ∑ k : ZMod (q ^ (n - m)), F (fiberLift q n m a k) := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun y : ZMod (q ^ n) => projZMod q n m hmn y) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => sum_projZMod_fiber hq hmn a F
  unfold ringLpPow ringMeanQ
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [hfib_sum, hfib_sum]
  exact Finset.sum_le_sum fun a _ => hpt a

/-- Monotonicity of stationary `L^p` norms along the projective tower: `‖π_m‖_{L^p} ≤ ‖π_n‖_{L^p}`. -/
lemma ringLpNorm_ringDensityQ_mono {q m n : ℕ} [NeZero q] (hq : 1 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hmn : m ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    ringLpNorm q m p (ringDensityQ q ρ m) ≤ ringLpNorm q n p (ringDensityQ q ρ n) := by
  have hcomp : ringLpPow q m p (ringDensityQ q ρ m) =
      ringLpPow q n p (condExpZMod q n m hmn (ringDensityQ q ρ n)) := by
    have hfun : condExpZMod q n m hmn (ringDensityQ q ρ n) =
        fun y => ringDensityQ q ρ m (projZMod q n m hmn y) := by
      funext y; exact condExpZMod_ringDensityQ hq hρ0 hρ1 hmn y
    rw [hfun]
    unfold ringLpPow
    exact (ringMeanQ_comp_proj hq hmn (fun z => |ringDensityQ q ρ m z| ^ p)).symm
  unfold ringLpNorm
  rw [hcomp]
  exact Real.rpow_le_rpow (ringLpPow_nonneg p _)
    (ringLpPow_condExpZMod_le hq hmn hp (ringDensityQ q ρ n)) (inv_nonneg.mpr (by linarith))

/-! ## Section 1 — Pillar `W7`: Universal Multi-Step Intra-Shell `L^p` No-Go Theorem -/

/-- The intra-shell (top-digit, zero conditional expectation) subspace `V_n ⊆ (ZMod (q^n) → ℝ)`. -/
def IsIntraShell (q n : ℕ) (_hn : 1 ≤ n) (g : ZMod (q ^ n) → ℝ) : Prop :=
  ∀ y : ZMod (q ^ n), condExpZMod q n (n - 1) (Nat.sub_le n 1) g y = 0

/-- Exact Fourier characterization: every `g ∈ V_n` vanishes on all non-primitive modes `q ∣ ξ.val`. -/
lemma ringHat_eq_zero_of_isIntraShell_of_dvd {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    {g : ZMod (q ^ n) → ℝ} (hg : IsIntraShell q n hn g)
    (ξ : ZMod (q ^ n)) (hdvd : q ∣ ξ.val) :
    ringHat q n g ξ = 0 := by
  have hsub : (fun y => g y - condExpZMod q n (n - 1) (Nat.sub_le n 1) g y) = g := by
    funext y; rw [hg y, sub_zero]
  have h1 := ringHat_sub_condExpZMod hq (Nat.sub_le n 1) g ξ
  rw [hsub] at h1
  have hpow : q ^ (n - (n - 1)) = q := by
    have : n - (n - 1) = 1 := by omega
    rw [this, pow_one]
  rw [hpow, ite_eq_left hdvd] at h1
  exact h1

/-- Exact fiber-shift characterization of `IsIntraShell`. -/
lemma isIntraShell_iff_sum_top_shift {q n : ℕ} [NeZero q] (hq : 1 ≤ q) (hn : 1 ≤ n)
    (g : ZMod (q ^ n) → ℝ) :
    IsIntraShell q n hn g ↔
      ∀ y : ZMod (q ^ n),
        ∑ t : ZMod q, g (y + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n))) = 0 := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le hq n
  have : NeZero (q ^ (n - 1)) := neZero_pow_of_one_le hq (n - 1)
  have hsub1 : n - (n - 1) = 1 := by omega
  have : NeZero (q ^ (n - (n - 1))) := neZero_pow_of_one_le hq _
  have hqpos : (0 : ℝ) < (q : ℝ) ^ (n - (n - 1)) := by positivity
  have hfib_eq : ∀ y : ZMod (q ^ n),
      ∑ y' ∈ Finset.univ.filter (fun y' : ZMod (q ^ n) =>
          projZMod q n (n - 1) (Nat.sub_le n 1) y' = projZMod q n (n - 1) (Nat.sub_le n 1) y), g y' =
        ∑ t : ZMod q, g (y + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n))) := by
    intro y
    symm
    refine Finset.sum_bij'
      (fun t _ => y + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)))
      (fun y' _ => (((y' - y).val / q ^ (n - 1) : ℕ) : ZMod q))
      ?_ ?_ ?_ ?_ ?_
    · intro t _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast]
      have hzero : (q : ZMod (q ^ (n - 1))) ^ (n - 1) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hzero, zero_mul, add_zero]
    · intro _ _; exact Finset.mem_univ _
    · intro t _
      have hdiff : y + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)) - y =
          ((q ^ (n - 1) * t.val : ℕ) : ZMod (q ^ n)) := by
        push_cast; ring
      rw [hdiff]
      have hlt : q ^ (n - 1) * t.val < q ^ n := by
        have ht : t.val < q := t.val_lt
        have hpow : q ^ n = q ^ (n - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hn]
        rw [hpow]
        exact Nat.mul_lt_mul_of_pos_left ht (Nat.pow_pos (by omega : 0 < q))
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (Nat.pow_pos (by omega : 0 < q)),
        ZMod.natCast_zmod_val]
    · intro y' hy'
      have hproj : projZMod q n (n - 1) (Nat.sub_le n 1) (y' - y) = 0 := by
        rw [map_sub, (Finset.mem_filter.mp hy').2, sub_self]
      have hmod0 : (y' - y).val % q ^ (n - 1) = 0 := by
        have h1 := val_projZMod hq (Nat.sub_le n 1) (y' - y)
        rw [hproj, ZMod.val_zero] at h1
        exact h1.symm
      have hdiv_lt : (y' - y).val / q ^ (n - 1) < q := by
        have hlt : (y' - y).val < q ^ (n - 1) * q :=
          lt_of_lt_of_eq (y' - y).val_lt (by rw [← pow_succ, Nat.sub_add_cancel hn])
        exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < q))).mpr (by linarith)
      have hval_eq : ((((y' - y).val / q ^ (n - 1) : ℕ) : ZMod q)).val = (y' - y).val / q ^ (n - 1) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      rw [hval_eq]
      have hdm := Nat.div_add_mod (y' - y).val (q ^ (n - 1))
      rw [hmod0, add_zero] at hdm
      have hcast : (q : ZMod (q ^ n)) ^ (n - 1) * (((y' - y).val / q ^ (n - 1) : ℕ) : ZMod (q ^ n)) = y' - y := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, hdm, ZMod.natCast_zmod_val]
      rw [hcast, add_sub_cancel]
    · intro _ _; rfl
  constructor
  · intro hg y
    have h0 := hg y
    rw [condExpZMod_eq hq (Nat.sub_le n 1), hfib_eq y, mul_eq_zero] at h0
    exact h0.resolve_left (inv_ne_zero hqpos.ne')
  · intro hsum y
    rw [condExpZMod_eq hq (Nat.sub_le n 1), hfib_eq y, hsum y, mul_zero]

/-- Single length-`m` word transport on `ZMod (q^(n + m))` indexed by `w : Fin m → ℕ`. -/
def wordLenTransportZMod (q : ℕ) (ρ : ℝ) (m n : ℕ) (w : Fin m → ℕ)
    (g : ZMod (q ^ n) → ℝ) (y : ZMod (q ^ (n + m))) : ℝ :=
  wordTransportZMod q ρ (List.ofFn w) n g (castZModPow (by simp) y)

/-- Restricted `m`-step Syracuse transfer operator summing over words `w ∈ S ⊆ (Fin m → ℕ)`. -/
def syracuseTransferRestrictZMod (q : ℕ) (ρ : ℝ) (m n : ℕ) (S : Set (Fin m → ℕ))
    (g : ZMod (q ^ n) → ℝ) (y : ZMod (q ^ (n + m))) : ℝ :=
  ∑' w : Fin m → ℕ, if w ∈ S then wordLenTransportZMod q ρ m n w g y else 0

/-- Full `m`-step tilted Syracuse density transfer operator `P_m : (ZMod (q^n) → ℝ) → (ZMod (q^(n+m)) → ℝ)`. -/
def syracuseTransferZMod (q : ℕ) (ρ : ℝ) (m n : ℕ)
    (g : ZMod (q ^ n) → ℝ) (y : ZMod (q ^ (n + m))) : ℝ :=
  ∑' w : Fin m → ℕ, wordLenTransportZMod q ρ m n w g y

/-- Restricted `m`-step stationary density `π_m^{(S)}(u) = q^m ∑_{w ∈ S, Φ_m(w)=u} P_ρ(w)`. -/
def piRestrict (q : ℕ) (ρ : ℝ) (m : ℕ) (S : Set (Fin m → ℕ)) (u : ZMod (q ^ m)) : ℝ :=
  syracuseTransferRestrictZMod q ρ m 0 S (fun _ => 1) (castZModPow (Nat.zero_add m).symm u)

lemma hasSum_wordProbQ_ofFn {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ m : ℕ, HasSum (fun w : Fin m → ℕ => wordProbQ ρ (List.ofFn w)) 1 := by
  intro m
  induction m with
  | zero =>
    have hfun : (fun w : Fin 0 → ℕ => wordProbQ ρ (List.ofFn w)) = fun _ => 1 := by
      funext w
      have : List.ofFn w = [] := by simp
      rw [this, wordProbQ_nil]
    rw [hfun]
    have hsum_one : ∑ _ : Fin 0 → ℕ, (1 : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, nsmul_eq_mul, Nat.cast_one, mul_one]
    have h := hasSum_fintype (fun _ : Fin 0 → ℕ => (1 : ℝ))
    rw [hsum_one] at h
    exact h
  | succ m ih =>
    have hgeom : HasSum (fun a : ℕ => ρ * (1 - ρ) ^ a) 1 := by
      have h1 := (hasSum_geometric_of_lt_one (by linarith) (by linarith : 1 - ρ < 1)).mul_left ρ
      simpa [mul_inv_cancel₀ hρ0.ne'] using h1
    have hrow : ∀ a : ℕ, Summable (fun w : Fin m → ℕ => (ρ * (1 - ρ) ^ a) * wordProbQ ρ (List.ofFn w)) :=
      fun a => ih.summable.mul_left (ρ * (1 - ρ) ^ a)
    have houter : Summable (fun a : ℕ => ∑' w : Fin m → ℕ, (ρ * (1 - ρ) ^ a) * wordProbQ ρ (List.ofFn w)) := by
      have hrewrite : (fun a : ℕ => ∑' w : Fin m → ℕ, (ρ * (1 - ρ) ^ a) * wordProbQ ρ (List.ofFn w)) =
          fun a => ρ * (1 - ρ) ^ a := by
        funext a; rw [tsum_mul_left, ih.tsum_eq, mul_one]
      rw [hrewrite]; exact hgeom.summable
    have hnn_prod : ∀ p : ℕ × (Fin m → ℕ), 0 ≤ (ρ * (1 - ρ) ^ p.1) * wordProbQ ρ (List.ofFn p.2) :=
      fun p => mul_nonneg (mul_nonneg hρ0.le (pow_nonneg (by linarith) _)) (wordProbQ_nonneg hρ0.le hρ1.le _)
    have hprod_summ : Summable (fun p : ℕ × (Fin m → ℕ) => (ρ * (1 - ρ) ^ p.1) * wordProbQ ρ (List.ofFn p.2)) :=
      (summable_prod_of_nonneg hnn_prod).mpr ⟨hrow, houter⟩
    have hprod : HasSum (fun p : ℕ × (Fin m → ℕ) => (ρ * (1 - ρ) ^ p.1) * wordProbQ ρ (List.ofFn p.2)) 1 := by
      have hval : ∑' p : ℕ × (Fin m → ℕ), (ρ * (1 - ρ) ^ p.1) * wordProbQ ρ (List.ofFn p.2) = 1 := by
        rw [hprod_summ.tsum_prod]
        simp_rw [tsum_mul_left, ih.tsum_eq, mul_one]
        exact hgeom.tsum_eq
      have h := hprod_summ.hasSum
      rw [hval] at h
      exact h
    have hfun_eq : (fun p : ℕ × (Fin m → ℕ) => (ρ * (1 - ρ) ^ p.1) * wordProbQ ρ (List.ofFn p.2)) =
        (fun w : Fin (m + 1) → ℕ => wordProbQ ρ (List.ofFn w)) ∘ finConsEquiv m := by
      funext ⟨a, w⟩
      change (ρ * (1 - ρ) ^ a) * wordProbQ ρ (List.ofFn w) = wordProbQ ρ (List.ofFn (Fin.cons a w))
      rw [List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      exact (wordProbQ_cons ρ a (List.ofFn w)).symm
    rw [hfun_eq] at hprod
    exact ((finConsEquiv m).hasSum_iff).mp hprod

lemma summable_wordLenTransportZMod {q : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m n : ℕ) (g : ZMod (q ^ n) → ℝ) (y : ZMod (q ^ (n + m))) :
    Summable (fun w : Fin m → ℕ => wordLenTransportZMod q ρ m n w g y) := by
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hm : m = 0
    · subst hm; exact (hasSum_fintype _).summable
    · have hzero : (fun w : Fin m → ℕ => wordLenTransportZMod 0 ρ m n w g y) = fun _ => 0 := by
        funext w
        unfold wordLenTransportZMod wordTransportZMod
        have hlen_ne : (List.ofFn w).length ≠ 0 := by rw [List.length_ofFn]; exact hm
        rw [Nat.cast_zero, zero_pow hlen_ne, zero_mul, zero_mul]
      rw [hzero]
      exact summable_zero
  · have : NeZero q := ⟨hq0⟩
    have : NeZero (q ^ n) := neZero_pow_of_one_le (Nat.pos_of_ne_zero hq0) n
    set M : ℝ := ∑ z : ZMod (q ^ n), |g z|
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hdom : Summable (fun w : Fin m → ℕ => ((q : ℝ) ^ m * M) * wordProbQ ρ (List.ofFn w)) :=
      (hasSum_wordProbQ_ofFn hρ0 hρ1 m).summable.mul_left _
    refine Summable.of_norm_bounded hdom fun w => ?_
    unfold wordLenTransportZMod wordTransportZMod
    have hqpow : (q : ℝ) ^ (List.ofFn w).length = (q : ℝ) ^ m := by rw [List.length_ofFn]
    rw [Real.norm_eq_abs, hqpow, abs_mul,
      abs_of_nonneg (mul_nonneg (by positivity) (wordProbQ_nonneg hρ0.le hρ1.le _))]
    have helim : |Option.elim' 0 g (wordStepZMod q (List.ofFn w) n (castZModPow (by simp) y))| ≤ M := by
      cases wordStepZMod q (List.ofFn w) n (castZModPow (by simp) y) with
      | none => simpa using hM_nn
      | some z =>
        simpa using Finset.single_le_sum (fun x _ => abs_nonneg (g x)) (Finset.mem_univ z)
    have hmul := mul_le_mul_of_nonneg_left helim
      (mul_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ m) (wordProbQ_nonneg hρ0.le hρ1.le (List.ofFn w)))
    linarith

lemma summable_wordLenTransportZMod_restrict {q : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m n : ℕ) (S : Set (Fin m → ℕ)) (g : ZMod (q ^ n) → ℝ) (y : ZMod (q ^ (n + m))) :
    Summable (fun w : Fin m → ℕ => if w ∈ S then wordLenTransportZMod q ρ m n w g y else 0) :=
  (summable_wordLenTransportZMod hρ0 hρ1 m n g y).indicator S

lemma syracuseTransferRestrictZMod_univ (q : ℕ) (ρ : ℝ) (m n : ℕ)
    (g : ZMod (q ^ n) → ℝ) (y : ZMod (q ^ (n + m))) :
    syracuseTransferRestrictZMod q ρ m n Set.univ g y = syracuseTransferZMod q ρ m n g y := by
  unfold syracuseTransferRestrictZMod syracuseTransferZMod
  simp

lemma syracuseTransferZMod_split {q : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m n : ℕ) (S : Set (Fin m → ℕ)) (g : ZMod (q ^ n) → ℝ) (y : ZMod (q ^ (n + m))) :
    syracuseTransferZMod q ρ m n g y =
      syracuseTransferRestrictZMod q ρ m n S g y +
        syracuseTransferRestrictZMod q ρ m n Sᶜ g y := by
  unfold syracuseTransferZMod syracuseTransferRestrictZMod
  rw [← (summable_wordLenTransportZMod_restrict hρ0 hρ1 m n S g y).tsum_add
    (summable_wordLenTransportZMod_restrict hρ0 hρ1 m n Sᶜ g y)]
  congr 1; funext w
  by_cases hw : w ∈ S <;> simp [hw]

private lemma wordStepZMod_cons_cast {q n : ℕ} {w : List ℕ} {a : ℕ} {L : List ℕ} (hL : L = a :: w)
    {k : ℕ} (hk : k = n + L.length) (y : ZMod (q ^ k)) :
    wordStepZMod q L n (castZModPow hk y) =
      (stepZMod q (n + w.length) a (castZModPow (by rw [hk, hL, List.length_cons]; omega) y)).bind
        (wordStepZMod q w n) := by
  subst hL
  simp only [wordStepZMod]

/-- Exact stationarity: `syracuseTransferZMod q ρ m n (ringDensityQ q ρ n) = ringDensityQ q ρ (n + m)`. -/
theorem syracuseTransferZMod_ringDensityQ {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ (m n : ℕ) (y : ZMod (q ^ (n + m))),
      syracuseTransferZMod q ρ m n (ringDensityQ q ρ n) y = ringDensityQ q ρ (n + m) y := by
  intro m
  induction m with
  | zero =>
    intro n y
    unfold syracuseTransferZMod
    rw [tsum_fintype, Fintype.sum_unique]
    unfold wordLenTransportZMod wordTransportZMod
    have hnil : ∀ f : Fin 0 → ℕ, List.ofFn f = [] := fun _ => by simp
    have hstep : ∀ (f : Fin 0 → ℕ) (h : n + 0 = n + (List.ofFn f).length),
        wordStepZMod q (List.ofFn f) n (castZModPow h y) =
          some (castZModPow (Nat.add_zero n) y) := fun f h => by
      rw [wordStepZMod_eq_of_nil (List.ofFn f) (hnil f), castZModPow_comp]
    have hcoef : ∀ f : Fin 0 → ℕ,
        (q : ℝ) ^ (List.ofFn f).length * wordProbQ ρ (List.ofFn f) = 1 := fun f => by
      rw [hnil f, List.length_nil, pow_zero, wordProbQ_nil, mul_one]
    rw [hstep, Option.elim'_some, hcoef, one_mul]
    exact (ringDensityQ_castZModPow ρ (Nat.add_zero n) y).symm
  | succ m ih =>
    intro n y
    have h1 := ringDensityQ_one_step_tsum hq hq3 (n + m) hρ0 hρ1 y
    have hih := fun z : ZMod (q ^ (n + m)) => ih n z
    have hsum_all := summable_wordLenTransportZMod hρ0 hρ1 (m + 1) n (ringDensityQ q ρ n) y
    have hsum_prod : Summable (fun p : ℕ × (Fin m → ℕ) =>
        wordLenTransportZMod q ρ (m + 1) n (finConsEquiv m p) (ringDensityQ q ρ n) y) := by
      let F : (Fin (m + 1) → ℕ) → ℝ := fun w =>
        wordLenTransportZMod q ρ (m + 1) n w (ringDensityQ q ρ n) y
      have hF : Summable F := hsum_all
      exact ((finConsEquiv m).summable_iff (f := F)).mpr hF
    have hterm : ∀ (a : ℕ) (w : Fin m → ℕ),
        wordLenTransportZMod q ρ (m + 1) n (finConsEquiv m (a, w)) (ringDensityQ q ρ n) y =
          (q : ℝ) * (ρ * (1 - ρ) ^ a) *
            Option.elim' 0 (fun z => wordLenTransportZMod q ρ m n w (ringDensityQ q ρ n) z)
              (stepZMod q (n + m) a y) := by
      intro a w
      change wordLenTransportZMod q ρ (m + 1) n (Fin.cons a w) (ringDensityQ q ρ n) y = _
      unfold wordLenTransportZMod wordTransportZMod
      have hof : List.ofFn (Fin.cons a w) = a :: List.ofFn w := by
        rw [List.ofFn_succ, Fin.cons_zero]; simp
      have hws : wordStepZMod q (List.ofFn (Fin.cons a w)) n
          (castZModPow (by simp : n + (m + 1) = n + (List.ofFn (Fin.cons a w)).length) y) =
          (stepZMod q (n + m) a y).bind fun z =>
            wordStepZMod q (List.ofFn w) n (castZModPow (by simp) z) := by
        rw [wordStepZMod_cons_cast hof (by simp : n + (m + 1) = n + (List.ofFn (Fin.cons a w)).length) y]
        have hsc := stepZMod_castZModPow (q := q) (n₁ := n + m) (n₂ := n + (List.ofFn w).length)
          (by simp) a y
        cases hs : stepZMod q (n + m) a y with
        | none =>
          rw [hs, Option.map_none] at hsc
          rw [← hsc]; rfl
        | some z =>
          rw [hs, Option.map_some] at hsc
          rw [← hsc]; rfl
      rw [hws]
      simp only [hof, List.length_cons, List.length_ofFn, wordProbQ_cons]
      cases stepZMod q (n + m) a y with
      | none => simp
      | some z =>
        simp only [Option.bind_some, Option.elim'_some]
        rw [pow_succ]; ring
    calc
      syracuseTransferZMod q ρ (m + 1) n (ringDensityQ q ρ n) y
        = ∑' p : ℕ × (Fin m → ℕ),
            wordLenTransportZMod q ρ (m + 1) n (finConsEquiv m p) (ringDensityQ q ρ n) y :=
          ((finConsEquiv m).tsum_eq
            (fun w => wordLenTransportZMod q ρ (m + 1) n w (ringDensityQ q ρ n) y)).symm
      _ = ∑' a : ℕ, ∑' w : Fin m → ℕ,
            wordLenTransportZMod q ρ (m + 1) n (finConsEquiv m (a, w)) (ringDensityQ q ρ n) y :=
          hsum_prod.tsum_prod
      _ = ∑' a : ℕ, (q : ℝ) * (ρ * (1 - ρ) ^ a) *
            Option.elim' 0 (ringDensityQ q ρ (n + m)) (stepZMod q (n + m) a y) := by
          refine tsum_congr fun a => ?_
          simp_rw [hterm a]
          cases stepZMod q (n + m) a y with
          | none => simp
          | some z =>
            simp only [Option.elim'_some]
            rw [tsum_mul_left]
            exact congrArg ((q : ℝ) * (ρ * (1 - ρ) ^ a) * ·) (hih z)
      _ = ringDensityQ q ρ (n + (m + 1)) y := h1.tsum_eq

lemma syracuseTransferRestrictZMod_one_eq_piRestrict {q : ℕ} (hq3 : 3 ≤ q) (ρ : ℝ)
    (m n : ℕ) (S : Set (Fin m → ℕ)) (y : ZMod (q ^ (n + m))) :
    syracuseTransferRestrictZMod q ρ m n S (fun _ => 1) y =
      piRestrict q ρ m S (projZMod q (n + m) m (by omega) y) := by
  unfold syracuseTransferRestrictZMod piRestrict
  refine tsum_congr fun w => ?_
  split_ifs with hw
  · unfold wordLenTransportZMod wordTransportZMod
    congr 1
    have hp := projZMod_wordStepZMod hq3 (List.ofFn w) (n := n) (m := 0) (Nat.zero_le n)
      (castZModPow (by simp) y)
    have hcast :
        projZMod q (n + (List.ofFn w).length) (0 + (List.ofFn w).length)
          (Nat.add_le_add_right (Nat.zero_le n) _) (castZModPow (by simp) y) =
        castZModPow (by simp) (castZModPow (Nat.zero_add m).symm (projZMod q (n + m) m (by omega) y)) := by
      have : NeZero (q ^ (0 + (List.ofFn w).length)) := neZero_pow_of_one_le (by omega) _
      apply ZMod.val_injective
      rw [val_projZMod (by omega), val_castZModPow, val_castZModPow, val_castZModPow,
        val_projZMod (by omega)]
      simp
    rw [hcast] at hp
    cases hws : wordStepZMod q (List.ofFn w) n (castZModPow (by simp) y) with
    | none =>
      rw [hws, Option.map_none] at hp
      rw [← hp]; rfl
    | some z =>
      rw [hws, Option.map_some] at hp
      rw [← hp]; rfl
  · rfl

lemma piRestrict_univ {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m : ℕ) (u : ZMod (q ^ m)) :
    piRestrict q ρ m Set.univ u = ringDensityQ q ρ m u := by
  unfold piRestrict
  rw [syracuseTransferRestrictZMod_univ]
  have h0 : ringDensityQ q ρ 0 = fun _ => 1 := by
    funext x; unfold ringDensityQ; rw [piFinTilted_zero q hρ0 hρ1 x]; simp
  rw [← h0, syracuseTransferZMod_ringDensityQ hq hq3 hρ0 hρ1 m 0,
    ← ringDensityQ_castZModPow ρ (Nat.zero_add m).symm u]

lemma piRestrict_nonneg {q : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (m : ℕ) (S : Set (Fin m → ℕ)) (u : ZMod (q ^ m)) :
    0 ≤ piRestrict q ρ m S u := by
  unfold piRestrict syracuseTransferRestrictZMod
  refine tsum_nonneg fun w => ?_
  split_ifs
  · unfold wordLenTransportZMod wordTransportZMod
    refine mul_nonneg (mul_nonneg (by positivity) (wordProbQ_nonneg hρ0 hρ1 _)) ?_
    cases wordStepZMod q (List.ofFn w) 0 _ <;> norm_num
  · exact le_rfl

/-- Helper: `q^m * (z.val : ZMod (q^(n+m))) = q^m * u` whenever `projZMod q (n+m) n u = z`. -/
lemma q_pow_mul_val_projZMod {q n m : ℕ} (hq : 1 ≤ q)
    (u : ZMod (q ^ (n + m))) (z : ZMod (q ^ n)) (h : projZMod q (n + m) n (by omega) u = z) :
    (q : ZMod (q ^ (n + m))) ^ m * (z.val : ZMod (q ^ (n + m))) =
      (q : ZMod (q ^ (n + m))) ^ m * u := by
  have : NeZero (q ^ (n + m)) := neZero_pow_of_one_le hq (n + m)
  have hz : z.val = u.val % q ^ n := by rw [← h, val_projZMod hq]
  have hdiv := Nat.div_add_mod u.val (q ^ n)
  have hpow : q ^ (n + m) = q ^ m * q ^ n := by rw [add_comm, pow_add]
  have hnat : q ^ m * u.val = q ^ m * z.val + (u.val / q ^ n) * q ^ (n + m) := by
    calc
      q ^ m * u.val = q ^ m * (q ^ n * (u.val / q ^ n) + z.val) := by rw [hz, hdiv]
      _ = q ^ m * z.val + (u.val / q ^ n) * (q ^ m * q ^ n) := by ring
      _ = q ^ m * z.val + (u.val / q ^ n) * q ^ (n + m) := by rw [← hpow]
  have hcast := congrArg (fun t : ℕ => (t : ZMod (q ^ (n + m)))) hnat
  have hq0 : ((q ^ (n + m) : ℕ) : ZMod (q ^ (n + m))) = 0 := ZMod.natCast_self _
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hq0, mul_zero, add_zero,
    Nat.cast_pow, ZMod.natCast_zmod_val] at hcast
  exact hcast.symm

/-- Exact top-digit equivariance of `wordStepZMod` under `y ↦ y + q^(n+m-1) * s`. -/
lemma wordStepZMod_add_top_shift {q n : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (hn : 1 ≤ n)
    (w : List ℕ) (y : ZMod (q ^ (n + w.length))) (s : ZMod q) :
    wordStepZMod q w n (y + (q : ZMod (q ^ (n + w.length))) ^ (n + w.length - 1) *
        (s.val : ZMod (q ^ (n + w.length)))) =
      Option.map (fun z : ZMod (q ^ n) =>
        z + (q : ZMod (q ^ n)) ^ (n - 1) *
          (((2 : ZMod q) ^ wordGapSum w * s).val : ZMod (q ^ n)))
        (wordStepZMod q w n y) := by
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
  have : NeZero (q ^ (n + w.length)) := neZero_pow_of_one_le (by omega) (n + w.length)
  set S : ℕ := wordGapSum w
  set y' : ZMod (q ^ (n + w.length)) :=
    y + (q : ZMod (q ^ (n + w.length))) ^ (n + w.length - 1) * (s.val : ZMod (q ^ (n + w.length)))
  have hinv_two : (inv2Mod q (n + w.length)) ^ S * (2 : ZMod (q ^ (n + w.length))) ^ S = 1 := by
    rw [← mul_pow, inv2Mod_mul_two hq (n + w.length), one_pow]
  have hshift_eq : ∀ z : ZMod (q ^ n),
      let z' : ZMod (q ^ n) := z + (q : ZMod (q ^ n)) ^ (n - 1) *
        (((2 : ZMod q) ^ S * s).val : ZMod (q ^ n))
      (q : ZMod (q ^ (n + w.length))) ^ w.length * (inv2Mod q (n + w.length)) ^ S * (z'.val : ZMod (q ^ (n + w.length))) =
        (q : ZMod (q ^ (n + w.length))) ^ w.length * (inv2Mod q (n + w.length)) ^ S * (z.val : ZMod (q ^ (n + w.length))) +
          (q : ZMod (q ^ (n + w.length))) ^ (n + w.length - 1) * (s.val : ZMod (q ^ (n + w.length))) := by
    intro z z'
    let u : ZMod (q ^ (n + w.length)) :=
      (z.val : ZMod (q ^ (n + w.length))) +
        (q : ZMod (q ^ (n + w.length))) ^ (n - 1) * (2 : ZMod (q ^ (n + w.length))) ^ S *
          (s.val : ZMod (q ^ (n + w.length)))
    have hproj_u : projZMod q (n + w.length) n (by omega) u = z' := by
      dsimp only [u, z']
      simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, ZMod.natCast_zmod_val]
      congr 1
      have hmul_top : (q : ZMod (q ^ n)) ^ (n - 1) * ((2 : ZMod (q ^ n)) ^ S * (s.val : ZMod (q ^ n))) =
          (q : ZMod (q ^ n)) ^ (n - 1) * (((2 : ZMod q) ^ S * s).val : ZMod (q ^ n)) := by
        have hval_mod : ((2 : ZMod q) ^ S * s).val = (2 ^ S * s.val) % q := by
          have hcastq : (2 : ZMod q) ^ S * s = ((2 ^ S * s.val : ℕ) : ZMod q) := by push_cast; simp
          rw [hcastq, ZMod.val_natCast]
        have hdm := Nat.div_add_mod (2 ^ S * s.val) q
        have hpow : q ^ (n - 1) * q = q ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
        have hnat : q ^ (n - 1) * (2 ^ S * s.val) =
            q ^ (n - 1) * ((2 ^ S * s.val) % q) + ((2 ^ S * s.val) / q) * q ^ n := by
          calc
            q ^ (n - 1) * (2 ^ S * s.val)
              = q ^ (n - 1) * (q * ((2 ^ S * s.val) / q) + (2 ^ S * s.val) % q) := by rw [hdm]
            _ = q ^ (n - 1) * ((2 ^ S * s.val) % q) + ((2 ^ S * s.val) / q) * (q ^ (n - 1) * q) := by ring
            _ = q ^ (n - 1) * ((2 ^ S * s.val) % q) + ((2 ^ S * s.val) / q) * q ^ n := by rw [hpow]
        have hcast := congrArg (fun t : ℕ => (t : ZMod (q ^ n))) hnat
        have hq0 : ((q ^ n : ℕ) : ZMod (q ^ n)) = 0 := ZMod.natCast_self _
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hq0, mul_zero,
          add_zero, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hcast
        rw [hval_mod]; exact hcast
      rw [mul_assoc, hmul_top]
    have hqmul := q_pow_mul_val_projZMod (q := q) (n := n) (m := w.length) (by omega) u z' hproj_u
    calc
      (q : ZMod (q ^ (n + w.length))) ^ w.length * (inv2Mod q (n + w.length)) ^ S * (z'.val : ZMod (q ^ (n + w.length)))
        = (inv2Mod q (n + w.length)) ^ S * ((q : ZMod (q ^ (n + w.length))) ^ w.length * (z'.val : ZMod (q ^ (n + w.length)))) := by ring
      _ = (inv2Mod q (n + w.length)) ^ S * ((q : ZMod (q ^ (n + w.length))) ^ w.length * u) := by rw [hqmul]
      _ = (q : ZMod (q ^ (n + w.length))) ^ w.length * (inv2Mod q (n + w.length)) ^ S * (z.val : ZMod (q ^ (n + w.length))) +
            ((q : ZMod (q ^ (n + w.length))) ^ w.length * (q : ZMod (q ^ (n + w.length))) ^ (n - 1)) *
              ((inv2Mod q (n + w.length)) ^ S * (2 : ZMod (q ^ (n + w.length))) ^ S) *
                (s.val : ZMod (q ^ (n + w.length))) := by dsimp only [u]; ring
      _ = (q : ZMod (q ^ (n + w.length))) ^ w.length * (inv2Mod q (n + w.length)) ^ S * (z.val : ZMod (q ^ (n + w.length))) +
            (q : ZMod (q ^ (n + w.length))) ^ (n + w.length - 1) * (s.val : ZMod (q ^ (n + w.length))) := by
          rw [hinv_two, mul_one, ← pow_add, show w.length + (n - 1) = n + w.length - 1 by omega]
  cases hws : wordStepZMod q w n y with
  | some z =>
    rw [Option.map_some]
    have hy := (wordStepZMod_eq_some_iff hq hq3 w n y z).mp hws
    refine (wordStepZMod_eq_some_iff hq hq3 w n y' _).mpr ?_
    dsimp only [y']
    rw [hshift_eq z, hy]
    ring
  | none =>
    rw [Option.map_none]
    by_contra hne
    rcases Option.ne_none_iff_exists'.mp hne with ⟨z', hz'⟩
    have hy' := (wordStepZMod_eq_some_iff hq hq3 w n y' z').mp hz'
    let z : ZMod (q ^ n) :=
      z' - (q : ZMod (q ^ n)) ^ (n - 1) * (((2 : ZMod q) ^ S * s).val : ZMod (q ^ n))
    have hz'_eq : z' = z + (q : ZMod (q ^ n)) ^ (n - 1) * (((2 : ZMod q) ^ S * s).val : ZMod (q ^ n)) := by
      dsimp only [z]; ring
    have hsh := hshift_eq z
    dsimp only at hsh
    rw [← hz'_eq] at hsh
    have hy : y = wordEvalZMod q (n + w.length) w +
        (q : ZMod (q ^ (n + w.length))) ^ w.length * (inv2Mod q (n + w.length)) ^ S * (z.val : ZMod (q ^ (n + w.length))) := by
      dsimp only [y'] at hy'
      rw [hsh] at hy'
      have h1 := congrArg (fun t => t - (q : ZMod (q ^ (n + w.length))) ^ (n + w.length - 1) * (s.val : ZMod (q ^ (n + w.length)))) hy'
      rw [add_sub_cancel_right, ← add_assoc, add_sub_cancel_right] at h1
      exact h1
    have hsome := (wordStepZMod_eq_some_iff hq hq3 w n y z).mpr hy
    rw [hws] at hsome
    simp at hsome

/-- Exact intra-shell invariance: `syracuseTransferZMod` maps `V_n` into `V_{n + m}`. -/
theorem syracuseTransferZMod_isIntraShell {q m n : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {g : ZMod (q ^ n) → ℝ} (hg : IsIntraShell q n hn g) :
    IsIntraShell q (n + m) (by omega) (syracuseTransferZMod q ρ m n g) := by
  have : NeZero q := neZero_of_one_le (by omega)
  have hsum_g := (isIntraShell_iff_sum_top_shift (by omega) hn g).mp hg
  refine (isIntraShell_iff_sum_top_shift (by omega) (by omega) _).mpr fun y => ?_
  unfold syracuseTransferZMod
  rw [← Summable.tsum_finsetSum (fun s _ => summable_wordLenTransportZMod hρ0 hρ1 m n g _)]
  refine (tsum_congr fun w => ?_).trans tsum_zero
  unfold wordLenTransportZMod wordTransportZMod
  rw [← Finset.mul_sum]
  suffices h0 : ∑ s : ZMod q,
      Option.elim' 0 g (wordStepZMod q (List.ofFn w) n
        (castZModPow (by simp) (y + (q : ZMod (q ^ (n + m))) ^ (n + m - 1) * (s.val : ZMod (q ^ (n + m)))))) = 0 by
    rw [h0, mul_zero]
  have hcast_add : ∀ s : ZMod q,
      castZModPow (by simp : n + m = n + (List.ofFn w).length)
        (y + (q : ZMod (q ^ (n + m))) ^ (n + m - 1) * (s.val : ZMod (q ^ (n + m)))) =
      castZModPow (by simp) y +
        (q : ZMod (q ^ (n + (List.ofFn w).length))) ^ (n + (List.ofFn w).length - 1) *
          (s.val : ZMod (q ^ (n + (List.ofFn w).length))) := by
    intro s
    simp only [map_add, map_mul, map_pow, map_natCast, List.length_ofFn]
  simp_rw [hcast_add, wordStepZMod_add_top_shift hq hq3 hn (List.ofFn w)]
  cases wordStepZMod q (List.ofFn w) n (castZModPow (by simp) y) with
  | none => simp
  | some z =>
    simp only [Option.map_some, Option.elim'_some]
    set S : ℕ := wordGapSum (List.ofFn w)
    have hcop : Nat.Coprime 2 q := by
      rcases hq with ⟨k, rfl⟩
      exact (Nat.coprime_two_left).mpr (by exact ⟨k, rfl⟩)
    have hunit : IsUnit ((2 : ZMod q) ^ S) :=
      ((ZMod.isUnit_iff_coprime 2 q).mpr hcop).pow S
    rcases hunit with ⟨u, hu⟩
    let e : ZMod q ≃ ZMod q :=
      { toFun := fun s => (u : ZMod q) * s
        invFun := fun s => (u⁻¹ : ZMod q) * s
        left_inv := fun s => by simp [← mul_assoc]
        right_inv := fun s => by simp [← mul_assoc] }
    have hbij : ∑ s : ZMod q, g (z + (q : ZMod (q ^ n)) ^ (n - 1) * (((2 : ZMod q) ^ S * s).val : ZMod (q ^ n))) =
        ∑ t : ZMod q, g (z + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n))) := by
      simpa [e, hu] using Equiv.sum_comp e
        (fun t : ZMod q => g (z + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n))))
    rw [hbij]
    exact hsum_g z

/-- **Universal Finite-Level `L^p` Upper Bound (`ringLpPow_syracuseTransferRestrictZMod_le`):**
For EVERY odd `q ≥ 3`, `ρ ∈ (0, 1)`, `m, n : ℕ`, `1 ≤ p`, ANY word subset `S ⊆ (Fin m → ℕ)`, and
ANY `g : ZMod (q^n) → ℝ`, `‖P_m^{(S)} g‖_{L^p}^p ≤ ‖π_m^{(S)}‖_{L^p}^p * ‖g‖_{L^p}^p`. -/
theorem ringLpPow_syracuseTransferRestrictZMod_le {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m n : ℕ) (S : Set (Fin m → ℕ))
    {p : ℝ} (hp : 1 ≤ p) (g : ZMod (q ^ n) → ℝ) :
    ringLpPow q (n + m) p (syracuseTransferRestrictZMod q ρ m n S g) ≤
      ringLpPow q m p (piRestrict q ρ m S) * ringLpPow q n p g := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
  have : NeZero (q ^ m) := neZero_pow_of_one_le (by omega) m
  have : NeZero (q ^ (n + m)) := neZero_pow_of_one_le (by omega) (n + m)
  have hp0 : 0 < p := by linarith
  -- Pointwise finite-truncation bound via `sum_mul_rpow_le`, then pass to the `tsum` limit.
  have hpt : ∀ y : ZMod (q ^ (n + m)),
      |syracuseTransferRestrictZMod q ρ m n S g y| ^ p ≤
        (piRestrict q ρ m S (projZMod q (n + m) m (by omega) y)) ^ (p - 1) *
          syracuseTransferRestrictZMod q ρ m n S (fun z => |g z| ^ p) y := by
    intro y
    let term : (Fin m → ℕ) → ℝ := fun w =>
      if w ∈ S then wordLenTransportZMod q ρ m n w g y else 0
    let wt : (Fin m → ℕ) → ℝ := fun w =>
      if w ∈ S then wordLenTransportZMod q ρ m n w (fun _ => 1) y else 0
    let termP : (Fin m → ℕ) → ℝ := fun w =>
      if w ∈ S then wordLenTransportZMod q ρ m n w (fun z => |g z| ^ p) y else 0
    have hsum_term : HasSum term (syracuseTransferRestrictZMod q ρ m n S g y) :=
      (summable_wordLenTransportZMod_restrict hρ0 hρ1 m n S g y).hasSum
    have hsum_wt : HasSum wt (piRestrict q ρ m S (projZMod q (n + m) m (by omega) y)) := by
      rw [← syracuseTransferRestrictZMod_one_eq_piRestrict hq3 ρ m n S y]
      exact (summable_wordLenTransportZMod_restrict hρ0 hρ1 m n S (fun _ => 1) y).hasSum
    have hsum_termP : HasSum termP (syracuseTransferRestrictZMod q ρ m n S (fun z => |g z| ^ p) y) :=
      (summable_wordLenTransportZMod_restrict hρ0 hρ1 m n S (fun z => |g z| ^ p) y).hasSum
    have hfin : ∀ F : Finset (Fin m → ℕ),
        |∑ w ∈ F, term w| ^ p ≤
          (∑ w ∈ F, wt w) ^ (p - 1) * ∑ w ∈ F, termP w := by
      intro F
      let a : (Fin m → ℕ) → ℝ := fun w =>
        Option.elim' 0 (fun z => |g z|) (wordStepZMod q (List.ofFn w) n (castZModPow (by simp) y))
      have ha_nn : ∀ w ∈ F, 0 ≤ a w := fun w _ => by
        dsimp only [a]; cases wordStepZMod q (List.ofFn w) n _ <;> simp [abs_nonneg]
      have hwt_nn : ∀ w ∈ F, 0 ≤ wt w := fun w _ => by
        dsimp only [wt]; split_ifs
        · unfold wordLenTransportZMod wordTransportZMod
          refine mul_nonneg (mul_nonneg (by positivity) (wordProbQ_nonneg hρ0.le hρ1.le _)) ?_
          cases wordStepZMod q (List.ofFn w) n _ <;> norm_num
        · exact le_rfl
      have hterm_le : |∑ w ∈ F, term w| ≤ ∑ w ∈ F, wt w * a w := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
        dsimp only [term, wt, a]
        split_ifs
        · unfold wordLenTransportZMod wordTransportZMod
          rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (wordProbQ_nonneg hρ0.le hρ1.le _))]
          cases wordStepZMod q (List.ofFn w) n _ <;> simp [mul_assoc]
        · simp
      have htermP_eq : ∀ w ∈ F, wt w * (a w) ^ p = termP w := fun w _ => by
        dsimp only [wt, a, termP]
        split_ifs
        · unfold wordLenTransportZMod wordTransportZMod
          cases wordStepZMod q (List.ofFn w) n _ with
          | none => simp
          | some z => simp
        · simp
      have hjen := sum_mul_rpow_le F wt a hwt_nn ha_nn hp
      rw [Finset.sum_congr rfl htermP_eq] at hjen
      exact (Real.rpow_le_rpow (abs_nonneg _) hterm_le hp0.le).trans hjen
    have hcont_l : Tendsto (fun F : Finset (Fin m → ℕ) => |∑ w ∈ F, term w| ^ p) atTop
        (𝓝 (|syracuseTransferRestrictZMod q ρ m n S g y| ^ p)) :=
      ((Real.continuous_rpow_const hp0.le).comp continuous_abs).continuousAt.tendsto.comp hsum_term
    have hcont_r : Tendsto (fun F : Finset (Fin m → ℕ) => (∑ w ∈ F, wt w) ^ (p - 1) * ∑ w ∈ F, termP w) atTop
        (𝓝 ((piRestrict q ρ m S (projZMod q (n + m) m (by omega) y)) ^ (p - 1) *
          syracuseTransferRestrictZMod q ρ m n S (fun z => |g z| ^ p) y)) :=
      (((Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).continuousAt.tendsto.comp hsum_wt).mul
        hsum_termP)
    exact le_of_tendsto_of_tendsto hcont_l hcont_r (Eventually.of_forall hfin)
  -- Sum over `y : ZMod (q^(n+m))` and interchange with `∑' w`.
  have hsum_y : ringLpPow q (n + m) p (syracuseTransferRestrictZMod q ρ m n S g) ≤
      ringMeanQ q (n + m) (fun y =>
        (piRestrict q ρ m S (projZMod q (n + m) m (by omega) y)) ^ (p - 1) *
          syracuseTransferRestrictZMod q ρ m n S (fun z => |g z| ^ p) y) := by
    unfold ringLpPow ringMeanQ
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hpt y) (by positivity)
  refine hsum_y.trans_eq ?_
  unfold ringMeanQ syracuseTransferRestrictZMod
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun y _ =>
    (summable_wordLenTransportZMod_restrict hρ0 hρ1 m n S (fun z => |g z| ^ p) y).mul_left _)]
  rw [← tsum_div_const]
  have hword_eval : ∀ w : Fin m → ℕ,
      (∑ y : ZMod (q ^ (n + m)),
        (piRestrict q ρ m S (projZMod q (n + m) m (by omega) y)) ^ (p - 1) *
          (if w ∈ S then wordLenTransportZMod q ρ m n w (fun z => |g z| ^ p) y else 0)) /
          (q : ℝ) ^ (n + m) =
        (if w ∈ S then
          wordProbQ ρ (List.ofFn w) *
            (piRestrict q ρ m S (wordEvalZMod q m (List.ofFn w))) ^ (p - 1) *
            ringLpPow q n p g
        else 0) := by
    intro w
    split_ifs with hw
    · have hpt_w : ∀ y : ZMod (q ^ (n + m)),
          (piRestrict q ρ m S (projZMod q (n + m) m (by omega) y)) ^ (p - 1) *
            wordLenTransportZMod q ρ m n w (fun z => |g z| ^ p) y =
          (piRestrict q ρ m S (wordEvalZMod q m (List.ofFn w))) ^ (p - 1) *
            wordLenTransportZMod q ρ m n w (fun z => |g z| ^ p) y := by
        intro y
        unfold wordLenTransportZMod wordTransportZMod
        cases hws : wordStepZMod q (List.ofFn w) n (castZModPow (by simp) y) with
        | none => simp
        | some z =>
          have hy := (wordStepZMod_eq_some_iff hq hq3 (List.ofFn w) n _ z).mp hws
          have hproj : projZMod q (n + m) m (by omega) y = wordEvalZMod q m (List.ofFn w) := by
            have hle_m : m ≤ n + (List.ofFn w).length := by rw [List.length_ofFn]; omega
            have h1 := congrArg (projZMod q (n + (List.ofFn w).length) m hle_m) hy
            simp only [map_add, map_mul, map_pow, map_natCast,
              projZMod_wordEvalZMod hq hle_m] at h1
            have hq0 : (q : ZMod (q ^ m)) ^ (List.ofFn w).length = 0 := by
              rw [List.length_ofFn, ← Nat.cast_pow, ZMod.natCast_self]
            rw [hq0, zero_mul, zero_mul, add_zero] at h1
            have hcast_proj : projZMod q (n + (List.ofFn w).length) m hle_m
                (castZModPow (by simp) y) = projZMod q (n + m) m (by omega) y := by
              apply ZMod.val_injective
              rw [val_projZMod (by omega), val_castZModPow, val_projZMod (by omega)]
            rw [← hcast_proj]; exact h1
          rw [hproj]
      simp_rw [hpt_w]
      rw [← Finset.mul_sum, mul_div_assoc]
      have hmean_w : (∑ y : ZMod (q ^ (n + m)), wordLenTransportZMod q ρ m n w (fun z => |g z| ^ p) y) /
          (q : ℝ) ^ (n + m) = wordProbQ ρ (List.ofFn w) * ringLpPow q n p g := by
        have hcast_eq :
            ringMeanQ q (n + m) (wordLenTransportZMod q ρ m n w (fun z => |g z| ^ p)) =
              ringMeanQ q (n + (List.ofFn w).length) (wordTransportZMod q ρ (List.ofFn w) n (fun z => |g z| ^ p)) :=
          ringMeanQ_castZModPow (by simp) (wordTransportZMod q ρ (List.ofFn w) n (fun z => |g z| ^ p))
        change ringMeanQ q (n + m) (wordLenTransportZMod q ρ m n w (fun z => |g z| ^ p)) = _
        rw [hcast_eq, ringMeanQ_wordTransportZMod hq hq3 ρ (List.ofFn w) n (fun z => |g z| ^ p)]
        rfl
      rw [hmean_w]; ring
    · simp
  simp_rw [hword_eval]
  have htsum_pi : (∑' w : Fin m → ℕ,
      if w ∈ S then
        wordProbQ ρ (List.ofFn w) * (piRestrict q ρ m S (wordEvalZMod q m (List.ofFn w))) ^ (p - 1) *
          ringLpPow q n p g
      else 0) =
      ringLpPow q m p (piRestrict q ρ m S) * ringLpPow q n p g := by
    have hpull : ∀ w : Fin m → ℕ,
        (if w ∈ S then
          wordProbQ ρ (List.ofFn w) * (piRestrict q ρ m S (wordEvalZMod q m (List.ofFn w))) ^ (p - 1) *
            ringLpPow q n p g
        else 0) =
        (if w ∈ S then
          wordProbQ ρ (List.ofFn w) * (piRestrict q ρ m S (wordEvalZMod q m (List.ofFn w))) ^ (p - 1)
        else 0) * ringLpPow q n p g := fun w => by split_ifs <;> ring
    simp_rw [hpull, tsum_mul_right]
    congr 1
    -- Identify `∑'_{w ∈ S} P_ρ(w) * π_S(Φ_m(w))^{p-1} = q^{-m} ∑_u π_S(u)^p`.
    have hpi_eval : ∀ u : ZMod (q ^ m),
        piRestrict q ρ m S u =
          (q : ℝ) ^ m * ∑' w : Fin m → ℕ,
            if w ∈ S then (if wordEvalZMod q m (List.ofFn w) = u then wordProbQ ρ (List.ofFn w) else 0) else 0 := by
      intro u
      unfold piRestrict syracuseTransferRestrictZMod
      rw [← tsum_mul_left]
      refine tsum_congr fun w => ?_
      by_cases hw : w ∈ S
      · simp only [hw, ↓reduceIte]
        unfold wordLenTransportZMod wordTransportZMod
        have hqpow : (q : ℝ) ^ (List.ofFn w).length = (q : ℝ) ^ m := by rw [List.length_ofFn]
        rw [hqpow]
        have hiff : wordStepZMod q (List.ofFn w) 0 (castZModPow (by simp) (castZModPow (Nat.zero_add m).symm u)) = some 0 ↔
            wordEvalZMod q m (List.ofFn w) = u := by
          rw [wordStepZMod_eq_some_iff hq hq3 (List.ofFn w) 0]
          have hq0 : (q : ZMod (q ^ (0 + (List.ofFn w).length))) ^ (List.ofFn w).length = 0 := by
            rw [zero_add, ← Nat.cast_pow, ZMod.natCast_self]
          rw [hq0, zero_mul, zero_mul, add_zero]
          have hcast_u : castZModPow (by simp : 0 + m = 0 + (List.ofFn w).length)
              (castZModPow (Nat.zero_add m).symm u) =
              castZModPow (by rw [List.length_ofFn, zero_add]) u := by
            rw [castZModPow_comp]
          rw [hcast_u]
          have hwev : wordEvalZMod q (0 + (List.ofFn w).length) (List.ofFn w) =
              castZModPow (by rw [List.length_ofFn, zero_add]) (wordEvalZMod q m (List.ofFn w)) :=
            (castZModPow_wordEvalZMod (by rw [List.length_ofFn, zero_add]) (List.ofFn w)).symm
          rw [hwev]
          constructor
          · intro h
            have := congrArg (castZModPow (by rw [List.length_ofFn, zero_add])) h
            simpa [castZModPow_comp, castZModPow_rfl] using this.symm
          · intro h; rw [h]
        cases hws : wordStepZMod q (List.ofFn w) 0 (castZModPow (by simp) (castZModPow (Nat.zero_add m).symm u)) with
        | none =>
          have hne : wordEvalZMod q m (List.ofFn w) ≠ u := fun h => by
            have h1 := hiff.mpr h; rw [hws] at h1; simp at h1
          simp [hne]
        | some z =>
          have hz0 : z = 0 := zmod_pow_zero_eq_zero z
          subst hz0
          have heq : wordEvalZMod q m (List.ofFn w) = u := hiff.mp hws
          simp only [heq, ↓reduceIte, Option.elim'_some, mul_one]
      · simp [hw]
    unfold ringLpPow ringMeanQ
    have hsumm_u : ∀ u : ZMod (q ^ m),
        Summable (fun w : Fin m → ℕ =>
          if w ∈ S then (if wordEvalZMod q m (List.ofFn w) = u then
            wordProbQ ρ (List.ofFn w) * (piRestrict q ρ m S u) ^ (p - 1) else 0) else 0) := by
      intro u
      refine Summable.of_nonneg_of_le (fun w => by
        split_ifs
        · exact mul_nonneg (wordProbQ_nonneg hρ0.le hρ1.le _)
            (Real.rpow_nonneg (piRestrict_nonneg hρ0.le hρ1.le m S u) _)
        · exact le_rfl
        · exact le_rfl)
        (fun w => ?_) ((hasSum_wordProbQ_ofFn hρ0 hρ1 m).summable.mul_right ((piRestrict q ρ m S u) ^ (p - 1)))
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (wordProbQ_nonneg hρ0.le hρ1.le _)
          (Real.rpow_nonneg (piRestrict_nonneg hρ0.le hρ1.le m S u) _)
      · exact mul_nonneg (wordProbQ_nonneg hρ0.le hρ1.le _)
          (Real.rpow_nonneg (piRestrict_nonneg hρ0.le hρ1.le m S u) _)
    have hsplit : ∀ w : Fin m → ℕ,
        (if w ∈ S then
          wordProbQ ρ (List.ofFn w) * (piRestrict q ρ m S (wordEvalZMod q m (List.ofFn w))) ^ (p - 1)
        else 0) =
        ∑ u : ZMod (q ^ m),
          if w ∈ S then (if wordEvalZMod q m (List.ofFn w) = u then
            wordProbQ ρ (List.ofFn w) * (piRestrict q ρ m S u) ^ (p - 1) else 0) else 0 := by
      intro w
      split_ifs with hw
      · simp [Finset.sum_ite_eq]
      · simp
    simp_rw [hsplit]
    rw [Summable.tsum_finsetSum (fun u _ => hsumm_u u)]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hfactor : (∑' w : Fin m → ℕ,
        if w ∈ S then (if wordEvalZMod q m (List.ofFn w) = u then
          wordProbQ ρ (List.ofFn w) * (piRestrict q ρ m S u) ^ (p - 1) else 0) else 0) =
        (∑' w : Fin m → ℕ,
          if w ∈ S then (if wordEvalZMod q m (List.ofFn w) = u then wordProbQ ρ (List.ofFn w) else 0) else 0) *
          (piRestrict q ρ m S u) ^ (p - 1) := by
      rw [← tsum_mul_right]
      refine tsum_congr fun w => by split_ifs <;> ring
    rw [hfactor]
    have hpi_nn : 0 ≤ piRestrict q ρ m S u := piRestrict_nonneg hρ0.le hρ1.le m S u
    have hdiv : (∑' w : Fin m → ℕ,
        if w ∈ S then (if wordEvalZMod q m (List.ofFn w) = u then wordProbQ ρ (List.ofFn w) else 0) else 0) =
        piRestrict q ρ m S u / (q : ℝ) ^ m := by
      rw [hpi_eval u, mul_div_cancel_left₀ _ (by positivity)]
    rw [hdiv, div_mul_eq_mul_div, abs_of_nonneg hpi_nn]
    congr 1
    rcases eq_or_lt_of_le hpi_nn with h0 | hpos
    · rw [← h0, zero_mul, Real.zero_rpow hp0.ne']
    · conv_lhs => arg 1; rw [← Real.rpow_one (piRestrict q ρ m S u)]
      rw [← Real.rpow_add hpos]; congr 1; ring
  exact htsum_pi

theorem ringLpNorm_syracuseTransferRestrictZMod_le {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m n : ℕ) (S : Set (Fin m → ℕ))
    {p : ℝ} (hp : 1 ≤ p) (g : ZMod (q ^ n) → ℝ) :
    ringLpNorm q (n + m) p (syracuseTransferRestrictZMod q ρ m n S g) ≤
      ringLpNorm q m p (piRestrict q ρ m S) * ringLpNorm q n p g := by
  have hp0 : 0 < p := by linarith
  unfold ringLpNorm
  rw [← Real.mul_rpow (ringLpPow_nonneg p _) (ringLpPow_nonneg p _)]
  exact Real.rpow_le_rpow (ringLpPow_nonneg p _)
    (ringLpPow_syracuseTransferRestrictZMod_le hq hq3 hρ0 hρ1 m n S hp g) (inv_nonneg.mpr hp0.le)

theorem ringLpNorm_syracuseTransferZMod_le {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m n : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (g : ZMod (q ^ n) → ℝ) :
    ringLpNorm q (n + m) p (syracuseTransferZMod q ρ m n g) ≤
      ringLpNorm q m p (ringDensityQ q ρ m) * ringLpNorm q n p g := by
  have h1 := ringLpNorm_syracuseTransferRestrictZMod_le hq hq3 hρ0 hρ1 m n Set.univ hp g
  have hfn : syracuseTransferRestrictZMod q ρ m n Set.univ g = syracuseTransferZMod q ρ m n g := by
    funext y; exact syracuseTransferRestrictZMod_univ q ρ m n g y
  have hpi : piRestrict q ρ m Set.univ = ringDensityQ q ρ m := by
    funext u; exact piRestrict_univ hq hq3 hρ0 hρ1 m u
  rw [hfn, hpi] at h1
  exact h1

/-! ### Universal Strictly-Greater-Than-1 Floor for `‖π_m‖_{L^p}` (`Odd q ≥ 3`, `p > 1`) -/

lemma orderOf_two_pos_and_lt {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    0 < orderOf (2 : ZMod q) ∧ orderOf (2 : ZMod q) < q := by
  have : NeZero q := neZero_of_one_le (by omega)
  have hcop : Nat.Coprime 2 q := by
    rcases hq with ⟨k, rfl⟩
    exact Nat.coprime_two_left.mpr ⟨k, rfl⟩
  have hunit : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop
  rcases hunit with ⟨u, hu⟩
  have hord_eq : orderOf (2 : ZMod q) = orderOf u := by
    rw [← hu, orderOf_units]
  have hpos : 0 < orderOf u := orderOf_pos u
  have hdvd : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
  have hcard : Fintype.card (ZMod q)ˣ = Nat.totient q := ZMod.card_units_eq_totient q
  have hle_tot : orderOf u ≤ Nat.totient q := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (hcard ▸ hdvd)
  have htot_lt : Nat.totient q < q := Nat.totient_lt q (by omega)
  omega

/-- **Universal `W7` Floor (`ringLpNorm_ringDensityQ_ge_div_ord`):**
For every odd `q ≥ 3`, every `ρ ∈ (0, 1)`, every `m ≥ 1`, and every `p > 1`,
`1 < (q / orderOf (2 : ZMod q)) ^ (1 - p⁻¹) ≤ ‖π_1‖_{L^p} ≤ ‖π_m‖_{L^p}`. -/
theorem ringLpNorm_ringDensityQ_ge_div_ord {q m : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    (hm : 1 ≤ m) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {p : ℝ} (hp1 : 1 < p) :
    1 < ((q : ℝ) / (orderOf (2 : ZMod q) : ℝ)) ^ (1 - p⁻¹) ∧
      ((q : ℝ) / (orderOf (2 : ZMod q) : ℝ)) ^ (1 - p⁻¹) ≤ ringLpNorm q 1 p (ringDensityQ q ρ 1) ∧
      ringLpNorm q 1 p (ringDensityQ q ρ 1) ≤ ringLpNorm q m p (ringDensityQ q ρ m) := by
  have : NeZero (q ^ 1) := neZero_pow_of_one_le (by omega) 1
  have hp0 : 0 < p := by linarith
  have ⟨hd_pos, hd_lt⟩ := orderOf_two_pos_and_lt hq hq3
  set d : ℕ := orderOf (2 : ZMod q)
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hqd_gt1 : 1 < (q : ℝ) / (d : ℝ) := (one_lt_div hd_posR).mpr (by exact_mod_cast hd_lt)
  have hexp_pos : 0 < 1 - p⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  have hgt1 : 1 < ((q : ℝ) / (d : ℝ)) ^ (1 - p⁻¹) := Real.one_lt_rpow hqd_gt1 hexp_pos
  have hmono : ringLpNorm q 1 p (ringDensityQ q ρ 1) ≤ ringLpNorm q m p (ringDensityQ q ρ m) :=
    ringLpNorm_ringDensityQ_mono (by omega) hρ0 hρ1 hm hp1.le
  -- Support of `ringDensityQ q ρ 1` lies inside the subgroup `⟨inv2Mod q 1⟩` of size `≤ d`.
  let S2 : Finset (ZMod (q ^ 1)) :=
    (Finset.range d).image (fun k => (inv2Mod q 1) ^ k)
  have hS2_card : S2.card ≤ d := (Finset.card_image_le).trans (by simp)
  have hinv_pow_d : (inv2Mod q 1) ^ d = 1 := by
    have h2d : (2 : ZMod (q ^ 1)) ^ d = 1 := by
      have h1 : (2 : ZMod q) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod q)
      have hmod : 2 ^ d % q = 1 % q := by
        have hval := congrArg ZMod.val h1
        have hcast1 : (2 : ZMod q) ^ d = ((2 ^ d : ℕ) : ZMod q) := by push_cast; rfl
        have hcast2 : (1 : ZMod q) = ((1 : ℕ) : ZMod q) := by simp
        rw [hcast1, hcast2, ZMod.val_natCast, ZMod.val_natCast] at hval
        exact hval
      apply ZMod.val_injective
      have hcast1 : (2 : ZMod (q ^ 1)) ^ d = ((2 ^ d : ℕ) : ZMod (q ^ 1)) := by push_cast; rfl
      have hcast2 : (1 : ZMod (q ^ 1)) = ((1 : ℕ) : ZMod (q ^ 1)) := by simp
      rw [hcast1, hcast2, ZMod.val_natCast, ZMod.val_natCast, pow_one]
      exact hmod
    calc
      (inv2Mod q 1) ^ d = (inv2Mod q 1) ^ d * (2 : ZMod (q ^ 1)) ^ d := by rw [h2d, mul_one]
      _ = (inv2Mod q 1 * 2) ^ d := (mul_pow _ _ _).symm
      _ = 1 := by rw [inv2Mod_mul_two hq 1, one_pow]
  have hsupp : ∀ u : ZMod (q ^ 1), u ∉ S2 → ringDensityQ q ρ 1 u = 0 := by
    intro u hu
    rw [← piRestrict_univ hq hq3 hρ0 hρ1 1 u]
    unfold piRestrict syracuseTransferRestrictZMod
    refine (tsum_congr fun w => ?_).trans tsum_zero
    simp only [Set.mem_univ, ↓reduceIte]
    unfold wordLenTransportZMod wordTransportZMod
    suffices hnone : wordStepZMod q (List.ofFn w) 0
        (castZModPow (by simp) (castZModPow (Nat.zero_add 1).symm u)) = none by
      rw [hnone]; simp
    by_contra hne
    rcases Option.ne_none_iff_exists'.mp hne with ⟨z, hz⟩
    have hz0 : z = 0 := zmod_pow_zero_eq_zero z
    subst hz0
    have hy := (wordStepZMod_eq_some_iff hq hq3 (List.ofFn w) 0 _ 0).mp hz
    have hq0 : (q : ZMod (q ^ (0 + (List.ofFn w).length))) ^ (List.ofFn w).length = 0 := by
      rw [zero_add, ← Nat.cast_pow, ZMod.natCast_self]
    rw [hq0, zero_mul, zero_mul, add_zero] at hy
    have hcast_back := congrArg (castZModPow (by rw [List.length_ofFn, zero_add] : 0 + (List.ofFn w).length = 1)) hy
    rw [castZModPow_comp, castZModPow_comp, castZModPow_rfl, castZModPow_wordEvalZMod] at hcast_back
    have hof : List.ofFn w = [w 0] := by simp [List.ofFn_succ]
    have hwev : wordEvalZMod q 1 (List.ofFn w) = (inv2Mod q 1) ^ (w 0 + 1) := by
      rw [hof]; simp [wordEvalZMod]
    rw [hwev] at hcast_back
    have hmod_pow : (inv2Mod q 1) ^ (w 0 + 1) = (inv2Mod q 1) ^ ((w 0 + 1) % d) := by
      conv_lhs => rw [← Nat.div_add_mod (w 0 + 1) d, pow_add, pow_mul, hinv_pow_d, one_pow, one_mul]
    rw [hmod_pow] at hcast_back
    apply hu
    rw [hcast_back]
    exact Finset.mem_image.mpr ⟨(w 0 + 1) % d, Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), rfl⟩
  have hsum_S2 : ∑ u ∈ S2, ringDensityQ q ρ 1 u = (q : ℝ) := by
    have h1 := ringMeanQ_ringDensityQ hq hq3 hρ0 hρ1 1
    unfold ringMeanQ at h1
    have hq1R : (q : ℝ) ^ 1 = (q : ℝ) := pow_one (q : ℝ)
    rw [hq1R] at h1
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    have htot : ∑ u : ZMod (q ^ 1), ringDensityQ q ρ 1 u = (q : ℝ) := by
      have := (div_eq_iff hq_ne).mp h1; linarith
    rw [← htot]
    refine Finset.sum_subset (Finset.subset_univ S2) fun u _ hu => hsupp u hu
  have hnn : ∀ u : ZMod (q ^ 1), 0 ≤ ringDensityQ q ρ 1 u := fun u =>
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hjen := sum_mul_rpow_le S2 (fun _ => (1 : ℝ)) (fun u => ringDensityQ q ρ 1 u)
    (fun _ _ => zero_le_one) (fun u _ => hnn u) hp1.le
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hjen
  rw [hsum_S2] at hjen
  have hcard_le_d : (S2.card : ℝ) ^ (p - 1) ≤ (d : ℝ) ^ (p - 1) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hS2_card) (by linarith)
  have hsum_p_nn : 0 ≤ ∑ u ∈ S2, (ringDensityQ q ρ 1 u) ^ p :=
    Finset.sum_nonneg fun u _ => Real.rpow_nonneg (hnn u) p
  have hsum_p_le : ∑ u ∈ S2, (ringDensityQ q ρ 1 u) ^ p ≤
      ∑ u : ZMod (q ^ 1), |ringDensityQ q ρ 1 u| ^ p := by
    calc
      ∑ u ∈ S2, (ringDensityQ q ρ 1 u) ^ p
        = ∑ u ∈ S2, |ringDensityQ q ρ 1 u| ^ p :=
          Finset.sum_congr rfl fun u _ => by rw [abs_of_nonneg (hnn u)]
      _ ≤ ∑ u : ZMod (q ^ 1), |ringDensityQ q ρ 1 u| ^ p :=
          Finset.sum_le_univ_sum_of_nonneg fun u => Real.rpow_nonneg (abs_nonneg _) p
  have hqp_le : (q : ℝ) ^ p ≤ (d : ℝ) ^ (p - 1) * ∑ u : ZMod (q ^ 1), |ringDensityQ q ρ 1 u| ^ p :=
    hjen.trans ((mul_le_mul_of_nonneg_right hcard_le_d hsum_p_nn).trans
      (mul_le_mul_of_nonneg_left hsum_p_le (Real.rpow_nonneg hd_posR.le _)))
  have hpow_ge : ((q : ℝ) / (d : ℝ)) ^ (p - 1) ≤ ringLpPow q 1 p (ringDensityQ q ρ 1) := by
    unfold ringLpPow ringMeanQ
    have hq1R : (q : ℝ) ^ 1 = (q : ℝ) := pow_one (q : ℝ)
    rw [hq1R, le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ)),
      Real.div_rpow (by positivity) hd_posR.le, div_mul_eq_mul_div,
      div_le_iff₀ (Real.rpow_pos_of_pos hd_posR _)]
    have hqpow : (q : ℝ) ^ (p - 1) * (q : ℝ) = (q : ℝ) ^ p := by
      conv_lhs => arg 2; rw [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (q : ℝ))]; congr 1; ring
    rw [hqpow, mul_comm]
    exact hqp_le
  have hnorm_ge : ((q : ℝ) / (d : ℝ)) ^ (1 - p⁻¹) ≤ ringLpNorm q 1 p (ringDensityQ q ρ 1) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow_ge (inv_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul (by positivity)] at h1
    have hexp : (p - 1) * p⁻¹ = 1 - p⁻¹ := by field_simp [hp0.ne']
    rw [hexp] at h1
    exact h1
  exact ⟨hgt1, hnorm_ge, hmono⟩

/-! ### Constructive `BS(1, 2)` Følner Lower Bound on `IsIntraShell q n` -/

/-- Exact natural-number numerator of the dyadic word evaluation:
`wordEvalZMod q k w = (inv2Mod q k)^(wordGapSum w) * wordEvalNat q w`. -/
def wordEvalNat (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | _ :: w => 2 ^ wordGapSum w + q * wordEvalNat q w

lemma wordEvalNat_lt {q : ℕ} (hq3 : 3 ≤ q) :
    ∀ w : List ℕ, wordEvalNat q w < q ^ w.length * 2 ^ wordGapSum w
  | [] => by simp [wordEvalNat, wordGapSum]
  | a :: w => by
    have ih := wordEvalNat_lt hq3 w
    simp only [wordEvalNat, List.length_cons, wordGapSum_cons, pow_succ, pow_add]
    have h2 : 2 ≤ 2 ^ (a + 1) := by
      have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
      rw [pow_succ]; omega
    have hq_pow : 1 ≤ q ^ w.length := Nat.one_le_pow _ _ (by omega)
    have h1 : q * wordEvalNat q w < q * (q ^ w.length * 2 ^ wordGapSum w) :=
      Nat.mul_lt_mul_of_pos_left ih (by omega)
    have h2' : 2 ^ wordGapSum w ≤ q * (q ^ w.length * 2 ^ wordGapSum w) := by
      calc
        2 ^ wordGapSum w = 1 * 2 ^ wordGapSum w := (one_mul _).symm
        _ ≤ (q * q ^ w.length) * 2 ^ wordGapSum w :=
          Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul (by omega : 1 ≤ q) hq_pow; simpa using this)
        _ = q * (q ^ w.length * 2 ^ wordGapSum w) := by ring
    have h3 : 2 * (q * (q ^ w.length * 2 ^ wordGapSum w)) ≤
        2 ^ (a + 1) * (q * (q ^ w.length * 2 ^ wordGapSum w)) :=
      Nat.mul_le_mul_right _ h2
    calc
      2 ^ wordGapSum w + q * wordEvalNat q w
        < q * (q ^ w.length * 2 ^ wordGapSum w) + q * (q ^ w.length * 2 ^ wordGapSum w) := by omega
      _ = 2 * (q * (q ^ w.length * 2 ^ wordGapSum w)) := by ring
      _ ≤ 2 ^ (a + 1) * (q * (q ^ w.length * 2 ^ wordGapSum w)) := h3
      _ = q ^ w.length * q * (2 ^ (a + 1) * 2 ^ wordGapSum w) := by ring

lemma wordEvalZMod_eq_wordEvalNat {q k : ℕ} (hq : Odd q) :
    ∀ w : List ℕ, wordEvalZMod q k w =
      (inv2Mod q k) ^ wordGapSum w * (wordEvalNat q w : ZMod (q ^ k))
  | [] => by simp [wordEvalZMod, wordEvalNat, wordGapSum]
  | a :: w => by
    have ih := wordEvalZMod_eq_wordEvalNat (k := k) hq w
    simp only [wordEvalZMod_cons, wordEvalNat, wordGapSum_cons, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_mul, ih]
    have hcancel : (inv2Mod q k) ^ wordGapSum w * (2 : ZMod (q ^ k)) ^ wordGapSum w = 1 := by
      rw [← mul_pow, inv2Mod_mul_two hq k, one_pow]
    calc
      (inv2Mod q k) ^ (a + 1) * (1 + (q : ZMod (q ^ k)) * ((inv2Mod q k) ^ wordGapSum w * (wordEvalNat q w : ZMod (q ^ k))))
        = (inv2Mod q k) ^ (a + 1) * ((inv2Mod q k) ^ wordGapSum w * (2 : ZMod (q ^ k)) ^ wordGapSum w +
            (inv2Mod q k) ^ wordGapSum w * ((q : ZMod (q ^ k)) * (wordEvalNat q w : ZMod (q ^ k)))) := by
          rw [hcancel]; ring
      _ = (inv2Mod q k) ^ (a + 1 + wordGapSum w) *
            ((2 : ZMod (q ^ k)) ^ wordGapSum w + (q : ZMod (q ^ k)) * (wordEvalNat q w : ZMod (q ^ k))) := by
          rw [pow_add]; ring

/-- Exact dyadic integer numerator `num(j, a) = 2^{K - j} * (2^{K + L + 2} - a)` for the
explicit `BS(1, 2)` Følner set `F_{K, L} = {2^{-2K} · num(j, a) : 0 ≤ j < K, 0 ≤ a < 2^{K+L}}`. -/
def folnerNum (K L j a : ℕ) : ℕ :=
  2 ^ (K - j) * (2 ^ (K + L + 2) - a)

/-- Image of the `BS(1, 2)` Følner element `(j, a)` in `ZMod (q^k)`. -/
def folnerLift (q k K L j a : ℕ) : ZMod (q ^ k) :=
  (inv2Mod q k) ^ (2 * K) * (folnerNum K L j a : ZMod (q ^ k))

lemma projZMod_folnerLift {q n m K L j a : ℕ} (hq : Odd q) (hmn : m ≤ n) :
    projZMod q n m hmn (folnerLift q n K L j a) = folnerLift q m K L j a := by
  unfold folnerLift
  simp only [map_mul, map_pow, map_natCast, projZMod_inv2Mod hq hmn]

lemma folnerNum_le {K L j a : ℕ} :
    folnerNum K L j a ≤ 2 ^ (2 * K + L + 2) := by
  unfold folnerNum
  calc
    2 ^ (K - j) * (2 ^ (K + L + 2) - a)
      ≤ 2 ^ K * 2 ^ (K + L + 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.sub_le K j)) (Nat.sub_le _ _)
    _ = 2 ^ (2 * K + L + 2) := by rw [← pow_add]; congr 1; omega

/-- Dyadic annulus separation: `(j, a) ↦ folnerNum K L j a` is strictly injective on `Fin K × Fin (2^(K+L))`. -/
lemma folnerNum_injective {K L : ℕ} :
    Function.Injective (fun ja : Fin K × Fin (2 ^ (K + L)) => folnerNum K L ja.1.val ja.2.val) := by
  rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ heq
  have hband : ∀ (j : Fin K) (a : Fin (2 ^ (K + L))),
      3 * 2 ^ (K - j.val + K + L) < folnerNum K L j.val a.val ∧
        folnerNum K L j.val a.val ≤ 4 * 2 ^ (K - j.val + K + L) := by
    intro j a
    unfold folnerNum
    have h4 : 2 ^ (K + L + 2) = 4 * 2 ^ (K + L) := by
      rw [pow_add]; norm_num; ring
    have ha_lt : a.val < 2 ^ (K + L) := a.isLt
    have hlow : 3 * 2 ^ (K + L) < 2 ^ (K + L + 2) - a.val := by omega
    have hhi : 2 ^ (K + L + 2) - a.val ≤ 4 * 2 ^ (K + L) := by omega
    have hpow : 2 ^ (K - j.val) * 2 ^ (K + L) = 2 ^ (K - j.val + K + L) := by
      rw [← pow_add]; congr 1; omega
    constructor
    · have hmul := Nat.mul_lt_mul_of_pos_left hlow (by positivity : 0 < 2 ^ (K - j.val))
      calc
        3 * 2 ^ (K - j.val + K + L) = 2 ^ (K - j.val) * (3 * 2 ^ (K + L)) := by rw [← hpow]; ring
        _ < 2 ^ (K - j.val) * (2 ^ (K + L + 2) - a.val) := hmul
    · have hmul := Nat.mul_le_mul_left (2 ^ (K - j.val)) hhi
      calc
        2 ^ (K - j.val) * (2 ^ (K + L + 2) - a.val) ≤ 2 ^ (K - j.val) * (4 * 2 ^ (K + L)) := hmul
        _ = 4 * 2 ^ (K - j.val + K + L) := by rw [← hpow]; ring
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 := (hband j₁ a₁).1
      have h2 := (hband j₂ a₂).2
      have hsub : K - j₂.val + 1 ≤ K - j₁.val := by omega
      have hpow_le : 2 * 2 ^ (K - j₂.val + K + L) ≤ 2 ^ (K - j₁.val + K + L) := by
        calc
          2 * 2 ^ (K - j₂.val + K + L) = 2 ^ (K - j₂.val + 1 + K + L) := by
            rw [show K - j₂.val + 1 + K + L = (K - j₂.val + K + L) + 1 by omega, pow_succ]; ring
          _ ≤ 2 ^ (K - j₁.val + K + L) := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only at heq
      rw [heq] at h1
      omega
    · have h1 := (hband j₂ a₂).1
      have h2 := (hband j₁ a₁).2
      have hsub : K - j₁.val + 1 ≤ K - j₂.val := by omega
      have hpow_le : 2 * 2 ^ (K - j₁.val + K + L) ≤ 2 ^ (K - j₂.val + K + L) := by
        calc
          2 * 2 ^ (K - j₁.val + K + L) = 2 ^ (K - j₁.val + 1 + K + L) := by
            rw [show K - j₁.val + 1 + K + L = (K - j₁.val + K + L) + 1 by omega, pow_succ]; ring
          _ ≤ 2 ^ (K - j₂.val + K + L) := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only at heq
      rw [← heq] at h1
      omega
  subst hj_eq
  unfold folnerNum at heq
  have hsub_eq : 2 ^ (K + L + 2) - a₁.val = 2 ^ (K + L + 2) - a₂.val :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (K - j₁.val)) heq
  have ha1 : a₁.val ≤ 2 ^ (K + L + 2) :=
    le_trans a₁.isLt.le (Nat.pow_le_pow_right (by omega) (by omega))
  have ha2 : a₂.val ≤ 2 ^ (K + L + 2) :=
    le_trans a₂.isLt.le (Nat.pow_le_pow_right (by omega) (by omega))
  have ha_eq : a₁ = a₂ := Fin.ext (by omega)
  subst ha_eq
  rfl

/-- Modular injectivity of `folnerLift` once `2^(2K + L + 2) < q^k`. -/
lemma folnerLift_injective {q k K L : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hbig : 2 ^ (2 * K + L + 2) < q ^ k) :
    Function.Injective (fun ja : Fin K × Fin (2 ^ (K + L)) => folnerLift q k K L ja.1.val ja.2.val) := by
  have : NeZero (q ^ k) := neZero_pow_of_one_le (by omega) k
  rintro ja₁ ja₂ heq
  unfold folnerLift at heq
  have hmul := congrArg (fun x => (2 : ZMod (q ^ k)) ^ (2 * K) * x) heq
  have hcancel : (2 : ZMod (q ^ k)) ^ (2 * K) * (inv2Mod q k) ^ (2 * K) = 1 := by
    rw [← mul_pow, two_mul_inv2Mod hq k, one_pow]
  simp only [← mul_assoc, hcancel, one_mul] at hmul
  have hval := congrArg ZMod.val hmul
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (lt_of_le_of_lt folnerNum_le hbig),
    Nat.mod_eq_of_lt (lt_of_le_of_lt folnerNum_le hbig)] at hval
  exact folnerNum_injective hval

/-- The real, mean-zero, `⟨2⟩`-invariant `BS(1, 2)` Følner intra-shell test function on `ZMod (q^n)`. -/
def folnerWave (q n K L : ℕ) (z : ZMod (q ^ n)) : ℝ :=
  ∑ ja : Fin K × Fin (2 ^ (K + L)),
    if projZMod q n (n - 1) (Nat.sub_le n 1) z = folnerLift q (n - 1) K L ja.1.val ja.2.val then
      if z = folnerLift q n K L ja.1.val ja.2.val then (q : ℝ) - 1 else -1
    else 0

lemma folnerWave_isIntraShell {q n K L : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (hn : 1 ≤ n) :
    IsIntraShell q n hn (folnerWave q n K L) := by
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
  refine (isIntraShell_iff_sum_top_shift (by omega) hn _).mpr fun y => ?_
  unfold folnerWave
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ja _ => ?_
  have hproj_shift : ∀ t : ZMod q,
      projZMod q n (n - 1) (Nat.sub_le n 1) (y + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n))) =
        projZMod q n (n - 1) (Nat.sub_le n 1) y := by
    intro t
    simp only [map_add, map_mul, map_pow, map_natCast]
    have h0 : (q : ZMod (q ^ (n - 1))) ^ (n - 1) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [h0, zero_mul, add_zero]
  simp_rw [hproj_shift]
  by_cases hmatch : projZMod q n (n - 1) (Nat.sub_le n 1) y = folnerLift q (n - 1) K L ja.1.val ja.2.val
  · simp only [hmatch, ↓reduceIte]
    -- Exactly one `t : ZMod q` hits `folnerLift q n K L ja.1.val ja.2.val`.
    have hproj_lift : projZMod q n (n - 1) (Nat.sub_le n 1) (folnerLift q n K L ja.1.val ja.2.val) =
        projZMod q n (n - 1) (Nat.sub_le n 1) y := by
      rw [projZMod_folnerLift hq (Nat.sub_le n 1), hmatch]
    set x : ZMod (q ^ n) := folnerLift q n K L ja.1.val ja.2.val
    have hmod0 : (x - y).val % q ^ (n - 1) = 0 := by
      have h0 : projZMod q n (n - 1) (Nat.sub_le n 1) (x - y) = 0 := by
        rw [map_sub, hproj_lift, sub_self]
      have h1 := val_projZMod (by omega : 1 ≤ q) (Nat.sub_le n 1) (x - y)
      rw [h0, ZMod.val_zero] at h1
      exact h1.symm
    have hdiv_lt : (x - y).val / q ^ (n - 1) < q := by
      have hlt : (x - y).val < q ^ (n - 1) * q :=
        lt_of_lt_of_eq (x - y).val_lt (by rw [← pow_succ, Nat.sub_add_cancel hn])
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < q))).mpr (by linarith)
    set t₀ : ZMod q := (((x - y).val / q ^ (n - 1) : ℕ) : ZMod q)
    have ht₀_iff : ∀ t : ZMod q,
        y + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)) = x ↔ t = t₀ := by
      intro t
      have ht₀_val : t₀.val = (x - y).val / q ^ (n - 1) := by
        dsimp only [t₀]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      have hx_eq : y + (q : ZMod (q ^ n)) ^ (n - 1) * (t₀.val : ZMod (q ^ n)) = x := by
        rw [ht₀_val]
        have hdm := Nat.div_add_mod (x - y).val (q ^ (n - 1))
        rw [hmod0, add_zero] at hdm
        have hcast : (q : ZMod (q ^ n)) ^ (n - 1) * (((x - y).val / q ^ (n - 1) : ℕ) : ZMod (q ^ n)) = x - y := by
          rw [← Nat.cast_pow, ← Nat.cast_mul, hdm, ZMod.natCast_zmod_val]
        rw [hcast, add_sub_cancel]
      constructor
      · intro h
        have hdiff : (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)) =
            (q : ZMod (q ^ n)) ^ (n - 1) * (t₀.val : ZMod (q ^ n)) := by
          rw [← hx_eq] at h; exact add_left_cancel h
        have hval := congrArg ZMod.val hdiff
        have hlt_t : q ^ (n - 1) * t.val < q ^ n := by
          rw [show q ^ n = q ^ (n - 1) * q by rw [← pow_succ, Nat.sub_add_cancel hn]]
          exact Nat.mul_lt_mul_of_pos_left t.val_lt (Nat.pow_pos (by omega))
        have hlt_t0 : q ^ (n - 1) * t₀.val < q ^ n := by
          rw [show q ^ n = q ^ (n - 1) * q by rw [← pow_succ, Nat.sub_add_cancel hn]]
          exact Nat.mul_lt_mul_of_pos_left t₀.val_lt (Nat.pow_pos (by omega))
        have hcast1 : (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)) =
            ((q ^ (n - 1) * t.val : ℕ) : ZMod (q ^ n)) := by push_cast; rfl
        have hcast2 : (q : ZMod (q ^ n)) ^ (n - 1) * (t₀.val : ZMod (q ^ n)) =
            ((q ^ (n - 1) * t₀.val : ℕ) : ZMod (q ^ n)) := by push_cast; rfl
        rw [hcast1, hcast2, ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt hlt_t, Nat.mod_eq_of_lt hlt_t0] at hval
        exact ZMod.val_injective q (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hval)
      · rintro rfl; exact hx_eq
    simp_rw [ht₀_iff]
    have hsplit : ∑ t : ZMod q, (if t = t₀ then (q : ℝ) - 1 else -1) =
        ∑ t : ZMod q, ((if t = t₀ then (q : ℝ) else 0) + (-1 : ℝ)) := by
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ t₀),
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  · simp [hmatch]

lemma folnerWave_eval_shift {q n K L : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (hn : 1 ≤ n)
    (hbig : 2 ^ (2 * K + L + 2) < q ^ (n - 1))
    (ja : Fin K × Fin (2 ^ (K + L))) (t : ZMod q) :
    folnerWave q n K L (folnerLift q n K L ja.1.val ja.2.val +
        (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n))) =
      if t = 0 then (q : ℝ) - 1 else -1 := by
  have : NeZero q := neZero_of_one_le (by omega)
  have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
  have hinj := folnerLift_injective (q := q) (k := n - 1) (K := K) (L := L) hq hq3 hbig
  unfold folnerWave
  have hproj : projZMod q n (n - 1) (Nat.sub_le n 1)
      (folnerLift q n K L ja.1.val ja.2.val + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n))) =
      folnerLift q (n - 1) K L ja.1.val ja.2.val := by
    simp only [map_add, map_mul, map_pow, map_natCast, projZMod_folnerLift hq (Nat.sub_le n 1)]
    have h0 : (q : ZMod (q ^ (n - 1))) ^ (n - 1) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [h0, zero_mul, add_zero]
  rw [Finset.sum_eq_single ja]
  · rw [hproj, ite_eq_left rfl]
    have hiff : folnerLift q n K L ja.1.val ja.2.val +
        (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)) = folnerLift q n K L ja.1.val ja.2.val ↔
        t = 0 := by
      constructor
      · intro h
        have h0 : (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)) = 0 := by
          have := add_left_cancel (h.trans (add_zero _).symm); exact this
        have hcast : (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)) =
            ((q ^ (n - 1) * t.val : ℕ) : ZMod (q ^ n)) := by push_cast; rfl
        have hlt : q ^ (n - 1) * t.val < q ^ n := by
          rw [show q ^ n = q ^ (n - 1) * q by rw [← pow_succ, Nat.sub_add_cancel hn]]
          exact Nat.mul_lt_mul_of_pos_left t.val_lt (Nat.pow_pos (by omega))
        have hval := congrArg ZMod.val (hcast.symm.trans h0)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hval
        have ht0 : t.val = 0 := (Nat.mul_eq_zero.mp hval).resolve_left (Nat.pow_pos (by omega)).ne'
        exact ZMod.val_injective q (by rw [ht0, ZMod.val_zero])
      · rintro rfl; simp
    simp only [hiff]
  · intro jb _ hne
    rw [hproj, ite_eq_right (fun h => hne (hinj h).symm)]
  · intro h; exact absurd (Finset.mem_univ ja) h

lemma ringLpPow_folnerWave {q n K L : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) (hn : 1 ≤ n)
    (hbig : 2 ^ (2 * K + L + 2) < q ^ (n - 1)) {p : ℝ} (hp : 0 < p) :
    ringLpPow q n p (folnerWave q n K L) =
      (((K * 2 ^ (K + L) : ℕ) : ℝ) *
        ∑ t : ZMod q, |(if t = 0 then (q : ℝ) - 1 else -1)| ^ p) / (q : ℝ) ^ n := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
  have : NeZero (q ^ (n - 1)) := neZero_pow_of_one_le (by omega) (n - 1)
  have hinj := folnerLift_injective (q := q) (k := n - 1) (K := K) (L := L) hq hq3 hbig
  set img : Finset (ZMod (q ^ (n - 1))) :=
    Finset.univ.image (fun ja : Fin K × Fin (2 ^ (K + L)) => folnerLift q (n - 1) K L ja.1.val ja.2.val)
  unfold ringLpPow ringMeanQ
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := fun z : ZMod (q ^ n) => projZMod q n (n - 1) (Nat.sub_le n 1) z) (fun _ _ => Finset.mem_univ _)]
  have hzero_off : ∀ u : ZMod (q ^ (n - 1)), u ∉ img →
      ∑ z ∈ Finset.univ.filter (fun z : ZMod (q ^ n) => projZMod q n (n - 1) (Nat.sub_le n 1) z = u),
        |folnerWave q n K L z| ^ p = 0 := by
    intro u hu
    refine Finset.sum_eq_zero fun z hz => ?_
    have hz_u : projZMod q n (n - 1) (Nat.sub_le n 1) z = u := (Finset.mem_filter.mp hz).2
    have hw0 : folnerWave q n K L z = 0 := by
      unfold folnerWave
      refine Finset.sum_eq_zero fun ja _ => ?_
      rw [hz_u, ite_eq_right]
      intro h; apply hu
      exact Finset.mem_image.mpr ⟨ja, Finset.mem_univ _, h.symm⟩
    rw [hw0, abs_zero, Real.zero_rpow hp.ne']
  rw [← Finset.sum_subset (Finset.subset_univ img) (fun u _ hu => hzero_off u hu)]
  rw [Finset.sum_image (fun ja₁ _ ja₂ _ h => hinj h)]
  have hfib_ja : ∀ ja : Fin K × Fin (2 ^ (K + L)),
      ∑ z ∈ Finset.univ.filter (fun z : ZMod (q ^ n) =>
          projZMod q n (n - 1) (Nat.sub_le n 1) z = folnerLift q (n - 1) K L ja.1.val ja.2.val),
        |folnerWave q n K L z| ^ p =
        ∑ t : ZMod q, |(if t = 0 then (q : ℝ) - 1 else -1)| ^ p := by
    intro ja
    set x : ZMod (q ^ n) := folnerLift q n K L ja.1.val ja.2.val
    have hpx : projZMod q n (n - 1) (Nat.sub_le n 1) x = folnerLift q (n - 1) K L ja.1.val ja.2.val :=
      projZMod_folnerLift hq (Nat.sub_le n 1)
    refine Finset.sum_bij'
      (fun z _ => (((z - x).val / q ^ (n - 1) : ℕ) : ZMod q))
      (fun t _ => x + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)))
      ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast, hpx]
      have h0 : (q : ZMod (q ^ (n - 1))) ^ (n - 1) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [h0, zero_mul, add_zero]
    · intro z hz
      have hproj : projZMod q n (n - 1) (Nat.sub_le n 1) (z - x) = 0 := by
        rw [map_sub, (Finset.mem_filter.mp hz).2, hpx, sub_self]
      have hmod0 : (z - x).val % q ^ (n - 1) = 0 := by
        have h1 := val_projZMod (by omega : 1 ≤ q) (Nat.sub_le n 1) (z - x)
        rw [hproj, ZMod.val_zero] at h1; exact h1.symm
      have hdiv_lt : (z - x).val / q ^ (n - 1) < q := by
        have hlt : (z - x).val < q ^ (n - 1) * q :=
          lt_of_lt_of_eq (z - x).val_lt (by rw [← pow_succ, Nat.sub_add_cancel hn])
        exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < q))).mpr (by linarith)
      have hval_eq : ((((z - x).val / q ^ (n - 1) : ℕ) : ZMod q)).val = (z - x).val / q ^ (n - 1) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      rw [hval_eq]
      have hdm := Nat.div_add_mod (z - x).val (q ^ (n - 1))
      rw [hmod0, add_zero] at hdm
      have hcast : (q : ZMod (q ^ n)) ^ (n - 1) * (((z - x).val / q ^ (n - 1) : ℕ) : ZMod (q ^ n)) = z - x := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, hdm, ZMod.natCast_zmod_val]
      rw [hcast, add_sub_cancel]
    · intro t _
      have hdiff : x + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)) - x =
          ((q ^ (n - 1) * t.val : ℕ) : ZMod (q ^ n)) := by push_cast; ring
      rw [hdiff]
      have hlt : q ^ (n - 1) * t.val < q ^ n := by
        rw [show q ^ n = q ^ (n - 1) * q by rw [← pow_succ, Nat.sub_add_cancel hn]]
        exact Nat.mul_lt_mul_of_pos_left t.val_lt (Nat.pow_pos (by omega))
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (Nat.pow_pos (by omega)),
        ZMod.natCast_zmod_val]
    · intro z hz
      have hproj : projZMod q n (n - 1) (Nat.sub_le n 1) (z - x) = 0 := by
        rw [map_sub, (Finset.mem_filter.mp hz).2, hpx, sub_self]
      have hmod0 : (z - x).val % q ^ (n - 1) = 0 := by
        have h1 := val_projZMod (by omega : 1 ≤ q) (Nat.sub_le n 1) (z - x)
        rw [hproj, ZMod.val_zero] at h1; exact h1.symm
      have hdiv_lt : (z - x).val / q ^ (n - 1) < q := by
        have hlt : (z - x).val < q ^ (n - 1) * q :=
          lt_of_lt_of_eq (z - x).val_lt (by rw [← pow_succ, Nat.sub_add_cancel hn])
        exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < q))).mpr (by linarith)
      set t : ZMod q := (((z - x).val / q ^ (n - 1) : ℕ) : ZMod q)
      have ht_val : t.val = (z - x).val / q ^ (n - 1) := by
        dsimp only [t]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      have hz_eq : z = x + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)) := by
        rw [ht_val]
        have hdm := Nat.div_add_mod (z - x).val (q ^ (n - 1))
        rw [hmod0, add_zero] at hdm
        have hcast : (q : ZMod (q ^ n)) ^ (n - 1) * (((z - x).val / q ^ (n - 1) : ℕ) : ZMod (q ^ n)) = z - x := by
          rw [← Nat.cast_pow, ← Nat.cast_mul, hdm, ZMod.natCast_zmod_val]
        rw [hcast, add_sub_cancel]
      conv_lhs => rw [hz_eq]
      rw [folnerWave_eval_shift hq hq3 hn hbig ja t]
  rw [Finset.sum_congr rfl (fun ja _ => hfib_ja ja), Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]

/-- Exact `BS(1, 2)` interior transition for words `w₀, w'` sharing `wordEvalZMod q m`:
every interior Følner point `(j, a)` maps cleanly into `F_{K, L}` with exact `ZMod (q^(n+m))` alignment. -/
lemma folner_transition_exists {q m n B K L : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (_hK : 2 * B + 1 ≤ K) (_hL : 2 * K + B + 1 ≤ L)
    {w₀ w' : List ℕ} (hlen₀ : w₀.length = m) (hlen' : w'.length = m)
    (hS₀ : wordGapSum w₀ ≤ B) (hS' : wordGapSum w' ≤ B)
    (heval : wordEvalZMod q m w₀ = wordEvalZMod q m w')
    {j a : ℕ} (hj_lo : B ≤ j) (hj_hi : j + B < K)
    (ha_lo : 2 ^ (2 * K + B) ≤ a) (ha_hi : a + 2 ^ (2 * K + B) < 2 ^ (K + L)) :
    ∃ (j' : Fin K) (a' : Fin (2 ^ (K + L))),
      wordEvalZMod q (n + m) w' +
          (q : ZMod (q ^ (n + m))) ^ m * (inv2Mod q (n + m)) ^ wordGapSum w' *
            folnerLift q (n + m) K L j'.val a'.val =
        wordEvalZMod q (n + m) w₀ +
          (q : ZMod (q ^ (n + m))) ^ m * (inv2Mod q (n + m)) ^ wordGapSum w₀ *
            folnerLift q (n + m) K L j a := by
  have : NeZero (q ^ m) := neZero_pow_of_one_le (by omega) m
  have : NeZero (q ^ (n + m)) := neZero_pow_of_one_le (by omega) (n + m)
  set S₀ : ℕ := wordGapSum w₀
  set S' : ℕ := wordGapSum w'
  set N₀ : ℕ := wordEvalNat q w₀
  set N' : ℕ := wordEvalNat q w'
  -- Step 1: Extract exact integer quotient `c` with `2^(B - S₀)*N₀ - 2^(B - S')*N' = q^m * c` and `|c| < 2^B`.
  have hmod_eq : ((2 ^ (B - S₀) * N₀ : ℕ) : ZMod (q ^ m)) = ((2 ^ (B - S') * N' : ℕ) : ZMod (q ^ m)) := by
    rw [wordEvalZMod_eq_wordEvalNat hq w₀, wordEvalZMod_eq_wordEvalNat hq w'] at heval
    have hmul := congrArg (fun x => (2 : ZMod (q ^ m)) ^ B * x) heval
    have hpow_cancel : ∀ (S : ℕ), S ≤ B →
        (2 : ZMod (q ^ m)) ^ B * (inv2Mod q m) ^ S = (2 : ZMod (q ^ m)) ^ (B - S) := by
      intro S hSB
      calc
        (2 : ZMod (q ^ m)) ^ B * (inv2Mod q m) ^ S
          = (2 : ZMod (q ^ m)) ^ (B - S) * ((2 : ZMod (q ^ m)) ^ S * (inv2Mod q m) ^ S) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hSB]
        _ = (2 : ZMod (q ^ m)) ^ (B - S) := by rw [← mul_pow, two_mul_inv2Mod hq m, one_pow, mul_one]
    dsimp only [S₀, S', N₀, N']
    simp only [← mul_assoc, hpow_cancel (wordGapSum w₀) hS₀, hpow_cancel (wordGapSum w') hS'] at hmul
    simpa [Nat.cast_mul, Nat.cast_pow] using hmul
  have hdvd : ((q ^ m : ℕ) : ℤ) ∣ (((2 ^ (B - S₀) * N₀ : ℕ) : ℤ) - ((2 ^ (B - S') * N' : ℕ) : ℤ)) := by
    set diffZ : ℤ := ((2 ^ (B - S₀) * N₀ : ℕ) : ℤ) - ((2 ^ (B - S') * N' : ℕ) : ℤ)
    have hZ : (diffZ : ZMod (q ^ m)) = 0 := by
      dsimp only [diffZ]
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hmod_eq, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd diffZ (q ^ m)).mp hZ
  rcases hdvd with ⟨c, hc⟩
  have hN₀_lt : 2 ^ (B - S₀) * N₀ < q ^ m * 2 ^ B := by
    have h1 := wordEvalNat_lt hq3 w₀
    rw [hlen₀] at h1
    calc
      2 ^ (B - S₀) * N₀ < 2 ^ (B - S₀) * (q ^ m * 2 ^ S₀) := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
      _ = q ^ m * (2 ^ (B - S₀) * 2 ^ S₀) := by ring
      _ = q ^ m * 2 ^ B := by rw [← pow_add, Nat.sub_add_cancel hS₀]
  have hN'_lt : 2 ^ (B - S') * N' < q ^ m * 2 ^ B := by
    have h1 := wordEvalNat_lt hq3 w'
    rw [hlen'] at h1
    calc
      2 ^ (B - S') * N' < 2 ^ (B - S') * (q ^ m * 2 ^ S') := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
      _ = q ^ m * (2 ^ (B - S') * 2 ^ S') := by ring
      _ = q ^ m * 2 ^ B := by rw [← pow_add, Nat.sub_add_cancel hS']
  have hqm_posZ : (0 : ℤ) < ((q ^ m : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < q)
  have hc_lt : c < (2 ^ B : ℤ) := by
    have h1 : ((q ^ m : ℕ) : ℤ) * c < ((q ^ m : ℕ) : ℤ) * (2 ^ B : ℤ) := by
      rw [← hc]
      have h0 : (0 : ℤ) ≤ ((2 ^ (B - S') * N' : ℕ) : ℤ) := Int.natCast_nonneg _
      have hhi : ((2 ^ (B - S₀) * N₀ : ℕ) : ℤ) < ((q ^ m : ℕ) : ℤ) * (2 ^ B : ℤ) := by
        exact_mod_cast hN₀_lt
      linarith
    exact lt_of_mul_lt_mul_left h1 hqm_posZ.le
  have hc_gt : -(2 ^ B : ℤ) < c := by
    have h1 : ((q ^ m : ℕ) : ℤ) * (-(2 ^ B : ℤ)) < ((q ^ m : ℕ) : ℤ) * c := by
      rw [← hc]
      have h0 : (0 : ℤ) ≤ ((2 ^ (B - S₀) * N₀ : ℕ) : ℤ) := Int.natCast_nonneg _
      have hhi : ((2 ^ (B - S') * N' : ℕ) : ℤ) < ((q ^ m : ℕ) : ℤ) * (2 ^ B : ℤ) := by
        exact_mod_cast hN'_lt
      linarith
    exact lt_of_mul_lt_mul_left h1 hqm_posZ.le
  -- Step 2: Construct `(j', a') ∈ Fin K × Fin (2^(K + L))`.
  set j'_nat : ℕ := j + S₀ - S'
  have hj'_lt : j'_nat < K := by dsimp only [j'_nat]; omega
  have hj'_eq : j'_nat + S' = j + S₀ := by dsimp only [j'_nat]; omega
  set exp_shift : ℕ := K + j + S₀ - B
  have hexp_lt : exp_shift < 2 * K := by dsimp only [exp_shift]; omega
  have hshift_bound : |(2 ^ exp_shift : ℤ) * c| < (2 ^ (2 * K + B) : ℤ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ exp_shift)]
    have hpow_le : (2 ^ exp_shift : ℤ) ≤ (2 ^ (2 * K) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hexp_lt.le
    have habs_c : |c| < (2 ^ B : ℤ) := abs_lt.mpr ⟨hc_gt, hc_lt⟩
    calc
      (2 ^ exp_shift : ℤ) * |c| < (2 ^ exp_shift : ℤ) * (2 ^ B : ℤ) :=
        mul_lt_mul_of_pos_left habs_c (by positivity)
      _ ≤ (2 ^ (2 * K) : ℤ) * (2 ^ B : ℤ) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (2 ^ (2 * K + B) : ℤ) := by rw [← pow_add]
  set a'_int : ℤ := (a : ℤ) - (2 ^ exp_shift : ℤ) * c
  have ha'_nn : 0 ≤ a'_int := by
    have h1 := (abs_lt.mp hshift_bound).2
    have ha_loZ : (2 ^ (2 * K + B) : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_lo
    dsimp only [a'_int]; linarith
  have ha'_ltZ : a'_int < (2 ^ (K + L) : ℤ) := by
    have h1 := (abs_lt.mp hshift_bound).1
    have ha_hiZ : (a : ℤ) + (2 ^ (2 * K + B) : ℤ) < (2 ^ (K + L) : ℤ) := by exact_mod_cast ha_hi
    dsimp only [a'_int]; linarith
  set a'_nat : ℕ := a'_int.toNat
  have ha'_cast : (a'_nat : ℤ) = a'_int := Int.toNat_of_nonneg ha'_nn
  have ha'_lt : a'_nat < 2 ^ (K + L) := by
    have : (a'_nat : ℤ) < ((2 ^ (K + L) : ℕ) : ℤ) := by rw [ha'_cast]; exact_mod_cast ha'_ltZ
    exact_mod_cast this
  refine ⟨⟨j'_nat, hj'_lt⟩, ⟨a'_nat, ha'_lt⟩, ?_⟩
  -- Step 3: Exact integer identity `2^(2K + B - S') * N' + q^m * 2^(B - S') * folnerNum(j', a') = ...`.
  set E : ℕ := (B - S₀) + (K - j)
  have hE' : (B - S') + (K - j'_nat) = E := by dsimp only [E, j'_nat, S₀, S']; omega
  have hE_sum : E + exp_shift = 2 * K := by dsimp only [E, exp_shift, S₀]; omega
  have ha_le_top : a ≤ 2 ^ (K + L + 2) :=
    le_trans (Nat.le_of_lt (lt_of_le_of_lt (Nat.le_add_right a _) ha_hi))
      (Nat.pow_le_pow_right (by omega) (by omega))
  have ha'_le_top : a'_nat ≤ 2 ^ (K + L + 2) :=
    le_trans ha'_lt.le (Nat.pow_le_pow_right (by omega) (by omega))
  have hdiff_folner :
      ((2 ^ (B - S') * folnerNum K L j'_nat a'_nat : ℕ) : ℤ) -
        ((2 ^ (B - S₀) * folnerNum K L j a : ℕ) : ℤ) = (2 ^ (2 * K) : ℤ) * c := by
    unfold folnerNum
    have hL1 : ((2 ^ (B - S') * (2 ^ (K - j'_nat) * (2 ^ (K + L + 2) - a'_nat)) : ℕ) : ℤ) =
        (2 ^ E : ℤ) * ((2 ^ (K + L + 2) : ℤ) - (a'_nat : ℤ)) := by
      have h1 : 2 ^ (B - S') * (2 ^ (K - j'_nat) * (2 ^ (K + L + 2) - a'_nat)) =
          2 ^ E * (2 ^ (K + L + 2) - a'_nat) := by
        rw [← mul_assoc, ← pow_add, hE']
      rw [h1]; push_cast [Nat.cast_sub ha'_le_top]; ring
    have hL2 : ((2 ^ (B - S₀) * (2 ^ (K - j) * (2 ^ (K + L + 2) - a)) : ℕ) : ℤ) =
        (2 ^ E : ℤ) * ((2 ^ (K + L + 2) : ℤ) - (a : ℤ)) := by
      have h1 : 2 ^ (B - S₀) * (2 ^ (K - j) * (2 ^ (K + L + 2) - a)) =
          2 ^ E * (2 ^ (K + L + 2) - a) := by
        rw [← mul_assoc, ← pow_add]
      rw [h1]; push_cast [Nat.cast_sub ha_le_top]; ring
    rw [hL1, hL2, ha'_cast]
    dsimp only [a'_int]
    calc
      (2 ^ E : ℤ) * ((2 ^ (K + L + 2) : ℤ) - ((a : ℤ) - (2 ^ exp_shift : ℤ) * c)) -
          (2 ^ E : ℤ) * ((2 ^ (K + L + 2) : ℤ) - (a : ℤ))
        = ((2 ^ E : ℤ) * (2 ^ exp_shift : ℤ)) * c := by ring
      _ = (2 ^ (2 * K) : ℤ) * c := by rw [← pow_add, hE_sum]
  have hZ_id :
      ((2 ^ (2 * K) : ℤ) * ((2 ^ (B - S') * N' : ℕ) : ℤ) +
        ((q ^ m : ℕ) : ℤ) * ((2 ^ (B - S') * folnerNum K L j'_nat a'_nat : ℕ) : ℤ)) =
      ((2 ^ (2 * K) : ℤ) * ((2 ^ (B - S₀) * N₀ : ℕ) : ℤ) +
        ((q ^ m : ℕ) : ℤ) * ((2 ^ (B - S₀) * folnerNum K L j a : ℕ) : ℤ)) := by
    have h1 : ((q ^ m : ℕ) : ℤ) * (((2 ^ (B - S') * folnerNum K L j'_nat a'_nat : ℕ) : ℤ) -
        ((2 ^ (B - S₀) * folnerNum K L j a : ℕ) : ℤ)) =
        (2 ^ (2 * K) : ℤ) * (((2 ^ (B - S₀) * N₀ : ℕ) : ℤ) - ((2 ^ (B - S') * N' : ℕ) : ℤ)) := by
      rw [hdiff_folner, hc]; ring
    linarith
  -- Step 4: Cast into `ZMod (q^(n+m))` and multiply by `(inv2Mod q (n+m))^(2K + B)`.
  have hZM := congrArg (fun x : ℤ => (inv2Mod q (n + m)) ^ (2 * K + B) * (x : ZMod (q ^ (n + m)))) hZ_id
  have hcancel_inv : ∀ (S : ℕ), S ≤ B →
      (inv2Mod q (n + m)) ^ (2 * K + B) * ((2 : ZMod (q ^ (n + m))) ^ (2 * K) * (2 : ZMod (q ^ (n + m))) ^ (B - S)) =
        (inv2Mod q (n + m)) ^ S := by
    intro S hSB
    calc
      (inv2Mod q (n + m)) ^ (2 * K + B) * ((2 : ZMod (q ^ (n + m))) ^ (2 * K) * (2 : ZMod (q ^ (n + m))) ^ (B - S))
        = (inv2Mod q (n + m)) ^ S *
            ((inv2Mod q (n + m)) ^ (2 * K + (B - S)) * (2 : ZMod (q ^ (n + m))) ^ (2 * K + (B - S))) := by
          rw [← pow_add, ← mul_assoc, ← pow_add]; congr 2; omega
      _ = (inv2Mod q (n + m)) ^ S := by rw [← mul_pow, inv2Mod_mul_two hq (n + m), one_pow, mul_one]
  have hcancel_inv2 : ∀ (S : ℕ), S ≤ B →
      (inv2Mod q (n + m)) ^ (2 * K + B) * (2 : ZMod (q ^ (n + m))) ^ (B - S) =
        (inv2Mod q (n + m)) ^ S * (inv2Mod q (n + m)) ^ (2 * K) := by
    intro S hSB
    calc
      (inv2Mod q (n + m)) ^ (2 * K + B) * (2 : ZMod (q ^ (n + m))) ^ (B - S)
        = (inv2Mod q (n + m)) ^ S * (inv2Mod q (n + m)) ^ (2 * K) *
            ((inv2Mod q (n + m)) ^ (B - S) * (2 : ZMod (q ^ (n + m))) ^ (B - S)) := by
          rw [← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
      _ = (inv2Mod q (n + m)) ^ S * (inv2Mod q (n + m)) ^ (2 * K) := by
          rw [← mul_pow, inv2Mod_mul_two hq (n + m), one_pow, mul_one]
  rw [wordEvalZMod_eq_wordEvalNat hq w', wordEvalZMod_eq_wordEvalNat hq w₀]
  unfold folnerLift
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add] at hZM
  have hL_simp :
      (inv2Mod q (n + m)) ^ (2 * K + B) *
          ((2 : ZMod (q ^ (n + m))) ^ (2 * K) * ((2 : ZMod (q ^ (n + m))) ^ (B - S') * (N' : ZMod (q ^ (n + m))))) +
        (inv2Mod q (n + m)) ^ (2 * K + B) *
          ((q : ZMod (q ^ (n + m))) ^ m * ((2 : ZMod (q ^ (n + m))) ^ (B - S') * (folnerNum K L j'_nat a'_nat : ZMod (q ^ (n + m))))) =
      (inv2Mod q (n + m)) ^ S' * (N' : ZMod (q ^ (n + m))) +
        (q : ZMod (q ^ (n + m))) ^ m * (inv2Mod q (n + m)) ^ S' *
          ((inv2Mod q (n + m)) ^ (2 * K) * (folnerNum K L j'_nat a'_nat : ZMod (q ^ (n + m)))) := by
    have h1 := hcancel_inv S' hS'
    have h2 := hcancel_inv2 S' hS'
    calc
      (inv2Mod q (n + m)) ^ (2 * K + B) *
            ((2 : ZMod (q ^ (n + m))) ^ (2 * K) * ((2 : ZMod (q ^ (n + m))) ^ (B - S') * (N' : ZMod (q ^ (n + m))))) +
          (inv2Mod q (n + m)) ^ (2 * K + B) *
            ((q : ZMod (q ^ (n + m))) ^ m * ((2 : ZMod (q ^ (n + m))) ^ (B - S') * (folnerNum K L j'_nat a'_nat : ZMod (q ^ (n + m)))))
        = ((inv2Mod q (n + m)) ^ (2 * K + B) * ((2 : ZMod (q ^ (n + m))) ^ (2 * K) * (2 : ZMod (q ^ (n + m))) ^ (B - S'))) *
            (N' : ZMod (q ^ (n + m))) +
          (q : ZMod (q ^ (n + m))) ^ m *
            ((inv2Mod q (n + m)) ^ (2 * K + B) * (2 : ZMod (q ^ (n + m))) ^ (B - S')) *
            (folnerNum K L j'_nat a'_nat : ZMod (q ^ (n + m))) := by ring
      _ = _ := by rw [h1, h2]; ring
  have hR_simp :
      (inv2Mod q (n + m)) ^ (2 * K + B) *
          ((2 : ZMod (q ^ (n + m))) ^ (2 * K) * ((2 : ZMod (q ^ (n + m))) ^ (B - S₀) * (N₀ : ZMod (q ^ (n + m))))) +
        (inv2Mod q (n + m)) ^ (2 * K + B) *
          ((q : ZMod (q ^ (n + m))) ^ m * ((2 : ZMod (q ^ (n + m))) ^ (B - S₀) * (folnerNum K L j a : ZMod (q ^ (n + m))))) =
      (inv2Mod q (n + m)) ^ S₀ * (N₀ : ZMod (q ^ (n + m))) +
        (q : ZMod (q ^ (n + m))) ^ m * (inv2Mod q (n + m)) ^ S₀ *
          ((inv2Mod q (n + m)) ^ (2 * K) * (folnerNum K L j a : ZMod (q ^ (n + m)))) := by
    have h1 := hcancel_inv S₀ hS₀
    have h2 := hcancel_inv2 S₀ hS₀
    calc
      (inv2Mod q (n + m)) ^ (2 * K + B) *
            ((2 : ZMod (q ^ (n + m))) ^ (2 * K) * ((2 : ZMod (q ^ (n + m))) ^ (B - S₀) * (N₀ : ZMod (q ^ (n + m))))) +
          (inv2Mod q (n + m)) ^ (2 * K + B) *
            ((q : ZMod (q ^ (n + m))) ^ m * ((2 : ZMod (q ^ (n + m))) ^ (B - S₀) * (folnerNum K L j a : ZMod (q ^ (n + m)))))
        = ((inv2Mod q (n + m)) ^ (2 * K + B) * ((2 : ZMod (q ^ (n + m))) ^ (2 * K) * (2 : ZMod (q ^ (n + m))) ^ (B - S₀))) *
            (N₀ : ZMod (q ^ (n + m))) +
          (q : ZMod (q ^ (n + m))) ^ m *
            ((inv2Mod q (n + m)) ^ (2 * K + B) * (2 : ZMod (q ^ (n + m))) ^ (B - S₀)) *
            (folnerNum K L j a : ZMod (q ^ (n + m))) := by ring
      _ = _ := by rw [h1, h2]; ring
  rw [← hL_simp, ← hR_simp]
  exact hZM

/-- Exact `L^p` lower bound for the finitely truncated transfer operator on `folnerWave`. -/
lemma ringLpPow_syracuseTransferRestrict_folnerWave_ge {q m n M K L : ℕ} [NeZero q]
    (hq : Odd q) (hq3 : 3 ≤ q) (hn : 1 ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {p : ℝ} (hp : 1 ≤ p)
    (hK : 2 * (m * (M + 1)) + 1 ≤ K) (hL : 2 * K + m * (M + 1) + 1 ≤ L)
    (hbig : 2 ^ (2 * K + L + 2) < q ^ (n - 1)) :
    let B : ℕ := m * (M + 1)
    (((K - 2 * B) * (2 ^ (K + L) - 2 * 2 ^ (2 * K + B)) : ℕ) : ℝ) / ((K * 2 ^ (K + L) : ℕ) : ℝ) *
        ringLpPow q m p (piRestrict q ρ m (boxWords m M : Set (Fin m → ℕ))) *
        ringLpPow q n p (folnerWave q n K L) ≤
      ringLpPow q (n + m) p (syracuseTransferRestrictZMod q ρ m n (boxWords m M : Set (Fin m → ℕ)) (folnerWave q n K L)) := by
  intro B
  let W_M : Finset (Fin m → ℕ) := boxWords m M
  have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
  have : NeZero (q ^ m) := neZero_pow_of_one_le (by omega) m
  have : NeZero (q ^ (n + m)) := neZero_pow_of_one_le (by omega) (n + m)
  have hp0 : 0 < p := by linarith
  have hinj := folnerLift_injective (q := q) (k := n - 1) (K := K) (L := L) hq hq3 hbig
  -- Every word `w ∈ W_M` has `wordGapSum (List.ofFn w) ≤ B = m * (M + 1)`.
  have hW_gap : ∀ w ∈ W_M, wordGapSum (List.ofFn w) ≤ B := by
    intro w hw
    have hwi : ∀ i : Fin m, w i < M + 1 := fun i => Finset.mem_range.mp ((Fintype.mem_piFinset.mp hw) i)
    have hsum : wordGapSum (List.ofFn w) = ∑ i : Fin m, (w i + 1) := by
      unfold wordGapSum
      rw [List.length_ofFn, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hsum]
    calc
      ∑ i : Fin m, (w i + 1) ≤ ∑ _i : Fin m, (M + 1) := Finset.sum_le_sum fun i _ => hwi i
      _ = B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Define the active output residues `U := {u : ZMod (q^m) | ∃ w ∈ W_M, wordEvalZMod q m (List.ofFn w) = u}`.
  let U : Finset (ZMod (q ^ m)) :=
    Finset.univ.filter (fun u : ZMod (q ^ m) => ∃ w ∈ W_M, wordEvalZMod q m (List.ofFn w) = u)
  -- Define the interior index set `J_int × A_int`.
  let J_int : Finset (Fin K) :=
    Finset.univ.filter (fun j : Fin K => B ≤ j.val ∧ j.val + B < K)
  let A_int : Finset (Fin (2 ^ (K + L))) :=
    Finset.univ.filter (fun a : Fin (2 ^ (K + L)) =>
      2 ^ (2 * K + B) ≤ a.val ∧ a.val + 2 ^ (2 * K + B) < 2 ^ (K + L))
  have hJ_card : J_int.card = K - 2 * B := by
    have h1 : J_int = Finset.univ.filter (fun j : Fin K => B ≤ j.val ∧ j.val < K - B) := by
      ext j; simp only [J_int, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [h1]
    have hcard_eq : (Finset.univ.filter (fun j : Fin K => B ≤ j.val ∧ j.val < K - B)).card =
        (Finset.Ico B (K - B)).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.mpr hj
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hlo, hhi⟩
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hcard_eq, Nat.card_Ico]; omega
  have hA_card : A_int.card = 2 ^ (K + L) - 2 * 2 ^ (2 * K + B) := by
    have hpow_le : 2 * 2 ^ (2 * K + B) ≤ 2 ^ (K + L) := by
      have : 2 * 2 ^ (2 * K + B) = 2 ^ (2 * K + B + 1) := by rw [pow_succ]; ring
      rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : A_int = Finset.univ.filter (fun a : Fin (2 ^ (K + L)) =>
        2 ^ (2 * K + B) ≤ a.val ∧ a.val < 2 ^ (K + L) - 2 ^ (2 * K + B)) := by
      ext a; simp only [A_int, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [h1]
    have hcard_eq : (Finset.univ.filter (fun a : Fin (2 ^ (K + L)) =>
        2 ^ (2 * K + B) ≤ a.val ∧ a.val < 2 ^ (K + L) - 2 ^ (2 * K + B))).card =
        (Finset.Ico (2 ^ (2 * K + B)) (2 ^ (K + L) - 2 ^ (2 * K + B))).card := by
      refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Finset.mem_Ico.mpr ha
      · intro a₁ _ a₂ _ h; exact Fin.ext h
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hlo, hhi⟩
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hcard_eq, Nat.card_Ico]; omega
  -- Pick a canonical representative word `rep u ∈ W_M` for each `u ∈ U`.
  let rep : ZMod (q ^ m) → (Fin m → ℕ) := fun u =>
    if h : ∃ w ∈ W_M, wordEvalZMod q m (List.ofFn w) = u then Classical.choose h else fun _ => 0
  have hrep_mem : ∀ u ∈ U, rep u ∈ W_M := fun u hu => by
    have h := (Finset.mem_filter.mp hu).2
    dsimp only [rep]; rw [dite_eq_left h]; exact (Classical.choose_spec h).1
  have hrep_eval : ∀ u ∈ U, wordEvalZMod q m (List.ofFn (rep u)) = u := fun u hu => by
    have h := (Finset.mem_filter.mp hu).2
    dsimp only [rep]; rw [dite_eq_left h]; exact (Classical.choose_spec h).2
  -- Define the embedding `yMap : U × J_int × A_int × ZMod q → ZMod (q^(n+m))`.
  let yMap : (ZMod (q ^ m) × Fin K × Fin (2 ^ (K + L)) × ZMod q) → ZMod (q ^ (n + m)) :=
    fun ⟨u, j, a, s⟩ =>
      wordEvalZMod q (n + m) (List.ofFn (rep u)) +
        (q : ZMod (q ^ (n + m))) ^ m * (inv2Mod q (n + m)) ^ wordGapSum (List.ofFn (rep u)) *
          folnerLift q (n + m) K L j.val a.val +
        (q : ZMod (q ^ (n + m))) ^ (n + m - 1) * (s.val : ZMod (q ^ (n + m)))
  -- Step 1: Exact evaluation of `wordStepZMod` at `yMap(u, j, a, s)` for EVERY `w' ∈ W_M`.
  have hstep_base : ∀ (u : ZMod (q ^ m)) (hu : u ∈ U) (j : Fin K) (hj : j ∈ J_int)
      (a : Fin (2 ^ (K + L))) (ha : a ∈ A_int) (s : ZMod q) (w' : Fin m → ℕ) (hw' : w' ∈ W_M),
      wordEvalZMod q m (List.ofFn w') = u →
      ∃ (j' : Fin K) (a' : Fin (2 ^ (K + L))),
        wordStepZMod q (List.ofFn w') n (castZModPow (by simp) (yMap (u, j, a, s))) =
          some (folnerLift q n K L j'.val a'.val +
            (q : ZMod (q ^ n)) ^ (n - 1) *
              (((2 : ZMod q) ^ wordGapSum (List.ofFn w') * s).val : ZMod (q ^ n))) := by
    intro u hu j hj a ha s w' hw' hev'
    have hj_b := (Finset.mem_filter.mp hj).2
    have ha_b := (Finset.mem_filter.mp ha).2
    have htrans := folner_transition_exists (q := q) (m := m) (n := n) (B := B) (K := K) (L := L)
      hq hq3 hK hL (w₀ := List.ofFn (rep u)) (w' := List.ofFn w')
      (List.length_ofFn) (List.length_ofFn)
      (hW_gap _ (hrep_mem u hu)) (hW_gap _ hw')
      ((hrep_eval u hu).trans hev'.symm) hj_b.1 hj_b.2 ha_b.1 ha_b.2
    rcases htrans with ⟨j', a', halign⟩
    refine ⟨j', a', ?_⟩
    set y0 : ZMod (q ^ (n + m)) :=
      wordEvalZMod q (n + m) (List.ofFn (rep u)) +
        (q : ZMod (q ^ (n + m))) ^ m * (inv2Mod q (n + m)) ^ wordGapSum (List.ofFn (rep u)) *
          folnerLift q (n + m) K L j.val a.val
    have hy_split : castZModPow (by simp : n + m = n + (List.ofFn w').length) (yMap (u, j, a, s)) =
        castZModPow (by simp) y0 +
          (q : ZMod (q ^ (n + (List.ofFn w').length))) ^ (n + (List.ofFn w').length - 1) *
            (s.val : ZMod (q ^ (n + (List.ofFn w').length))) := by
      dsimp only [yMap, y0]
      simp only [map_add, map_mul, map_pow, map_natCast, List.length_ofFn]
    rw [hy_split, wordStepZMod_add_top_shift hq hq3 hn (List.ofFn w')]
    suffices hbase : wordStepZMod q (List.ofFn w') n (castZModPow (by simp) y0) =
        some (folnerLift q n K L j'.val a'.val) by
      rw [hbase, Option.map_some]
    refine (wordStepZMod_eq_some_iff hq hq3 (List.ofFn w') n _ _).mpr ?_
    have hqm_val := q_pow_mul_val_projZMod (q := q) (n := n) (m := m) (by omega)
      (folnerLift q (n + m) K L j'.val a'.val) (folnerLift q n K L j'.val a'.val)
      (projZMod_folnerLift hq (by omega))
    have hbase_nm : y0 = wordEvalZMod q (n + m) (List.ofFn w') +
        (q : ZMod (q ^ (n + m))) ^ m * (inv2Mod q (n + m)) ^ wordGapSum (List.ofFn w') *
          ((folnerLift q n K L j'.val a'.val).val : ZMod (q ^ (n + m))) := by
      calc
        y0 = wordEvalZMod q (n + m) (List.ofFn w') +
              (q : ZMod (q ^ (n + m))) ^ m * (inv2Mod q (n + m)) ^ wordGapSum (List.ofFn w') *
                folnerLift q (n + m) K L j'.val a'.val := halign.symm
        _ = wordEvalZMod q (n + m) (List.ofFn w') +
              (inv2Mod q (n + m)) ^ wordGapSum (List.ofFn w') *
                ((q : ZMod (q ^ (n + m))) ^ m * folnerLift q (n + m) K L j'.val a'.val) := by ring
        _ = wordEvalZMod q (n + m) (List.ofFn w') +
              (inv2Mod q (n + m)) ^ wordGapSum (List.ofFn w') *
                ((q : ZMod (q ^ (n + m))) ^ m * ((folnerLift q n K L j'.val a'.val).val : ZMod (q ^ (n + m)))) := by
            rw [hqm_val]
        _ = _ := by ring
    have hcast_eq := congrArg (castZModPow (by simp : n + m = n + (List.ofFn w').length)) hbase_nm
    simp only [map_add, map_mul, map_pow, map_natCast, castZModPow_wordEvalZMod,
      castZModPow_inv2Mod] at hcast_eq
    simpa only [List.length_ofFn] using hcast_eq
  -- Step 2: Injectivity of `yMap` on `U × J_int × A_int × ZMod q`.
  let dom : Finset (ZMod (q ^ m) × Fin K × Fin (2 ^ (K + L)) × ZMod q) :=
    U ×ˢ (J_int ×ˢ (A_int ×ˢ (Finset.univ : Finset (ZMod q))))
  have hyMap_inj : Set.InjOn yMap (dom : Set _) := by
    rintro ⟨u₁, j₁, a₁, s₁⟩ h₁ ⟨u₂, j₂, a₂, s₂⟩ h₂ heq
    rcases Finset.mem_product.mp h₁ with ⟨hu₁, h₁'⟩
    rcases Finset.mem_product.mp h₁' with ⟨hj₁, h₁''⟩
    rcases Finset.mem_product.mp h₁'' with ⟨ha₁, _⟩
    rcases Finset.mem_product.mp h₂ with ⟨hu₂, h₂'⟩
    rcases Finset.mem_product.mp h₂' with ⟨hj₂, h₂''⟩
    rcases Finset.mem_product.mp h₂'' with ⟨ha₂, _⟩
    -- Recover `u₁ = u₂` by projecting mod `q^m`.
    have hproj_m : ∀ (u : ZMod (q ^ m)) (hu : u ∈ U) j a s,
        projZMod q (n + m) m (by omega) (yMap (u, j, a, s)) = u := by
      intro u hu j a s
      dsimp only [yMap]
      simp only [map_add, map_mul, map_pow, map_natCast]
      rw [projZMod_wordEvalZMod hq (by omega), hrep_eval u hu]
      have hqm0 : (q : ZMod (q ^ m)) ^ m = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      have hqnm0 : (q : ZMod (q ^ m)) ^ (n + m - 1) = 0 := by
        rw [show n + m - 1 = m + (n - 1) by omega, pow_add, hqm0, zero_mul]
      rw [hqm0, hqnm0]; ring
    have hu_eq : u₁ = u₂ := by
      have := congrArg (projZMod q (n + m) m (by omega)) heq
      rw [hproj_m u₁ hu₁ j₁ a₁ s₁, hproj_m u₂ hu₂ j₂ a₂ s₂] at this
      exact this
    subst hu_eq
    -- Recover `(j₁, a₁) = (j₂, a₂)` via `wordStepZMod` of `rep u₁`, then `projZMod q n (n-1)`.
    have hws_rep : ∀ (j : Fin K) (a : Fin (2 ^ (K + L))) (s : ZMod q),
        wordStepZMod q (List.ofFn (rep u₁)) n (castZModPow (by simp) (yMap (u₁, j, a, s))) =
          some (folnerLift q n K L j.val a.val +
            (q : ZMod (q ^ n)) ^ (n - 1) *
              (((2 : ZMod q) ^ wordGapSum (List.ofFn (rep u₁)) * s).val : ZMod (q ^ n))) := by
      intro j a s
      set w₀ := List.ofFn (rep u₁)
      have hw₀_len : n + m = n + w₀.length := by simp [w₀]
      set y0 : ZMod (q ^ (n + m)) :=
        wordEvalZMod q (n + m) w₀ +
          (q : ZMod (q ^ (n + m))) ^ m * (inv2Mod q (n + m)) ^ wordGapSum w₀ *
            folnerLift q (n + m) K L j.val a.val
      have hy_split : castZModPow hw₀_len (yMap (u₁, j, a, s)) =
          castZModPow hw₀_len y0 +
            (q : ZMod (q ^ (n + w₀.length))) ^ (n + w₀.length - 1) *
              (s.val : ZMod (q ^ (n + w₀.length))) := by
        dsimp only [yMap, y0]
        simp only [map_add, map_mul, map_pow, map_natCast]
        have hlen_eq : n + m - 1 = n + w₀.length - 1 := by omega
        rw [hlen_eq]
      rw [hy_split, wordStepZMod_add_top_shift hq hq3 hn w₀]
      suffices hbase : wordStepZMod q w₀ n (castZModPow hw₀_len y0) = some (folnerLift q n K L j.val a.val) by
        rw [hbase, Option.map_some]
      refine (wordStepZMod_eq_some_iff hq hq3 w₀ n _ _).mpr ?_
      have hqm_val := q_pow_mul_val_projZMod (q := q) (n := n) (m := m) (by omega)
        (folnerLift q (n + m) K L j.val a.val) (folnerLift q n K L j.val a.val)
        (projZMod_folnerLift hq (by omega))
      have hbase_nm : y0 = wordEvalZMod q (n + m) w₀ +
          (q : ZMod (q ^ (n + m))) ^ m * (inv2Mod q (n + m)) ^ wordGapSum w₀ *
            ((folnerLift q n K L j.val a.val).val : ZMod (q ^ (n + m))) := by
        dsimp only [y0]
        congr 1
        calc
          (q : ZMod (q ^ (n + m))) ^ m * (inv2Mod q (n + m)) ^ wordGapSum w₀ *
              folnerLift q (n + m) K L j.val a.val
            = (inv2Mod q (n + m)) ^ wordGapSum w₀ *
                ((q : ZMod (q ^ (n + m))) ^ m * folnerLift q (n + m) K L j.val a.val) := by ring
          _ = (inv2Mod q (n + m)) ^ wordGapSum w₀ *
                ((q : ZMod (q ^ (n + m))) ^ m * ((folnerLift q n K L j.val a.val).val : ZMod (q ^ (n + m)))) := by
              rw [hqm_val]
          _ = _ := by ring
      have hcast_eq := congrArg (castZModPow hw₀_len) hbase_nm
      simp only [map_add, map_mul, map_pow, map_natCast, castZModPow_wordEvalZMod,
        castZModPow_inv2Mod] at hcast_eq
      have hm_eq : m = w₀.length := by simp [w₀]
      simpa only [hm_eq] using hcast_eq
    have hz_eq : folnerLift q n K L j₁.val a₁.val +
          (q : ZMod (q ^ n)) ^ (n - 1) * (((2 : ZMod q) ^ wordGapSum (List.ofFn (rep u₁)) * s₁).val : ZMod (q ^ n)) =
        folnerLift q n K L j₂.val a₂.val +
          (q : ZMod (q ^ n)) ^ (n - 1) * (((2 : ZMod q) ^ wordGapSum (List.ofFn (rep u₁)) * s₂).val : ZMod (q ^ n)) := by
      have h1 := congrArg (fun y => wordStepZMod q (List.ofFn (rep u₁)) n (castZModPow (by simp) y)) heq
      rw [hws_rep j₁ a₁ s₁, hws_rep j₂ a₂ s₂] at h1
      exact Option.some.inj h1
    have hja_eq : (j₁, a₁) = (j₂, a₂) := by
      have hproj := congrArg (projZMod q n (n - 1) (Nat.sub_le n 1)) hz_eq
      simp only [map_add, map_mul, map_pow, map_natCast, projZMod_folnerLift hq (Nat.sub_le n 1)] at hproj
      have h0 : (q : ZMod (q ^ (n - 1))) ^ (n - 1) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [h0, zero_mul, zero_mul, add_zero, add_zero] at hproj
      exact hinj hproj
    rcases Prod.mk.inj hja_eq with ⟨rfl, rfl⟩
    -- Recover `s₁ = s₂` from `q^(n+m-1) * s₁ = q^(n+m-1) * s₂`.
    have hs_diff : (q : ZMod (q ^ (n + m))) ^ (n + m - 1) * (s₁.val : ZMod (q ^ (n + m))) =
        (q : ZMod (q ^ (n + m))) ^ (n + m - 1) * (s₂.val : ZMod (q ^ (n + m))) :=
      add_left_cancel heq
    have hval := congrArg ZMod.val hs_diff
    have hcast1 : (q : ZMod (q ^ (n + m))) ^ (n + m - 1) * (s₁.val : ZMod (q ^ (n + m))) =
        ((q ^ (n + m - 1) * s₁.val : ℕ) : ZMod (q ^ (n + m))) := by push_cast; rfl
    have hcast2 : (q : ZMod (q ^ (n + m))) ^ (n + m - 1) * (s₂.val : ZMod (q ^ (n + m))) =
        ((q ^ (n + m - 1) * s₂.val : ℕ) : ZMod (q ^ (n + m))) := by push_cast; rfl
    have hlt1 : q ^ (n + m - 1) * s₁.val < q ^ (n + m) := by
      rw [show q ^ (n + m) = q ^ (n + m - 1) * q by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      exact Nat.mul_lt_mul_of_pos_left s₁.val_lt (Nat.pow_pos (by omega))
    have hlt2 : q ^ (n + m - 1) * s₂.val < q ^ (n + m) := by
      rw [show q ^ (n + m) = q ^ (n + m - 1) * q by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      exact Nat.mul_lt_mul_of_pos_left s₂.val_lt (Nat.pow_pos (by omega))
    rw [hcast1, hcast2, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
    have hs_eq : s₁ = s₂ := ZMod.val_injective q (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hval)
    subst hs_eq; rfl
  -- Step 3: Exact value of `syracuseTransferRestrictZMod W_M (folnerWave)` on `yMap(u, j, a, s)`.
  have heval_yMap : ∀ x ∈ dom,
      syracuseTransferRestrictZMod q ρ m n (W_M : Set (Fin m → ℕ)) (folnerWave q n K L) (yMap x) =
        piRestrict q ρ m (W_M : Set (Fin m → ℕ)) x.1 * (if x.2.2.2 = 0 then (q : ℝ) - 1 else -1) := by
    rintro ⟨u, j, a, s⟩ hx
    rcases Finset.mem_product.mp hx with ⟨hu, hx'⟩
    rcases Finset.mem_product.mp hx' with ⟨hj, hx''⟩
    rcases Finset.mem_product.mp hx'' with ⟨ha, _⟩
    have hproj_u : projZMod q (n + m) m (by omega) (yMap (u, j, a, s)) = u := by
      dsimp only [yMap]
      simp only [map_add, map_mul, map_pow, map_natCast]
      rw [projZMod_wordEvalZMod hq (by omega), hrep_eval u hu]
      have hqm0 : (q : ZMod (q ^ m)) ^ m = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      have hqnm0 : (q : ZMod (q ^ m)) ^ (n + m - 1) = 0 := by
        rw [show n + m - 1 = m + (n - 1) by omega, pow_add, hqm0, zero_mul]
      rw [hqm0, hqnm0]; ring
    conv_rhs => rw [← hproj_u, ← syracuseTransferRestrictZMod_one_eq_piRestrict hq3 ρ m n (W_M : Set _) (yMap (u, j, a, s))]
    unfold syracuseTransferRestrictZMod
    rw [← tsum_mul_right]
    refine tsum_congr fun w' => ?_
    by_cases hw' : w' ∈ W_M
    · simp only [Finset.mem_coe, hw', ↓reduceIte]
      by_cases hev' : wordEvalZMod q m (List.ofFn w') = u
      · rcases hstep_base u hu j hj a ha s w' hw' hev' with ⟨j', a', hws'⟩
        unfold wordLenTransportZMod wordTransportZMod
        rw [hws', Option.elim'_some, Option.elim'_some, mul_one,
          folnerWave_eval_shift hq hq3 hn hbig (j', a') ((2 : ZMod q) ^ wordGapSum (List.ofFn w') * s)]
        have hzero_iff : (2 : ZMod q) ^ wordGapSum (List.ofFn w') * s = 0 ↔ s = 0 := by
          have hcop : Nat.Coprime 2 q := by rcases hq with ⟨k, rfl⟩; exact Nat.coprime_two_left.mpr ⟨k, rfl⟩
          have hunit : IsUnit ((2 : ZMod q) ^ wordGapSum (List.ofFn w')) :=
            ((ZMod.isUnit_iff_coprime 2 q).mpr hcop).pow _
          exact hunit.mul_right_eq_zero
        simp [hzero_iff]
      · -- `wordEvalZMod q m (List.ofFn w') ≠ u` forces `wordStepZMod = none`.
        have hnone : wordStepZMod q (List.ofFn w') n (castZModPow (by simp) (yMap (u, j, a, s))) = none := by
          by_contra hne
          rcases Option.ne_none_iff_exists'.mp hne with ⟨z, hz⟩
          have hy := (wordStepZMod_eq_some_iff hq hq3 (List.ofFn w') n _ z).mp hz
          have hle_m : m ≤ n + (List.ofFn w').length := by rw [List.length_ofFn]; omega
          have hp1 := congrArg (projZMod q (n + (List.ofFn w').length) m hle_m) hy
          simp only [map_add, map_mul, map_pow, map_natCast,
            projZMod_wordEvalZMod hq hle_m] at hp1
          have hq0 : (q : ZMod (q ^ m)) ^ (List.ofFn w').length = 0 := by
            rw [List.length_ofFn, ← Nat.cast_pow, ZMod.natCast_self]
          rw [hq0, zero_mul, zero_mul, add_zero] at hp1
          have hcast_proj : projZMod q (n + (List.ofFn w').length) m hle_m
              (castZModPow (by simp) (yMap (u, j, a, s))) = projZMod q (n + m) m (by omega) (yMap (u, j, a, s)) := by
            apply ZMod.val_injective
            rw [val_projZMod (by omega), val_castZModPow, val_projZMod (by omega)]
          rw [hcast_proj, hproj_u] at hp1
          exact hev' hp1.symm
        unfold wordLenTransportZMod wordTransportZMod
        rw [hnone]; simp
    · simp [hw']
  -- Step 4: Sum over the disjoint image `dom.image yMap ⊆ ZMod (q^(n+m))`.
  have hpi_off_U : ∀ u : ZMod (q ^ m), u ∉ U → piRestrict q ρ m (W_M : Set (Fin m → ℕ)) u = 0 := by
    intro u hu
    unfold piRestrict syracuseTransferRestrictZMod
    refine (tsum_congr fun w' => ?_).trans tsum_zero
    by_cases hw' : w' ∈ W_M
    · simp only [Finset.mem_coe, hw', ↓reduceIte]
      have hne_ev : wordEvalZMod q m (List.ofFn w') ≠ u := fun h =>
        hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w', hw', h⟩⟩)
      have hnone : wordStepZMod q (List.ofFn w') 0
          (castZModPow (by simp) (castZModPow (Nat.zero_add m).symm u)) = none := by
        by_contra hne
        rcases Option.ne_none_iff_exists'.mp hne with ⟨z, hz⟩
        have hz0 : z = 0 := zmod_pow_zero_eq_zero z; subst hz0
        have hy := (wordStepZMod_eq_some_iff hq hq3 (List.ofFn w') 0 _ 0).mp hz
        have hq0 : (q : ZMod (q ^ (0 + (List.ofFn w').length))) ^ (List.ofFn w').length = 0 := by
          rw [zero_add, ← Nat.cast_pow, ZMod.natCast_self]
        rw [hq0, zero_mul, zero_mul, add_zero] at hy
        have hcast_u := congrArg (castZModPow (by rw [List.length_ofFn, zero_add] : 0 + (List.ofFn w').length = m)) hy
        rw [castZModPow_comp, castZModPow_comp, castZModPow_rfl, castZModPow_wordEvalZMod] at hcast_u
        exact hne_ev hcast_u.symm
      unfold wordLenTransportZMod wordTransportZMod
      rw [hnone]; simp
    · simp [hw']
  have hsum_U : ∑ u ∈ U, |piRestrict q ρ m (W_M : Set (Fin m → ℕ)) u| ^ p =
      ∑ u : ZMod (q ^ m), |piRestrict q ρ m (W_M : Set (Fin m → ℕ)) u| ^ p := by
    refine Finset.sum_subset (Finset.subset_univ U) fun u _ hu => ?_
    rw [hpi_off_U u hu, abs_zero, Real.zero_rpow hp0.ne']
  have hsum_img :
      ∑ x ∈ dom, |syracuseTransferRestrictZMod q ρ m n (W_M : Set (Fin m → ℕ)) (folnerWave q n K L) (yMap x)| ^ p ≤
        ∑ y : ZMod (q ^ (n + m)),
          |syracuseTransferRestrictZMod q ρ m n (W_M : Set (Fin m → ℕ)) (folnerWave q n K L) y| ^ p := by
    rw [← Finset.sum_image (f := fun y => |syracuseTransferRestrictZMod q ρ m n (W_M : Set (Fin m → ℕ)) (folnerWave q n K L) y| ^ p)
      (fun x₁ hx₁ x₂ hx₂ h => hyMap_inj hx₁ hx₂ h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p
  have hdom_eval :
      ∑ x ∈ dom, |syracuseTransferRestrictZMod q ρ m n (W_M : Set (Fin m → ℕ)) (folnerWave q n K L) (yMap x)| ^ p =
        (((K - 2 * B) * (2 ^ (K + L) - 2 * 2 ^ (2 * K + B)) : ℕ) : ℝ) *
          (∑ u : ZMod (q ^ m), |piRestrict q ρ m (W_M : Set (Fin m → ℕ)) u| ^ p) *
          (∑ s : ZMod q, |(if s = 0 then (q : ℝ) - 1 else -1)| ^ p) := by
    have hcongr : ∑ x ∈ dom,
        |syracuseTransferRestrictZMod q ρ m n (W_M : Set (Fin m → ℕ)) (folnerWave q n K L) (yMap x)| ^ p =
        ∑ x ∈ dom, |piRestrict q ρ m (W_M : Set (Fin m → ℕ)) x.1| ^ p *
          |(if x.2.2.2 = 0 then (q : ℝ) - 1 else -1)| ^ p := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [heval_yMap x hx, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [hcongr]
    calc
      ∑ x ∈ dom, |piRestrict q ρ m (W_M : Set (Fin m → ℕ)) x.1| ^ p *
          |(if x.2.2.2 = 0 then (q : ℝ) - 1 else -1)| ^ p
        = ∑ u ∈ U, ∑ _j ∈ J_int, ∑ _a ∈ A_int, ∑ s : ZMod q,
            |piRestrict q ρ m (W_M : Set (Fin m → ℕ)) u| ^ p *
              |(if s = 0 then (q : ℝ) - 1 else -1)| ^ p := by
          dsimp only [dom]; simp_rw [Finset.sum_product]
      _ = ∑ u ∈ U, ((K - 2 * B : ℕ) : ℝ) * (((2 ^ (K + L) - 2 * 2 ^ (2 * K + B) : ℕ) : ℝ) *
            (|piRestrict q ρ m (W_M : Set (Fin m → ℕ)) u| ^ p *
              ∑ s : ZMod q, |(if s = 0 then (q : ℝ) - 1 else -1)| ^ p)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp_rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hJ_card, hA_card]
          ring
      _ = _ := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [hsum_U]; push_cast; ring
  rw [ringLpPow_folnerWave hq hq3 hn hbig hp0]
  unfold ringLpPow ringMeanQ
  have hKpos : (0 : ℝ) < ((K * 2 ^ (K + L) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by positivity)
  have hqpow : (q : ℝ) ^ (n + m) = (q : ℝ) ^ m * (q : ℝ) ^ n := by rw [add_comm, pow_add]
  calc
    (((K - 2 * B) * (2 ^ (K + L) - 2 * 2 ^ (2 * K + B)) : ℕ) : ℝ) / ((K * 2 ^ (K + L) : ℕ) : ℝ) *
        ((∑ u : ZMod (q ^ m), |piRestrict q ρ m (W_M : Set (Fin m → ℕ)) u| ^ p) / (q : ℝ) ^ m) *
        ((((K * 2 ^ (K + L) : ℕ) : ℝ) *
          ∑ t : ZMod q, |(if t = 0 then (q : ℝ) - 1 else -1)| ^ p) / (q : ℝ) ^ n)
      = ((((K - 2 * B) * (2 ^ (K + L) - 2 * 2 ^ (2 * K + B)) : ℕ) : ℝ) *
          (∑ u : ZMod (q ^ m), |piRestrict q ρ m (W_M : Set (Fin m → ℕ)) u| ^ p) *
          (∑ t : ZMod q, |(if t = 0 then (q : ℝ) - 1 else -1)| ^ p)) / (q : ℝ) ^ (n + m) := by
        rw [hqpow]; field_simp [hKpos.ne']
    _ = (∑ x ∈ dom, |syracuseTransferRestrictZMod q ρ m n (W_M : Set (Fin m → ℕ)) (folnerWave q n K L) (yMap x)| ^ p) /
          (q : ℝ) ^ (n + m) := by rw [hdom_eval]
    _ ≤ (∑ y : ZMod (q ^ (n + m)),
          |syracuseTransferRestrictZMod q ρ m n (W_M : Set (Fin m → ℕ)) (folnerWave q n K L) y| ^ p) /
          (q : ℝ) ^ (n + m) := div_le_div_of_nonneg_right hsum_img (by positivity)

/-- **Constructive `BS(1, 2)` Følner Intra-Shell Lower Bound (`exists_intraShell_syracuseTransferZMod_ge`):**
For every odd `q ≥ 3`, `ρ ∈ (0, 1)`, `m ≥ 1`, `1 ≤ p`, and every `ε > 0`, there exists `N0 : ℕ`
such that for all `n ≥ N0`, there exists a nonzero intra-shell test function `g ∈ V_n` with
`(‖π_m‖_{L^p} - ε) * ‖g‖_{L^p} ≤ ‖P_m g‖_{L^p}`. -/
theorem exists_intraShell_syracuseTransferZMod_ge {q m : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N0 : ℕ, ∃ hN0 : 1 ≤ N0, ∀ (n : ℕ) (hn : N0 ≤ n),
      ∃ g : ZMod (q ^ n) → ℝ,
        IsIntraShell q n (le_trans hN0 hn) g ∧
        0 < ringLpNorm q n p g ∧
        (ringLpNorm q m p (ringDensityQ q ρ m) - ε) * ringLpNorm q n p g ≤
          ringLpNorm q (n + m) p (syracuseTransferZMod q ρ m n g) := by
  have hp0 : 0 < p := by linarith
  have hpi_nn : 0 ≤ ringLpNorm q m p (ringDensityQ q ρ m) := ringLpNorm_nonneg p _
  -- Step 1: Choose finite cutoff `M` so `‖piRestrict W_Mᶜ‖_{L^p} ≤ ε / 3`.
  set δ : ℝ := ε / (3 * (q : ℝ) ^ m)
  have hδ_pos : 0 < δ := by positivity
  have hsum1 := hasSum_wordProbQ_ofFn hρ0 hρ1 m
  rcases Metric.tendsto_atTop.mp hsum1 δ hδ_pos with ⟨F₀, hF₀⟩
  set M : ℕ := F₀.sup (fun w => Finset.univ.sup w)
  set S_M : Set (Fin m → ℕ) := (boxWords m M : Set (Fin m → ℕ))
  have hF0_sub : F₀ ⊆ boxWords m M := by
    intro w hw
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
    have h1 : w i ≤ Finset.univ.sup w := Finset.le_sup (f := w) (Finset.mem_univ i)
    have h2 : Finset.univ.sup w ≤ M := Finset.le_sup (f := fun w => Finset.univ.sup w) hw
    omega
  have htail_mass : ∑' w : Fin m → ℕ, (if w ∈ S_Mᶜ then wordProbQ ρ (List.ofFn w) else 0) < δ := by
    have hsumm_in : Summable (fun w : Fin m → ℕ => if w ∈ S_M then wordProbQ ρ (List.ofFn w) else 0) :=
      Summable.of_nonneg_of_le
        (fun w => by by_cases hw : w ∈ S_M <;> simp [hw, wordProbQ_nonneg hρ0.le hρ1.le])
        (fun w => by by_cases hw : w ∈ S_M <;> simp [hw, wordProbQ_nonneg hρ0.le hρ1.le])
        hsum1.summable
    have hsumm_out : Summable (fun w : Fin m → ℕ => if w ∈ S_Mᶜ then wordProbQ ρ (List.ofFn w) else 0) :=
      Summable.of_nonneg_of_le
        (fun w => by by_cases hw : w ∈ S_Mᶜ <;> simp [hw, wordProbQ_nonneg hρ0.le hρ1.le])
        (fun w => by by_cases hw : w ∈ S_Mᶜ <;> simp [hw, wordProbQ_nonneg hρ0.le hρ1.le])
        hsum1.summable
    have hsplit : (∑' w : Fin m → ℕ, if w ∈ S_M then wordProbQ ρ (List.ofFn w) else 0) +
        (∑' w : Fin m → ℕ, if w ∈ S_Mᶜ then wordProbQ ρ (List.ofFn w) else 0) = 1 := by
      rw [← hsumm_in.tsum_add hsumm_out]
      have hfun : (fun w : Fin m → ℕ =>
          (if w ∈ S_M then wordProbQ ρ (List.ofFn w) else 0) +
          (if w ∈ S_Mᶜ then wordProbQ ρ (List.ofFn w) else 0)) =
          fun w => wordProbQ ρ (List.ofFn w) := by
        funext w; by_cases hw : w ∈ S_M <;> simp [hw]
      rw [hfun, hsum1.tsum_eq]
    have hW_eq : (∑' w : Fin m → ℕ, if w ∈ S_M then wordProbQ ρ (List.ofFn w) else 0) =
        ∑ w ∈ boxWords m M, wordProbQ ρ (List.ofFn w) := by
      rw [tsum_eq_sum (s := boxWords m M) (fun w hw => ite_eq_right (show w ∉ S_M from hw))]
      exact Finset.sum_congr rfl fun w hw => ite_eq_left (show w ∈ S_M from hw)
    have hW_dist := hF₀ (boxWords m M) hF0_sub
    rw [Real.dist_eq] at hW_dist
    have hW_le1 : ∑ w ∈ boxWords m M, wordProbQ ρ (List.ofFn w) ≤ 1 := by
      have hnn : 0 ≤ ∑' w : Fin m → ℕ, if w ∈ S_Mᶜ then wordProbQ ρ (List.ofFn w) else 0 :=
        tsum_nonneg fun w => by by_cases hw : w ∈ S_Mᶜ <;> simp [hw, wordProbQ_nonneg hρ0.le hρ1.le]
      linarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hW_dist
    linarith
  have htail_pi_le : ∀ u : ZMod (q ^ m), |piRestrict q ρ m S_Mᶜ u| ≤ ε / 3 := by
    intro u
    rw [abs_of_nonneg (piRestrict_nonneg hρ0.le hρ1.le m _ u)]
    unfold piRestrict
    have hdom_summ : Summable (fun w : Fin m → ℕ => if w ∈ S_Mᶜ then (q : ℝ) ^ m * wordProbQ ρ (List.ofFn w) else 0) :=
      Summable.of_nonneg_of_le
        (fun w => by
          by_cases hw : w ∈ S_Mᶜ
          · simp [hw]; exact mul_nonneg (by positivity) (wordProbQ_nonneg hρ0.le hρ1.le _)
          · simp [hw])
        (fun w => by
          by_cases hw : w ∈ S_Mᶜ
          · simp [hw]
          · simp [hw]; exact mul_nonneg (by positivity) (wordProbQ_nonneg hρ0.le hρ1.le _))
        (hsum1.summable.mul_left ((q : ℝ) ^ m))
    have hpt_le : ∀ w : Fin m → ℕ,
        (if w ∈ S_Mᶜ then wordLenTransportZMod q ρ m 0 w (fun _ => 1) (castZModPow (Nat.zero_add m).symm u) else 0) ≤
          (if w ∈ S_Mᶜ then (q : ℝ) ^ m * wordProbQ ρ (List.ofFn w) else 0) := by
      intro w
      by_cases hw : w ∈ S_Mᶜ
      · simp only [hw, ↓reduceIte]
        unfold wordLenTransportZMod wordTransportZMod
        have hqpow : (q : ℝ) ^ (List.ofFn w).length = (q : ℝ) ^ m := by rw [List.length_ofFn]
        rw [hqpow]
        cases wordStepZMod q (List.ofFn w) 0 _ with
        | none => simp; exact mul_nonneg (by positivity) (wordProbQ_nonneg hρ0.le hρ1.le _)
        | some _ => simp only [Option.elim'_some, mul_one, le_refl]
      · simp [hw]
    have hpt_nn : ∀ w : Fin m → ℕ,
        0 ≤ (if w ∈ S_Mᶜ then wordLenTransportZMod q ρ m 0 w (fun _ => 1) (castZModPow (Nat.zero_add m).symm u) else 0) := by
      intro w
      by_cases hw : w ∈ S_Mᶜ
      · simp only [hw, ↓reduceIte]
        unfold wordLenTransportZMod wordTransportZMod
        refine mul_nonneg (mul_nonneg (by positivity) (wordProbQ_nonneg hρ0.le hρ1.le _)) ?_
        cases wordStepZMod q (List.ofFn w) 0 _ <;> norm_num
      · simp [hw]
    have hlhs_summ : Summable (fun w : Fin m → ℕ =>
        if w ∈ S_Mᶜ then wordLenTransportZMod q ρ m 0 w (fun _ => 1) (castZModPow (Nat.zero_add m).symm u) else 0) :=
      Summable.of_nonneg_of_le hpt_nn hpt_le hdom_summ
    have hdec_eq : syracuseTransferRestrictZMod q ρ m 0 S_Mᶜ (fun _ => 1) (castZModPow (Nat.zero_add m).symm u) =
        ∑' w : Fin m → ℕ,
          if w ∈ S_Mᶜ then wordLenTransportZMod q ρ m 0 w (fun _ => 1) (castZModPow (Nat.zero_add m).symm u) else 0 := by
      unfold syracuseTransferRestrictZMod
      exact tsum_congr fun w => by by_cases hw : w ∈ S_Mᶜ <;> simp [hw]
    rw [hdec_eq]
    have hle_sum : (∑' w : Fin m → ℕ,
        if w ∈ S_Mᶜ then wordLenTransportZMod q ρ m 0 w (fun _ => 1) (castZModPow (Nat.zero_add m).symm u) else 0) ≤
        ∑' w : Fin m → ℕ, if w ∈ S_Mᶜ then (q : ℝ) ^ m * wordProbQ ρ (List.ofFn w) else 0 :=
      Summable.tsum_le_tsum hpt_le hlhs_summ hdom_summ
    refine hle_sum.trans ?_
    have hpull : (∑' w : Fin m → ℕ, if w ∈ S_Mᶜ then (q : ℝ) ^ m * wordProbQ ρ (List.ofFn w) else 0) =
        (q : ℝ) ^ m * ∑' w : Fin m → ℕ, if w ∈ S_Mᶜ then wordProbQ ρ (List.ofFn w) else 0 := by
      rw [← tsum_mul_left]; refine tsum_congr fun w => by split_ifs <;> ring
    rw [hpull]
    have h1 := mul_le_mul_of_nonneg_left htail_mass.le (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ m)
    refine h1.trans_eq ?_
    dsimp only [δ]; field_simp [(show (q : ℝ) ^ m ≠ 0 by positivity)]
  have htail_norm : ringLpNorm q m p (piRestrict q ρ m S_Mᶜ) ≤ ε / 3 :=
    ringLpNorm_le_const (by omega) hp0 (by linarith) htail_pi_le
  have hpiM_ge : ringLpNorm q m p (ringDensityQ q ρ m) - ε / 3 ≤
      ringLpNorm q m p (piRestrict q ρ m S_M) := by
    have hsplit_pi : ringDensityQ q ρ m =
        fun u => piRestrict q ρ m S_M u + piRestrict q ρ m S_Mᶜ u := by
      funext u
      rw [← piRestrict_univ hq hq3 hρ0 hρ1 m u]
      unfold piRestrict
      rw [syracuseTransferRestrictZMod_univ]
      exact syracuseTransferZMod_split hρ0 hρ1 m 0 S_M (fun _ => 1) _
    have htri := ringLpNorm_add_le (q := q) (k := m) (by omega) hp
      (piRestrict q ρ m S_M) (piRestrict q ρ m S_Mᶜ)
    rw [← hsplit_pi] at htri
    linarith
  -- Step 2: Choose `K` large enough so the Følner interior ratio `((K - 2B)/K * (1 - 2^(1-K)))^{1/p}`
  -- makes `(1 - ratio^{1/p}) * ‖π_M‖ ≤ ε / 3`.
  set B : ℕ := m * (M + 1)
  set η : ℝ := min (1 / 2) (ε / (3 * (ringLpNorm q m p (ringDensityQ q ρ m) + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  have h1η_pos : 0 < 1 - η := by linarith
  set γ : ℝ := 1 - (1 - η) ^ p
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    have h1 : (1 - η) ^ p < 1 := Real.rpow_lt_one h1η_pos.le (by linarith) hp0
    linarith
  set K : ℕ := max (2 * B + 1) (Nat.ceil ((4 * (B : ℝ) + 4) / γ) + 2)
  set L : ℕ := 2 * K + B + 1
  have hK_ge : 2 * B + 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by omega
  have hK_large : (4 * (B : ℝ) + 4) / γ ≤ (K : ℝ) := by
    have h1 : (4 * (B : ℝ) + 4) / γ ≤ (Nat.ceil ((4 * (B : ℝ) + 4) / γ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil ((4 * (B : ℝ) + 4) / γ) ≤ K := le_trans (by omega) (le_max_right _ _)
    exact h1.trans (Nat.cast_le.mpr h2)
  -- Interior ratio `≥ (1 - η)^p`.
  have hratio_ge : (1 - η) ^ p ≤
      (((K - 2 * B) * (2 ^ (K + L) - 2 * 2 ^ (2 * K + B)) : ℕ) : ℝ) / ((K * 2 ^ (K + L) : ℕ) : ℝ) := by
    have h2B_le_K : 2 * B ≤ K := by omega
    have h2pow_le : 2 * 2 ^ (2 * K + B) ≤ 2 ^ (K + L) := by
      have : 2 * 2 ^ (2 * K + B) = 2 ^ (2 * K + B + 1) := by rw [pow_succ]; ring
      rw [this]; exact Nat.pow_le_pow_right (by omega) (by dsimp only [L]; omega)
    have hKL_eq : 2 ^ (K + L) = 2 ^ K * 2 ^ (2 * K + B + 1) := by
      rw [← pow_add]
    have h2K_ge : (K : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := K))
    have hratio1 : 1 - (2 * (B : ℝ) + 1) / (K : ℝ) ≤
        (((K - 2 * B) * (2 ^ (K + L) - 2 * 2 ^ (2 * K + B)) : ℕ) : ℝ) / ((K * 2 ^ (K + L) : ℕ) : ℝ) := by
      have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
      have hfrac1 : ((K - 2 * B : ℕ) : ℝ) / (K : ℝ) = 1 - 2 * (B : ℝ) / (K : ℝ) := by
        rw [Nat.cast_sub h2B_le_K]; push_cast; field_simp [hK_ne]
      have hfrac2 : ((2 ^ (K + L) - 2 * 2 ^ (2 * K + B) : ℕ) : ℝ) / (2 : ℝ) ^ (K + L) = 1 - 1 / (2 : ℝ) ^ K := by
        rw [Nat.cast_sub h2pow_le]
        have hnum : ((2 * 2 ^ (2 * K + B) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * K + B + 1) := by
          push_cast; rw [pow_succ]; ring
        have hden : ((2 ^ (K + L) : ℕ) : ℝ) = (2 : ℝ) ^ K * (2 : ℝ) ^ (2 * K + B + 1) := by
          rw [hKL_eq]; push_cast; rfl
        have hden2 : (2 : ℝ) ^ (K + L) = (2 : ℝ) ^ K * (2 : ℝ) ^ (2 * K + B + 1) := by
          simpa using hden
        rw [hnum, hden, hden2]
        have hpos1 : (2 : ℝ) ^ (2 * K + B + 1) ≠ 0 := by positivity
        have hpos2 : (2 : ℝ) ^ K ≠ 0 := by positivity
        field_simp [hpos1, hpos2]
      have hprod :
          (((K - 2 * B) * (2 ^ (K + L) - 2 * 2 ^ (2 * K + B)) : ℕ) : ℝ) / ((K * 2 ^ (K + L) : ℕ) : ℝ) =
            (1 - 2 * (B : ℝ) / (K : ℝ)) * (1 - 1 / (2 : ℝ) ^ K) := by
        rw [← hfrac1, ← hfrac2, div_mul_div_comm]; push_cast; rfl
      rw [hprod]
      have h12K : 1 / (2 : ℝ) ^ K ≤ 1 / (K : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast hK_pos) h2K_ge
      have hnn1 : 0 ≤ 2 * (B : ℝ) / (K : ℝ) := by positivity
      have hnn2 : 0 ≤ 1 / (2 : ℝ) ^ K := by positivity
      have hle1 : 2 * (B : ℝ) / (K : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hK_pos)]; exact_mod_cast h2B_le_K
      have hcomb : (2 * (B : ℝ) + 1) / (K : ℝ) = 2 * (B : ℝ) / (K : ℝ) + 1 / (K : ℝ) := by ring
      nlinarith
    have hgamma_le : (2 * (B : ℝ) + 1) / (K : ℝ) ≤ γ := by
      have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      rw [div_le_iff₀ hK_posR]
      have h1 := (div_le_iff₀ hγ_pos).mp hK_large
      nlinarith
    dsimp only [γ] at hgamma_le
    linarith
  -- Step 3: Choose threshold `N0` so `2^(2K + L + 2) < q^(n - 1)` for all `n ≥ N0`.
  set N0 : ℕ := 2 * K + L + 4
  refine ⟨N0, by omega, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hbig : 2 ^ (2 * K + L + 2) < q ^ (n - 1) := by
    have hq_ge2 : 2 ≤ q := by omega
    calc
      2 ^ (2 * K + L + 2) < 2 ^ (2 * K + L + 3) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ q ^ (n - 1) := Nat.pow_le_pow_left hq_ge2 (n - 1)
  refine ⟨folnerWave q n K L, folnerWave_isIntraShell hq hq3 hn1, ?_, ?_⟩
  · -- Positivity of `‖folnerWave‖_{L^p}`.
    refine ringLpNorm_pos_of_exists_ne_zero (by omega) hp0 ?_
    refine ⟨folnerLift q n K L 0 0, ?_⟩
    have hev := folnerWave_eval_shift hq hq3 hn1 hbig (⟨0, hK_pos⟩, ⟨0, by positivity⟩) 0
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero, ↓reduceIte] at hev
    rw [hev]
    have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  · -- Lower bound `‖P_m g‖ ≥ ‖P_m^{(S_M)} g‖ - ‖P_m^{(S_Mᶜ)} g‖ ≥ (‖π_m‖ - ε) * ‖g‖`.
    have hsplit_g : syracuseTransferZMod q ρ m n (folnerWave q n K L) =
        fun y => syracuseTransferRestrictZMod q ρ m n S_M (folnerWave q n K L) y +
          syracuseTransferRestrictZMod q ρ m n S_Mᶜ (folnerWave q n K L) y := by
      funext y; exact syracuseTransferZMod_split hρ0 hρ1 m n S_M (folnerWave q n K L) y
    have hrev := ringLpNorm_sub_ge (q := q) (k := n + m) (by omega) hp
      (syracuseTransferRestrictZMod q ρ m n S_M (folnerWave q n K L))
      (syracuseTransferRestrictZMod q ρ m n S_Mᶜ (folnerWave q n K L))
    rw [← hsplit_g] at hrev
    have htail_g : ringLpNorm q (n + m) p
        (syracuseTransferRestrictZMod q ρ m n S_Mᶜ (folnerWave q n K L)) ≤
        (ε / 3) * ringLpNorm q n p (folnerWave q n K L) := by
      refine (ringLpNorm_syracuseTransferRestrictZMod_le hq hq3 hρ0 hρ1 m n S_Mᶜ hp _).trans ?_
      exact mul_le_mul_of_nonneg_right htail_norm (ringLpNorm_nonneg p _)
    have hmain_pow := ringLpPow_syracuseTransferRestrict_folnerWave_ge hq hq3 hn1 hρ0 hρ1 hp
      hK_ge le_rfl hbig
    have hmain_ge : (1 - η) * ringLpNorm q m p (piRestrict q ρ m S_M) *
        ringLpNorm q n p (folnerWave q n K L) ≤
        ringLpNorm q (n + m) p (syracuseTransferRestrictZMod q ρ m n S_M (folnerWave q n K L)) := by
      have hpow_step : ((1 - η) ^ p) * ringLpPow q m p (piRestrict q ρ m S_M) *
          ringLpPow q n p (folnerWave q n K L) ≤
          ringLpPow q (n + m) p (syracuseTransferRestrictZMod q ρ m n S_M (folnerWave q n K L)) := by
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio_ge (ringLpPow_nonneg p _))
          (ringLpPow_nonneg p _)).trans hmain_pow
      have htake := Real.rpow_le_rpow
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1η_pos.le p) (ringLpPow_nonneg p _)) (ringLpPow_nonneg p _))
        hpow_step (inv_nonneg.mpr hp0.le)
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg h1η_pos.le p) (ringLpPow_nonneg p _)) (ringLpPow_nonneg p _),
        Real.mul_rpow (Real.rpow_nonneg h1η_pos.le p) (ringLpPow_nonneg p _),
        ← Real.rpow_mul h1η_pos.le, mul_inv_cancel₀ hp0.ne', Real.rpow_one] at htake
      exact htake
    have hpiM_le : ringLpNorm q m p (piRestrict q ρ m S_M) ≤ ringLpNorm q m p (ringDensityQ q ρ m) := by
      refine ringLpNorm_le_of_le hp0 fun u => ?_
      have h1 : 0 ≤ piRestrict q ρ m S_M u := piRestrict_nonneg hρ0.le hρ1.le m _ u
      have h2 : 0 ≤ piRestrict q ρ m S_Mᶜ u := piRestrict_nonneg hρ0.le hρ1.le m _ u
      have h3 : ringDensityQ q ρ m u = piRestrict q ρ m S_M u + piRestrict q ρ m S_Mᶜ u := by
        rw [← piRestrict_univ hq hq3 hρ0 hρ1 m u]
        unfold piRestrict; rw [syracuseTransferRestrictZMod_univ]
        exact syracuseTransferZMod_split hρ0 hρ1 m 0 S_M (fun _ => 1) _
      rw [abs_of_nonneg h1, abs_of_nonneg (by linarith : 0 ≤ ringDensityQ q ρ m u)]
      linarith
    have hη_bound : η * ringLpNorm q m p (piRestrict q ρ m S_M) ≤ ε / 3 := by
      have h1 : η ≤ ε / (3 * (ringLpNorm q m p (ringDensityQ q ρ m) + 1)) := min_le_right _ _
      have h2 : ringLpNorm q m p (piRestrict q ρ m S_M) ≤ ringLpNorm q m p (ringDensityQ q ρ m) + 1 := by
        linarith
      calc
        η * ringLpNorm q m p (piRestrict q ρ m S_M)
          ≤ (ε / (3 * (ringLpNorm q m p (ringDensityQ q ρ m) + 1))) *
              (ringLpNorm q m p (ringDensityQ q ρ m) + 1) :=
            mul_le_mul h1 h2 (ringLpNorm_nonneg p _) (by positivity)
        _ = ε / 3 := by
            have hpos : ringLpNorm q m p (ringDensityQ q ρ m) + 1 ≠ 0 := by linarith
            field_simp [hpos]
    have hcoeff : ringLpNorm q m p (ringDensityQ q ρ m) - ε ≤
        (1 - η) * ringLpNorm q m p (piRestrict q ρ m S_M) - ε / 3 := by
      linarith
    have hmul_coeff := mul_le_mul_of_nonneg_right hcoeff (ringLpNorm_nonneg p (folnerWave q n K L))
    linarith

/-- Exact `L^p` intra-shell operator norm `‖P_m‖_{V_n^{(p)} → V_{n+m}^{(p)}}`. -/
def intraShellOpNorm (q : ℕ) [NeZero q] (ρ : ℝ) (m n : ℕ) (hn : 1 ≤ n) (p : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ g : ZMod (q ^ n) → ℝ,
    IsIntraShell q n hn g ∧ 0 < ringLpNorm q n p g ∧
      r = ringLpNorm q (n + m) p (syracuseTransferZMod q ρ m n g) / ringLpNorm q n p g }

lemma intraShellOpNorm_set_nonempty {q m n : ℕ} [NeZero q] (_hq : Odd q) (hq3 : 3 ≤ q)
    (hn : 1 ≤ n) (ρ : ℝ) {p : ℝ} (hp : 0 < p) :
    { r : ℝ | ∃ g : ZMod (q ^ n) → ℝ,
      IsIntraShell q n hn g ∧ 0 < ringLpNorm q n p g ∧
        r = ringLpNorm q (n + m) p (syracuseTransferZMod q ρ m n g) / ringLpNorm q n p g }.Nonempty := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
  let g0 : ZMod (q ^ n) → ℝ := fun z =>
    if projZMod q n (n - 1) (Nat.sub_le n 1) z = 0 then
      if z = 0 then (q : ℝ) - 1 else -1
    else 0
  have hg0_shell : IsIntraShell q n hn g0 := by
    refine (isIntraShell_iff_sum_top_shift (by omega) hn g0).mpr fun y => ?_
    have hproj_shift : ∀ t : ZMod q,
        projZMod q n (n - 1) (Nat.sub_le n 1) (y + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n))) =
          projZMod q n (n - 1) (Nat.sub_le n 1) y := by
      intro t; simp only [map_add, map_mul, map_pow, map_natCast]
      have h0 : (q : ZMod (q ^ (n - 1))) ^ (n - 1) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [h0, zero_mul, add_zero]
    by_cases hy0 : projZMod q n (n - 1) (Nat.sub_le n 1) y = 0
    · have hmod0 : (-y).val % q ^ (n - 1) = 0 := by
        have h1 := val_projZMod (by omega : 1 ≤ q) (Nat.sub_le n 1) (-y)
        rw [map_neg, hy0, neg_zero, ZMod.val_zero] at h1; exact h1.symm
      have hdiv_lt : (-y).val / q ^ (n - 1) < q := by
        have hlt : (-y).val < q ^ (n - 1) * q :=
          lt_of_lt_of_eq (-y).val_lt (by rw [← pow_succ, Nat.sub_add_cancel hn])
        exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < q))).mpr (by linarith)
      set t₀ : ZMod q := (((-y).val / q ^ (n - 1) : ℕ) : ZMod q)
      have ht₀_iff : ∀ t : ZMod q,
          y + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)) = 0 ↔ t = t₀ := by
        intro t
        have ht₀_val : t₀.val = (-y).val / q ^ (n - 1) := by
          dsimp only [t₀]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
        have hx_eq : y + (q : ZMod (q ^ n)) ^ (n - 1) * (t₀.val : ZMod (q ^ n)) = 0 := by
          rw [ht₀_val]
          have hdm := Nat.div_add_mod (-y).val (q ^ (n - 1))
          rw [hmod0, add_zero] at hdm
          have hcast : (q : ZMod (q ^ n)) ^ (n - 1) * (((-y).val / q ^ (n - 1) : ℕ) : ZMod (q ^ n)) = -y := by
            rw [← Nat.cast_pow, ← Nat.cast_mul, hdm, ZMod.natCast_zmod_val]
          rw [hcast, add_neg_cancel]
        constructor
        · intro h
          have hdiff : (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)) =
              (q : ZMod (q ^ n)) ^ (n - 1) * (t₀.val : ZMod (q ^ n)) := add_left_cancel (h.trans hx_eq.symm)
          have hval := congrArg ZMod.val hdiff
          have hlt_t : q ^ (n - 1) * t.val < q ^ n := by
            rw [show q ^ n = q ^ (n - 1) * q by rw [← pow_succ, Nat.sub_add_cancel hn]]
            exact Nat.mul_lt_mul_of_pos_left t.val_lt (Nat.pow_pos (by omega))
          have hlt_t0 : q ^ (n - 1) * t₀.val < q ^ n := by
            rw [show q ^ n = q ^ (n - 1) * q by rw [← pow_succ, Nat.sub_add_cancel hn]]
            exact Nat.mul_lt_mul_of_pos_left t₀.val_lt (Nat.pow_pos (by omega))
          have hc1 : (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n)) = ((q ^ (n - 1) * t.val : ℕ) : ZMod (q ^ n)) := by push_cast; rfl
          have hc2 : (q : ZMod (q ^ n)) ^ (n - 1) * (t₀.val : ZMod (q ^ n)) = ((q ^ (n - 1) * t₀.val : ℕ) : ZMod (q ^ n)) := by push_cast; rfl
          rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_t, Nat.mod_eq_of_lt hlt_t0] at hval
          exact ZMod.val_injective q (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hval)
        · rintro rfl; exact hx_eq
      have hterm : ∀ t : ZMod q,
          g0 (y + (q : ZMod (q ^ n)) ^ (n - 1) * (t.val : ZMod (q ^ n))) =
            (if t = t₀ then (q : ℝ) else 0) + (-1 : ℝ) := fun t => by
        dsimp only [g0]; rw [hproj_shift t, ite_eq_left hy0]; simp only [ht₀_iff t]; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ t₀),
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    · refine Finset.sum_eq_zero fun t _ => ?_
      dsimp only [g0]; rw [hproj_shift t, ite_eq_right hy0]
  have hg0_pos : 0 < ringLpNorm q n p g0 := by
    refine ringLpNorm_pos_of_exists_ne_zero (by omega) hp ⟨0, ?_⟩
    dsimp only [g0]; simp
    have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  exact ⟨_, g0, hg0_shell, hg0_pos, rfl⟩

lemma intraShellOpNorm_le {q m n : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) (hn : 1 ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {p : ℝ} (hp : 1 ≤ p) :
    intraShellOpNorm q ρ m n hn p ≤ ringLpNorm q m p (ringDensityQ q ρ m) := by
  unfold intraShellOpNorm
  refine csSup_le (intraShellOpNorm_set_nonempty hq hq3 hn ρ (by linarith)) ?_
  rintro r ⟨g, _, hgn, rfl⟩
  exact (div_le_iff₀ hgn).mpr (ringLpNorm_syracuseTransferZMod_le hq hq3 hρ0 hρ1 m n hp g)

/-- **Pillar `W7` Master Theorem 1 (`tendsto_intraShellOpNorm_syracuseTransferZMod`):**
For every odd integer `q ≥ 3`, every tilt `ρ ∈ (0, 1)`, every fixed step count `m ≥ 1`, and every
exponent `p ≥ 1`, the `L^p` intra-shell operator norm `‖P_m‖_{V_n^{(p)} → V_{n+m}^{(p)}}` converges
to `‖π_m‖_{L^p(ZMod (q^m))}` as `n → ∞`. -/
theorem tendsto_intraShellOpNorm_syracuseTransferZMod {q m : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ => intraShellOpNorm q ρ m (n + 1) (Nat.succ_pos n) p)
      atTop (𝓝 (ringLpNorm q m p (ringDensityQ q ρ m))) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  rcases exists_intraShell_syracuseTransferZMod_ge hq hq3 hρ0 hρ1 hp (show 0 < ε / 2 by linarith)
    with ⟨N0, _, hN0⟩
  refine ⟨N0, fun n hn => ?_⟩
  have hle := intraShellOpNorm_le hq hq3 (Nat.succ_pos n) hρ0 hρ1 hp (m := m)
  rcases hN0 (n + 1) (by omega) with ⟨g, hgs, hgp, hg_ge⟩
  have hge : ringLpNorm q m p (ringDensityQ q ρ m) - ε / 2 ≤
      intraShellOpNorm q ρ m (n + 1) (Nat.succ_pos n) p := by
    have hmem : ringLpNorm q (n + 1 + m) p (syracuseTransferZMod q ρ m (n + 1) g) / ringLpNorm q (n + 1) p g ∈
        { r : ℝ | ∃ g' : ZMod (q ^ (n + 1)) → ℝ,
          IsIntraShell q (n + 1) (Nat.succ_pos n) g' ∧ 0 < ringLpNorm q (n + 1) p g' ∧
            r = ringLpNorm q (n + 1 + m) p (syracuseTransferZMod q ρ m (n + 1) g') /
              ringLpNorm q (n + 1) p g' } := ⟨g, hgs, hgp, rfl⟩
    have hbdd : BddAbove { r : ℝ | ∃ g' : ZMod (q ^ (n + 1)) → ℝ,
        IsIntraShell q (n + 1) (Nat.succ_pos n) g' ∧ 0 < ringLpNorm q (n + 1) p g' ∧
          r = ringLpNorm q (n + 1 + m) p (syracuseTransferZMod q ρ m (n + 1) g') /
            ringLpNorm q (n + 1) p g' } := by
      refine ⟨ringLpNorm q m p (ringDensityQ q ρ m), ?_⟩
      rintro r ⟨g', _, hgp', rfl⟩
      exact (div_le_iff₀ hgp').mpr (ringLpNorm_syracuseTransferZMod_le hq hq3 hρ0 hρ1 m (n + 1) hp g')
    exact ((le_div_iff₀ hgp).mpr hg_ge).trans (le_csSup hbdd hmem)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Pillar `W7` Master Theorem 2 (`wall7_multistep_intrashell_lp_nogo`):**
For EVERY odd integer `q ≥ 3`, EVERY tilt `ρ ∈ (0, 1)`, EVERY fixed step count `m ≥ 1`, and EVERY
`p > 1`, the asymptotic intra-shell operator norm `lim_{n → ∞} ‖P_m‖_{V_n^{(p)} → V_{n+m}^{(p)}}`
is strictly bounded below by `(q / orderOf (2 : ZMod q)) ^ (1 - p⁻¹) > 1`, and therefore exceeds
`(1 + (q / d_q)^(1 - p⁻¹)) / 2 > 1` for all sufficiently large `n`. -/
theorem wall7_multistep_intrashell_lp_nogo {q m : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    (hm : 1 ≤ m) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {p : ℝ} (hp1 : 1 < p) :
    let floor_qp : ℝ := ((q : ℝ) / (orderOf (2 : ZMod q) : ℝ)) ^ (1 - p⁻¹)
    1 < floor_qp ∧
      ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
        (1 + floor_qp) / 2 < intraShellOpNorm q ρ m (n + 1) (Nat.succ_pos n) p := by
  intro floor_qp
  have ⟨hgt1, hle1, hmono⟩ := ringLpNorm_ringDensityQ_ge_div_ord hq hq3 hm hρ0 hρ1 hp1
  refine ⟨hgt1, ?_⟩
  have htend := tendsto_intraShellOpNorm_syracuseTransferZMod (q := q) (m := m) hq hq3 hρ0 hρ1 hp1.le
  have hlt : (1 + floor_qp) / 2 < ringLpNorm q m p (ringDensityQ q ρ m) := by linarith
  rcases Filter.eventually_atTop.mp (htend.eventually (isOpen_Ioi.mem_nhds hlt))
    with ⟨N0, hN0⟩
  exact ⟨N0, fun n hn => hN0 n hn⟩

/-- Exact `L²` Fourier-shell Plancherel identity on `IsIntraShell q n`:
`‖g‖_{L²}^2 = ∑_{ξ : ZMod (q^n), ¬ q ∣ ξ.val} ‖ringHat q n g ξ‖^2`. -/
theorem ringLpNorm_two_sq_eq_primitive_fourier {q n : ℕ} [NeZero q] (hq : 1 ≤ q) (hn : 1 ≤ n)
    {g : ZMod (q ^ n) → ℝ} (hg : IsIntraShell q n hn g) :
    (ringLpNorm q n 2 g) ^ 2 =
      ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (q ^ n) => ¬ q ∣ ξ.val),
        ‖ringHat q n g ξ‖ ^ 2 := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le hq n
  rw [ringLpNorm_two_sq, parseval_ringHat hq n g]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ξ _ hnot => ?_
  have hdvd : q ∣ ξ.val := by
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [ringHat_eq_zero_of_isIntraShell_of_dvd hq hn hg ξ hdvd, norm_zero, zero_pow (by norm_num)]

/-! ## Section 2 — Pillar `T2-Lp`: Output-Trimmed `L^p` Bridge (`BiasedQuasipolyFourierDecayQ + TailCollisionLpQ → L1MixingQ`) -/

/-- **Interface `TailCollisionLpQ` (`1 < p ≤ 2`):**
Probability-normalized `L^p` collision energy bound
`((q : ℝ)^n)^(p - 1) * ∑ y, (tailProbW q ρ ⌊θ n⌋ C n y)^p ≤ C_tail * exp(c_tail * (log n)^2)`
on `H019`'s supercritical left-prefix ballot tail `tailProbW`.
At `p = 2` this reduces identically to `H019`'s `TailCollisionL2Q`; for `q = 5` at the critical
tilt `ρ_crit(5)` (where the single-step affine second-moment factor `α_2(5) > 1` blocks `L^2`
moments), choosing `p ∈ (1, 1.53)` avoids the single-step diagonal blowup barrier `E1`
(`α_p(5) < 1`), while proving `TailCollisionLpQ` with overlapping preimages remains open. -/
structure TailCollisionLpQ (q : ℕ) (ρ θ C p : ℝ) where
  C_tail : ℝ
  C_tail_nonneg : 0 ≤ C_tail
  c_tail : ℝ
  c_tail_nonneg : 0 ≤ c_tail
  N0 : ℕ
  lp_le : ∀ (n : ℕ) [NeZero (q ^ n)], N0 ≤ n →
    ((q : ℝ) ^ n) ^ (p - 1) * ∑ y : ZMod (q ^ n),
        (tailProbW q ρ (Nat.floor (θ * (n : ℝ))) C n y) ^ p ≤
      C_tail * Real.exp (c_tail * (Real.log (n : ℝ)) ^ 2)

/-- **Strict Weakening of `H019` (`tailCollisionLpQ_of_tailCollisionL2Q`):**
Every `TailCollisionL2Q` (with coupling `c_tail < 2 * c_F`) implies `TailCollisionLpQ` for EVERY
`p ∈ (1, 2]` with exponent `c_tail' = (p - 1) * c_tail` (preserving `c_tail' < 2 * (p - 1) * c_F`). -/
def tailCollisionLpQ_of_tailCollisionL2Q {q : ℕ} [NeZero q] {ρ θ C p : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hT : TailCollisionL2Q q ρ θ C) : TailCollisionLpQ q ρ θ C p where
  C_tail := hT.C_tail ^ (p - 1)
  C_tail_nonneg := Real.rpow_nonneg hT.C_tail_nonneg _
  c_tail := (p - 1) * hT.c_tail
  c_tail_nonneg := mul_nonneg (by linarith) hT.c_tail_nonneg
  N0 := hT.N0
  lp_le := fun n _ hn => by
    set k : ℕ := Nat.floor (θ * (n : ℝ))
    let ν : ZMod (q ^ n) → ℝ := tailProbW q ρ k C n
    have hν_nn : ∀ y : ZMod (q ^ n), 0 ≤ ν y := fun y => tailProbW_nonneg hρ0.le hρ1.le k C n y
    have hsum_le1 : ∑ y : ZMod (q ^ n), ν y ≤ 1 := sum_tailProbW_le_one q hρ0 hρ1 k C n
    have hp1_pos : 0 < p - 1 := by linarith
    set r : ℝ := (p - 1)⁻¹
    have hr1 : 1 ≤ r := (one_le_inv₀ hp1_pos).mpr (by linarith)
    have hjen := sum_mul_rpow_le (Finset.univ : Finset (ZMod (q ^ n))) ν
      (fun y => ((q : ℝ) ^ n * ν y) ^ (p - 1)) (fun y _ => hν_nn y)
      (fun y _ => Real.rpow_nonneg (mul_nonneg (by positivity) (hν_nn y)) _) hr1
    have hLHS_eq : ∑ y : ZMod (q ^ n), ν y * ((q : ℝ) ^ n * ν y) ^ (p - 1) =
        ((q : ℝ) ^ n) ^ (p - 1) * ∑ y : ZMod (q ^ n), (ν y) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ n) (hν_nn y)]
      rcases eq_or_lt_of_le (hν_nn y) with h0 | hpos
      · rw [← h0, zero_mul, Real.zero_rpow (by linarith : p ≠ 0), mul_zero]
      · calc
          ν y * (((q : ℝ) ^ n) ^ (p - 1) * (ν y) ^ (p - 1))
            = ((q : ℝ) ^ n) ^ (p - 1) * ((ν y) ^ (1 : ℝ) * (ν y) ^ (p - 1)) := by
              rw [Real.rpow_one]; ring
          _ = ((q : ℝ) ^ n) ^ (p - 1) * (ν y) ^ p := by
              rw [← Real.rpow_add hpos]; congr 2; ring
    have hRHS_eq : ∑ y : ZMod (q ^ n), ν y * (((q : ℝ) ^ n * ν y) ^ (p - 1)) ^ r =
        (q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (ν y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Real.rpow_mul (mul_nonneg (by positivity) (hν_nn y)),
        mul_inv_cancel₀ hp1_pos.ne', Real.rpow_one]
      ring
    rw [hLHS_eq, hRHS_eq] at hjen
    have hsum_nn : 0 ≤ ∑ y : ZMod (q ^ n), ν y := Finset.sum_nonneg fun y _ => hν_nn y
    have hfac_le1 : (∑ y : ZMod (q ^ n), ν y) ^ (r - 1) ≤ 1 :=
      Real.rpow_le_one hsum_nn hsum_le1 (by linarith)
    have hl2_nn : 0 ≤ (q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (ν y) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hpow_r : (((q : ℝ) ^ n) ^ (p - 1) * ∑ y : ZMod (q ^ n), (ν y) ^ p) ^ r ≤
        (q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (ν y) ^ 2 :=
      hjen.trans ((mul_le_mul_of_nonneg_right hfac_le1 hl2_nn).trans_eq (one_mul _))
    have hLHS_nn : 0 ≤ ((q : ℝ) ^ n) ^ (p - 1) * ∑ y : ZMod (q ^ n), (ν y) ^ p :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (hν_nn y) p)
    have hstep := Real.rpow_le_rpow (Real.rpow_nonneg hLHS_nn r) (hpow_r.trans (hT.l2_le n hn))
      hp1_pos.le
    rw [← Real.rpow_mul hLHS_nn, inv_mul_cancel₀ hp1_pos.ne', Real.rpow_one,
      Real.mul_rpow hT.C_tail_nonneg (Real.exp_pos _).le, ← Real.exp_mul] at hstep
    refine hstep.trans_eq ?_
    congr 2; ring

/-- Pointwise diagonal `L^p` upper bound on `ballotTailQ` for every `p > 1`. -/
lemma ballotTailQ_diag_lp_le {q : ℕ} (hq : 3 ≤ q) {ρ p_exp : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hp1 : 1 < p_exp) {k : ℕ} (hk : 1 ≤ k) (C : ℝ) (n : ℕ) :
    ((q : ℝ) ^ n) ^ (p_exp - 1) * ∑ v ∈ ballotTailQ ρ k C n, (wordProbQ ρ v) ^ p_exp ≤
      Real.exp ((p_exp - 1) * ((n : ℝ) * Real.log (q : ℝ) - (k : ℝ) * geomEntropy ρ +
        |Real.log (1 - ρ)| * ballotBand C n k)) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hlog1ρ_neg : Real.log (1 - ρ) < 0 := Real.log_neg h1ρ (by linarith)
  have habs_log : |Real.log (1 - ρ)| = -Real.log (1 - ρ) := abs_of_neg hlog1ρ_neg
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set E : ℝ := -(k : ℝ) * geomEntropy ρ + |Real.log (1 - ρ)| * ballotBand C n k
  have hword_le : ∀ v ∈ ballotTailQ ρ k C n, wordProbQ ρ v ≤ Real.exp E := by
    intro v hv
    have ⟨hlen, hbal⟩ := mem_ballotTailQ_iff.mp hv
    have hbal_k := hbal k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
    rw [List.take_of_length_le (le_of_eq hlen)] at hbal_k
    have hw_pos : 0 < wordProbQ ρ v := mul_pos (pow_pos hρ0 _) (pow_pos h1ρ _)
    rw [← Real.exp_log hw_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog_w : Real.log (wordProbQ ρ v) =
        -(k : ℝ) * geomEntropy ρ + ((wordGapSum v : ℝ) - (k : ℝ) / ρ) * Real.log (1 - ρ) := by
      unfold wordProbQ geomEntropy wordGapSum
      rw [hlen, Real.log_mul (pow_pos hρ0 _).ne' (pow_pos h1ρ _).ne',
        Real.log_pow, Real.log_pow, Nat.cast_add]
      field_simp [hρ0.ne']; ring
    dsimp only [E]
    rw [hlog_w, habs_log]
    have hlow : -ballotBand C n k ≤ (wordGapSum v : ℝ) - (k : ℝ) / ρ := (abs_le.mp hbal_k).1
    nlinarith
  have hsum_p : ∑ v ∈ ballotTailQ ρ k C n, (wordProbQ ρ v) ^ p_exp ≤
      Real.exp ((p_exp - 1) * E) := by
    calc
      ∑ v ∈ ballotTailQ ρ k C n, (wordProbQ ρ v) ^ p_exp
        = ∑ v ∈ ballotTailQ ρ k C n, wordProbQ ρ v * (wordProbQ ρ v) ^ (p_exp - 1) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          have hw_pos : 0 < wordProbQ ρ v := mul_pos (pow_pos hρ0 _) (pow_pos h1ρ _)
          conv_rhs => arg 1; rw [← Real.rpow_one (wordProbQ ρ v)]
          rw [← Real.rpow_add hw_pos]; congr 1; ring
      _ ≤ ∑ v ∈ ballotTailQ ρ k C n, wordProbQ ρ v * Real.exp ((p_exp - 1) * E) := by
          refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (wordProbQ_nonneg hρ0.le hρ1.le v)
          have h1 := Real.rpow_le_rpow (wordProbQ_nonneg hρ0.le hρ1.le v) (hword_le v hv) (by linarith : 0 ≤ p_exp - 1)
          rw [← Real.exp_mul, mul_comm E (p_exp - 1)] at h1
          exact h1
      _ = (∑ v ∈ ballotTailQ ρ k C n, wordProbQ ρ v) * Real.exp ((p_exp - 1) * E) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * Real.exp ((p_exp - 1) * E) :=
          mul_le_mul_of_nonneg_right (ballotTailQ_sum_le_one hρ0 hρ1 k C n) (Real.exp_pos _).le
      _ = Real.exp ((p_exp - 1) * E) := one_mul _
  have hqn_eq : ((q : ℝ) ^ n) ^ (p_exp - 1) = Real.exp ((p_exp - 1) * ((n : ℝ) * Real.log (q : ℝ))) := by
    have h1 : (q : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (q : ℝ)) := by
      rw [Real.exp_natCast_mul, Real.exp_log hq_pos]
    rw [h1, ← Real.exp_mul]; congr 1; ring
  calc
    ((q : ℝ) ^ n) ^ (p_exp - 1) * ∑ v ∈ ballotTailQ ρ k C n, (wordProbQ ρ v) ^ p_exp
      ≤ Real.exp ((p_exp - 1) * ((n : ℝ) * Real.log (q : ℝ))) * Real.exp ((p_exp - 1) * E) := by
        rw [← hqn_eq]
        exact mul_le_mul_of_nonneg_left hsum_p (Real.rpow_nonneg (by positivity) _)
    _ = Real.exp ((p_exp - 1) * ((n : ℝ) * Real.log (q : ℝ) - (k : ℝ) * geomEntropy ρ +
          |Real.log (1 - ρ)| * ballotBand C n k)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [E]; ring

/-- Exponential `L^p` diagonal decay of `ballotTailQ` for EVERY `p > 1` in the supercritical window. -/
theorem tendsto_ballotTailQ_diag_lp_zero {q : ℕ} (hq : 3 ≤ q) {ρ θ C p_exp : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp1 : 1 < p_exp)
    (hθ_lo : Real.log (q : ℝ) / geomEntropy ρ < θ) (hθ_hi : θ < 1) (hC : 0 < C) :
    Tendsto (fun n : ℕ =>
      ((q : ℝ) ^ n) ^ (p_exp - 1) *
        ∑ v ∈ ballotTailQ ρ (Nat.floor (θ * (n : ℝ))) C n, (wordProbQ ρ v) ^ p_exp)
      atTop (𝓝 0) := by
  have hp1_pos : 0 < p_exp - 1 := by linarith
  -- Repeat the squeeze against `exp(-((p-1)*γ/2) * n) → 0` via `ballotTailQ_diag_lp_le`.
  have hH_pos : 0 < geomEntropy ρ := geomEntropy_pos hρ0 hρ1
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hθ_pos : 0 < θ := lt_trans (div_pos hlogq hH_pos) hθ_lo
  set γ : ℝ := θ * geomEntropy ρ - Real.log (q : ℝ)
  have hγ : 0 < γ := by
    have := (div_lt_iff₀ hH_pos).mp hθ_lo; dsimp only [γ]; linarith
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog2_div : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hsqrt_log : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun n : ℕ => 2 * (Real.log (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      have hsq_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
          |>.congr fun n => (Real.sqrt_eq_rpow (n : ℝ)).symm
      simpa [mul_zero] using (hlog_div.comp hsq_top).const_mul (2 : ℝ)
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [Real.log_sqrt hn_pos.le]
    field_simp [hsq_pos.ne', hn_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]
  have hband_div : Tendsto (fun n : ℕ =>
      (geomEntropy ρ + |Real.log (1 - ρ)| * ballotBand C n (Nat.floor (θ * (n : ℝ)))) / (n : ℝ))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => geomEntropy ρ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlog2_nat : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
      hlog2_div.comp tendsto_natCast_atTop_atTop
    have hsum_top : Tendsto (fun n : ℕ =>
        geomEntropy ρ / (n : ℝ) + |Real.log (1 - ρ)| * C *
          (Real.sqrt (n : ℝ) * Real.log (n : ℝ) / (n : ℝ) + (Real.log (n : ℝ)) ^ 2 / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using hinv.add ((hsqrt_log.add hlog2_nat).const_mul (|Real.log (1 - ρ)| * C))
    refine squeeze_zero' ?_ ?_ hsum_top
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have hband_nn : 0 ≤ ballotBand C n (Nat.floor (θ * (n : ℝ))) := by
        unfold ballotBand
        exact mul_nonneg hC.le (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlog_nn) (sq_nonneg _))
      exact div_nonneg (add_nonneg hH_pos.le (mul_nonneg (abs_nonneg _) hband_nn)) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have hfl_le : (Nat.floor (θ * (n : ℝ)) : ℝ) ≤ (n : ℝ) :=
        (Nat.floor_le (mul_nonneg hθ_pos.le hn_pos.le)).trans (by nlinarith)
      have hsq_le : Real.sqrt (Nat.floor (θ * (n : ℝ)) : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt hfl_le
      have hband_le : ballotBand C n (Nat.floor (θ * (n : ℝ))) ≤
          C * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ 2) := by
        unfold ballotBand
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hsq_le hlog_nn) le_rfl) hC.le
      rw [add_div]
      refine add_le_add le_rfl ?_
      have hmul := mul_le_mul_of_nonneg_left hband_le (abs_nonneg (Real.log (1 - ρ)))
      have hdiv := div_le_div_of_nonneg_right hmul hn_pos.le
      refine hdiv.trans_eq ?_
      ring
  have hexp_zero : Tendsto (fun n : ℕ => Real.exp (-((p_exp - 1) * γ / 2) * (n : ℝ))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ => -((p_exp - 1) * γ / 2) * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp hneg
  refine squeeze_zero' ?_ ?_ hexp_zero
  · exact Eventually.of_forall fun n => mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Finset.sum_nonneg fun v _ => Real.rpow_nonneg (wordProbQ_nonneg hρ0.le hρ1.le v) _)
  · have hev1 := (Metric.tendsto_atTop.mp hband_div) (γ / 2) (by linarith)
    rcases hev1 with ⟨N₁, hN₁⟩
    filter_upwards [eventually_ge_atTop (max N₁ (Nat.ceil (1 / θ) + 1))] with n hn
    have hn_N1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans (by omega : 1 ≤ Nat.ceil (1 / θ) + 1) (le_trans (le_max_right _ _) hn)
      exact_mod_cast this
    have hk1 : 1 ≤ Nat.floor (θ * (n : ℝ)) := by
      refine Nat.le_floor ?_
      have h1 : 1 / θ ≤ (Nat.ceil (1 / θ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / θ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (by omega : Nat.ceil (1 / θ) ≤ Nat.ceil (1 / θ) + 1) (le_trans (le_max_right _ _) hn))
      have h3 : 1 / θ ≤ (n : ℝ) := h1.trans h2
      have := (div_le_iff₀ hθ_pos).mp h3
      push_cast; linarith
    have hfl_gt : θ * (n : ℝ) - 1 < (Nat.floor (θ * (n : ℝ)) : ℝ) := Nat.sub_one_lt_floor _
    have hdist := hN₁ n hn_N1
    rw [Real.dist_eq, sub_zero] at hdist
    have hbd_le : (geomEntropy ρ + |Real.log (1 - ρ)| * ballotBand C n (Nat.floor (θ * (n : ℝ)))) / (n : ℝ) ≤ γ / 2 :=
      (le_abs_self _).trans hdist.le
    have hbd_mul : geomEntropy ρ + |Real.log (1 - ρ)| * ballotBand C n (Nat.floor (θ * (n : ℝ))) ≤ (γ / 2) * (n : ℝ) :=
      (div_le_iff₀ hn_pos).mp hbd_le
    refine (ballotTailQ_diag_lp_le hq hρ0 hρ1 hp1 hk1 C n).trans (Real.exp_le_exp.mpr ?_)
    have hinner : (n : ℝ) * Real.log (q : ℝ) - (Nat.floor (θ * (n : ℝ)) : ℝ) * geomEntropy ρ +
        |Real.log (1 - ρ)| * ballotBand C n (Nat.floor (θ * (n : ℝ))) ≤ -(γ / 2) * (n : ℝ) := by
      dsimp only [γ] at hbd_mul ⊢
      nlinarith
    nlinarith

/-! ### Output-Trimmed Ballot Family `trimmedBallotTailQ` & `L^p` High-Regime Decay -/

/-- Output-density-trimmed ballot family keeping only words `v ∈ ballotTailQ` whose residue
`y = wordEvalZMod q n v` has normalized tail density `q^n * tailProbW(y) ≤ M`. -/
def trimmedBallotTailQ (q : ℕ) (ρ : ℝ) (p : ℕ) (C : ℝ) (n : ℕ) (M : ℝ) : Finset (List ℕ) :=
  (ballotTailQ ρ p C n).filter
    (fun v => (q : ℝ) ^ n * tailProbW q ρ p C n (wordEvalZMod q n v) ≤ M)

lemma trimmedBallotTailQ_subset (q : ℕ) (ρ : ℝ) (p : ℕ) (C : ℝ) (n : ℕ) (M : ℝ) :
    trimmedBallotTailQ q ρ p C n M ⊆ ballotTailQ ρ p C n :=
  Finset.filter_subset _ _

lemma trimmedBallotTailQ_len {q : ℕ} {ρ : ℝ} {p : ℕ} {C : ℝ} {n : ℕ} {M : ℝ} {v : List ℕ}
    (hv : v ∈ trimmedBallotTailQ q ρ p C n M) : v.length = p :=
  ballotTailQ_len (trimmedBallotTailQ_subset q ρ p C n M hv)

/-- Good trimmed density on `ZMod (q^n)` obtained by concatenating `v ∈ trimmedBallotTailQ` with
a free right head `u ~ Geom(ρ)^j`. -/
def trimmedDensityZMod (q : ℕ) (ρ : ℝ) (p j n : ℕ) (hpn : p + j = n) (C M : ℝ)
    (y : ZMod (q ^ n)) : ℝ :=
  familyTransportZMod q ρ (trimmedBallotTailQ q ρ p C n M) p j (ringDensityQ q ρ j)
    (castZModPow (by omega : n = j + p) y)

/-- Trimmed slice probability sub-mass on `ZMod (q^n)`. -/
def trimmedSliceW (q : ℕ) (ρ : ℝ) (p : ℕ) (C : ℝ) (n A : ℕ) (M : ℝ) (y : ZMod (q ^ n)) : ℝ :=
  if (q : ℝ) ^ n * tailProbW q ρ p C n y ≤ M then tailProbSliceW q ρ p C n A y else 0

/-- Unnormalized DFT of `trimmedSliceW`. -/
def trimmedSliceHat (q : ℕ) (ρ : ℝ) (p : ℕ) (C : ℝ) (n A : ℕ) [NeZero (q ^ n)] (M : ℝ)
    (ξ : ZMod (q ^ n)) : ℂ :=
  ∑ y : ZMod (q ^ n), (trimmedSliceW q ρ p C n A M y : ℂ) * eChar (q ^ n) (ξ * y)

/-- Exact slice-DFT convolution factorization for `trimmedDensityZMod`. -/
lemma ringHat_trimmedDensityZMod {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (ρ : ℝ)
    {p j n : ℕ} [NeZero (q ^ n)] (hpn : p + j = n) (C M : ℝ) (ξ : ZMod (q ^ n)) :
    ringHat q n (trimmedDensityZMod q ρ p j n hpn C M) ξ =
      ∑ A ∈ ballotSumBand ρ p C n,
        trimmedSliceHat q ρ p C n A M ξ *
          piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ A) := by
  have : NeZero q := neZero_of_one_le (by omega)
  have hcast_hat : ringHat q n (trimmedDensityZMod q ρ p j n hpn C M) ξ =
      ringHat q (j + p)
        (familyTransportZMod q ρ (trimmedBallotTailQ q ρ p C n M) p j (ringDensityQ q ρ j))
        (castZModPow (by omega : n = j + p) ξ) := by
    unfold trimmedDensityZMod
    exact ringHat_comp_castZModPow (by omega : n = j + p) _ ξ
  rw [hcast_hat, ringHat_familyTransportZMod hq hq3 ρ (trimmedBallotTailQ q ρ p C n M) p j
    (fun _ hv => trimmedBallotTailQ_len hv) (ringDensityQ q ρ j)]
  have hterm : ∀ v ∈ trimmedBallotTailQ q ρ p C n M,
      (wordProbQ ρ v : ℂ) *
          eChar (q ^ (j + p)) (castZModPow (by omega : n = j + p) ξ * wordEvalZMod q (j + p) v) *
          ringHat q j (ringDensityQ q ρ j)
            (projZMod q (j + p) j (by omega) (castZModPow (by omega : n = j + p) ξ) *
              (inv2Mod q j) ^ wordGapSum v) =
        (wordProbQ ρ v : ℂ) * eChar (q ^ n) (ξ * wordEvalZMod q n v) *
          piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ wordGapSum v) := by
    intro v _
    rw [ringHat_ringDensityQ (by omega) ρ j]
    have hec : eChar (q ^ (j + p)) (castZModPow (by omega : n = j + p) ξ * wordEvalZMod q (j + p) v) =
        eChar (q ^ n) (ξ * wordEvalZMod q n v) := by
      have hmul : castZModPow (by omega : n = j + p) ξ * wordEvalZMod q (j + p) v =
          castZModPow (by omega : n = j + p) (ξ * wordEvalZMod q n v) := by
        rw [map_mul, castZModPow_wordEvalZMod]
      rw [hmul]
      have h1 : n = j + p := by omega
      generalize h2 : ξ * wordEvalZMod q n v = z
      clear hmul hcast_hat; subst h1; simp [castZModPow_rfl]
    have hpr : projZMod q (j + p) j (by omega) (castZModPow (by omega : n = j + p) ξ) =
        projZMod q n j (by omega) ξ := by
      apply ZMod.val_injective
      rw [val_projZMod (by omega), val_castZModPow, val_projZMod (by omega)]
    rw [hec, hpr]
  rw [Finset.sum_congr rfl hterm]
  -- Group `v ∈ trimmedBallotTailQ` by `A = wordGapSum v ∈ ballotSumBand` and `y = wordEvalZMod q n v`.
  have hmaps : ∀ v ∈ trimmedBallotTailQ q ρ p C n M, wordGapSum v ∈ ballotSumBand ρ p C n :=
    fun v hv => wordGapSum_mem_ballotSumBand (trimmedBallotTailQ_subset q ρ p C n M hv)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hpull : ∑ v ∈ (trimmedBallotTailQ q ρ p C n M).filter (fun v => wordGapSum v = A),
      (wordProbQ ρ v : ℂ) * eChar (q ^ n) (ξ * wordEvalZMod q n v) *
        piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ wordGapSum v) =
      (∑ v ∈ (trimmedBallotTailQ q ρ p C n M).filter (fun v => wordGapSum v = A),
        (wordProbQ ρ v : ℂ) * eChar (q ^ n) (ξ * wordEvalZMod q n v)) *
        piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ A) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
  rw [hpull]
  congr 1
  unfold trimmedSliceHat
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun v => wordEvalZMod q n v)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hinner : ∑ v ∈ ((trimmedBallotTailQ q ρ p C n M).filter (fun v => wordGapSum v = A)).filter
        (fun v => wordEvalZMod q n v = y),
      (wordProbQ ρ v : ℂ) * eChar (q ^ n) (ξ * wordEvalZMod q n v) =
      ((∑ v ∈ ((trimmedBallotTailQ q ρ p C n M).filter (fun v => wordGapSum v = A)).filter
        (fun v => wordEvalZMod q n v = y), wordProbQ ρ v : ℝ) : ℂ) * eChar (q ^ n) (ξ * y) := by
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
  rw [hinner]
  congr 1; congr 1
  unfold trimmedSliceW tailProbSliceW trimmedBallotTailQ
  by_cases hM : (q : ℝ) ^ n * tailProbW q ρ p C n y ≤ M
  · simp only [hM, ↓reduceIte]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : wordEvalZMod q n v = y
    · by_cases h2 : wordGapSum v = A
      · simp [h1, h2, hM]
      · simp [h1, h2]
    · simp [h1]
  · simp only [hM, ↓reduceIte]
    refine Finset.sum_eq_zero fun v hv => ?_
    simp only [Finset.mem_filter] at hv
    have hle' : (q : ℝ) ^ n * tailProbW q ρ p C n (wordEvalZMod q n v) ≤ M := hv.1.1.2
    rw [hv.2] at hle'
    exact absurd hle' hM

/-- 1-line Markov bound in `L^p` on the trimmed word mass `ballotTailQ \ trimmedBallotTailQ`. -/
lemma ballotTailQ_sub_trimmed_mass_le {q : ℕ} [NeZero q] {ρ p_exp : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp1 : 1 < p_exp) (p : ℕ) (C : ℝ) (n : ℕ) {M : ℝ} (hM : 0 < M) :
    (∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v) -
        (∑ v ∈ trimmedBallotTailQ q ρ p C n M, wordProbQ ρ v) ≤
      M ^ (-(p_exp - 1)) *
        (((q : ℝ) ^ n) ^ (p_exp - 1) * ∑ y : ZMod (q ^ n), (tailProbW q ρ p C n y) ^ p_exp) := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le (Nat.pos_of_ne_zero (NeZero.ne q)) n
  have hdiff_eq : (∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v) -
      (∑ v ∈ trimmedBallotTailQ q ρ p C n M, wordProbQ ρ v) =
      ∑ v ∈ (ballotTailQ ρ p C n).filter
        (fun v => ¬ (q : ℝ) ^ n * tailProbW q ρ p C n (wordEvalZMod q n v) ≤ M), wordProbQ ρ v := by
    unfold trimmedBallotTailQ
    have hadd := Finset.sum_filter_add_sum_filter_not (ballotTailQ ρ p C n)
      (fun v => (q : ℝ) ^ n * tailProbW q ρ p C n (wordEvalZMod q n v) ≤ M) (wordProbQ ρ)
    linarith
  rw [hdiff_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun v => wordEvalZMod q n v)
    (fun _ _ => Finset.mem_univ _)]
  have hpt : ∀ y : ZMod (q ^ n),
      ∑ v ∈ ((ballotTailQ ρ p C n).filter
          (fun v => ¬ (q : ℝ) ^ n * tailProbW q ρ p C n (wordEvalZMod q n v) ≤ M)).filter
          (fun v => wordEvalZMod q n v = y), wordProbQ ρ v ≤
        M ^ (-(p_exp - 1)) * (((q : ℝ) ^ n) ^ (p_exp - 1) * (tailProbW q ρ p C n y) ^ p_exp) := by
    intro y
    have hν_nn : 0 ≤ tailProbW q ρ p C n y := tailProbW_nonneg hρ0.le hρ1.le p C n y
    by_cases hle : (q : ℝ) ^ n * tailProbW q ρ p C n y ≤ M
    · have hempty : ∑ v ∈ ((ballotTailQ ρ p C n).filter
          (fun v => ¬ (q : ℝ) ^ n * tailProbW q ρ p C n (wordEvalZMod q n v) ≤ M)).filter
          (fun v => wordEvalZMod q n v = y), wordProbQ ρ v = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        simp only [Finset.mem_filter] at hv
        exact absurd (by rwa [hv.2]) hv.1.2
      rw [hempty]
      exact mul_nonneg (Real.rpow_nonneg hM.le _)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hν_nn _))
    · have hgt : M < (q : ℝ) ^ n * tailProbW q ρ p C n y := not_le.mp hle
      have hν_pos : 0 < tailProbW q ρ p C n y := by
        by_contra h0
        have hEq0 : tailProbW q ρ p C n y = 0 := le_antisymm (not_lt.mp h0) hν_nn
        rw [hEq0, mul_zero] at hgt; linarith
      have hsub_eq : ∑ v ∈ ((ballotTailQ ρ p C n).filter
          (fun v => ¬ (q : ℝ) ^ n * tailProbW q ρ p C n (wordEvalZMod q n v) ≤ M)).filter
          (fun v => wordEvalZMod q n v = y), wordProbQ ρ v = tailProbW q ρ p C n y := by
        conv_rhs => unfold tailProbW
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hy : wordEvalZMod q n v = y
        · simp [hy, hle]
        · simp [hy]
      rw [hsub_eq]
      have hratio : 1 ≤ ((q : ℝ) ^ n * tailProbW q ρ p C n y / M) ^ (p_exp - 1) :=
        Real.one_le_rpow ((one_le_div hM).mpr hgt.le) (by linarith)
      calc
        tailProbW q ρ p C n y
          = tailProbW q ρ p C n y * 1 := (mul_one _).symm
        _ ≤ tailProbW q ρ p C n y * ((q : ℝ) ^ n * tailProbW q ρ p C n y / M) ^ (p_exp - 1) :=
            mul_le_mul_of_nonneg_left hratio hν_nn
        _ = M ^ (-(p_exp - 1)) * (((q : ℝ) ^ n) ^ (p_exp - 1) * (tailProbW q ρ p C n y) ^ p_exp) := by
            rw [Real.div_rpow (mul_nonneg (by positivity) hν_nn) hM.le,
              Real.mul_rpow (by positivity) hν_nn, Real.rpow_neg hM.le, div_eq_mul_inv]
            have hpow_ν : tailProbW q ρ p C n y * (tailProbW q ρ p C n y) ^ (p_exp - 1) =
                (tailProbW q ρ p C n y) ^ p_exp := by
              conv_lhs => arg 1; rw [← Real.rpow_one (tailProbW q ρ p C n y)]
              rw [← Real.rpow_add hν_pos]; congr 1; ring
            calc
              tailProbW q ρ p C n y * (((q : ℝ) ^ n) ^ (p_exp - 1) * (tailProbW q ρ p C n y) ^ (p_exp - 1) * (M ^ (p_exp - 1))⁻¹)
                = (M ^ (p_exp - 1))⁻¹ * (((q : ℝ) ^ n) ^ (p_exp - 1) * (tailProbW q ρ p C n y * (tailProbW q ρ p C n y) ^ (p_exp - 1))) := by ring
              _ = _ := by rw [hpow_ν]
  refine (Finset.sum_le_sum fun y _ => hpt y).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- 1-line `L^p → L^2` cap interpolation on the good trimmed slices (`1 < p ≤ 2`). -/
lemma trimmedSliceW_l2_le_lp {q : ℕ} [NeZero q] {ρ p_exp : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp1 : 1 < p_exp) (hp2 : p_exp ≤ 2)
    (p : ℕ) (C : ℝ) (n : ℕ) {M : ℝ} (hM : 0 < M) :
    (q : ℝ) ^ n * ∑ y : ZMod (q ^ n),
        ∑ A ∈ ballotSumBand ρ p C n, (trimmedSliceW q ρ p C n A M y) ^ 2 ≤
      M ^ (2 - p_exp) *
        (((q : ℝ) ^ n) ^ (p_exp - 1) * ∑ y : ZMod (q ^ n), (tailProbW q ρ p C n y) ^ p_exp) := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le (Nat.pos_of_ne_zero (NeZero.ne q)) n
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hν_nn : 0 ≤ tailProbW q ρ p C n y := tailProbW_nonneg hρ0.le hρ1.le p C n y
  by_cases hle : (q : ℝ) ^ n * tailProbW q ρ p C n y ≤ M
  · have hsum_sq : ∑ A ∈ ballotSumBand ρ p C n, (trimmedSliceW q ρ p C n A M y) ^ 2 ≤
        (tailProbW q ρ p C n y) ^ 2 := by
      have heq : ∑ A ∈ ballotSumBand ρ p C n, (trimmedSliceW q ρ p C n A M y) ^ 2 =
          ∑ A ∈ ballotSumBand ρ p C n, (tailProbSliceW q ρ p C n A y) ^ 2 := by
        refine Finset.sum_congr rfl fun A _ => by unfold trimmedSliceW; rw [ite_eq_left hle]
      rw [heq]
      exact sum_tailProbSliceW_sq_le q hρ0.le hρ1.le p C n y
    refine (mul_le_mul_of_nonneg_left hsum_sq (by positivity)).trans ?_
    rcases eq_or_lt_of_le hν_nn with h0 | hpos
    · rw [← h0, zero_pow (by norm_num), mul_zero, Real.zero_rpow (by linarith : p_exp ≠ 0), mul_zero, mul_zero]
    · have hcap : ((q : ℝ) ^ n * tailProbW q ρ p C n y) ^ (2 - p_exp) ≤ M ^ (2 - p_exp) :=
        Real.rpow_le_rpow (mul_nonneg (by positivity) hν_nn) hle (by linarith)
      have hfac_eq : (q : ℝ) ^ n * (tailProbW q ρ p C n y) ^ 2 =
          ((q : ℝ) ^ n * tailProbW q ρ p C n y) ^ (2 - p_exp) *
            (((q : ℝ) ^ n) ^ (p_exp - 1) * (tailProbW q ρ p C n y) ^ p_exp) := by
        rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ n) hν_nn]
        have hq_pos : (0 : ℝ) < (q : ℝ) ^ n :=
          pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)) n
        have hq_comb : ((q : ℝ) ^ n) ^ (2 - p_exp) * ((q : ℝ) ^ n) ^ (p_exp - 1) = (q : ℝ) ^ n := by
          rw [← Real.rpow_add hq_pos]; rw [show (2 - p_exp) + (p_exp - 1) = 1 by ring, Real.rpow_one]
        have hν_comb : (tailProbW q ρ p C n y) ^ (2 - p_exp) * (tailProbW q ρ p C n y) ^ p_exp =
            (tailProbW q ρ p C n y) ^ 2 := by
          rw [← Real.rpow_add hpos]; rw [show (2 - p_exp) + p_exp = (2 : ℝ) by ring]; norm_cast
        calc
          (q : ℝ) ^ n * (tailProbW q ρ p C n y) ^ 2
            = (((q : ℝ) ^ n) ^ (2 - p_exp) * ((q : ℝ) ^ n) ^ (p_exp - 1)) *
                ((tailProbW q ρ p C n y) ^ (2 - p_exp) * (tailProbW q ρ p C n y) ^ p_exp) := by
              rw [hq_comb, hν_comb]
          _ = _ := by ring
      have hq_pos' : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
      rw [hfac_eq]
      exact mul_le_mul_of_nonneg_right hcap
        (mul_nonneg (Real.rpow_nonneg hq_pos' _) (Real.rpow_nonneg hν_nn _))
  · have hzero : ∑ A ∈ ballotSumBand ρ p C n, (trimmedSliceW q ρ p C n A M y) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun A _ => by unfold trimmedSliceW; rw [ite_eq_right hle, zero_pow (by norm_num)]
    rw [hzero, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg hM.le _)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hν_nn _))

/-- **High-Regime Full-Ring `L¹` Decay from `TailCollisionLpQ` (`high_regime_ringMeanQ_decay_lp`):**
Under `BiasedQuasipolyFourierDecayQ` (`C_F, c_F`) and `TailCollisionLpQ` (`C_tail, c_tail`, `1 < p ≤ 2`)
with coupling `c_tail < 2 * (p - 1) * c_F`, choosing the universal zero-case-split cutoff
`M = exp(((2 * c_F + c_tail) / p) * (log n)^2)` yields
`ringMeanQ q n |D_n - D_m ∘ proj| ≤ C₁ * exp(-c₁ * (log n)^2)`
for every `0 < c₁ < min ((2 * (p - 1) * c_F - c_tail) / p) (ballotExponent ρ C)` and all
`⌈((1 + θ)/2) * n⌉₊ ≤ m ≤ n`. -/
theorem high_regime_ringMeanQ_decay_lp {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ θ C p_exp : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C)
    (hp1 : 1 < p_exp) (hp2 : p_exp ≤ 2)
    (hF : BiasedQuasipolyFourierDecayQ q ρ) (hT : TailCollisionLpQ q ρ θ C p_exp)
    {c₁ : ℝ} (hc₁_pos : 0 < c₁)
    (hc₁_eff : c₁ < (2 * (p_exp - 1) * hF.c_F - hT.c_tail) / p_exp)
    (hc₁_bal : c₁ < ballotExponent ρ C) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (n m : ℕ), 1 ≤ n → Nat.ceil (((1 + θ) / 2) * (n : ℝ)) ≤ m → (hmn : m ≤ n) →
        ringMeanQ q n (fun y =>
          |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
          C₁ * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
  have hp0 : 0 < p_exp := by linarith
  set α : ℝ := (1 + θ) / 2
  set β : ℝ := (1 - θ) / 2
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hβ_lt1 : β < 1 := by dsimp only [β]; linarith
  set B : ℝ := -Real.log β
  have hB_pos : 0 < B := by dsimp only [B]; linarith [Real.log_neg hβ_pos hβ_lt1]
  set α_cut : ℝ := (2 * hF.c_F + hT.c_tail) / p_exp
  set c_eff : ℝ := (2 * (p_exp - 1) * hF.c_F - hT.c_tail) / p_exp
  set γ₁ : ℝ := c_eff - c₁
  have hγ₁ : 0 < γ₁ := by dsimp only [γ₁, c_eff]; linarith
  set γ₂ : ℝ := ballotExponent ρ C - c₁
  have hγ₂ : 0 < γ₂ := by dsimp only [γ₂]; linarith
  set L_req : ℝ := max B (max ((1 + 2 * hF.c_F * B) / γ₁) (1 / γ₂))
  set N_hi : ℕ := max (max hT.N0 2) (max (Nat.ceil (1 / β) + 1) (Nat.ceil (Real.exp L_req) + 1))
  set C_asym : ℝ := 4 + 2 * hT.C_tail + Real.sqrt (4 * C + 1) * hF.C_F * Real.sqrt hT.C_tail
  have hC_asym_pos : 0 < C_asym := by
    have h1 : 0 ≤ 2 * hT.C_tail := by linarith [hT.C_tail_nonneg]
    have h2 : 0 ≤ Real.sqrt (4 * C + 1) * hF.C_F * Real.sqrt hT.C_tail :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hF.C_F_pos.le) (Real.sqrt_nonneg _)
    dsimp only [C_asym]; linarith
  set C₁ : ℝ := max C_asym (2 * Real.exp (c₁ * (Real.log (N_hi : ℝ)) ^ 2))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hC_asym_pos (le_max_left _ _)
  refine ⟨C₁, hC₁_pos, fun n m hn1 hm_hi hmn => ?_⟩
  have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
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
        have hlt : (Nat.ceil (Real.exp L_req) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (Real.exp L_req) ≤ n)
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
      have h1 : 1 / β ≤ (Nat.ceil (1 / β) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / β) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / β) < n)
      have h3 : 1 < β * (n : ℝ) := by
        have := (div_lt_iff₀ hβ_pos).mp (lt_of_le_of_lt h1 h2); linarith
      have : (p : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    have hp_le_n : p ≤ n := le_trans hpm.le hmn
    set j : ℕ := n - p
    have hpn : p + j = n := Nat.add_sub_of_le hp_le_n
    set M : ℝ := Real.exp (α_cut * (Real.log (n : ℝ)) ^ 2)
    have hM_pos : 0 < M := Real.exp_pos _
    let D_trim : ZMod (q ^ n) → ℝ := trimmedDensityZMod q ρ p j n hpn C M
    have hD_trim_le : ∀ y : ZMod (q ^ n), D_trim y ≤ ringDensityQ q ρ n y := fun y => by
      dsimp only [D_trim, trimmedDensityZMod]
      have hle := familyTransportZMod_le_ringDensityQ hq hq3 hρ0 hρ1
        (trimmedBallotTailQ q ρ p C n M) p j (fun _ hv => trimmedBallotTailQ_len hv)
        (castZModPow (by omega : n = j + p) y)
      rwa [← ringDensityQ_castZModPow ρ (by omega : n = j + p) y] at hle
    -- Step 1: Split `|D_n - D_m ∘ proj| ≤ 2 * (1 - mass(trimmed)) + ringMeanQ |D_trim - E_m[D_trim]|`.
    have hsplit : ringMeanQ q n (fun y =>
        |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
        2 * (1 - ∑ v ∈ trimmedBallotTailQ q ρ p C n M, wordProbQ ρ v) +
          ringMeanQ q n (fun y => |D_trim y - condExpZMod q n m hmn D_trim y|) := by
      have htri : ∀ y : ZMod (q ^ n),
          |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)| ≤
            (ringDensityQ q ρ n y - D_trim y) +
              |D_trim y - condExpZMod q n m hmn D_trim y| +
              |condExpZMod q n m hmn (fun z => ringDensityQ q ρ n z - D_trim z) y| := by
        intro y
        have hcond_eq : ringDensityQ q ρ m (projZMod q n m hmn y) =
            condExpZMod q n m hmn (ringDensityQ q ρ n) y :=
          (condExpZMod_ringDensityQ (by omega) hρ0 hρ1 hmn y).symm
        have hcond_sub : condExpZMod q n m hmn (ringDensityQ q ρ n) y -
            condExpZMod q n m hmn D_trim y =
            condExpZMod q n m hmn (fun z => ringDensityQ q ρ n z - D_trim z) y := by
          rw [condExpZMod_eq (by omega) hmn, condExpZMod_eq (by omega) hmn,
            condExpZMod_eq (by omega) hmn, ← mul_sub, ← Finset.sum_sub_distrib]
        have hdecomp : ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y) =
            (ringDensityQ q ρ n y - D_trim y) + (D_trim y - condExpZMod q n m hmn D_trim y) -
              condExpZMod q n m hmn (fun z => ringDensityQ q ρ n z - D_trim z) y := by
          rw [hcond_eq, ← hcond_sub]; ring
        have h1 := abs_sub ((ringDensityQ q ρ n y - D_trim y) + (D_trim y - condExpZMod q n m hmn D_trim y))
          (condExpZMod q n m hmn (fun z => ringDensityQ q ρ n z - D_trim z) y)
        have h2 := abs_add_le (ringDensityQ q ρ n y - D_trim y) (D_trim y - condExpZMod q n m hmn D_trim y)
        rw [abs_of_nonneg (sub_nonneg.mpr (hD_trim_le y))] at h2
        rw [hdecomp]; linarith
      have hmean_le : ringMeanQ q n (fun y =>
          |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
          ringMeanQ q n (fun y => ringDensityQ q ρ n y - D_trim y) +
            ringMeanQ q n (fun y => |D_trim y - condExpZMod q n m hmn D_trim y|) +
            ringMeanQ q n (fun y => |condExpZMod q n m hmn (fun z => ringDensityQ q ρ n z - D_trim z) y|) := by
        rw [← ringMeanQ_add, ← ringMeanQ_add]
        unfold ringMeanQ
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => htri y) (by positivity)
      have hcond_contr := ringMeanQ_abs_condExpZMod_le (by omega) hmn
        (fun z => ringDensityQ q ρ n z - D_trim z)
      have habs_eq : ringMeanQ q n (fun z => |ringDensityQ q ρ n z - D_trim z|) =
          ringMeanQ q n (fun z => ringDensityQ q ρ n z - D_trim z) := by
        unfold ringMeanQ; congr 1
        refine Finset.sum_congr rfl fun z _ => abs_of_nonneg (sub_nonneg.mpr (hD_trim_le z))
      have hrej_eq : ringMeanQ q n (fun z => ringDensityQ q ρ n z - D_trim z) =
          1 - ∑ v ∈ trimmedBallotTailQ q ρ p C n M, wordProbQ ρ v := by
        rw [ringMeanQ_sub, ringMeanQ_ringDensityQ hq hq3 hρ0 hρ1 n]
        have hDt_mean : ringMeanQ q n D_trim = ∑ v ∈ trimmedBallotTailQ q ρ p C n M, wordProbQ ρ v := by
          change ringMeanQ q n (fun y =>
            familyTransportZMod q ρ (trimmedBallotTailQ q ρ p C n M) p j (ringDensityQ q ρ j)
              (castZModPow (by omega : n = j + p) y)) = _
          rw [ringMeanQ_castZModPow (by omega : n = j + p),
            ringMeanQ_familyTransportZMod hq hq3 ρ (trimmedBallotTailQ q ρ p C n M) p j
              (fun _ hv => trimmedBallotTailQ_len hv) (ringDensityQ q ρ j),
            ringMeanQ_ringDensityQ hq hq3 hρ0 hρ1 j, mul_one]
        rw [hDt_mean]
      linarith
    -- Step 2: Bound rejection = Bernstein + Markov `L^p` bad mass.
    have hEp_le := hT.lp_le n hn_N0
    have hbern_bound : 2 * (1 - ∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v) ≤
        4 * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
      have h1 := ballotTailQ_bernstein_rejection hρ0 hρ1 hC hn2 p
      have hp_le_nR : (p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hp_le_n
      have hlog_ge2 : 1 / γ₂ ≤ Real.log (n : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogn_ge
      have hexp_le : (n : ℝ) * Real.exp (-ballotExponent ρ C * (Real.log (n : ℝ)) ^ 2) ≤
          Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
        have hγ2_mul : 1 ≤ γ₂ * Real.log (n : ℝ) := by
          have h := (div_le_iff₀ hγ₂).mp hlog_ge2; linarith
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
              refine Real.exp_le_exp.mpr ?_; dsimp only [γ₂] at hmul_log; linarith
      have hexp_nn : 0 ≤ Real.exp (-ballotExponent ρ C * (Real.log (n : ℝ)) ^ 2) := (Real.exp_pos _).le
      nlinarith
    have hmarkov_bound : 2 * ((∑ v ∈ ballotTailQ ρ p C n, wordProbQ ρ v) -
        (∑ v ∈ trimmedBallotTailQ q ρ p C n M, wordProbQ ρ v)) ≤
        2 * hT.C_tail * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
      have hmk := ballotTailQ_sub_trimmed_mass_le (q := q) hρ0 hρ1 hp1 p C n hM_pos
      have hbad_exp : -(p_exp - 1) * α_cut + hT.c_tail = -c_eff := by
        dsimp only [α_cut, c_eff]; field_simp [hp0.ne']; ring
      have hprod_le : M ^ (-(p_exp - 1)) * (hT.C_tail * Real.exp (hT.c_tail * (Real.log (n : ℝ)) ^ 2)) ≤
          hT.C_tail * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
        dsimp only [M]
        rw [← Real.exp_mul]
        calc
          Real.exp (α_cut * (Real.log (n : ℝ)) ^ 2 * -(p_exp - 1)) *
              (hT.C_tail * Real.exp (hT.c_tail * (Real.log (n : ℝ)) ^ 2))
            = hT.C_tail * Real.exp (( -(p_exp - 1) * α_cut + hT.c_tail) * (Real.log (n : ℝ)) ^ 2) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          _ = hT.C_tail * Real.exp (-c_eff * (Real.log (n : ℝ)) ^ 2) := by rw [hbad_exp]
          _ ≤ hT.C_tail * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hT.C_tail_nonneg
              have hsq : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
              dsimp only [c_eff] at *; nlinarith
      have h1 : M ^ (-(p_exp - 1)) *
          (((q : ℝ) ^ n) ^ (p_exp - 1) * ∑ y : ZMod (q ^ n), (tailProbW q ρ p C n y) ^ p_exp) ≤
          hT.C_tail * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) :=
        (mul_le_mul_of_nonneg_left hEp_le (Real.rpow_nonneg hM_pos.le _)).trans hprod_le
      linarith
    -- Step 3: Parseval + Slice-DFT + `L^p → L^2` cap interpolation on `D_trim`.
    set E_F : ℝ := hF.C_F * Real.exp (-hF.c_F * (Real.log ((m - p + 1 : ℕ) : ℝ)) ^ 2)
    have hl2_trim :
        ringMeanQ q n (fun y => (D_trim y - condExpZMod q n m hmn D_trim y) ^ 2) ≤
          ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
            (M ^ (2 - p_exp) * (hT.C_tail * Real.exp (hT.c_tail * (Real.log (n : ℝ)) ^ 2))) := by
      rw [parseval_ringHat (by omega) n]
      have hmode : ∀ ξ : ZMod (q ^ n),
          ‖ringHat q n (fun y => D_trim y - condExpZMod q n m hmn D_trim y) ξ‖ ^ 2 ≤
            ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
              ∑ A ∈ ballotSumBand ρ p C n, ‖trimmedSliceHat q ρ p C n A M ξ‖ ^ 2 := by
        intro ξ
        rw [ringHat_sub_condExpZMod (by omega) hmn D_trim ξ]
        by_cases hdvd : q ^ (n - m) ∣ ξ.val
        · rw [ite_eq_left hdvd, norm_zero, zero_pow (by norm_num)]
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · rw [ite_eq_right hdvd]
          dsimp only [D_trim]
          rw [ringHat_trimmedDensityZMod hq hq3 ρ hpn C M ξ]
          have htri_sum :
              ‖∑ A ∈ ballotSumBand ρ p C n,
                  trimmedSliceHat q ρ p C n A M ξ *
                    piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ A)‖ ≤
                ∑ A ∈ ballotSumBand ρ p C n, ‖trimmedSliceHat q ρ p C n A M ξ‖ * E_F := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (norm_piFinHat_of_not_dvd_pow hq hq3 hρ0 hρ1 hF hpn hpm hmn ξ hdvd A) (norm_nonneg _)
          have hsq1 :
              ‖∑ A ∈ ballotSumBand ρ p C n,
                  trimmedSliceHat q ρ p C n A M ξ *
                    piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ A)‖ ^ 2 ≤
                (∑ A ∈ ballotSumBand ρ p C n, ‖trimmedSliceHat q ρ p C n A M ξ‖ * E_F) ^ 2 := by
            have hnn : 0 ≤ ‖∑ A ∈ ballotSumBand ρ p C n,
                trimmedSliceHat q ρ p C n A M ξ *
                  piFinHat q ρ j (projZMod q n j (by omega) ξ * (inv2Mod q j) ^ A)‖ := norm_nonneg _
            nlinarith
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (ballotSumBand ρ p C n)
            (fun _ => (1 : ℝ)) (fun A => ‖trimmedSliceHat q ρ p C n A M ξ‖ * E_F)
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
          have hpull : ∑ A ∈ ballotSumBand ρ p C n, (‖trimmedSliceHat q ρ p C n A M ξ‖ * E_F) ^ 2 =
              E_F ^ 2 * ∑ A ∈ ballotSumBand ρ p C n, ‖trimmedSliceHat q ρ p C n A M ξ‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => by ring
          rw [hpull] at hcs
          linarith [hsq1, hcs]
      calc
        ∑ ξ : ZMod (q ^ n), ‖ringHat q n (fun y => D_trim y - condExpZMod q n m hmn D_trim y) ξ‖ ^ 2
          ≤ ∑ ξ : ZMod (q ^ n), ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
              ∑ A ∈ ballotSumBand ρ p C n, ‖trimmedSliceHat q ρ p C n A M ξ‖ ^ 2 :=
            Finset.sum_le_sum fun ξ _ => hmode ξ
        _ = ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
              ∑ A ∈ ballotSumBand ρ p C n, ∑ ξ : ZMod (q ^ n), ‖trimmedSliceHat q ρ p C n A M ξ‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
              ∑ A ∈ ballotSumBand ρ p C n,
                (q : ℝ) ^ n * ∑ y : ZMod (q ^ n), (trimmedSliceW q ρ p C n A M y) ^ 2 := by
            congr 1; refine Finset.sum_congr rfl fun A _ => ?_
            unfold trimmedSliceHat
            exact parseval_unnormHat (q := q) (by omega) n (trimmedSliceW q ρ p C n A M)
        _ = ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
              ((q : ℝ) ^ n * ∑ y : ZMod (q ^ n),
                ∑ A ∈ ballotSumBand ρ p C n, (trimmedSliceW q ρ p C n A M y) ^ 2) := by
            congr 1; rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
              (M ^ (2 - p_exp) *
                (((q : ℝ) ^ n) ^ (p_exp - 1) * ∑ y : ZMod (q ^ n), (tailProbW q ρ p C n y) ^ p_exp)) :=
            mul_le_mul_of_nonneg_left (trimmedSliceW_l2_le_lp hρ0 hρ1 hp1 hp2 p C n hM_pos)
              (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        _ ≤ ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
              (M ^ (2 - p_exp) * (hT.C_tail * Real.exp (hT.c_tail * (Real.log (n : ℝ)) ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEp_le (Real.rpow_nonneg hM_pos.le _))
              (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    -- Step 4: Collapse the square root into `sqrt(4C+1) * C_F * sqrt(C_tail) * exp(-c₁ * (log n)^2)`.
    have hcard_le : ((ballotSumBand ρ p C n).card : ℝ) ≤ (4 * C + 1) * (n : ℝ) ^ 2 := by
      have h1 := card_ballotSumBand_le (ρ := ρ) (p := p) hC.le hn1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1R
      have hsq_p_le : Real.sqrt (p : ℝ) ≤ (n : ℝ) := by
        have hp_le_n2 : (p : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hp_le : (p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hp_le_n
          have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hn1R hn_pos.le; simpa [sq] using this
          exact hp_le.trans hn_le_n2
        calc Real.sqrt (p : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hp_le_n2
          _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
      have hband_le : ballotBand C n p ≤ 2 * C * (n : ℝ) ^ 2 := by
        unfold ballotBand
        have hm1 : Real.sqrt (p : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 :=
          (mul_le_mul hsq_p_le hlog_le_n hlog_nn hn_pos.le).trans_eq (sq _).symm
        have hm2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le_n 2
        have hmulC := mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) hC.le
        linarith
      linarith
    have hEF_le : E_F ≤ hF.C_F * Real.exp (-hF.c_F * (Real.log (n : ℝ)) ^ 2 +
        2 * hF.c_F * B * Real.log (n : ℝ)) := by
      dsimp only [E_F]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hF.C_F_pos.le
      have hmp1_ge : β * (n : ℝ) ≤ ((m - p + 1 : ℕ) : ℝ) := by
        have hsub : ((m - p : ℕ) : ℝ) = (m : ℝ) - (p : ℝ) := Nat.cast_sub hpm.le
        push_cast; linarith [hmp_real, hsub]
      have hlog_ge : Real.log (n : ℝ) - B ≤ Real.log ((m - p + 1 : ℕ) : ℝ) := by
        have h1 : Real.log (β * (n : ℝ)) ≤ Real.log ((m - p + 1 : ℕ) : ℝ) :=
          Real.log_le_log (mul_pos hβ_pos hn_pos) hmp1_ge
        rw [Real.log_mul hβ_pos.ne' hn_pos.ne'] at h1
        dsimp only [B]; linarith
      have hlog_diff_nn : 0 ≤ Real.log (n : ℝ) - B := by linarith [le_trans (le_max_left B _) hlogn_ge]
      have hsq_ge : (Real.log (n : ℝ) - B) ^ 2 ≤ (Real.log ((m - p + 1 : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog_diff_nn hlog_ge 2
      have hmul_cF := mul_le_mul_of_nonneg_left hsq_ge hF.c_F_pos.le
      have hB2_nn : 0 ≤ hF.c_F * B ^ 2 := mul_nonneg hF.c_F_pos.le (sq_nonneg B)
      linarith
    have hgood_exp : ((2 - p_exp) / 2) * α_cut + hT.c_tail / 2 - hF.c_F = -c_eff := by
      dsimp only [α_cut, c_eff]; field_simp [hp0.ne']; ring
    have hl1_trim : ringMeanQ q n (fun y => |D_trim y - condExpZMod q n m hmn D_trim y|) ≤
        Real.sqrt (4 * C + 1) * hF.C_F * Real.sqrt hT.C_tail *
          Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
      refine (ringMeanQ_abs_le_sqrt_sq (by omega) n _).trans ?_
      have hsqrt_le := Real.sqrt_le_sqrt hl2_trim
      have hEF_nn : 0 ≤ E_F := mul_nonneg hF.C_F_pos.le (Real.exp_pos _).le
      have hsq_split : Real.sqrt (((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
          (M ^ (2 - p_exp) * (hT.C_tail * Real.exp (hT.c_tail * (Real.log (n : ℝ)) ^ 2)))) =
          Real.sqrt ((ballotSumBand ρ p C n).card : ℝ) * E_F * Real.sqrt hT.C_tail *
            Real.exp ((((2 - p_exp) / 2) * α_cut + hT.c_tail / 2) * (Real.log (n : ℝ)) ^ 2) := by
        have hM_sq : M ^ (2 - p_exp) * Real.exp (hT.c_tail * (Real.log (n : ℝ)) ^ 2) =
            (Real.exp ((((2 - p_exp) / 2) * α_cut + hT.c_tail / 2) * (Real.log (n : ℝ)) ^ 2)) ^ 2 := by
          dsimp only [M]
          rw [← Real.exp_mul, ← Real.exp_add]
          conv_rhs => rw [sq, ← Real.exp_add]
          congr 1; ring
        have hre : ((ballotSumBand ρ p C n).card : ℝ) * E_F ^ 2 *
            (M ^ (2 - p_exp) * (hT.C_tail * Real.exp (hT.c_tail * (Real.log (n : ℝ)) ^ 2))) =
            ((ballotSumBand ρ p C n).card : ℝ) * hT.C_tail *
              (E_F * Real.exp ((((2 - p_exp) / 2) * α_cut + hT.c_tail / 2) * (Real.log (n : ℝ)) ^ 2)) ^ 2 := by
          calc
            _ = ((ballotSumBand ρ p C n).card : ℝ) * hT.C_tail *
                  (E_F ^ 2 * (M ^ (2 - p_exp) * Real.exp (hT.c_tail * (Real.log (n : ℝ)) ^ 2))) := by ring
            _ = ((ballotSumBand ρ p C n).card : ℝ) * hT.C_tail *
                  (E_F ^ 2 * (Real.exp ((((2 - p_exp) / 2) * α_cut + hT.c_tail / 2) * (Real.log (n : ℝ)) ^ 2)) ^ 2) := by
                rw [hM_sq]
            _ = _ := by ring
        rw [hre, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hT.C_tail_nonneg),
          Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq (mul_nonneg hEF_nn (Real.exp_pos _).le)]
        ring
      rw [hsq_split] at hsqrt_le
      refine hsqrt_le.trans ?_
      have hcard_sqrt : Real.sqrt ((ballotSumBand ρ p C n).card : ℝ) ≤ Real.sqrt (4 * C + 1) * (n : ℝ) := by
        calc
          Real.sqrt ((ballotSumBand ρ p C n).card : ℝ)
            ≤ Real.sqrt ((4 * C + 1) * (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hcard_le
          _ = Real.sqrt (4 * C + 1) * (n : ℝ) := by
              rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hn_pos.le]
      have hlog_ge1 : (1 + 2 * hF.c_F * B) / γ₁ ≤ Real.log (n : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogn_ge
      have hcomb_exp : (n : ℝ) *
          Real.exp (-hF.c_F * (Real.log (n : ℝ)) ^ 2 + 2 * hF.c_F * B * Real.log (n : ℝ)) *
          Real.exp ((((2 - p_exp) / 2) * α_cut + hT.c_tail / 2) * (Real.log (n : ℝ)) ^ 2) ≤
          Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
        have hLHS_exp : (n : ℝ) *
            Real.exp (-hF.c_F * (Real.log (n : ℝ)) ^ 2 + 2 * hF.c_F * B * Real.log (n : ℝ)) *
            Real.exp ((((2 - p_exp) / 2) * α_cut + hT.c_tail / 2) * (Real.log (n : ℝ)) ^ 2) =
            Real.exp (Real.log (n : ℝ) +
              (-hF.c_F * (Real.log (n : ℝ)) ^ 2 + 2 * hF.c_F * B * Real.log (n : ℝ)) +
              (((2 - p_exp) / 2) * α_cut + hT.c_tail / 2) * (Real.log (n : ℝ)) ^ 2) := by
          conv_rhs => rw [Real.exp_add, Real.exp_add, Real.exp_log hn_pos]
        rw [hLHS_exp]
        refine Real.exp_le_exp.mpr ?_
        have hγ1_mul : 1 + 2 * hF.c_F * B ≤ γ₁ * Real.log (n : ℝ) := by
          have := (div_le_iff₀ hγ₁).mp hlog_ge1; linarith
        have hlin : (1 + 2 * hF.c_F * B) * Real.log (n : ℝ) ≤ γ₁ * (Real.log (n : ℝ)) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hγ1_mul hlogn_pos.le
          linarith [sq (Real.log (n : ℝ))]
        have hrew : Real.log (n : ℝ) +
            (-hF.c_F * (Real.log (n : ℝ)) ^ 2 + 2 * hF.c_F * B * Real.log (n : ℝ)) +
            (((2 - p_exp) / 2) * α_cut + hT.c_tail / 2) * (Real.log (n : ℝ)) ^ 2 =
            (1 + 2 * hF.c_F * B) * Real.log (n : ℝ) +
              (((2 - p_exp) / 2) * α_cut + hT.c_tail / 2 - hF.c_F) * (Real.log (n : ℝ)) ^ 2 := by ring
        rw [hrew, hgood_exp]
        dsimp only [γ₁] at hlin
        linarith
      calc
        Real.sqrt ((ballotSumBand ρ p C n).card : ℝ) * E_F * Real.sqrt hT.C_tail *
            Real.exp ((((2 - p_exp) / 2) * α_cut + hT.c_tail / 2) * (Real.log (n : ℝ)) ^ 2)
          ≤ (Real.sqrt (4 * C + 1) * (n : ℝ)) *
              (hF.C_F * Real.exp (-hF.c_F * (Real.log (n : ℝ)) ^ 2 + 2 * hF.c_F * B * Real.log (n : ℝ))) *
              Real.sqrt hT.C_tail *
              Real.exp ((((2 - p_exp) / 2) * α_cut + hT.c_tail / 2) * (Real.log (n : ℝ)) ^ 2) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul hcard_sqrt hEF_le hEF_nn (mul_nonneg (Real.sqrt_nonneg _) hn_pos.le))
              (Real.sqrt_nonneg _)) (Real.exp_pos _).le
        _ = Real.sqrt (4 * C + 1) * hF.C_F * Real.sqrt hT.C_tail *
              ((n : ℝ) * Real.exp (-hF.c_F * (Real.log (n : ℝ)) ^ 2 + 2 * hF.c_F * B * Real.log (n : ℝ)) *
                Real.exp ((((2 - p_exp) / 2) * α_cut + hT.c_tail / 2) * (Real.log (n : ℝ)) ^ 2)) := by ring
        _ ≤ Real.sqrt (4 * C + 1) * hF.C_F * Real.sqrt hT.C_tail *
              Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hcomb_exp
              (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hF.C_F_pos.le) (Real.sqrt_nonneg _))
    have hC1_ge : C_asym ≤ C₁ := le_max_left _ _
    have hsum_all :
        ringMeanQ q n (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
          C_asym * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
      dsimp only [C_asym]; linarith
    exact hsum_all.trans (mul_le_mul_of_nonneg_right hC1_ge (Real.exp_pos _).le)
  · -- Finite low-`n` absorption (`1 ≤ n < N_hi`) via universal cap `≤ 2`.
    have hn_le : (n : ℝ) ≤ (N_hi : ℝ) := by exact_mod_cast (le_of_lt (not_le.mp hn_big))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (N_hi : ℝ) := Real.log_le_log hn_pos hn_le
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (N_hi : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
    have hcap := ringMeanQ_abs_diff_le_two hq hq3 hρ0 hρ1 hmn
    have hexp_ge1 : 1 ≤ Real.exp (c₁ * (Real.log (N_hi : ℝ)) ^ 2) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hC1_ge : 2 * Real.exp (c₁ * (Real.log (N_hi : ℝ)) ^ 2) ≤ C₁ := le_max_right _ _
    calc
      ringMeanQ q n (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|)
        ≤ 2 := hcap
      _ ≤ 2 * (Real.exp (c₁ * (Real.log (N_hi : ℝ)) ^ 2) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2)) := by linarith
      _ = (2 * Real.exp (c₁ * (Real.log (N_hi : ℝ)) ^ 2)) * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) := by ring
      _ ≤ C₁ * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hC1_ge (Real.exp_pos _).le

/-- Generic geometric telescoping upgrading ANY high-regime quasi-polynomial `L¹` decay
(`⌈((1 + θ)/2) * n⌉₊ ≤ m ≤ n`) to ALL scales `1 ≤ m ≤ n`. -/
lemma all_scale_of_high_regime_ringMeanQ_decay {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ θ C₁ c₁ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hC₁_pos : 0 < C₁) (hc₁_pos : 0 < c₁)
    (hhi : ∀ (n m : ℕ), 1 ≤ n → Nat.ceil (((1 + θ) / 2) * (n : ℝ)) ≤ m → (hmn : m ≤ n) →
      ringMeanQ q n (fun y =>
        |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
        C₁ * Real.exp (-c₁ * (Real.log (n : ℝ)) ^ 2)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (m n : ℕ), 1 ≤ m → (hmn : m ≤ n) →
        ringMeanQ q n (fun y =>
          |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
          C₂ * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) := by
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
    have hαr : α * r ≤ 1 := by dsimp only [r]; rw [← div_eq_mul_inv, div_le_one hβ_pos]; exact hα_lt_β.le
    calc α * (l : ℝ) ≤ α * (r * (k : ℝ)) := mul_le_mul_of_nonneg_left (hlR.trans hfl) hα_pos.le
      _ = (α * r) * (k : ℝ) := by ring
      _ ≤ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right hαr (Nat.cast_nonneg k)
      _ = (k : ℝ) := one_mul _
  have hstep_grow : ∀ k : ℕ, M₁ ≤ k → r₀ * (k : ℝ) ≤ (stepUp k : ℝ) ∧ k < stepUp k := by
    intro k hk
    have hk_rr0 : 1 / (r - r₀) < (k : ℝ) := by
      have h1 : 1 / (r - r₀) ≤ (Nat.ceil (1 / (r - r₀)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (1 / (r - r₀)) < k := by
        have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk; omega
      linarith [show (Nat.ceil (1 / (r - r₀)) : ℝ) < (k : ℝ) by exact_mod_cast h2]
    have hk_r01 : 1 / (r₀ - 1) < (k : ℝ) := by
      have h1 : 1 / (r₀ - 1) ≤ (Nat.ceil (1 / (r₀ - 1)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (1 / (r₀ - 1)) < k := by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk; omega
      linarith [show (Nat.ceil (1 / (r₀ - 1)) : ℝ) < (k : ℝ) by exact_mod_cast h2]
    have hfl : r * (k : ℝ) - 1 < (stepUp k : ℝ) := Nat.sub_one_lt_floor _
    have h1 : 1 < (r - r₀) * (k : ℝ) := by
      have := (div_lt_iff₀ (show 0 < r - r₀ by linarith)).mp hk_rr0; linarith
    have h2 : 1 < (r₀ - 1) * (k : ℝ) := by
      have := (div_lt_iff₀ (show 0 < r₀ - 1 by linarith)).mp hk_r01; linarith
    exact ⟨by linarith, by exact_mod_cast (show (k : ℝ) < (stepUp k : ℝ) by linarith)⟩
  have htele : ∀ (d m n : ℕ), n - m = d → M₁ ≤ m → (hmn : m ≤ n) →
      ringMeanQ q n (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
        B_const * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro m n hdiff hm_M1 hmn
      have hm1 : 1 ≤ m := by have := le_trans (le_max_left _ _) hm_M1; omega
      have hn1 : 1 ≤ n := hm1.trans hmn
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      by_cases hshort : n ≤ stepUp m
      · have hosc := hhi n m hn1 (hstep_ceil m n hshort) hmn
        have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hm_pos (Nat.cast_le.mpr hmn)
        have hsq_le : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hm1)) hlog_le 2
        have hC1_le_B : C₁ ≤ B_const := by
          dsimp only [B_const]; rw [le_div_iff₀ h1q_pos]
          have : 0 < q_geo := Real.exp_pos _; nlinarith
        exact hosc.trans (mul_le_mul hC1_le_B (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hB_pos.le)
      · set m' : ℕ := stepUp m
        have ⟨hm'_r0, hm_lt_m'⟩ := hstep_grow m hm_M1
        have hm'_le_n : m' ≤ n := le_of_not_ge hshort
        have hm'_pos : (0 : ℝ) < (m' : ℝ) := by
          exact_mod_cast (lt_trans zero_lt_one (lt_of_le_of_lt hm1 hm_lt_m'))
        have hstep1 := hhi m' m (by omega) (hstep_ceil m m' le_rfl) hm_lt_m'.le
        have hstep2 := ih (n - m') (by omega) m' n rfl (le_trans hm_M1 hm_lt_m'.le) hm'_le_n
        have htri : ringMeanQ q n (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
            ringMeanQ q n (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m' (projZMod q n m' hm'_le_n y)|) +
              ringMeanQ q m' (fun z => |ringDensityQ q ρ m' z - ringDensityQ q ρ m (projZMod q m' m hm_lt_m'.le z)|) := by
          rw [← ringMeanQ_comp_proj (by omega) hm'_le_n
            (fun z => |ringDensityQ q ρ m' z - ringDensityQ q ρ m (projZMod q m' m hm_lt_m'.le z)|),
            ← ringMeanQ_add]
          unfold ringMeanQ
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (by positivity)
          rw [projZMod_comp hm_lt_m'.le hm'_le_n y]
          exact abs_sub_le _ _ _
        have hlog_m' : Real.log (m : ℝ) + Real.log r₀ ≤ Real.log (m' : ℝ) := by
          rw [← Real.log_mul hm_pos.ne' (by linarith : r₀ ≠ 0), mul_comm (m : ℝ) r₀]
          exact Real.log_le_log (mul_pos (by linarith) hm_pos) hm'_r0
        have hsq_m' : (Real.log (m : ℝ)) ^ 2 + (Real.log r₀) ^ 2 ≤ (Real.log (m' : ℝ)) ^ 2 := by
          have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
          have h1 : (Real.log (m : ℝ) + Real.log r₀) ^ 2 ≤ (Real.log (m' : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hlog_m' 2
          nlinarith
        have hexp_m' : Real.exp (-c₁ * (Real.log (m' : ℝ)) ^ 2) ≤
            q_geo * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) := by
          dsimp only [q_geo]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        have hexp_m'_le : Real.exp (-c₁ * (Real.log (m' : ℝ)) ^ 2) ≤ Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_pos_of_pos hlogr₀_pos])
        have hB_id : C₁ + B_const * q_geo = B_const := by
          dsimp only [B_const]; field_simp [h1q_pos.ne']; ring
        have h1 : ringMeanQ q n (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) ≤
            (C₁ + B_const * q_geo) * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hexp_m'_le hC₁_pos.le
          have := mul_le_mul_of_nonneg_left hexp_m' hB_pos.le
          linarith
        rwa [hB_id] at h1
  set C₂ : ℝ := max B_const (2 * Real.exp (c₁ * (Real.log (M₁ : ℝ)) ^ 2))
  refine ⟨C₂, lt_of_lt_of_le hB_pos (le_max_left _ _), fun m n hm1 hmn => ?_⟩
  by_cases hm_big : M₁ ≤ m
  · exact (htele (n - m) m n rfl hm_big hmn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hlog_le : Real.log (m : ℝ) ≤ Real.log (M₁ : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast (le_of_lt (not_le.mp hm_big)))
    have hsq_le : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (M₁ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hm1)) hlog_le 2
    have hexp_ge1 : 1 ≤ Real.exp (c₁ * (Real.log (M₁ : ℝ)) ^ 2) * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hcap := ringMeanQ_abs_diff_le_two hq hq3 hρ0 hρ1 hmn
    calc
      ringMeanQ q n (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|)
        ≤ 2 := hcap
      _ ≤ (2 * Real.exp (c₁ * (Real.log (M₁ : ℝ)) ^ 2)) * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) := by linarith
      _ ≤ C₂ * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **Pillar `T2-Lp` Master Theorem 1 (`l1MixingQ_of_fourierDecay_and_tailCollisionLpQ`):**
For every odd non-Wieferich prime `q ≥ 5`, every `λ > 1`, `θ ∈ (0, 1)`, `C > 0`, `p ∈ (1, 2]`,
and any `BiasedQuasipolyFourierDecayQ q ρ` + `TailCollisionLpQ q ρ θ C p` obeying the coupling
inequality `hT.c_tail < 2 * (p - 1) * hF.c_F`, constructs `L1MixingQ q _ lam A` for EVERY `A : ℝ`! -/
theorem l1MixingQ_of_fourierDecay_and_tailCollisionLpQ {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {lam θ C p_exp : ℝ} (hlam : 1 < lam) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C)
    (hp1 : 1 < p_exp) (hp2 : p_exp ≤ 2)
    (hF : BiasedQuasipolyFourierDecayQ q (1 - lam⁻¹))
    (hT : TailCollisionLpQ q (1 - lam⁻¹) θ C p_exp)
    (h_couple : hT.c_tail < 2 * (p_exp - 1) * hF.c_F) (A : ℝ) :
    Nonempty (L1MixingQ q (by omega) lam A) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hodd : Odd q := prime_odd_of_three_le hq (by omega)
  have hρ0 : 0 < 1 - lam⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  have hρ1 : 1 - lam⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam))
  have hC1_pos : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  have hbal_pos : 0 < ballotExponent (1 - lam⁻¹) C := ballotExponent_pos hρ0 hρ1 hC
  have heff_pos : 0 < (2 * (p_exp - 1) * hF.c_F - hT.c_tail) / p_exp :=
    div_pos (by linarith) (by linarith)
  set c₁ : ℝ := (1 / 2) * min ((2 * (p_exp - 1) * hF.c_F - hT.c_tail) / p_exp) (ballotExponent (1 - lam⁻¹) C)
  have hc₁_pos : 0 < c₁ := mul_pos (by norm_num) (lt_min heff_pos hbal_pos)
  have hc₁_eff : c₁ < (2 * (p_exp - 1) * hF.c_F - hT.c_tail) / p_exp := by
    have : min ((2 * (p_exp - 1) * hF.c_F - hT.c_tail) / p_exp) (ballotExponent (1 - lam⁻¹) C) ≤
        (2 * (p_exp - 1) * hF.c_F - hT.c_tail) / p_exp := min_le_left _ _
    dsimp only [c₁]; linarith
  have hc₁_bal : c₁ < ballotExponent (1 - lam⁻¹) C := by
    have : min ((2 * (p_exp - 1) * hF.c_F - hT.c_tail) / p_exp) (ballotExponent (1 - lam⁻¹) C) ≤
        ballotExponent (1 - lam⁻¹) C := min_le_right _ _
    dsimp only [c₁]; linarith
  rcases high_regime_ringMeanQ_decay_lp hodd (by omega) hρ0 hρ1 hθ0 hθ1 hC hp1 hp2 hF hT
    hc₁_pos hc₁_eff hc₁_bal with ⟨C₁, hC₁_pos, hhi⟩
  rcases all_scale_of_high_regime_ringMeanQ_decay hodd (by omega) hρ0 hρ1 hθ0 hθ1 hC₁_pos hc₁_pos hhi
    with ⟨C₂, hC₂_pos, hosc⟩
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
      have h1 := mul_le_mul_of_nonneg_left (hosc m n hm hmn) hC1_pos.le
      refine h1.trans ?_
      have hsq : A * Real.log (m : ℝ) - c₁ * (Real.log (m : ℝ)) ^ 2 ≤ A ^ 2 / (4 * c₁) := by
        have hnn : 0 ≤ c₁ * (Real.log (m : ℝ) - A / (2 * c₁)) ^ 2 := mul_nonneg hc₁_pos.le (sq_nonneg _)
        have hid : A ^ 2 / (4 * c₁) - (A * Real.log (m : ℝ) - c₁ * (Real.log (m : ℝ)) ^ 2) =
            c₁ * (Real.log (m : ℝ) - A / (2 * c₁)) ^ 2 := by field_simp [hc₁_pos.ne']; ring
        linarith
      have hexp_le : Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) * (m : ℝ) ^ A ≤ Real.exp (A ^ 2 / (4 * c₁)) := by
        rw [Real.rpow_def_of_pos hm_pos, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hdiv_le : Real.exp (-c₁ * (Real.log (m : ℝ)) ^ 2) ≤ Real.exp (A ^ 2 / (4 * c₁)) / (m : ℝ) ^ A :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hm_pos A)).mpr hexp_le
      dsimp only [C_mix]
      have hmul := mul_le_mul_of_nonneg_left hdiv_le (mul_pos hC1_pos hC₂_pos).le
      linarith [show C1_q q lam * C₂ * (Real.exp (A ^ 2 / (4 * c₁)) / (m : ℝ) ^ A) =
        C1_q q lam * C₂ * Real.exp (A ^ 2 / (4 * c₁)) / (m : ℝ) ^ A by ring]
  }⟩

/-- **Pillar `T2-Lp` Master Theorem 2 (`tendsto_lambdaK_q_of_fourier_tailLp_and_sparseKernel`):**
Reduces unconditional generalized Krasikov–Lagarias convergence `lambdaK_q q k → lamCrit q` to
`(BiasedQuasipolyFourierDecayQ, TailCollisionLpQ, SparseWordKernelQ)` with any `p = p(λ) ∈ (1, 2]`
(eliminating `q = 5`'s divergent `α_2(5) > 1` barrier from the Fourier-to-`L¹` bridge). -/
theorem tendsto_lambdaK_q_of_fourier_tailLp_and_sparseKernel
    {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (h_fourier_tail : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      ∃ (θ C p_exp : ℝ) (hF : BiasedQuasipolyFourierDecayQ q (1 - lam⁻¹))
        (hT : TailCollisionLpQ q (1 - lam⁻¹) θ C p_exp),
        Real.log (q : ℝ) / geomEntropy (1 - lam⁻¹) < θ ∧ θ < 1 ∧ 0 < C ∧
        1 < p_exp ∧ p_exp ≤ 2 ∧ hT.c_tail < 2 * (p_exp - 1) * hF.c_F)
    (h_kernel : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      ∃ S : ℕ, 4 ≤ S ∧ ∀ b₀ : ℕ, 4 * S ≤ b₀ →
        Nonempty (SparseWordKernelQ q lam S b₀)) :
    Tendsto (fun k : ℕ => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      atTop (nhds (lamCrit (q : ℝ))) := by
  refine tendsto_lambdaK_q_of_sparseWordKernelQ_and_l1MixingQ hq hq5 hW ?_
  intro lam hlam
  rcases h_fourier_tail lam hlam with ⟨θ, C, p_exp, hF, hT, hθ_lo, hθ_hi, hC, hp1, hp2, h_couple⟩
  rcases h_kernel lam hlam with ⟨S, hS, hK_all⟩
  have hθ0 : 0 < θ := lt_trans (supercritical_theta_nonempty hq5 hlam).1 hθ_lo
  refine ⟨S, hS, fun b₀ hb₀ => ?_⟩
  rcases hK_all b₀ hb₀ with ⟨hK⟩
  refine ⟨hK, hK.κ + 1, by linarith, ?_⟩
  exact l1MixingQ_of_fourierDecay_and_tailCollisionLpQ hq hq5 hW hlam.1 hθ0 hθ_hi hC hp1 hp2
    hF hT h_couple (hK.κ + 1)

/-! ## Section 3 — Pillar `S3-Lp`: One-Sided `LowerCoreWitnessQ` & Hölder-Interpolated `L^p_z` Kernel Weakening -/

/-- **One-Sided Core Witness (`LowerCoreWitnessQ`):**
Strictly weaker than `H017`'s `CoreWitnessQ`: replaces the two-sided increment condition
`|approx (N + 1) z - approx N (proj z)| ≤ stepBound N` with the one-sided lower-drop bound
`approx N (proj z) - approx (N + 1) z ≤ stepBound N`, which is all that `persistent_cylinder` uses. -/
structure LowerCoreWitnessQ (q : ℕ) (hq : 3 ≤ q) (lam : ℝ) where
  depth : ℕ → ℕ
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
  stepBound : ℕ → ℝ
  stepBound_nonneg : ∀ N, 0 ≤ stepBound N
  stepBound_summable : Summable stepBound
  step_lower : ∀ N (z : Fin (q ^ (depth (N + 1) - 1))),
    approx N (projToQ q (depth (N + 1)) (depth N) hq z) - approx (N + 1) z ≤ stepBound N

def CoreWitnessQ.toLowerCoreWitnessQ {q : ℕ} {hq : 3 ≤ q} {lam : ℝ}
    (W : CoreWitnessQ q hq lam) : LowerCoreWitnessQ q hq lam where
  depth := W.depth
  depth_pos := W.depth_pos
  depth_mono := W.depth_mono
  depth_tendsto := W.depth_tendsto
  approx := W.approx
  approx_le_density := W.approx_le_density
  mark := W.mark
  mark_pos := W.mark_pos
  mean_ge_mark := W.mean_ge_mark
  stepBound := W.stepBound
  stepBound_nonneg := W.stepBound_nonneg
  stepBound_summable := W.stepBound_summable
  step_lower := fun N z => by
    have h := (abs_le.mp (W.step_lip N z)).1
    linarith

lemma LowerCoreWitnessQ.telescope_lower {q : ℕ} {hq : 3 ≤ q} {lam : ℝ}
    (W : LowerCoreWitnessQ q hq lam) :
    ∀ (N m : ℕ) (z : Fin (q ^ (W.depth (N + m) - 1))),
      W.approx N (projToQ q (W.depth (N + m)) (W.depth N) hq z) - W.approx (N + m) z ≤
        ∑ j ∈ Finset.range m, W.stepBound (N + j)
  | N, 0, z => by simp [projToQ_self]
  | N, m + 1, z => by
    set z' : Fin (q ^ (W.depth (N + m) - 1)) :=
      projToQ q (W.depth (N + m + 1)) (W.depth (N + m)) hq z
    have hstep := W.step_lower (N + m) z
    have hih := W.telescope_lower N m z'
    have hproj : projToQ q (W.depth (N + m)) (W.depth N) hq z' =
        projToQ q (W.depth (N + m + 1)) (W.depth N) hq z :=
      projToQ_projToQ (q := q) (k := W.depth (N + m + 1)) (l := W.depth (N + m))
        (m := W.depth N) hq (W.depth_mono (Nat.le_add_right N m)) z
    rw [hproj] at hih
    dsimp only [z'] at hih
    rw [Finset.sum_range_succ]
    change W.approx N (projToQ q (W.depth (N + m + 1)) (W.depth N) hq z) - W.approx (N + m + 1) z ≤ _
    linarith

theorem persistent_cylinder_of_lowerCoreWitnessQ {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    (W : LowerCoreWitnessQ q (by omega) lam) :
    ∃ (N0 : ℕ) (u0 : Fin (q ^ (W.depth N0 - 1))),
      IsPersistentCylinder q (by omega) lam (W.depth N0) (W.depth_pos N0) u0 (W.mark / 2) := by
  have htail : Filter.Tendsto (fun N : ℕ => ∑' j : ℕ, W.stepBound (N + j)) Filter.atTop (nhds 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add W.stepBound
  rcases (Metric.tendsto_atTop.mp htail) (W.mark / 2) (by linarith [W.mark_pos]) with ⟨N0, hN0⟩
  have htail_lt : ∑' j : ℕ, W.stepBound (N0 + j) < W.mark / 2 := by
    have hdk := hN0 N0 (le_refl N0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun j => W.stepBound_nonneg (N0 + j))] at hdk
    exact hdk
  have : Nonempty (Fin (q ^ (W.depth N0 - 1))) := ⟨⟨0, Nat.pow_pos hq.pos⟩⟩
  have hmean : (Fintype.card (Fin (q ^ (W.depth N0 - 1))) : ℝ) * W.mark ≤
      ∑ i : Fin (q ^ (W.depth N0 - 1)), W.approx N0 i := by
    rw [Fintype.card_fin]; push_cast; exact W.mean_ge_mark N0
  rcases exists_ge_of_mean_ge _ W.mark hmean with ⟨u0, hu0⟩
  refine ⟨N0, u0, by linarith [W.mark_pos], ?_⟩
  have hsched : ∀ (N : ℕ), N0 ≤ N → ∀ (z : Fin (q ^ (W.depth N - 1))),
      projToQ q (W.depth N) (W.depth N0) (by omega) z = u0 →
      W.mark / 2 ≤ tiltedDensity_q q (W.depth N) (W.depth N) (by omega) (W.depth_pos N) lam z := by
    intro N hN z hz
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    have htel := W.telescope_lower N0 m z
    rw [hz] at htel
    have hshift_summ : Summable (fun j => W.stepBound (N0 + j)) := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff N0).mpr W.stepBound_summable
    have hsum_le : ∑ j ∈ Finset.range m, W.stepBound (N0 + j) ≤ ∑' j : ℕ, W.stepBound (N0 + j) :=
      hshift_summ.sum_le_tsum (Finset.range m) (fun j _ => W.stepBound_nonneg (N0 + j))
    have happrox : W.mark / 2 ≤ W.approx (N0 + m) z := by linarith
    exact le_trans happrox (W.approx_le_density (N0 + m) z)
  intro l hl y hy
  have hl1 : 1 ≤ l := le_trans (W.depth_pos N0) hl
  rcases Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp W.depth_tendsto) l) with ⟨N1, hN1⟩
  set N : ℕ := max N0 N1
  refine tiltedDensity_q_pullback_ge hq hq5 hW hlam hl1 (hN1 N (le_max_right N0 N1)) y fun z hz => ?_
  refine hsched N (le_max_left N0 N1) z ?_
  rw [← projToQ_projToQ (q := q) (k := W.depth N) (l := l) (m := W.depth N0) (by omega) hl z, hz, hy]

theorem tendsto_lambdaK_q_of_lowerCoreWitnessQ {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (hwit : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      Nonempty (LowerCoreWitnessQ q (by omega) lam)) :
    Filter.Tendsto
      (fun k : ℕ => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      Filter.atTop (nhds (lamCrit (q : ℝ))) := by
  refine tendsto_lambdaK_q_of_persistent_cylinder hq hq5 hW ?_
  intro lam hlam
  rcases hwit lam hlam with ⟨W⟩
  rcases persistent_cylinder_of_lowerCoreWitnessQ hq hq5 hW hlam.1 W with ⟨N0, u0, hpers⟩
  exact ⟨W.depth N0, W.depth_pos N0, u0, W.mark / 2, hpers⟩

/-- **Weakened Ladrillo 2 Interface (`SparseWordKernelLpQ`):**
Replaces the pointwise `max_{y, z}` kernel bound of `SparseWordKernelQ` with a uniform-in-`y`,
`L^p`-average-in-`z` bound `‖familyKernelMassZMod ... y‖_{L^p(z)} ≤ C * (d_N + 1)^κ`. -/
structure SparseWordKernelLpQ (q : ℕ) (lam : ℝ) (S b₀ : ℕ) (p : ℝ) where
  κ : ℝ
  κ_nonneg : 0 ≤ κ
  C : ℝ
  C_nonneg : 0 ≤ C
  N0 : ℕ
  kernel_lp_le : ∀ [NeZero q] (N : ℕ), N0 ≤ N →
    ∀ (y : ZMod (q ^ ((terminalDepthQ S b₀ (N + 1) + blockLenQ S b₀ N) + prefixDepthQ S b₀ N))),
      ringLpNorm q (terminalDepthQ S b₀ (N + 1) + blockLenQ S b₀ N) p
        (familyKernelMassZMod q (1 - lam⁻¹)
          (selectedPrefixesQ (1 - lam⁻¹) S b₀ N)
          (prefixDepthQ S b₀ N)
          (terminalDepthQ S b₀ (N + 1) + blockLenQ S b₀ N) y) ≤
        C * ((prefixDepthQ S b₀ N : ℝ) + 1) ^ κ

/-- Every `SparseWordKernelQ` (`L^∞_z`) immediately yields `SparseWordKernelLpQ` for every `p > 0`. -/
def sparseWordKernelLpQ_of_sparseWordKernelQ {q : ℕ} (hq : 1 ≤ q) {lam : ℝ}
    (hlam : 1 < lam) {S b₀ : ℕ} {p : ℝ} (hp : 0 < p) (hK : SparseWordKernelQ q lam S b₀) :
    SparseWordKernelLpQ q lam S b₀ p where
  κ := hK.κ
  κ_nonneg := hK.κ_nonneg
  C := hK.C
  C_nonneg := hK.C_nonneg
  N0 := hK.N0
  kernel_lp_le := fun N hN y => by
    have hρ0 : 0 ≤ 1 - lam⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hlam.le)
    have hρ1 : 1 - lam⁻¹ ≤ 1 := by linarith [inv_pos.mpr (lt_trans zero_lt_one hlam)]
    refine ringLpNorm_le_const hq hp
      (mul_nonneg hK.C_nonneg (Real.rpow_nonneg (by positivity) _)) fun z => ?_
    have hnn : 0 ≤ familyKernelMassZMod q (1 - lam⁻¹)
        (selectedPrefixesQ (1 - lam⁻¹) S b₀ N) (prefixDepthQ S b₀ N)
        (terminalDepthQ S b₀ (N + 1) + blockLenQ S b₀ N) y z := by
      unfold familyKernelMassZMod
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
      split_ifs
      · exact wordProbQ_nonneg hρ0 hρ1 w
      · exact le_rfl
      · exact le_rfl
    rw [abs_of_nonneg hnn]
    exact hK.kernel_le N hN y z

/-- Polynomial `L^s` growth bound on the projective stationary densities `ringDensityQ`.
For `q = 5` at `ρ_crit(5)`, taking `s ∈ (1, 1.53)` avoids the single-step affine blowup barrier
`α_s(5) ≥ 1` (`E1`), while proving `DensityLpQ` with overlapping preimages remains open;
for `q ≥ 7`, `s = 2` (and higher) likewise satisfies `α_s < 1`. -/
structure DensityLpQ (q : ℕ) (lam : ℝ) (s : ℝ) where
  β : ℝ
  β_nonneg : 0 ≤ β
  B : ℝ
  B_nonneg : 0 ≤ B
  N0 : ℕ
  density_lp_le : ∀ [NeZero q] (m : ℕ), N0 ≤ m →
    ringLpNorm q m s (ringDensityQ q (1 - lam⁻¹) m) ≤ B * ((m : ℝ) + 1) ^ β

/-- Exact Hölder + `L^1`–`L^s` interpolation transport bound for `familyTransportZMod`:
when `1 < p`, `1 < s`, and `p⁻¹ + s⁻¹ < 1`, setting `θ = p⁻¹ / (1 - s⁻¹) ∈ (0, 1)`,
`|familyTransportZMod s g y| ≤ ‖K(y, ·)‖_{L^p} * (ringMeanQ |g|)^{1-θ} * ‖g‖_{L^s}^θ`. -/
theorem abs_familyTransportZMod_le_lp_interp {q : ℕ} [NeZero q] (hq : 3 ≤ q) {ρ p s : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hp1 : 1 < p) (hs1 : 1 < s) (hslack : p⁻¹ + s⁻¹ < 1)
    (fam : Finset (List ℕ)) (d m : ℕ) (hlen : ∀ w ∈ fam, w.length = d)
    (g : ZMod (q ^ m) → ℝ) (y : ZMod (q ^ (m + d))) :
    let θ : ℝ := p⁻¹ / (1 - s⁻¹)
    |familyTransportZMod q ρ fam d m g y| ≤
      ringLpNorm q m p (familyKernelMassZMod q ρ fam d m y) *
        (ringMeanQ q m (fun z => |g z|)) ^ (1 - θ) *
        (ringLpNorm q m s g) ^ θ := by
  intro θ
  have : NeZero (q ^ m) := neZero_pow_of_one_le (by omega) m
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < s := by linarith
  set p' : ℝ := p / (p - 1)
  have hconj : p.HolderConjugate p' := by
    refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
    dsimp only [p']; field_simp [hp0.ne', (show p - 1 ≠ 0 by linarith)]; ring
  have hp'_gt1 : 1 < p' := hconj.symm.lt
  have hp'_inv : p'⁻¹ = 1 - p⁻¹ := by linarith [hconj.inv_add_inv_eq_one]
  have hp'_lt_s : p' < s := by
    have hinv : s⁻¹ < p'⁻¹ := by linarith
    exact (inv_lt_inv₀ hs0 (by linarith)).mp hinv
  -- Step 1: Fiber representation `|T_fam g y| ≤ ringMeanQ q m (K(y, ·) * |g|)`.
  have hfib_le : |familyTransportZMod q ρ fam d m g y| ≤
      ringMeanQ q m (fun z => familyKernelMassZMod q ρ fam d m y z * |g z|) := by
    have hqsplit : (q : ℝ) ^ m * (q : ℝ) ^ d = (q : ℝ) ^ (m + d) := (pow_add (q : ℝ) m d).symm
    have hqpos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
    have htri : |familyTransportZMod q ρ fam d m g y| ≤
        ∑ w ∈ fam, if hw : w.length = d then
          (q : ℝ) ^ d * wordProbQ ρ w *
            Option.elim' 0 (fun z => |g z|) (wordStepZMod q w m (castZModPow (by rw [hw]) y))
        else 0 := by
      unfold familyTransportZMod
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
      have hwd : w.length = d := hlen w hw
      simp only [hwd, ↓reduceDIte]
      unfold wordTransportZMod
      have hpow_d : (q : ℝ) ^ w.length = (q : ℝ) ^ d := by rw [hwd]
      rw [hpow_d, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (wordProbQ_nonneg hρ0 hρ1 w))]
      cases wordStepZMod q w m (castZModPow (by rw [hwd]) y) <;> simp
    refine htri.trans_eq ?_
    have h1 : ∀ w ∈ fam,
        (if hw : w.length = d then
          (q : ℝ) ^ d * wordProbQ ρ w *
            Option.elim' 0 (fun z => |g z|) (wordStepZMod q w m (castZModPow (by rw [hw]) y))
        else 0) =
        ∑ z : ZMod (q ^ m),
          (if hw : w.length = d then
            if wordStepZMod q w m (castZModPow (by rw [hw]) y) = some z then
              (q : ℝ) ^ d * wordProbQ ρ w * |g z|
            else 0
          else 0) := by
      intro w hw
      have hwd : w.length = d := hlen w hw
      simp only [hwd, ↓reduceDIte]
      cases wordStepZMod q w m (castZModPow (by rw [hwd]) y) with
      | none => simp
      | some z₀ =>
        simp only [Option.elim'_some, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    unfold ringMeanQ
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold familyKernelMassZMod
    rw [← hqsplit, mul_assoc, mul_assoc, mul_div_cancel_left₀ _ hqpos.ne', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  -- Step 2: Apply Hölder (`p`, `p'`) then `L¹`–`L^s` interpolation (`p'` between `1` and `s`).
  have hhol := ringMeanQ_mul_le_ringLpNorm (by omega) hconj
    (familyKernelMassZMod q ρ fam d m y) (fun z => |g z|)
  have habs_g_norm : ringLpNorm q m p' (fun z => |g z|) = ringLpNorm q m p' g := by
    unfold ringLpNorm ringLpPow ringMeanQ
    congr 1; congr 1; refine Finset.sum_congr rfl fun z _ => by dsimp only; rw [abs_abs]
  rw [habs_g_norm] at hhol
  have hinterp := ringLpNorm_interp_l1_ls (by omega) hp'_gt1 hp'_lt_s g
  have hθ_eq : (1 - p'⁻¹) / (1 - s⁻¹) = θ := by
    dsimp only [θ]; rw [hp'_inv]; ring
  rw [hθ_eq] at hinterp
  calc
    |familyTransportZMod q ρ fam d m g y|
      ≤ ringLpNorm q m p (familyKernelMassZMod q ρ fam d m y) * ringLpNorm q m p' g :=
        hfib_le.trans hhol
    _ ≤ ringLpNorm q m p (familyKernelMassZMod q ρ fam d m y) *
          ((ringMeanQ q m (fun z => |g z|)) ^ (1 - θ) * (ringLpNorm q m s g) ^ θ) :=
        mul_le_mul_of_nonneg_left hinterp (ringLpNorm_nonneg p _)
    _ = _ := by ring

/-- Subadditivity of `x ↦ x^α` for `0 < α ≤ 1` and `0 ≤ a, b`. -/
private lemma rpow_add_le_add_rpow {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (a + b) ^ α ≤ a ^ α + b ^ α := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hα0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hα0.ne']
  have hab_pos : 0 < a + b := by linarith
  have h1 : (a / (a + b)) ^ α ≥ a / (a + b) := by
    have := Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab_pos)
      ((div_le_one hab_pos).mpr (by linarith)) hα1
    simpa using this
  have h2 : (b / (a + b)) ^ α ≥ b / (a + b) := by
    have := Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab_pos)
      ((div_le_one hab_pos).mpr (by linarith)) hα1
    simpa using this
  have hsum : 1 ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := by
    have : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
    linarith
  rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div,
    one_le_div (Real.rpow_pos_of_pos hab_pos α)] at hsum
  exact hsum

/-- **Pillar `S3-Lp` Master Theorem 1 (`coreWitnessQ_of_sparseWordKernelLpQ_densityLp_and_l1MixingQ`):**
Replaces `H018`'s uniform `L^∞_z` `SparseWordKernelQ` with `SparseWordKernelLpQ` (`L^p_z`) +
`DensityLpQ` (`L^s`) whenever `p⁻¹ + s⁻¹ < 1` and `L1MixingQ` holds with exponent
`A > (κ + β * θ) / (1 - θ)` where `θ = p⁻¹ / (1 - s⁻¹) ∈ (0, 1)`. -/
theorem coreWitnessQ_of_sparseWordKernelLpQ_densityLp_and_l1MixingQ {q : ℕ} (hq : Nat.Prime q)
    (hq5 : 5 ≤ q) (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam p s : ℝ}
    (hlam : 1 < lam) (hp1 : 1 < p) (hs1 : 1 < s) (hslack : p⁻¹ + s⁻¹ < 1)
    {S b₀ : ℕ} (hS : 4 ≤ S) (hb₀ : 4 * S ≤ b₀) {c_ρ : ℝ} (hc_ρ : 0 < c_ρ)
    (hch : ∀ N : ℕ, 1 - ∑ v ∈ balancedBlockQ (1 - lam⁻¹) (blockLenQ S b₀ N), wordProbQ (1 - lam⁻¹) v ≤
      2 * Real.exp (-c_ρ * (blockLenQ S b₀ N : ℝ) ^ (1 / 5 : ℝ)))
    (hprob : ∀ N : ℕ, (1 - lam⁻¹) / 2 ≤
      ∑ w ∈ selectedPrefixesQ (1 - lam⁻¹) S b₀ N, wordProbQ (1 - lam⁻¹) w)
    (hK : SparseWordKernelLpQ q lam S b₀ p)
    (hD : DensityLpQ q lam s)
    {A : ℝ} (hA : hK.κ + hD.β * (p⁻¹ / (1 - s⁻¹)) < (1 - p⁻¹ / (1 - s⁻¹)) * A)
    (hM : L1MixingQ q (by omega) lam A) :
    Nonempty (CoreWitnessQ q (by omega) lam) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hodd : Odd q := prime_odd_of_three_le hq (by omega)
  set ρ : ℝ := 1 - lam⁻¹
  have hρ0 : 0 < ρ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  have hρ1 : ρ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam))
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  set θ : ℝ := p⁻¹ / (1 - s⁻¹)
  have h1s_pos : 0 < 1 - s⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hs1)
  have hθ_pos : 0 < θ := div_pos (inv_pos.mpr (by linarith)) h1s_pos
  have hθ_lt1 : θ < 1 := (div_lt_one h1s_pos).mpr (by linarith)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hA' : hK.κ + hD.β * θ < (1 - θ) * A := hA
  have hA_pos : 0 < A := by
    have hnn : 0 ≤ hK.κ + hD.β * θ := add_nonneg hK.κ_nonneg (mul_nonneg hD.β_nonneg hθ_pos.le)
    nlinarith
  -- Choose `N0` large enough so `N0 ≥ hK.N0`, `N0 ≥ 1`, and `terminalDepthQ S b₀ N0 ≥ hD.N0`.
  have hterm_tendsto : Tendsto (fun j : ℕ => terminalDepthQ S b₀ j) atTop atTop := by
    have hb_top := blockLenQ_tendsto (S := S) (b₀ := b₀) (by omega) (by omega)
    refine Filter.tendsto_atTop.mpr fun B => ?_
    rcases Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hb_top) ((4 * S * B : ℕ) : ℝ)) with ⟨J, hJ⟩
    refine Filter.eventually_atTop.mpr ⟨J, fun j hj => ?_⟩
    have h1 : 4 * S * B ≤ blockLenQ S b₀ j := by exact_mod_cast hJ j hj
    unfold terminalDepthQ
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  rcases Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hterm_tendsto) hD.N0) with ⟨N_D, hN_D⟩
  set N0 : ℕ := max (max hK.N0 1) N_D
  let depthN (N : ℕ) : ℕ := selectedDepthQ S b₀ (N + N0)
  let approxN (N : ℕ) (i : Fin (q ^ (depthN N - 1))) : ℝ :=
    (q : ℝ)⁻¹ *
      familyTransportZMod q ρ
        (selectedPrefixesQ ρ S b₀ (N + N0))
        (prefixDepthQ S b₀ (N + N0))
        (terminalDepthQ S b₀ (N + N0))
        (ringDensityQ q ρ (terminalDepthQ S b₀ (N + N0)))
        ((resQ q (depthN N) i : ℕ) : ZMod (q ^ (depthN N)))
  set κ_eff : ℝ := hK.κ + hD.β * θ
  -- Explicit summable majorant `stepBoundN`.
  let stepBoundN (N : ℕ) : ℝ :=
    let j : ℕ := N + N0
    let d_j : ℕ := prefixDepthQ S b₀ j
    let b_j : ℕ := blockLenQ S b₀ j
    let m_j : ℕ := terminalDepthQ S b₀ j
    let m_j1 : ℕ := terminalDepthQ S b₀ (j + 1)
    (q : ℝ)⁻¹ * (hK.C * ((d_j : ℝ) + 1) ^ hK.κ) *
      (2 * hD.B * ((m_j1 + b_j : ℝ) + 1) ^ hD.β) ^ θ *
      ((C1_q q lam)⁻¹ * (hM.C / (m_j : ℝ) ^ A) +
        2 * Real.exp (-c_ρ * (b_j : ℝ) ^ (1 / 5 : ℝ))) ^ (1 - θ)
  have hstep_nn : ∀ N, 0 ≤ stepBoundN N := fun N => by
    dsimp only [stepBoundN]
    refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg hK.C_nonneg (Real.rpow_nonneg (by positivity) _)))
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD.B_nonneg) (Real.rpow_nonneg (by positivity) _)) _))
      (Real.rpow_nonneg (add_nonneg (mul_nonneg (inv_nonneg.mpr hC1.le)
        (div_nonneg hM.C_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (by positivity)) _)
  -- Prove `Summable stepBoundN` by bounding `d_j, m_{j+1} + b_j ≲ b_j` and `m_j ≳ b_j`.
  have hstep_summ : Summable stepBoundN := by
    have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
    set r : ℝ := 1 + 1 / (2 * (S : ℝ))
    have hr1 : 1 < r := by
      have hpos : (0 : ℝ) < 1 / (2 * (S : ℝ)) := by positivity
      dsimp only [r]; linarith
    have hK_poly : ∀ N : ℕ, ((prefixDepthQ S b₀ (N + N0) : ℝ) + 1) ^ hK.κ ≤
        (2 * (S : ℝ) + 2) ^ hK.κ * (blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ := by
      intro N
      have h1 := prefixDepthQ_le_mul_blockLenQ (S := S) (b₀ := b₀) (by omega) (by omega) (N + N0)
      have hb1 : (1 : ℝ) ≤ (blockLenQ S b₀ (N + N0) : ℝ) := by
        exact_mod_cast (le_trans (by omega : 1 ≤ b₀) (blockLenQ_ge_base S b₀ (N + N0)))
      have hle : (prefixDepthQ S b₀ (N + N0) : ℝ) + 1 ≤ (2 * (S : ℝ) + 2) * (blockLenQ S b₀ (N + N0) : ℝ) := by
        nlinarith
      exact (Real.rpow_le_rpow (by positivity) hle hK.κ_nonneg).trans_eq
        (Real.mul_rpow (by positivity) (by positivity))
    have hm1b_poly : ∀ N : ℕ,
        ((terminalDepthQ S b₀ (N + N0 + 1) : ℝ) + (blockLenQ S b₀ (N + N0) : ℝ) + 1) ^ hD.β ≤
          (4 : ℝ) ^ hD.β * (blockLenQ S b₀ (N + N0) : ℝ) ^ hD.β := by
      intro N
      have hb1 : (1 : ℝ) ≤ (blockLenQ S b₀ (N + N0) : ℝ) := by
        exact_mod_cast (le_trans (by omega : 1 ≤ b₀) (blockLenQ_ge_base S b₀ (N + N0)))
      have hm1_le : terminalDepthQ S b₀ (N + N0 + 1) ≤ 2 * blockLenQ S b₀ (N + N0) := by
        unfold terminalDepthQ
        have hb_succ : blockLenQ S b₀ (N + N0 + 1) =
            blockLenQ S b₀ (N + N0) + blockLenQ S b₀ (N + N0) / S := rfl
        rw [hb_succ]
        have hstep_b : blockLenQ S b₀ (N + N0) + blockLenQ S b₀ (N + N0) / S ≤ 2 * blockLenQ S b₀ (N + N0) := by
          have : blockLenQ S b₀ (N + N0) / S ≤ blockLenQ S b₀ (N + N0) := Nat.div_le_self _ _
          omega
        exact (Nat.div_le_self _ _).trans hstep_b
      have hle : (terminalDepthQ S b₀ (N + N0 + 1) : ℝ) + (blockLenQ S b₀ (N + N0) : ℝ) + 1 ≤
          4 * (blockLenQ S b₀ (N + N0) : ℝ) := by
        have hm1R : (terminalDepthQ S b₀ (N + N0 + 1) : ℝ) ≤ 2 * (blockLenQ S b₀ (N + N0) : ℝ) := by
          exact_mod_cast hm1_le
        linarith
      exact (Real.rpow_le_rpow (by positivity) hle hD.β_nonneg).trans_eq
        (Real.mul_rpow (by positivity) (by positivity))
    have hm_lb : ∀ N : ℕ, (blockLenQ S b₀ (N + N0) : ℝ) / (8 * (S : ℝ)) ≤
        (terminalDepthQ S b₀ (N + N0) : ℝ) := by
      intro N
      unfold terminalDepthQ
      have hbN : 4 * S ≤ blockLenQ S b₀ (N + N0) := hb₀.trans (blockLenQ_ge_base S b₀ (N + N0))
      have hq1 : 1 ≤ blockLenQ S b₀ (N + N0) / (4 * S) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hdm := Nat.div_add_mod (blockLenQ S b₀ (N + N0)) (4 * S)
      have hmod := Nat.mod_lt (blockLenQ S b₀ (N + N0)) (by omega : 0 < 4 * S)
      have h2 : blockLenQ S b₀ (N + N0) ≤ 8 * S * (blockLenQ S b₀ (N + N0) / (4 * S)) := by
        have hle_mod : blockLenQ S b₀ (N + N0) % (4 * S) ≤ 4 * S * (blockLenQ S b₀ (N + N0) / (4 * S)) :=
          (le_of_lt hmod).trans (Nat.le_mul_of_pos_right (4 * S) hq1)
        have hdouble : 4 * S * (blockLenQ S b₀ (N + N0) / (4 * S)) +
            4 * S * (blockLenQ S b₀ (N + N0) / (4 * S)) =
            8 * S * (blockLenQ S b₀ (N + N0) / (4 * S)) := by ring
        linarith
      have h2R : (blockLenQ S b₀ (N + N0) : ℝ) ≤
          (8 * (S : ℝ)) * ((blockLenQ S b₀ (N + N0) / (4 * S) : ℕ) : ℝ) := by exact_mod_cast h2
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (S : ℝ))).mpr (by linarith)
    have hpow_summ : ∀ α : ℝ, α < 0 → Summable (fun N : ℕ => (blockLenQ S b₀ (N + N0) : ℝ) ^ α) := by
      intro α hα
      have hq_lt1 : r ^ α < 1 := Real.rpow_lt_one_of_one_lt_of_neg hr1 hα
      have hgeom : Summable (fun N : ℕ => (b₀ : ℝ) ^ α * (r ^ α) ^ N) :=
        (summable_geometric_of_lt_one (Real.rpow_pos_of_pos (by linarith) _).le hq_lt1).mul_left _
      refine hgeom.of_nonneg_of_le (fun N => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun N => ?_
      have hlow := blockLenQ_geom_lower (by omega : 1 ≤ S) (by omega : 2 * S ≤ b₀) (N + N0)
      have hle_N : (b₀ : ℝ) * r ^ N ≤ (blockLenQ S b₀ (N + N0) : ℝ) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1.le (Nat.le_add_right N N0)) (by positivity)).trans hlow
      have hpos_l : 0 < (b₀ : ℝ) * r ^ N := mul_pos (by exact_mod_cast (by omega : 0 < b₀)) (pow_pos (by linarith) N)
      have h1 := Real.rpow_le_rpow_of_nonpos hpos_l hle_N hα.le
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by linarith), mul_comm (N : ℝ) α, Real.rpow_mul (by linarith), Real.rpow_natCast] at h1
      exact h1
    have hs1 : Summable (fun N : ℕ => (blockLenQ S b₀ (N + N0) : ℝ) ^ (κ_eff - (1 - θ) * A)) :=
      hpow_summ _ (by dsimp only [κ_eff]; linarith [hA'])
    have hs2 : Summable (fun N : ℕ =>
        (blockLenQ S b₀ (N + N0) : ℝ) ^ κ_eff *
          Real.exp (-(c_ρ * (1 - θ)) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ))) := by
      have hb_top : Tendsto (fun N : ℕ => (blockLenQ S b₀ (N + N0) : ℝ)) atTop atTop :=
        (blockLenQ_tendsto (S := S) (b₀ := b₀) (by omega) (by omega)).comp (tendsto_add_atTop_nat N0)
      have hu_top : Tendsto (fun N : ℕ => (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hb_top
      have hlo := (isLittleO_exp_neg_mul_rpow_atTop (mul_pos hc_ρ h1θ_pos) (-(5 * (κ_eff + 1)))).bound zero_lt_one
      have hev := hu_top.eventually hlo
      refine (hpow_summ (-1) (by norm_num)).of_norm_bounded_eventually_nat ?_
      filter_upwards [hev] with N hN
      have hb_pos : (0 : ℝ) < (blockLenQ S b₀ (N + N0) : ℝ) := by
        exact_mod_cast (by have := blockLenQ_ge_base S b₀ (N + N0); omega : 0 < blockLenQ S b₀ (N + N0))
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hb_pos _) _)] at hN
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hb_pos.le _) (Real.exp_pos _).le)]
      calc
        (blockLenQ S b₀ (N + N0) : ℝ) ^ κ_eff *
            Real.exp (-(c_ρ * (1 - θ)) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ))
          ≤ (blockLenQ S b₀ (N + N0) : ℝ) ^ κ_eff *
              ((blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ)) ^ (-(5 * (κ_eff + 1))) :=
            mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hb_pos.le _)
        _ = (blockLenQ S b₀ (N + N0) : ℝ) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_mul hb_pos.le, ← Real.rpow_add hb_pos]; congr 1; ring
    set P_const : ℝ := (q : ℝ)⁻¹ * (hK.C * (2 * (S : ℝ) + 2) ^ hK.κ) * (2 * hD.B * (4 : ℝ) ^ hD.β) ^ θ
    set M_const : ℝ := ((C1_q q lam)⁻¹ * (hM.C * (8 * (S : ℝ)) ^ A)) ^ (1 - θ)
    set E_const : ℝ := (2 : ℝ) ^ (1 - θ)
    refine ((hs1.mul_left (P_const * M_const)).add (hs2.mul_left (P_const * E_const))).of_nonneg_of_le
      hstep_nn fun N => ?_
    have hb_pos : (0 : ℝ) < (blockLenQ S b₀ (N + N0) : ℝ) := by
      exact_mod_cast (by have := blockLenQ_ge_base S b₀ (N + N0); omega : 0 < blockLenQ S b₀ (N + N0))
    have hdiv_A : hM.C / (terminalDepthQ S b₀ (N + N0) : ℝ) ^ A ≤
        (hM.C * (8 * (S : ℝ)) ^ A) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (-A) := by
      have h1 := Real.rpow_le_rpow (by positivity) (hm_lb N) hA_pos.le
      rw [Real.div_rpow hb_pos.le (by positivity)] at h1
      have h2 := div_le_div_of_nonneg_left hM.C_nonneg
        (div_pos (Real.rpow_pos_of_pos hb_pos A) (Real.rpow_pos_of_pos (by positivity) A)) h1
      rw [div_div_eq_mul_div] at h2
      rw [Real.rpow_neg hb_pos.le, ← div_eq_mul_inv]
      exact h2
    have hfac1 : (q : ℝ)⁻¹ * (hK.C * ((prefixDepthQ S b₀ (N + N0) : ℝ) + 1) ^ hK.κ) *
        (2 * hD.B * ((terminalDepthQ S b₀ (N + N0 + 1) : ℝ) + (blockLenQ S b₀ (N + N0) : ℝ) + 1) ^ hD.β) ^ θ ≤
        P_const * (blockLenQ S b₀ (N + N0) : ℝ) ^ κ_eff := by
      have hA1 : (q : ℝ)⁻¹ * (hK.C * ((prefixDepthQ S b₀ (N + N0) : ℝ) + 1) ^ hK.κ) ≤
          (q : ℝ)⁻¹ * (hK.C * (2 * (S : ℝ) + 2) ^ hK.κ) * (blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK_poly N) hK.C_nonneg) (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
        linarith
      have hA2 : (2 * hD.B * ((terminalDepthQ S b₀ (N + N0 + 1) : ℝ) + (blockLenQ S b₀ (N + N0) : ℝ) + 1) ^ hD.β) ^ θ ≤
          (2 * hD.B * (4 : ℝ) ^ hD.β) ^ θ * (blockLenQ S b₀ (N + N0) : ℝ) ^ (hD.β * θ) := by
        have h2B_nn : 0 ≤ 2 * hD.B := mul_nonneg (by norm_num) hD.B_nonneg
        have h1 : 2 * hD.B * ((terminalDepthQ S b₀ (N + N0 + 1) : ℝ) + (blockLenQ S b₀ (N + N0) : ℝ) + 1) ^ hD.β ≤
            (2 * hD.B * (4 : ℝ) ^ hD.β) * (blockLenQ S b₀ (N + N0) : ℝ) ^ hD.β := by
          have := mul_le_mul_of_nonneg_left (hm1b_poly N) h2B_nn
          linarith
        have h2 := Real.rpow_le_rpow (mul_nonneg h2B_nn (Real.rpow_nonneg (by positivity) _))
          h1 hθ_pos.le
        rw [Real.mul_rpow (mul_nonneg h2B_nn (Real.rpow_nonneg (by positivity) _))
          (Real.rpow_nonneg hb_pos.le _), ← Real.rpow_mul hb_pos.le] at h2
        exact h2
      have hmul := mul_le_mul hA1 hA2
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD.B_nonneg) (Real.rpow_nonneg (by positivity) _)) _)
        (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hK.C_nonneg (Real.rpow_nonneg (by positivity) _))) (Real.rpow_nonneg hb_pos.le _))
      refine hmul.trans_eq ?_
      dsimp only [P_const, κ_eff]
      rw [Real.rpow_add hb_pos]; ring
    have hfac2 : ((C1_q q lam)⁻¹ * (hM.C / (terminalDepthQ S b₀ (N + N0) : ℝ) ^ A) +
        2 * Real.exp (-c_ρ * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ))) ^ (1 - θ) ≤
        M_const * (blockLenQ S b₀ (N + N0) : ℝ) ^ (-((1 - θ) * A)) +
          E_const * Real.exp (-(c_ρ * (1 - θ)) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ)) := by
      refine (rpow_add_le_add_rpow
        (mul_nonneg (inv_nonneg.mpr hC1.le) (div_nonneg hM.C_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
        (by positivity) h1θ_pos (by linarith)).trans (add_le_add ?_ ?_)
      · have h1 : (C1_q q lam)⁻¹ * (hM.C / (terminalDepthQ S b₀ (N + N0) : ℝ) ^ A) ≤
            ((C1_q q lam)⁻¹ * (hM.C * (8 * (S : ℝ)) ^ A)) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (-A) := by
          have := mul_le_mul_of_nonneg_left hdiv_A (inv_nonneg.mpr hC1.le); linarith
        have h2 := Real.rpow_le_rpow
          (mul_nonneg (inv_nonneg.mpr hC1.le) (div_nonneg hM.C_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
          h1 h1θ_pos.le
        rw [Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hC1.le) (mul_nonneg hM.C_nonneg (Real.rpow_nonneg (by positivity) _)))
          (Real.rpow_nonneg hb_pos.le _), ← Real.rpow_mul hb_pos.le] at h2
        refine h2.trans_eq ?_
        dsimp only [M_const]; congr 2; ring
      · refine le_of_eq ?_
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
        dsimp only [E_const]; congr 2; ring
    have hprod := mul_le_mul hfac1 hfac2
      (Real.rpow_nonneg (add_nonneg (mul_nonneg (inv_nonneg.mpr hC1.le)
        (div_nonneg hM.C_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (by positivity)) _)
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg hK.C_nonneg (Real.rpow_nonneg (by positivity) _)))
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD.B_nonneg) (Real.rpow_nonneg (by positivity) _)) _))
        (Real.rpow_nonneg hb_pos.le _))
    refine hprod.trans_eq ?_
    have hcomb : (blockLenQ S b₀ (N + N0) : ℝ) ^ κ_eff * (blockLenQ S b₀ (N + N0) : ℝ) ^ (-((1 - θ) * A)) =
        (blockLenQ S b₀ (N + N0) : ℝ) ^ (κ_eff - (1 - θ) * A) := by
      rw [← Real.rpow_add hb_pos]
      exact congrArg ((blockLenQ S b₀ (N + N0) : ℝ) ^ ·) (sub_eq_add_neg κ_eff _).symm
    calc
      P_const * (blockLenQ S b₀ (N + N0) : ℝ) ^ κ_eff *
          (M_const * (blockLenQ S b₀ (N + N0) : ℝ) ^ (-((1 - θ) * A)) +
            E_const * Real.exp (-(c_ρ * (1 - θ)) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ)))
        = P_const * M_const * ((blockLenQ S b₀ (N + N0) : ℝ) ^ κ_eff * (blockLenQ S b₀ (N + N0) : ℝ) ^ (-((1 - θ) * A))) +
          P_const * E_const * ((blockLenQ S b₀ (N + N0) : ℝ) ^ κ_eff *
            Real.exp (-(c_ρ * (1 - θ)) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ))) := by ring
      _ = _ := by rw [hcomb]
  -- Assemble full two-sided `CoreWitnessQ`!
  refine ⟨{
    depth := depthN
    depth_pos := fun N => by
      dsimp only [depthN, selectedDepthQ]
      have := terminalDepthQ_pos (by omega) hb₀ (N + N0); omega
    depth_mono := fun a b hab => selectedDepthQ_mono S b₀ (Nat.add_le_add_right hab N0)
    depth_tendsto := (selectedDepthQ_tendsto (S := S) (b₀ := b₀) (by omega) (by omega)).comp (tendsto_add_atTop_nat N0)
    approx := approxN
    approx_le_density := fun N i => by
      dsimp only [approxN, depthN, selectedDepthQ]
      have hle := familyTransportZMod_le_ringDensityQ hodd (by omega) hρ0 hρ1
        (selectedPrefixesQ ρ S b₀ (N + N0)) (prefixDepthQ S b₀ (N + N0))
        (terminalDepthQ S b₀ (N + N0)) (selectedPrefixesQ_len ρ S b₀ (N + N0))
        ((resQ q (terminalDepthQ S b₀ (N + N0) + prefixDepthQ S b₀ (N + N0)) i : ℕ) :
          ZMod (q ^ (terminalDepthQ S b₀ (N + N0) + prefixDepthQ S b₀ (N + N0))))
      have hres := ringDensityQ_resQ hq hq5 hW
        (by have := terminalDepthQ_pos (by omega) hb₀ (N + N0); omega :
          1 ≤ terminalDepthQ S b₀ (N + N0) + prefixDepthQ S b₀ (N + N0)) hlam i
      have h1 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
      rw [hres, ← mul_assoc, inv_mul_cancel₀ (by positivity : (q : ℝ) ≠ 0), one_mul] at h1
      exact h1
    mark := ρ / 2
    mark_pos := half_pos hρ0
    mean_ge_mark := fun N => by
      have hmean := baseMeanQ_familyTransportZMod_zeroHead hq (by omega) ρ
        (selectedPrefixesQ ρ S b₀ (N + N0))
        (prefixDepthQ S b₀ (N + N0))
        (terminalDepthQ S b₀ (N + N0))
        (selectedPrefixesQ_len ρ S b₀ (N + N0))
        (selectedPrefixesQ_zeroHead ρ S b₀ (N + N0))
        (ringDensityQ q ρ (terminalDepthQ S b₀ (N + N0)))
      rw [ringMeanQ_ringDensityQ hodd (by omega) hρ0 hρ1, mul_one] at hmean
      unfold baseMeanQ at hmean
      have hpos : (0 : ℝ) < (q : ℝ) ^ (depthN N - 1) := by positivity
      have hsum_eq : ∑ i : Fin (q ^ (depthN N - 1)), approxN N i =
          (∑ w ∈ selectedPrefixesQ ρ S b₀ (N + N0), wordProbQ ρ w) * (q : ℝ) ^ (depthN N - 1) :=
        (div_eq_iff hpos.ne').mp hmean
      rw [hsum_eq, mul_comm ((q : ℝ) ^ (depthN N - 1)) (ρ / 2)]
      exact mul_le_mul_of_nonneg_right (hprob (N + N0)) hpos.le
    stepBound := stepBoundN
    stepBound_nonneg := hstep_nn
    stepBound_summable := hstep_summ
    step_lip := fun N z => by
      set j : ℕ := N + N0
      have hj1 : N + 1 + N0 = j + 1 := by dsimp only [j]; omega
      have hj_ge : hK.N0 ≤ j :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_add_left N0 N)
      have hj_ND : N_D ≤ j := le_trans (le_max_right _ _) (Nat.le_add_left N0 N)
      set d_j : ℕ := prefixDepthQ S b₀ j
      set b_j : ℕ := blockLenQ S b₀ j
      set m_j : ℕ := terminalDepthQ S b₀ j
      set m_j1 : ℕ := terminalDepthQ S b₀ (j + 1)
      have hm_j : 1 ≤ m_j := terminalDepthQ_pos (by omega) hb₀ j
      have hm_j1 : 1 ≤ m_j1 := terminalDepthQ_pos (by omega) hb₀ (j + 1)
      have hmj_le : m_j ≤ m_j1 + b_j := by
        have hle : m_j ≤ m_j1 := terminalDepthQ_mono S b₀ (Nat.le_succ j)
        omega
      have hm_j_ND : hD.N0 ≤ m_j := hN_D j hj_ND
      have hm_qN_ND : hD.N0 ≤ m_j1 + b_j := le_trans hm_j_ND hmj_le
      have hdepth1_eq : depthN (N + 1) = (m_j1 + b_j) + d_j := by
        dsimp only [depthN, selectedDepthQ]
        rw [hj1]
        simp only [prefixDepthQ]
        dsimp only [m_j1, d_j, b_j]
        omega
      let y_top : ZMod (q ^ ((m_j1 + b_j) + d_j)) :=
        castZModPow hdepth1_eq
          ((resQ q (depthN (N + 1)) z : ℕ) : ZMod (q ^ (depthN (N + 1))))
      let D_m1 : ZMod (q ^ m_j1) → ℝ := ringDensityQ q ρ m_j1
      let D_m : ZMod (q ^ m_j) → ℝ := ringDensityQ q ρ m_j
      let D_qN : ZMod (q ^ (m_j1 + b_j)) → ℝ := ringDensityQ q ρ (m_j1 + b_j)
      let T_block : ZMod (q ^ (m_j1 + b_j)) → ℝ :=
        familyTransportZMod q ρ (balancedBlockQ ρ b_j) b_j m_j1 D_m1
      let h_N : ZMod (q ^ (m_j1 + b_j)) → ℝ :=
        fun r => T_block r - D_m (projZMod q (m_j1 + b_j) m_j hmj_le r)
      have hdiff_eq :
          approxN (N + 1) z - approxN N (projToQ q (depthN (N + 1)) (depthN N) (by omega) z) =
            (q : ℝ)⁻¹ * familyTransportZMod q ρ (selectedPrefixesQ ρ S b₀ j) d_j (m_j1 + b_j) h_N y_top := by
        have h1 : approxN (N + 1) z =
            (q : ℝ)⁻¹ * familyTransportZMod q ρ (selectedPrefixesQ ρ S b₀ j) d_j (m_j1 + b_j) T_block y_top := by
          dsimp only [approxN]
          congr 1
          have hcat := familyTransportZMod_concat q ρ
            (selectedPrefixesQ ρ S b₀ j) (balancedBlockQ ρ b_j) d_j b_j m_j1
            (selectedPrefixesQ_len ρ S b₀ j) (fun _ h => balancedBlockQ_len h) D_m1
            (castZModPow (by rw [hdepth1_eq]; omega)
              ((resQ q (depthN (N + 1)) z : ℕ) : ZMod (q ^ (depthN (N + 1)))))
          rw [castZModPow_comp] at hcat
          have hLHS :
              familyTransportZMod q ρ (selectedPrefixesQ ρ S b₀ (N + 1 + N0))
                (prefixDepthQ S b₀ (N + 1 + N0)) (terminalDepthQ S b₀ (N + 1 + N0))
                (ringDensityQ q ρ (terminalDepthQ S b₀ (N + 1 + N0)))
                ((resQ q (depthN (N + 1)) z : ℕ) : ZMod (q ^ (depthN (N + 1)))) =
              familyTransportZMod q ρ (concatFamilies (selectedPrefixesQ ρ S b₀ j) (balancedBlockQ ρ b_j))
                (d_j + b_j) m_j1 D_m1
                (castZModPow (by rw [hdepth1_eq]; omega)
                  ((resQ q (depthN (N + 1)) z : ℕ) : ZMod (q ^ (depthN (N + 1))))) :=
            familyTransportZMod_eq_of_eq
              (by rw [hj1]; rfl) (by rw [hj1]; rfl) (by rw [hj1])
              (ringDensityQ q ρ (terminalDepthQ S b₀ (N + 1 + N0))) D_m1
              (ringDensityQ_castZModPow ρ (by rw [hj1]))
              ((resQ q (depthN (N + 1)) z : ℕ) : ZMod (q ^ (depthN (N + 1))))
          rw [hLHS, hcat]
        have h2 : approxN N (projToQ q (depthN (N + 1)) (depthN N) (by omega) z) =
            (q : ℝ)⁻¹ * familyTransportZMod q ρ (selectedPrefixesQ ρ S b₀ j) d_j (m_j1 + b_j)
              (fun r => D_m (projZMod q (m_j1 + b_j) m_j hmj_le r)) y_top := by
          rw [familyTransportZMod_comp_proj (by omega) ρ (selectedPrefixesQ ρ S b₀ j) d_j (m_j1 + b_j) m_j
            hmj_le (selectedPrefixesQ_len ρ S b₀ j) D_m y_top]
          dsimp only [approxN, D_m]
          congr 2
          have hdn_pos : 1 ≤ depthN N := by
            have : depthN N = m_j + d_j := rfl
            omega
          have hdn1_pos : 1 ≤ depthN (N + 1) := by omega
          have hval_eq :
              (projZMod q ((m_j1 + b_j) + d_j) (m_j + d_j) (Nat.add_le_add_right hmj_le d_j) y_top).val =
              (((resQ q (depthN N) (projToQ q (depthN (N + 1)) (depthN N) (by omega) z) : ℕ) :
                ZMod (q ^ (depthN N))).val) := by
            rw [val_projZMod (by omega), val_castZModPow]
            have hlt1 := resQ_lt (q := q) (k := depthN (N + 1)) (by omega) hdn1_pos z
            have hlt2 := resQ_lt (q := q) (k := depthN N) (by omega) hdn_pos
              (projToQ q (depthN (N + 1)) (depthN N) (by omega) z)
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
            unfold resQ projToQ
            dsimp only
            have hqm : q ^ (m_j + d_j) = q * q ^ (depthN N - 1) := by
              have hdn : depthN N = m_j + d_j := rfl
              have hmd_pos : 1 ≤ m_j + d_j := by omega
              rw [hdn, ← pow_succ', Nat.sub_add_cancel hmd_pos]
            rw [hqm]
            have hrem_lt : q * (z.val % q ^ (depthN N - 1)) + (q + 1) / 2 < q * q ^ (depthN N - 1) := by
              have h1 : z.val % q ^ (depthN N - 1) < q ^ (depthN N - 1) :=
                Nat.mod_lt _ (Nat.pow_pos hq.pos)
              have h2 : q * (z.val % q ^ (depthN N - 1) + 1) ≤ q * q ^ (depthN N - 1) :=
                Nat.mul_le_mul_left q h1
              have h2' : q * (z.val % q ^ (depthN N - 1)) + q ≤ q * q ^ (depthN N - 1) := by
                simpa [Nat.mul_add] using h2
              have h3 := halfMod_lt (q := q) (by omega)
              omega
            have hsplit : q * z.val + (q + 1) / 2 =
                (q * (z.val % q ^ (depthN N - 1)) + (q + 1) / 2) +
                  (z.val / q ^ (depthN N - 1)) * (q * q ^ (depthN N - 1)) := by
              have hdm := Nat.div_add_mod z.val (q ^ (depthN N - 1))
              have : q * z.val = q * (q ^ (depthN N - 1) * (z.val / q ^ (depthN N - 1)) +
                  z.val % q ^ (depthN N - 1)) := by rw [hdm]
              linarith
            rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
          exact ZMod.val_injective _ hval_eq.symm
        rw [h1, h2, familyTransportZMod_sub]
        ring
      rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ)⁻¹)]
      have htrans := abs_familyTransportZMod_le_lp_interp (by omega) hρ0.le hρ1.le hp1 hs1 hslack
        (selectedPrefixesQ ρ S b₀ j) d_j (m_j1 + b_j)
        (selectedPrefixesQ_len ρ S b₀ j) h_N y_top
      dsimp only at htrans
      have hkern : ringLpNorm q (m_j1 + b_j) p
          (familyKernelMassZMod q ρ (selectedPrefixesQ ρ S b₀ j) d_j (m_j1 + b_j) y_top) ≤
          hK.C * ((d_j : ℝ) + 1) ^ hK.κ := hK.kernel_lp_le j hj_ge y_top
      have hnorm_s : ringLpNorm q (m_j1 + b_j) s h_N ≤
          2 * hD.B * ((m_j1 + b_j : ℝ) + 1) ^ hD.β := by
        have habs_le : ∀ r : ZMod (q ^ (m_j1 + b_j)),
            |h_N r| ≤ |D_qN r + D_m (projZMod q (m_j1 + b_j) m_j hmj_le r)| := by
          intro r
          have hT_nn : 0 ≤ T_block r := by
            unfold T_block familyTransportZMod
            refine Finset.sum_nonneg fun w _ => ?_
            split_ifs
            · unfold wordTransportZMod
              refine mul_nonneg (mul_nonneg (by positivity) (wordProbQ_nonneg hρ0.le hρ1.le w)) ?_
              cases wordStepZMod q w m_j1 _ with
              | none => exact le_rfl
              | some u => exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
            · exact le_rfl
          have hT_le : T_block r ≤ D_qN r :=
            familyTransportZMod_le_ringDensityQ hodd (by omega) hρ0 hρ1
              (balancedBlockQ ρ b_j) b_j m_j1 (fun _ h => balancedBlockQ_len h) r
          have hDm_nn : 0 ≤ D_m (projZMod q (m_j1 + b_j) m_j hmj_le r) :=
            mul_nonneg (by positivity) ENNReal.toReal_nonneg
          have hDqN_nn : 0 ≤ D_qN r := mul_nonneg (by positivity) ENNReal.toReal_nonneg
          dsimp only [h_N]
          rw [abs_of_nonneg (add_nonneg hDqN_nn hDm_nn)]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hstep1 := (ringLpNorm_le_of_le (by linarith : 0 < s) habs_le).trans
          (ringLpNorm_add_le (by omega) (by linarith : 1 ≤ s) D_qN
            (fun r => D_m (projZMod q (m_j1 + b_j) m_j hmj_le r)))
        rw [ringLpNorm_comp_proj (by omega) hmj_le s D_m] at hstep1
        have hD1 : ringLpNorm q (m_j1 + b_j) s D_qN ≤ hD.B * ((m_j1 + b_j : ℝ) + 1) ^ hD.β := by
          simpa [D_qN, ρ, Nat.cast_add] using hD.density_lp_le (m_j1 + b_j) hm_qN_ND
        have hD2 : ringLpNorm q m_j s D_m ≤ hD.B * ((m_j1 + b_j : ℝ) + 1) ^ hD.β := by
          have h1 := hD.density_lp_le m_j hm_j_ND
          have hmono : ((m_j : ℝ) + 1) ^ hD.β ≤ ((m_j1 + b_j : ℝ) + 1) ^ hD.β := by
            refine Real.rpow_le_rpow (by positivity) ?_ hD.β_nonneg
            have : (m_j : ℝ) ≤ ((m_j1 + b_j : ℕ) : ℝ) := by exact_mod_cast hmj_le
            rw [Nat.cast_add] at this; linarith
          exact h1.trans (mul_le_mul_of_nonneg_left hmono hD.B_nonneg)
        linarith
      have hh_mean : ringMeanQ q (m_j1 + b_j) (fun r => |h_N r|) ≤
          (C1_q q lam)⁻¹ * (hM.C / (m_j : ℝ) ^ A) +
            2 * Real.exp (-c_ρ * (b_j : ℝ) ^ (1 / 5 : ℝ)) := by
        have htri_r : ∀ r : ZMod (q ^ (m_j1 + b_j)),
            |h_N r| ≤ (D_qN r - T_block r) + |D_qN r - D_m (projZMod q (m_j1 + b_j) m_j hmj_le r)| := by
          intro r
          have hle_r : T_block r ≤ D_qN r :=
            familyTransportZMod_le_ringDensityQ hodd (by omega) hρ0 hρ1
              (balancedBlockQ ρ b_j) b_j m_j1 (fun _ h => balancedBlockQ_len h) r
          have h1 : |T_block r - D_m (projZMod q (m_j1 + b_j) m_j hmj_le r)| ≤
              |T_block r - D_qN r| + |D_qN r - D_m (projZMod q (m_j1 + b_j) m_j hmj_le r)| :=
            abs_sub_le _ _ _
          have h2 : |T_block r - D_qN r| = D_qN r - T_block r := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          dsimp only [h_N]; linarith
        have hsum_le : ringMeanQ q (m_j1 + b_j) (fun r => |h_N r|) ≤
            ringMeanQ q (m_j1 + b_j) (fun r => D_qN r - T_block r) +
              ringMeanQ q (m_j1 + b_j) (fun r => |D_qN r - D_m (projZMod q (m_j1 + b_j) m_j hmj_le r)|) := by
          rw [← ringMeanQ_add]
          unfold ringMeanQ
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => htri_r r) (by positivity)
        have hrej_mean : ringMeanQ q (m_j1 + b_j) (fun r => D_qN r - T_block r) =
            1 - ∑ v ∈ balancedBlockQ ρ b_j, wordProbQ ρ v := by
          rw [ringMeanQ_sub,
            ringMeanQ_ringDensityQ hodd (by omega) hρ0 hρ1 (m_j1 + b_j),
            ringMeanQ_familyTransportZMod hodd (by omega) ρ (balancedBlockQ ρ b_j) b_j m_j1
              (fun _ h => balancedBlockQ_len h) D_m1,
            ringMeanQ_ringDensityQ hodd (by omega) hρ0 hρ1 m_j1, mul_one]
        have hrej_bound : ringMeanQ q (m_j1 + b_j) (fun r => D_qN r - T_block r) ≤
            2 * Real.exp (-c_ρ * (b_j : ℝ) ^ (1 / 5 : ℝ)) := by
          rw [hrej_mean]; exact hch j
        have hosc_eq := ringMeanQ_abs_diff_eq hq hq5 hW hm_j hmj_le hlam
        have hosc_bound : ringMeanQ q (m_j1 + b_j)
            (fun r => |D_qN r - D_m (projZMod q (m_j1 + b_j) m_j hmj_le r)|) ≤
            (C1_q q lam)⁻¹ * (hM.C / (m_j : ℝ) ^ A) := by
          rw [hosc_eq]
          exact mul_le_mul_of_nonneg_left (hM.osc_le m_j (m_j1 + b_j) hm_j hmj_le)
            (inv_nonneg.mpr hC1.le)
        linarith
      have hmean_nn : 0 ≤ ringMeanQ q (m_j1 + b_j) (fun r => |h_N r|) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      have hpow_mean : (ringMeanQ q (m_j1 + b_j) (fun r => |h_N r|)) ^ (1 - θ) ≤
          ((C1_q q lam)⁻¹ * (hM.C / (m_j : ℝ) ^ A) +
            2 * Real.exp (-c_ρ * (b_j : ℝ) ^ (1 / 5 : ℝ))) ^ (1 - θ) :=
        Real.rpow_le_rpow hmean_nn hh_mean h1θ_pos.le
      have hpow_s : (ringLpNorm q (m_j1 + b_j) s h_N) ^ θ ≤
          (2 * hD.B * ((m_j1 + b_j : ℝ) + 1) ^ hD.β) ^ θ :=
        Real.rpow_le_rpow (ringLpNorm_nonneg s h_N) hnorm_s hθ_pos.le
      have hcomb1 :
          ringLpNorm q (m_j1 + b_j) p
              (familyKernelMassZMod q ρ (selectedPrefixesQ ρ S b₀ j) d_j (m_j1 + b_j) y_top) *
            (ringMeanQ q (m_j1 + b_j) (fun r => |h_N r|)) ^ (1 - θ) *
            (ringLpNorm q (m_j1 + b_j) s h_N) ^ θ ≤
          (hK.C * ((d_j : ℝ) + 1) ^ hK.κ) *
            (2 * hD.B * ((m_j1 + b_j : ℝ) + 1) ^ hD.β) ^ θ *
            ((C1_q q lam)⁻¹ * (hM.C / (m_j : ℝ) ^ A) +
              2 * Real.exp (-c_ρ * (b_j : ℝ) ^ (1 / 5 : ℝ))) ^ (1 - θ) := by
        have h12 := mul_le_mul hkern hpow_mean
          (Real.rpow_nonneg hmean_nn _)
          (mul_nonneg hK.C_nonneg (Real.rpow_nonneg (by positivity) _))
        have h123 := mul_le_mul h12 hpow_s
          (Real.rpow_nonneg (ringLpNorm_nonneg s h_N) _)
          (mul_nonneg (mul_nonneg hK.C_nonneg (Real.rpow_nonneg (by positivity) _))
            (Real.rpow_nonneg (add_nonneg (mul_nonneg (inv_nonneg.mpr hC1.le)
              (div_nonneg hM.C_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (by positivity)) _))
        linarith
      refine (mul_le_mul_of_nonneg_left (htrans.trans hcomb1) (by positivity)).trans_eq ?_
      dsimp only [stepBoundN, j, d_j, b_j, m_j, m_j1]
      ring
  }⟩

/-- **Combined `H020` Master Bridge (`tendsto_lambdaK_q_of_fourier_tailLp_densityLp_and_sparseKernelLp`):**
Combines Pillars `T2-Lp` and `S3-Lp`: for every non-Wieferich odd prime `q ≥ 5`, if at every
supercritical tilt `λ ∈ (1, λ_crit(q))`:
1. `BiasedQuasipolyFourierDecayQ` + `TailCollisionLpQ` hold at some `p_tail ∈ (1, 2]` with
   `c_tail < 2 * (p_tail - 1) * c_F` (bypassing `q = 5`'s divergent `α_2(5) > 1` in Ladrillo 1), and
2. `SparseWordKernelLpQ` (at exponent `p_ker > 1`) + `DensityLpQ` (at exponent `s_den > 1`, e.g.
   `s_den ∈ (1, 1.53)` for `q = 5` and `p_ker > s_den / (s_den - 1)`) hold with strict Hölder
   slack `p_ker⁻¹ + s_den⁻¹ < 1`,
then `lambdaK_q q k → lamCrit q` unconditionally! -/
theorem tendsto_lambdaK_q_of_fourier_tailLp_densityLp_and_sparseKernelLp
    {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (h_fourier_tail : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      ∃ (θ C p_tail : ℝ) (hF : BiasedQuasipolyFourierDecayQ q (1 - lam⁻¹))
        (hT : TailCollisionLpQ q (1 - lam⁻¹) θ C p_tail),
        Real.log (q : ℝ) / geomEntropy (1 - lam⁻¹) < θ ∧ θ < 1 ∧ 0 < C ∧
        1 < p_tail ∧ p_tail ≤ 2 ∧ hT.c_tail < 2 * (p_tail - 1) * hF.c_F)
    (h_kernel_density : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      ∃ (S : ℕ) (p_ker s_den : ℝ), 4 ≤ S ∧ 1 < p_ker ∧ 1 < s_den ∧ p_ker⁻¹ + s_den⁻¹ < 1 ∧
        Nonempty (DensityLpQ q lam s_den) ∧
        ∀ b₀ : ℕ, 4 * S ≤ b₀ → Nonempty (SparseWordKernelLpQ q lam S b₀ p_ker)) :
    Tendsto (fun k : ℕ => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      atTop (nhds (lamCrit (q : ℝ))) := by
  refine tendsto_lambdaK_q_of_coreWitnessQ hq hq5 hW ?_
  intro lam hlam
  have hρ0 : 0 < 1 - lam⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam.1)
  have hρ1 : 1 - lam⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam.1))
  rcases h_fourier_tail lam hlam with ⟨θ_bal, C_bal, p_tail, hF, hT, hθ_lo, hθ_hi, hC_bal, hp_t1, hp_t2, h_couple⟩
  rcases h_kernel_density lam hlam with ⟨S, p_ker, s_den, hS, hp_k1, hs_d1, hslack, ⟨hD⟩, hK_all⟩
  rcases exists_schedule_prefixProb_ge_half hρ0 hρ1 hS with ⟨b₀, c_ρ, hb₀, hc, hch, hprob⟩
  rcases hK_all b₀ hb₀ with ⟨hK⟩
  have hθ_bal0 : 0 < θ_bal := lt_trans (supercritical_theta_nonempty hq5 hlam).1 hθ_lo
  set θ_int : ℝ := p_ker⁻¹ / (1 - s_den⁻¹)
  have h1s_pos : 0 < 1 - s_den⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hs_d1)
  have hθ_int_lt1 : θ_int < 1 := (div_lt_one h1s_pos).mpr (by linarith)
  have h1θ_pos : 0 < 1 - θ_int := sub_pos.mpr hθ_int_lt1
  set A : ℝ := (hK.κ + hD.β * θ_int) / (1 - θ_int) + 1
  have hA : hK.κ + hD.β * θ_int < (1 - θ_int) * A := by
    have : (1 - θ_int) * A = hK.κ + hD.β * θ_int + (1 - θ_int) := by
      dsimp only [A]; field_simp [h1θ_pos.ne']
    linarith
  rcases l1MixingQ_of_fourierDecay_and_tailCollisionLpQ hq hq5 hW hlam.1 hθ_bal0 hθ_hi hC_bal
      hp_t1 hp_t2 hF hT h_couple A with ⟨hM⟩
  exact coreWitnessQ_of_sparseWordKernelLpQ_densityLp_and_l1MixingQ hq hq5 hW hlam.1
    hp_k1 hs_d1 hslack hS hb₀ hc hch hprob hK hD hA hM

end CollatzAnalytic
