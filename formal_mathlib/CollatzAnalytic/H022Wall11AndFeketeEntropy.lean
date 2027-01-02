module

public import CollatzAnalytic.H014ZAdicCore
public import CollatzAnalytic.H018EntropicPhaseAndDarkBand
public import CollatzAnalytic.H018SparseWordKernelAndCoreWitness
public import CollatzAnalytic.H021ExactFrontierAndColdPoints
public import CollatzAnalytic.H021LogFiberKLDeficit
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Subadditive
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

/-!
# H022: Wall #11 (`W11-a`/`W11-b`), Exact Multi-Scale Fekete Entropy Subadditivity, and Cofinal Convergence Bridges (`q ≥ 5`)

This compact capstone module closes the remaining analytic cracks of the `H014`–`H021` `q ≥ 5`
generalized Krasikov–Lagarias research arc (`0` holes, standard Lean foundations only, `0` warnings):

1. **Section 1 — Exact Multi-Scale Fekete Subadditivity of `ringKL` (`D_{k+m} ≤ D_k + D_m`):**
   Constructs the exact finite affine carry-scaling pushforward law `wordLaw` on
   `ZMod (q ^ (k + m)) × (ZMod (q ^ k))ˣ` matching `piFinTilted q ρ (k + m)` under the `a + 1 ≥ 1`
   Syracuse step law, proves finite Shannon entropy concavity `shannonEntropyFin_convex_comb_ge`,
   establishes exact superadditivity `H(π_k) + H(π_m) ≤ H(π_{k+m})` and exact subadditivity
   `ringKL q (k + m) ρ ≤ ringKL q k ρ + ringKL q m ρ` with nonnegative mixing deficit
   `mixingDeficit q ρ k m := ringKL q k ρ + ringKL q m ρ - ringKL q (k + m) ρ ≥ 0`, proves
   unconditional existence of the Fekete entropy-deficit rate `lim_n ringKL q n ρ / n`, and
   derives the exact dyadic doubling identity `D_{2k} - D_k = D_k - Δ_mix(k, k) = ∑_{j<k} δ_{k+j}`.

2. **Section 2 — Wall #11-b (`W11-b`: Log-Fiber Barrier #68 & Zero-Wrapping Obstruction):**
   Proves the exact closed-form discrete Fourier transform `foldedGeomDFT_eq` for `foldedGeomProb`
   on `Fin (q^n)` (with exact cancellation of `1 - θ^{q^n}`), the exact Fourier damping gap
   `1 - ‖ĝ_n(ξ)‖^2 = 4θ sin^2(πξ/q^n) / ((1-θ)^2 + 4θ sin^2(πξ/q^n))`, and its exponential
   collapse `1 - ‖ĝ_n(1)‖^2 ≤ (4π^2 θ / (1-θ)^2) q^{-2n} → 0`. Proves the 3-line pure-real
   cyclic inversion identity `(h * g_k)(z) - θ(h * g_k)(z+1) = (1-θ) h(z)`, deduces strict
   positivity `0 < δ_k` for ALL `k ≥ 1`, proves the zero-wrapping marginal identity
   `∑_{j<q^{n-k}} foldedGeomProb q n ρ (r + j q^k) = foldedGeomProb q k ρ r`, and shows that the
   exact `q^k`-periodic lift `periodicLiftDist q n k ρ` produces single-step `M1` deficit equal
   identically to `δ_k > 0` for all `n ≥ k ≥ 1`, obstructing every single-step or fixed-depth
   `mod q^k` proof of `δ_n → 0`.

3. **Section 3 — Wall #11-a (`W11-a`: `L1MixingQ` & Bounded `ringKL` Both Force `π_∞ ≪ μ_q`):**
   Proves that any `L^1(μ_q)`-Cauchy sequence of cylinder densities `ringDensityZAdic q ρ n`
   forces `piInfTilted q ρ = (haarZAdic q).withDensity f` (`piInfTilted q ρ ≪ haarZAdic q`),
   hence BOTH `L1MixingQ` (for any `A > 0`) and bounded `ringKL` (`∀ n, ringKL q n ρ ≤ D_inf`,
   via `pinsker_fin` + `L^1` completeness + Fatou's lemma giving `f log^+ f ∈ L^1(μ_q)`) require
   unconditional absolute continuity (`E4`) at every fixed parameter `λ`. Also formalizes the
   sharpened Kakutani–Hellinger counterexample (`a_∞ = 1/2 > 0`, `TV = 1/4`, yet `a_m - a_n → 0`).

4. **Section 4 — Cofinal-Sequence Strengthening of `H017`–`H021` Master Bridges:**
   Weakens the global `∀ λ ∈ (1, λ_crit(q))` quantifier in `H017`, `H018`, and `H021` to a
   cofinal sequence `lamSeq j ↑ λ_crit(q)` inside `(1, λ_crit(q))` (`CoreWitnessQ`,
   `SparseWordKernelQ + L1MixingQ`, and `SparseWordKernelQ + M1`).
-/

namespace CollatzAnalytic

open MeasureTheory ProbabilityTheory Finset BigOperators ZAdic
open scoped ENNReal

/-! ## Section 1 — Exact Multi-Scale Fekete Subadditivity of `ringKL` & Mixing Deficit -/

/-- The unit `2 ∈ (ZMod (q ^ k))ˣ` for odd `q`. -/
noncomputable def twoUnitPow {q : ℕ} (hq : Odd q) (k : ℕ) : (ZMod (q ^ k))ˣ :=
  (ZAdic.isUnit_two_zmod hq k).unit

/-- The inverse unit `2⁻¹ ∈ (ZMod (q ^ k))ˣ` for odd `q`. -/
noncomputable def inv2UnitPow {q : ℕ} (hq : Odd q) (k : ℕ) : (ZMod (q ^ k))ˣ :=
  (twoUnitPow hq k)⁻¹

lemma twoUnitPow_val {q : ℕ} (hq : Odd q) (k : ℕ) :
    ((twoUnitPow hq k : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) = 2 :=
  (ZAdic.isUnit_two_zmod hq k).unit_spec

lemma inv2UnitPow_mul_two {q : ℕ} (hq : Odd q) (k : ℕ) :
    ((inv2UnitPow hq k : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * 2 = 1 := by
  rw [← twoUnitPow_val hq k, inv2UnitPow, ← Units.val_mul, inv_mul_cancel, Units.val_one]

lemma inv2UnitPow_val_eq_inv2Mod {q : ℕ} (hq : Odd q) (k : ℕ) :
    ((inv2UnitPow hq k : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) = inv2Mod q k := by
  have h1 : (2 : ZMod (q ^ k)) * ((inv2UnitPow hq k : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) = 1 := by
    rw [mul_comm]; exact inv2UnitPow_mul_two hq k
  have h2 : (2 : ZMod (q ^ k)) * inv2Mod q k = 1 := ZAdic.two_mul_inv2Mod hq k
  calc
    ((inv2UnitPow hq k : (ZMod (q ^ k))ˣ) : ZMod (q ^ k))
      = 1 * ((inv2UnitPow hq k : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) := (one_mul _).symm
    _ = (inv2Mod q k * 2) * ((inv2UnitPow hq k : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) := by
          rw [mul_comm (inv2Mod q k) 2, h2]
    _ = inv2Mod q k * ((2 : ZMod (q ^ k)) * ((inv2UnitPow hq k : (ZMod (q ^ k))ˣ) : ZMod (q ^ k))) := by
          ring
    _ = inv2Mod q k := by rw [h1, mul_one]

/-- Exact finite affine word law on `ZMod (q ^ (k + m)) × (ZMod (q ^ k))ˣ` tracking the `m`-step
accumulated offset `B_m mod q^{k+m}` and multiplicative scaling `2^{-S_m} mod q^k`. -/
noncomputable def wordLaw {q : ℕ} (hq : Odd q) (ρ : ℝ) (k : ℕ) :
    (m : ℕ) → ZMod (q ^ (k + m)) × (ZMod (q ^ k))ˣ → ℝ
  | 0, p => if p = (0, 1) then 1 else 0
  | m + 1, p =>
      ∑' a : ℕ, ρ * (1 - ρ) ^ a *
        Option.elim' 0
          (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
          (stepZMod q (k + m) a p.1)

lemma wordLaw_nonneg_and_le_one {q : ℕ} (hq : Odd q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (k : ℕ) : ∀ (m : ℕ) (p : ZMod (q ^ (k + m)) × (ZMod (q ^ k))ˣ),
    0 ≤ wordLaw hq ρ k m p ∧ wordLaw hq ρ k m p ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro p
    unfold wordLaw
    split_ifs <;> constructor <;> norm_num
  | succ m ih =>
    intro p
    unfold wordLaw
    have h1ρ : 0 < 1 - ρ := by linarith
    have hg : Summable (fun a : ℕ => ρ * (1 - ρ) ^ a) :=
      (summable_geometric_of_lt_one h1ρ.le (by linarith)).mul_left ρ
    have hg_sum : (∑' a : ℕ, ρ * (1 - ρ) ^ a) = 1 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one h1ρ.le (by linarith)]
      have hsub : 1 - (1 - ρ) = ρ := by ring
      rw [hsub]
      field_simp [hρ0.ne']
    have hterm_nn : ∀ a : ℕ, 0 ≤ ρ * (1 - ρ) ^ a *
        Option.elim' 0 (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
          (stepZMod q (k + m) a p.1) := by
      intro a
      refine mul_nonneg (mul_nonneg hρ0.le (pow_nonneg h1ρ.le a)) ?_
      cases stepZMod q (k + m) a p.1 with
      | none => exact le_rfl
      | some b => exact (ih (b, _)).1
    have hterm_le : ∀ a : ℕ, ρ * (1 - ρ) ^ a *
        Option.elim' 0 (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
          (stepZMod q (k + m) a p.1) ≤ ρ * (1 - ρ) ^ a := by
      intro a
      calc
        ρ * (1 - ρ) ^ a *
            Option.elim' 0 (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
              (stepZMod q (k + m) a p.1)
          ≤ ρ * (1 - ρ) ^ a * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hρ0.le (pow_nonneg h1ρ.le a))
              cases stepZMod q (k + m) a p.1 with
              | none => norm_num
              | some b => exact (ih (b, _)).2
        _ = ρ * (1 - ρ) ^ a := mul_one _
    have hsumm : Summable (fun a : ℕ => ρ * (1 - ρ) ^ a *
        Option.elim' 0 (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
          (stepZMod q (k + m) a p.1)) :=
      hg.of_nonneg_of_le hterm_nn hterm_le
    exact ⟨tsum_nonneg hterm_nn, (hsumm.tsum_le_tsum hterm_le hg).trans hg_sum.le⟩

lemma wordLaw_summable_step {q : ℕ} (hq : Odd q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (k m : ℕ) (p : ZMod (q ^ (k + (m + 1))) × (ZMod (q ^ k))ˣ) :
    Summable (fun a : ℕ => ρ * (1 - ρ) ^ a *
      Option.elim' 0 (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
        (stepZMod q (k + m) a p.1)) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hg : Summable (fun a : ℕ => ρ * (1 - ρ) ^ a) :=
    (summable_geometric_of_lt_one h1ρ.le (by linarith)).mul_left ρ
  refine hg.of_nonneg_of_le (fun a => ?_) (fun a => ?_)
  · refine mul_nonneg (mul_nonneg hρ0.le (pow_nonneg h1ρ.le a)) ?_
    cases stepZMod q (k + m) a p.1 with
    | none => exact le_rfl
    | some b => exact (wordLaw_nonneg_and_le_one hq hρ0 hρ1 k m (b, _)).1
  · calc
      ρ * (1 - ρ) ^ a *
          Option.elim' 0 (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
            (stepZMod q (k + m) a p.1)
        ≤ ρ * (1 - ρ) ^ a * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hρ0.le (pow_nonneg h1ρ.le a))
            cases stepZMod q (k + m) a p.1 with
            | none => norm_num
            | some b => exact (wordLaw_nonneg_and_le_one hq hρ0 hρ1 k m (b, _)).2
      _ = ρ * (1 - ρ) ^ a := mul_one _

/-- Low-digit projection and high-digit carry decomposition of `ZMod (q ^ (k + m))`. -/
def highCarryMod (q k m : ℕ) (y : ZMod (q ^ (k + m))) : ZMod (q ^ k) :=
  ((y.val / q ^ m : ℕ) : ZMod (q ^ k))

/-- Recombine low `m` digits `r : ZMod (q ^ m)` and high `k` digits `v : ZMod (q ^ k)` into
`ZMod (q ^ (k + m))`. -/
def combineDigits (q k m : ℕ) (r : ZMod (q ^ m)) (v : ZMod (q ^ k)) : ZMod (q ^ (k + m)) :=
  ((r.val + q ^ m * v.val : ℕ) : ZMod (q ^ (k + m)))

lemma combineDigits_val {q : ℕ} [NeZero q] (hq : 1 ≤ q) (k m : ℕ)
    (r : ZMod (q ^ m)) (v : ZMod (q ^ k)) :
    (combineDigits q k m r v).val = r.val + q ^ m * v.val := by
  have : NeZero (q ^ (k + m)) := ⟨pow_ne_zero _ (by omega)⟩
  have : NeZero (q ^ m) := ⟨pow_ne_zero _ (by omega)⟩
  have : NeZero (q ^ k) := ⟨pow_ne_zero _ (by omega)⟩
  have hlt : r.val + q ^ m * v.val < q ^ (k + m) := by
    have h1 := Nat.add_lt_add_right r.val_lt (q ^ m * v.val)
    have h2 : q ^ m * (v.val + 1) ≤ q ^ m * q ^ k := Nat.mul_le_mul_left _ v.val_lt
    have h3 : q ^ m * q ^ k = q ^ (k + m) := by rw [← pow_add, Nat.add_comm]
    linarith
  unfold combineDigits
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

lemma projZMod_combineDigits {q : ℕ} [NeZero q] (hq : 1 ≤ q) (k m : ℕ)
    (r : ZMod (q ^ m)) (v : ZMod (q ^ k)) :
    projZMod q (k + m) m (Nat.le_add_left m k) (combineDigits q k m r v) = r := by
  have : NeZero (q ^ m) := ⟨pow_ne_zero _ (by omega)⟩
  unfold projZMod combineDigits
  rw [map_natCast]
  apply ZMod.val_injective
  rw [ZMod.val_natCast, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.val_lt]

lemma highCarryMod_combineDigits {q : ℕ} [NeZero q] (hq : 1 ≤ q) (k m : ℕ)
    (r : ZMod (q ^ m)) (v : ZMod (q ^ k)) :
    highCarryMod q k m (combineDigits q k m r v) = v := by
  have : NeZero (q ^ m) := ⟨pow_ne_zero _ (by omega)⟩
  have : NeZero (q ^ k) := ⟨pow_ne_zero _ (by omega)⟩
  unfold highCarryMod
  rw [combineDigits_val hq k m r v, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
    Nat.div_eq_of_lt r.val_lt, zero_add]
  exact ZMod.natCast_zmod_val v

lemma combineDigits_proj_highCarry {q : ℕ} [NeZero q] (hq : 1 ≤ q) (k m : ℕ)
    (y : ZMod (q ^ (k + m))) :
    combineDigits q k m (projZMod q (k + m) m (Nat.le_add_left m k) y) (highCarryMod q k m y) = y := by
  have : NeZero (q ^ (k + m)) := ⟨pow_ne_zero _ (by omega)⟩
  have : NeZero (q ^ m) := ⟨pow_ne_zero _ (by omega)⟩
  have : NeZero (q ^ k) := ⟨pow_ne_zero _ (by omega)⟩
  have hmod : (projZMod q (k + m) m (Nat.le_add_left m k) y).val = y.val % q ^ m := by
    unfold projZMod
    have hcast : ZMod.castHom (pow_dvd_pow q (Nat.le_add_left m k)) (ZMod (q ^ m)) y =
        (y.val : ZMod (q ^ m)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      rw [map_natCast]
    rw [hcast, ZMod.val_natCast]
  have hdiv : (highCarryMod q k m y).val = y.val / q ^ m := by
    unfold highCarryMod
    have hlt : y.val / q ^ m < q ^ k := by
      have hy : y.val < q ^ k * q ^ m := by rw [← pow_add]; exact y.val_lt
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  apply ZMod.val_injective
  rw [combineDigits_val hq k m, hmod, hdiv, Nat.mod_add_div]

/-- Exact bijection `ZMod (q ^ m) × ZMod (q ^ k) ≃ ZMod (q ^ (k + m))`. -/
def digitSplitEquiv {q : ℕ} [NeZero q] (hq : 1 ≤ q) (k m : ℕ) :
    ZMod (q ^ m) × ZMod (q ^ k) ≃ ZMod (q ^ (k + m)) where
  toFun p := combineDigits q k m p.1 p.2
  invFun y := (projZMod q (k + m) m (Nat.le_add_left m k) y, highCarryMod q k m y)
  left_inv p := Prod.ext (projZMod_combineDigits hq k m p.1 p.2) (highCarryMod_combineDigits hq k m p.1 p.2)
  right_inv y := combineDigits_proj_highCarry hq k m y

/-- Affine carry-shift formula in `ZMod (q ^ (k + m))`: shifting `b` by `q^m * z` preserves
`projZMod` and shifts `highCarryMod` by `z`. -/
lemma combineDigits_add_high {q : ℕ} [NeZero q] (hq : 1 ≤ q) (k m : ℕ)
    (b : ZMod (q ^ (k + m))) (z : ZMod (q ^ k)) :
    b + ((q ^ m : ℕ) : ZMod (q ^ (k + m))) * ((z.val : ℕ) : ZMod (q ^ (k + m))) =
      combineDigits q k m (projZMod q (k + m) m (Nat.le_add_left m k) b) (highCarryMod q k m b + z) := by
  have : NeZero (q ^ (k + m)) := ⟨pow_ne_zero _ (by omega)⟩
  have : NeZero (q ^ m) := ⟨pow_ne_zero _ (by omega)⟩
  have : NeZero (q ^ k) := ⟨pow_ne_zero _ (by omega)⟩
  set r := projZMod q (k + m) m (Nat.le_add_left m k) b
  set c := highCarryMod q k m b
  have hb : b = combineDigits q k m r c := (combineDigits_proj_highCarry hq k m b).symm
  rw [hb]
  unfold combineDigits
  have hcz : ((c + z).val : ℕ) ≡ c.val + z.val [MOD q ^ k] := by
    have hv : ((c + z).val : ZMod (q ^ k)) = ((c.val + z.val : ℕ) : ZMod (q ^ k)) := by
      simp
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hv
  have hmul : q ^ m * (c + z).val ≡ q ^ m * (c.val + z.val) [MOD q ^ (k + m)] := by
    have hpow : q ^ (k + m) = q ^ m * q ^ k := by rw [← pow_add, Nat.add_comm]
    rw [hpow]
    exact hcz.mul_left' (q ^ m)
  have hadd : r.val + q ^ m * (c + z).val ≡ r.val + q ^ m * (c.val + z.val) [MOD q ^ (k + m)] :=
    hmul.add_left r.val
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hadd
  push_cast at hcast ⊢
  rw [hcast]
  ring

/-- Action of `invStepZMod` on an affine shift `b + q^m * z`: commutes with shifting `b` and
scales `z` by `inv2UnitPow^{a+1} mod q^k`. -/
lemma invStepZMod_add_high {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) (k m a : ℕ)
    (b : ZMod (q ^ (k + m))) (z : ZMod (q ^ k)) :
    invStepZMod q (k + m) a
        (b + ((q ^ m : ℕ) : ZMod (q ^ (k + m))) * ((z.val : ℕ) : ZMod (q ^ (k + m)))) =
      invStepZMod q (k + m) a b +
        ((q ^ (m + 1) : ℕ) : ZMod (q ^ (k + (m + 1)))) *
          ((((inv2UnitPow hq k ^ (a + 1) : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * z).val : ZMod (q ^ (k + (m + 1)))) := by
  have : NeZero (q ^ (k + m)) := ⟨pow_ne_zero _ (by omega)⟩
  have : NeZero (q ^ (k + (m + 1))) := ⟨pow_ne_zero _ (by omega)⟩
  have : NeZero (q ^ k) := ⟨pow_ne_zero _ (by omega)⟩
  set N1 := k + (m + 1)
  have hN1 : N1 = k + m + 1 := by omega
  have h2_inv : ((2 : ZMod (q ^ (k + m + 1))) ^ (a + 1)) * (inv2Mod q (k + m + 1) ^ (a + 1)) = 1 := by
    rw [← mul_pow, ZAdic.two_mul_inv2Mod hq (k + m + 1), one_pow]
  -- Prove equality by multiplying both sides by `2^(a+1)` in `ZMod (q ^ (k + m + 1))`.
  have hmul2 : (2 : ZMod (q ^ (k + m + 1))) ^ (a + 1) *
      invStepZMod q (k + m) a
        (b + ((q ^ m : ℕ) : ZMod (q ^ (k + m))) * ((z.val : ℕ) : ZMod (q ^ (k + m)))) =
      (2 : ZMod (q ^ (k + m + 1))) ^ (a + 1) *
      (invStepZMod q (k + m) a b +
        ((q ^ (m + 1) : ℕ) : ZMod (q ^ (k + m + 1))) *
          ((((inv2UnitPow hq k ^ (a + 1) : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * z).val : ZMod (q ^ (k + m + 1)))) := by
    unfold invStepZMod
    rw [← mul_assoc, h2_inv, one_mul, mul_add, ← mul_assoc, h2_inv, one_mul]
    -- Show `q * (b + q^m * z.val).val ≡ q * b.val + q^{m+1} * z.val (mod q^{k+m+1})`.
    have hq_lhs : (q : ZMod (q ^ (k + m + 1))) *
        ((b + ((q ^ m : ℕ) : ZMod (q ^ (k + m))) * ((z.val : ℕ) : ZMod (q ^ (k + m)))).val :
          ZMod (q ^ (k + m + 1))) =
        (q : ZMod (q ^ (k + m + 1))) * (b.val : ZMod (q ^ (k + m + 1))) +
          ((q ^ (m + 1) : ℕ) : ZMod (q ^ (k + m + 1))) * (z.val : ZMod (q ^ (k + m + 1))) := by
      have hmod : (b + ((q ^ m : ℕ) : ZMod (q ^ (k + m))) * ((z.val : ℕ) : ZMod (q ^ (k + m)))).val ≡
          b.val + q ^ m * z.val [MOD q ^ (k + m)] := by
        have hv : ((b + ((q ^ m : ℕ) : ZMod (q ^ (k + m))) * ((z.val : ℕ) : ZMod (q ^ (k + m)))).val :
            ZMod (q ^ (k + m))) = ((b.val + q ^ m * z.val : ℕ) : ZMod (q ^ (k + m))) := by
          simp
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hv
      have hqmul := hmod.mul_left' q
      have hpow : q * q ^ (k + m) = q ^ (k + m + 1) := by rw [pow_succ']
      rw [hpow] at hqmul
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hqmul
      push_cast at hcast ⊢
      rw [hcast, pow_succ']
      ring
    -- Show `2^{a+1} * q^{m+1} * (inv2^{a+1} * z).val ≡ q^{m+1} * z.val (mod q^{k+m+1})`.
    have hq_rhs : (2 : ZMod (q ^ (k + m + 1))) ^ (a + 1) *
        (((q ^ (m + 1) : ℕ) : ZMod (q ^ (k + m + 1))) *
          ((((inv2UnitPow hq k ^ (a + 1) : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * z).val :
            ZMod (q ^ (k + m + 1)))) =
        ((q ^ (m + 1) : ℕ) : ZMod (q ^ (k + m + 1))) * (z.val : ZMod (q ^ (k + m + 1))) := by
      have hmod : 2 ^ (a + 1) * (((inv2UnitPow hq k ^ (a + 1) : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * z).val ≡
          z.val [MOD q ^ k] := by
        have hv : ((2 ^ (a + 1) * (((inv2UnitPow hq k ^ (a + 1) : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * z).val : ℕ) :
            ZMod (q ^ k)) = (z.val : ZMod (q ^ k)) := by
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← mul_assoc, ← mul_pow,
            mul_comm (2 : ZMod (q ^ k)), inv2UnitPow_mul_two hq k, one_pow, one_mul]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hv
      have hqmul := hmod.mul_left' (q ^ (m + 1))
      have hpow : q ^ (m + 1) * q ^ k = q ^ (k + m + 1) := by rw [← pow_add]; congr 1; omega
      rw [hpow] at hqmul
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hqmul
      push_cast at hcast ⊢
      calc
        (2 : ZMod (q ^ (k + m + 1))) ^ (a + 1) *
            ((q : ZMod (q ^ (k + m + 1))) ^ (m + 1) *
              ((((inv2UnitPow hq k ^ (a + 1) : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * z).val :
                ZMod (q ^ (k + m + 1))))
          = (q : ZMod (q ^ (k + m + 1))) ^ (m + 1) *
              ((2 : ZMod (q ^ (k + m + 1))) ^ (a + 1) *
                ((((inv2UnitPow hq k ^ (a + 1) : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * z).val :
                  ZMod (q ^ (k + m + 1)))) := by ring
        _ = (q : ZMod (q ^ (k + m + 1))) ^ (m + 1) * (z.val : ZMod (q ^ (k + m + 1))) := hcast
    push_cast at hq_lhs hq_rhs ⊢
    rw [hq_lhs, hq_rhs]
    ring
  -- Cancel the unit `2^(a+1)` on both sides.
  have hcancel := congrArg (fun t => inv2Mod q (k + m + 1) ^ (a + 1) * t) hmul2
  rw [← mul_assoc, ← mul_assoc, mul_comm (inv2Mod q (k + m + 1) ^ (a + 1)), h2_inv, one_mul, one_mul] at hcancel
  exact hcancel

/-- Helper to swap a finite sum and a `tsum` without triggering kernel `whnf` blow-up. -/
private lemma sum_tsum_eq_tsum_sum {α : Type*} (s : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ a ∈ s, Summable (f a)) :
    ∑ a ∈ s, ∑' n : ℕ, f a n = ∑' n : ℕ, ∑ a ∈ s, f a n :=
  (Summable.tsum_finsetSum hf).symm

/-- Low-digit marginal of `wordLaw`: summing `wordLaw q ρ k m` over all `(b, u)` projecting to
`r : ZMod (q ^ m)` reproduces `piFinTilted q ρ m r` identically. -/
theorem sum_wordLaw_proj {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∀ (m : ℕ) (r : ZMod (q ^ m)),
      ∑ p ∈ Finset.univ.filter (fun p : ZMod (q ^ (k + m)) × (ZMod (q ^ k))ˣ =>
        projZMod q (k + m) m (Nat.le_add_left m k) p.1 = r), wordLaw hq ρ k m p =
      piFinTilted q ρ m r := by
  intro m
  induction m with
  | zero =>
    intro r
    have hq0 : q ^ 0 = 1 := pow_zero q
    have hr : r = 0 := by
      apply ZMod.val_injective
      have hlt := r.val_lt
      simp only [ZMod.val_zero]; omega
    subst hr
    rw [piFinTilted_zero q hρ0 hρ1 0]
    have hfilt : Finset.univ.filter (fun p : ZMod (q ^ (k + 0)) × (ZMod (q ^ k))ˣ =>
        projZMod q (k + 0) 0 (Nat.le_add_left 0 k) p.1 = 0) = Finset.univ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      apply ZMod.val_injective
      have hlt := (projZMod q (k + 0) 0 (Nat.le_add_left 0 k) p.1).val_lt
      simp only [ZMod.val_zero]; omega
    rw [hfilt]
    simp [wordLaw]
  | succ m ih =>
    intro r
    have hstep := piFinTilted_one_step_tsum hq hq3 m hρ0 hρ1 r
    rw [← hstep.tsum_eq]
    set S_r := Finset.univ.filter (fun p : ZMod (q ^ (k + (m + 1))) × (ZMod (q ^ k))ˣ =>
      projZMod q (k + (m + 1)) (m + 1) (Nat.le_add_left (m + 1) k) p.1 = r)
    have hsum_tsum :
        ∑ p ∈ S_r, wordLaw hq ρ k (m + 1) p =
        ∑' a : ℕ, ∑ p ∈ S_r,
          ρ * (1 - ρ) ^ a *
            Option.elim' 0
              (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
              (stepZMod q (k + m) a p.1) := by
      have hw : ∀ p : ZMod (q ^ (k + (m + 1))) × (ZMod (q ^ k))ˣ,
          wordLaw hq ρ k (m + 1) p =
            ∑' a : ℕ, ρ * (1 - ρ) ^ a *
              Option.elim' 0
                (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
                (stepZMod q (k + m) a p.1) := fun _ => rfl
      simp_rw [hw]
      exact sum_tsum_eq_tsum_sum S_r _ (fun p _ => wordLaw_summable_step hq hρ0 hρ1 k m p)
    rw [hsum_tsum]
    congr 1
    ext a
    rw [← Finset.mul_sum]
    congr 1
    cases hst : stepZMod q m a r with
    | none =>
      simp only [Option.elim']
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpr : projZMod q (k + m + 1) (m + 1) (Nat.le_add_left (m + 1) k) p.1 = r :=
        (Finset.mem_filter.mp hp).2
      have hproj := projZMod_stepZMod (q := q) hq3 (n := k + m) (m := m) (Nat.le_add_left m k) a p.1
      rw [hpr, hst] at hproj
      cases hsp : stepZMod q (k + m) a p.1 with
      | none => rfl
      | some b => rw [hsp] at hproj; simp at hproj
    | some r0 =>
      rw [Option.elim'_some, ← ih r0]
      have hsub :
          ∑ p ∈ S_r,
            Option.elim' 0 (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
              (stepZMod q (k + m) a p.1) =
          ∑ p ∈ Finset.univ.filter (fun p : ZMod (q ^ (k + (m + 1))) × (ZMod (q ^ k))ˣ =>
              projZMod q (k + (m + 1)) (m + 1) (Nat.le_add_left (m + 1) k) p.1 = r ∧
              (stepZMod q (k + m) a p.1).isSome),
            Option.elim' 0 (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
              (stepZMod q (k + m) a p.1) := by
        symm
        refine Finset.sum_subset (fun p hp => by
          have := Finset.mem_filter.mp hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2.1⟩) ?_
        intro p hp hnot
        have hpr := (Finset.mem_filter.mp hp).2
        cases hsp : stepZMod q (k + m) a p.1 with
        | none => rfl
        | some b =>
          exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, by simp [hsp]⟩)
      rw [hsub]
      symm
      refine Finset.sum_nbij
        (fun p : ZMod (q ^ (k + m)) × (ZMod (q ^ k))ˣ =>
          (invStepZMod q (k + m) a p.1, inv2UnitPow hq k ^ (a + 1) * p.2))
        ?_ ?_ ?_ ?_
      · intro p hp
        have hpr0 : projZMod q (k + m) m (Nat.le_add_left m k) p.1 = r0 := (Finset.mem_filter.mp hp).2
        have hst_inv : stepZMod q (k + m) a (invStepZMod q (k + m) a p.1) = some p.1 :=
          (stepZMod_eq_some_iff hq hq3 a (invStepZMod q (k + m) a p.1) p.1).mpr rfl
        have hproj := projZMod_stepZMod (q := q) hq3 (n := k + m) (m := m) (Nat.le_add_left m k) a
          (invStepZMod q (k + m) a p.1)
        rw [hst_inv, Option.map_some, hpr0] at hproj
        have hr_eq : projZMod q (k + (m + 1)) (m + 1) (Nat.le_add_left (m + 1) k)
            (invStepZMod q (k + m) a p.1) = r := by
          have h1 := (stepZMod_eq_some_iff hq hq3 a
            (projZMod q (k + (m + 1)) (m + 1) (Nat.le_add_left (m + 1) k) (invStepZMod q (k + m) a p.1)) r0).mp hproj.symm
          have h2 := (stepZMod_eq_some_iff hq hq3 a r r0).mp hst
          exact h1.trans h2.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_eq, by simp [hst_inv]⟩
      · intro p₁ _ p₂ _ heq
        have h1 : invStepZMod q (k + m) a p₁.1 = invStepZMod q (k + m) a p₂.1 := congrArg Prod.fst heq
        have h2 : inv2UnitPow hq k ^ (a + 1) * p₁.2 = inv2UnitPow hq k ^ (a + 1) * p₂.2 := congrArg Prod.snd heq
        have hs1 := (stepZMod_eq_some_iff hq hq3 a (invStepZMod q (k + m) a p₁.1) p₁.1).mpr rfl
        have hs2 := (stepZMod_eq_some_iff hq hq3 a (invStepZMod q (k + m) a p₂.1) p₂.1).mpr rfl
        rw [h1] at hs1
        have hb : p₁.1 = p₂.1 := Option.some.inj (hs1.symm.trans hs2)
        have hu : p₁.2 = p₂.2 := mul_left_cancel h2
        exact Prod.ext hb hu
      · intro p' hp'
        rcases Finset.mem_filter.mp hp' with ⟨_, hpr, hsome⟩
        rcases Option.isSome_iff_exists.mp hsome with ⟨b, hsb⟩
        have hinv_b : invStepZMod q (k + m) a b = p'.1 :=
          ((stepZMod_eq_some_iff hq hq3 a p'.1 b).mp hsb).symm
        have hpr' : projZMod q (k + m + 1) (m + 1) (Nat.le_add_left (m + 1) k) p'.1 = r := hpr
        have hproj := projZMod_stepZMod (q := q) hq3 (n := k + m) (m := m) (Nat.le_add_left m k) a p'.1
        rw [hpr', hst, hsb, Option.map_some] at hproj
        have hbr0 : projZMod q (k + m) m (Nat.le_add_left m k) b = r0 := Option.some.inj hproj
        refine ⟨(b, twoUnitPow hq k ^ (a + 1) * p'.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr0⟩, ?_⟩
        refine Prod.ext hinv_b ?_
        dsimp only
        rw [← mul_assoc, ← mul_pow, inv2UnitPow, inv_mul_cancel, one_pow, one_mul]
      · intro p _
        have hst_inv : stepZMod q (k + m) a (invStepZMod q (k + m) a p.1) = some p.1 :=
          (stepZMod_eq_some_iff hq hq3 a (invStepZMod q (k + m) a p.1) p.1).mpr rfl
        rw [hst_inv]
        simp only [Option.elim']
        congr 1
        refine Prod.ext rfl ?_
        rw [← mul_assoc, ← mul_pow, inv2UnitPow, mul_inv_cancel, one_pow, one_mul]

/-- Exact multi-scale coupling identity: for every `r : ZMod (q ^ m)` and `v : ZMod (q ^ k)`,
`π_{k+m}(r + q^m v)` equals the `wordLaw`-weighted affine average of `π_k(u⁻¹ (v - carry(b)))`
over all `(b, u)` with `projZMod b = r`. -/
theorem piFinTilted_add_eq_wordLaw_avg {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∀ (m : ℕ) (r : ZMod (q ^ m)) (v : ZMod (q ^ k)),
      piFinTilted q ρ (k + m) (combineDigits q k m r v) =
        ∑ p ∈ Finset.univ.filter (fun p : ZMod (q ^ (k + m)) × (ZMod (q ^ k))ˣ =>
            projZMod q (k + m) m (Nat.le_add_left m k) p.1 = r),
          wordLaw hq ρ k m p *
            piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k m p.1)) := by
  intro m
  induction m with
  | zero =>
    intro r v
    have hq0 : q ^ 0 = 1 := pow_zero q
    have hr : r = 0 := by
      apply ZMod.val_injective
      have hlt := r.val_lt
      simp only [ZMod.val_zero]; omega
    subst hr
    have hcomb : combineDigits q k 0 0 v = v := by
      have : NeZero (q ^ k) := ⟨pow_ne_zero _ (by omega)⟩
      unfold combineDigits
      simp only [ZMod.val_zero, pow_zero, one_mul, zero_add, Nat.add_zero]
      exact ZMod.natCast_zmod_val v
    have hfilt : Finset.univ.filter (fun p : ZMod (q ^ (k + 0)) × (ZMod (q ^ k))ˣ =>
        projZMod q (k + 0) 0 (Nat.le_add_left 0 k) p.1 = 0) = Finset.univ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      apply ZMod.val_injective
      have hlt := (projZMod q (k + 0) 0 (Nat.le_add_left 0 k) p.1).val_lt
      simp only [ZMod.val_zero]; omega
    rw [hcomb, hfilt]
    simp [wordLaw, highCarryMod]
  | succ m ih =>
    intro r v
    set y : ZMod (q ^ (k + (m + 1))) := combineDigits q k (m + 1) r v
    have hstep := piFinTilted_one_step_tsum hq hq3 (k + m) hρ0 hρ1 y
    change piFinTilted q ρ (k + m + 1) y = _
    rw [← hstep.tsum_eq]
    set S_r := Finset.univ.filter (fun p : ZMod (q ^ (k + (m + 1))) × (ZMod (q ^ k))ˣ =>
      projZMod q (k + (m + 1)) (m + 1) (Nat.le_add_left (m + 1) k) p.1 = r)
    have hsum_tsum :
        ∑ p ∈ S_r,
          wordLaw hq ρ k (m + 1) p *
            piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k (m + 1) p.1)) =
        ∑' a : ℕ, ∑ p ∈ S_r,
          ρ * (1 - ρ) ^ a *
            (Option.elim' 0
              (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
              (stepZMod q (k + m) a p.1) *
            piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k (m + 1) p.1))) := by
      have hw : ∀ p : ZMod (q ^ (k + (m + 1))) × (ZMod (q ^ k))ˣ,
          wordLaw hq ρ k (m + 1) p =
            ∑' a : ℕ, ρ * (1 - ρ) ^ a *
              Option.elim' 0
                (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
                (stepZMod q (k + m) a p.1) := fun _ => rfl
      simp_rw [hw]
      have hsumm_p : ∀ p : ZMod (q ^ (k + (m + 1))) × (ZMod (q ^ k))ˣ,
          Summable (fun a : ℕ =>
            ρ * (1 - ρ) ^ a *
              (Option.elim' 0 (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
                (stepZMod q (k + m) a p.1) *
              piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k (m + 1) p.1)))) := by
        intro p
        have h := (wordLaw_summable_step hq hρ0 hρ1 k m p).mul_right
          (piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k (m + 1) p.1)))
        simpa [mul_assoc] using h
      have h1 : ∑ p ∈ S_r,
          (∑' a : ℕ, ρ * (1 - ρ) ^ a *
            Option.elim' 0 (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
              (stepZMod q (k + m) a p.1)) *
          piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k (m + 1) p.1)) =
        ∑ p ∈ S_r,
          ∑' a : ℕ, ρ * (1 - ρ) ^ a *
            (Option.elim' 0 (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
              (stepZMod q (k + m) a p.1) *
            piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k (m + 1) p.1))) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← tsum_mul_right]
        congr 1; ext a; ring
      rw [h1]
      exact sum_tsum_eq_tsum_sum S_r _ (fun p _ => hsumm_p p)
    rw [hsum_tsum]
    congr 1
    ext a
    rw [← Finset.mul_sum]
    congr 1
    have hpy : projZMod q (k + m + 1) (m + 1) (Nat.le_add_left (m + 1) k) y = r :=
      projZMod_combineDigits (by omega) k (m + 1) r v
    have hproj_y := projZMod_stepZMod (q := q) hq3 (n := k + m) (m := m) (Nat.le_add_left m k) a y
    rw [hpy] at hproj_y
    cases hst_r : stepZMod q m a r with
    | none =>
      rw [hst_r] at hproj_y
      have hst_y : stepZMod q (k + m) a y = none := by
        cases h : stepZMod q (k + m) a y with
        | none => rfl
        | some w => rw [h] at hproj_y; simp at hproj_y
      rw [hst_y]; simp only [Option.elim']
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpr : projZMod q (k + m + 1) (m + 1) (Nat.le_add_left (m + 1) k) p.1 = r :=
        (Finset.mem_filter.mp hp).2
      have hpj := projZMod_stepZMod (q := q) hq3 (n := k + m) (m := m) (Nat.le_add_left m k) a p.1
      rw [hpr, hst_r] at hpj
      cases hsp : stepZMod q (k + m) a p.1 with
      | none => simp
      | some b => rw [hsp] at hpj; simp at hpj
    | some r0 =>
      rw [hst_r] at hproj_y
      have hst_y_some : ∃ y0 : ZMod (q ^ (k + m)), stepZMod q (k + m) a y = some y0 := by
        cases h : stepZMod q (k + m) a y with
        | none => rw [h] at hproj_y; simp at hproj_y
        | some y0 => exact ⟨y0, rfl⟩
      rcases hst_y_some with ⟨y0, hy0⟩
      rw [hy0] at hproj_y ⊢
      rw [Option.elim'_some]
      have hy0_proj : projZMod q (k + m) m (Nat.le_add_left m k) y0 = r0 := Option.some.inj hproj_y
      set v0 : ZMod (q ^ k) := highCarryMod q k m y0
      have hy0_comb : y0 = combineDigits q k m r0 v0 := by
        rw [← hy0_proj]; exact (combineDigits_proj_highCarry (by omega) k m y0).symm
      rw [hy0_comb, ih r0 v0]
      have hsub :
          ∑ p ∈ S_r,
            Option.elim' 0 (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
              (stepZMod q (k + m) a p.1) *
            piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k (m + 1) p.1)) =
          ∑ p ∈ Finset.univ.filter (fun p : ZMod (q ^ (k + (m + 1))) × (ZMod (q ^ k))ˣ =>
              projZMod q (k + (m + 1)) (m + 1) (Nat.le_add_left (m + 1) k) p.1 = r ∧
              (stepZMod q (k + m) a p.1).isSome),
            Option.elim' 0 (fun b => wordLaw hq ρ k m (b, twoUnitPow hq k ^ (a + 1) * p.2))
              (stepZMod q (k + m) a p.1) *
            piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k (m + 1) p.1)) := by
        symm
        refine Finset.sum_subset (fun p hp => by
          have := Finset.mem_filter.mp hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2.1⟩) ?_
        intro p hp hnot
        have hpr := (Finset.mem_filter.mp hp).2
        cases hsp : stepZMod q (k + m) a p.1 with
        | none => simp
        | some b =>
          exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, by simp [hsp]⟩)
      rw [hsub]
      refine Finset.sum_nbij
        (fun p : ZMod (q ^ (k + m)) × (ZMod (q ^ k))ˣ =>
          (invStepZMod q (k + m) a p.1, inv2UnitPow hq k ^ (a + 1) * p.2))
        ?_ ?_ ?_ ?_
      · intro p hp
        have hpr0 := (Finset.mem_filter.mp hp).2
        have hst_inv : stepZMod q (k + m) a (invStepZMod q (k + m) a p.1) = some p.1 :=
          (stepZMod_eq_some_iff hq hq3 a (invStepZMod q (k + m) a p.1) p.1).mpr rfl
        have hproj := projZMod_stepZMod (q := q) hq3 (n := k + m) (m := m) (Nat.le_add_left m k) a
          (invStepZMod q (k + m) a p.1)
        rw [hst_inv, Option.map_some, hpr0] at hproj
        have hr_eq : projZMod q (k + (m + 1)) (m + 1) (Nat.le_add_left (m + 1) k)
            (invStepZMod q (k + m) a p.1) = r := by
          have h1 := (stepZMod_eq_some_iff hq hq3 a
            (projZMod q (k + (m + 1)) (m + 1) (Nat.le_add_left (m + 1) k) (invStepZMod q (k + m) a p.1)) r0).mp hproj.symm
          have h2 := (stepZMod_eq_some_iff hq hq3 a r r0).mp hst_r
          exact h1.trans h2.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_eq, by simp [hst_inv]⟩
      · intro p₁ _ p₂ _ heq
        have h1 : invStepZMod q (k + m) a p₁.1 = invStepZMod q (k + m) a p₂.1 := congrArg Prod.fst heq
        have h2 : inv2UnitPow hq k ^ (a + 1) * p₁.2 = inv2UnitPow hq k ^ (a + 1) * p₂.2 := congrArg Prod.snd heq
        have hs1 := (stepZMod_eq_some_iff hq hq3 a (invStepZMod q (k + m) a p₁.1) p₁.1).mpr rfl
        have hs2 := (stepZMod_eq_some_iff hq hq3 a (invStepZMod q (k + m) a p₂.1) p₂.1).mpr rfl
        rw [h1] at hs1
        exact Prod.ext (Option.some.inj (hs1.symm.trans hs2)) (mul_left_cancel h2)
      · intro p' hp'
        rcases Finset.mem_filter.mp hp' with ⟨_, hpr, hsome⟩
        rcases Option.isSome_iff_exists.mp hsome with ⟨b, hsb⟩
        have hinv_b := ((stepZMod_eq_some_iff hq hq3 a p'.1 b).mp hsb).symm
        have hpr' : projZMod q (k + m + 1) (m + 1) (Nat.le_add_left (m + 1) k) p'.1 = r := hpr
        have hproj := projZMod_stepZMod (q := q) hq3 (n := k + m) (m := m) (Nat.le_add_left m k) a p'.1
        rw [hpr', hst_r, hsb, Option.map_some] at hproj
        refine ⟨(b, twoUnitPow hq k ^ (a + 1) * p'.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.some.inj hproj⟩,
          Prod.ext hinv_b (by dsimp only; rw [← mul_assoc, ← mul_pow, inv2UnitPow, inv_mul_cancel, one_pow, one_mul])⟩
      · intro p hp
        have hpr0 : projZMod q (k + m) m (Nat.le_add_left m k) p.1 = r0 := (Finset.mem_filter.mp hp).2
        have hst_inv : stepZMod q (k + m) a (invStepZMod q (k + m) a p.1) = some p.1 :=
          (stepZMod_eq_some_iff hq hq3 a (invStepZMod q (k + m) a p.1) p.1).mpr rfl
        rw [hst_inv]
        simp only [Option.elim']
        have hfst : wordLaw hq ρ k m (p.1, twoUnitPow hq k ^ (a + 1) * (inv2UnitPow hq k ^ (a + 1) * p.2)) =
            wordLaw hq ρ k m p := by
          congr 1; refine Prod.ext rfl ?_
          rw [← mul_assoc, ← mul_pow, inv2UnitPow, mul_inv_cancel, one_pow, one_mul]
        rw [hfst]
        congr 1
        -- Key affine matching: `v - highCarryMod(invStepZMod p.1) = inv2UnitPow^{a+1} * (v0 - highCarryMod p.1)`.
        have hy_eq : invStepZMod q (k + m) a y0 = y := ((stepZMod_eq_some_iff hq hq3 a y y0).mp hy0).symm
        set z : ZMod (q ^ k) := v0 - highCarryMod q k m p.1
        have hy0_shift : p.1 + ((q ^ m : ℕ) : ZMod (q ^ (k + m))) * ((z.val : ℕ) : ZMod (q ^ (k + m))) = y0 := by
          rw [combineDigits_add_high (by omega) k m p.1 z, hpr0]
          have hadd : highCarryMod q k m p.1 + z = v0 := by dsimp only [z]; ring
          rw [hadd, hy0_comb]
        have hstep_shift := invStepZMod_add_high hq hq3 k m a p.1 z
        rw [hy0_shift, hy_eq] at hstep_shift
        have hcomb_shift := combineDigits_add_high (by omega) k (m + 1) (invStepZMod q (k + m) a p.1)
          (((inv2UnitPow hq k ^ (a + 1) : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * z)
        rw [hcomb_shift] at hstep_shift
        have hhigh : v = highCarryMod q k (m + 1) (invStepZMod q (k + m) a p.1) +
            ((inv2UnitPow hq k ^ (a + 1) : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * z := by
          have hv := congrArg (highCarryMod q k (m + 1)) hstep_shift
          rw [highCarryMod_combineDigits (by omega) k (m + 1),
            highCarryMod_combineDigits (by omega) k (m + 1)] at hv
          exact hv
        have hdiff : v - highCarryMod q k (m + 1) (invStepZMod q (k + m) a p.1) =
            ((inv2UnitPow hq k ^ (a + 1) : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * z := by
          rw [hhigh]; ring
        congr 1
        have hc : (((inv2UnitPow hq k ^ (a + 1))⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) *
            ((inv2UnitPow hq k ^ (a + 1) : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [hdiff, mul_inv, Units.val_mul]
        calc (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * z)
            = 1 * (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * z) := (one_mul _).symm
          _ = ((((inv2UnitPow hq k ^ (a + 1))⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) *
                ((inv2UnitPow hq k ^ (a + 1) : (ZMod (q ^ k))ˣ) : ZMod (q ^ k))) *
                (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * z) := by rw [hc]
          _ = _ := by ring

/-- Finite Shannon entropy concavity (convex combination inequality): for any probability weights
`w` on `ι` and probability distributions `P i` on `α`, `H(∑_i w_i P_i) ≥ ∑_i w_i H(P_i)`. -/
theorem shannonEntropyFin_convex_comb_ge {ι α : Type*} [Fintype ι] [Fintype α]
    {w : ι → ℝ} {P : ι → α → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hP_nn : ∀ i a, 0 ≤ P i a)
    (hsumP : ∀ i, ∑ a : α, P i a = 1) (hsumw : ∑ i : ι, w i = 1) :
    ∑ i : ι, w i * shannonEntropyFin (P i) ≤
      shannonEntropyFin (fun a => ∑ i : ι, w i * P i a) := by
  set Q : α → ℝ := fun a => ∑ i : ι, w i * P i a
  have hQ_nn : ∀ a, 0 ≤ Q a := fun a =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw_nn i) (hP_nn i a)
  have hsumQ : ∑ a : α, Q a = 1 := by
    dsimp only [Q]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsumP, mul_one]
    exact hsumw
  -- For each `i` with `w i > 0`, `KL(P i ‖ Q) ≥ 0` implies `H(P i) ≤ -∑_a P i a * log (Q a)`.
  have hkl_i : ∀ i : ι, 0 < w i →
      w i * shannonEntropyFin (P i) ≤ -∑ a : α, (w i * P i a) * Real.log (Q a) := by
    intro i hwi
    have habs : ∀ a, Q a = 0 → P i a = 0 := by
      intro a hQa
      have hle : w i * P i a ≤ Q a :=
        Finset.single_le_sum (f := fun j => w j * P j a)
          (fun j _ => mul_nonneg (hw_nn j) (hP_nn j a)) (Finset.mem_univ i)
      have h0 : w i * P i a = 0 := le_antisymm (hle.trans hQa.le) (mul_nonneg hwi.le (hP_nn i a))
      exact (mul_eq_zero.mp h0).resolve_left hwi.ne'
    have hkl := kl_nonneg_fin (hP_nn i) hQ_nn habs ((hsumP i).trans hsumQ.symm)
    -- Rewrite `∑_a P i a * log (P i a / Q a) = ∑_a P i a * log (P i a) - ∑_a P i a * log (Q a)`.
    have hsplit : ∑ a : α, P i a * Real.log (P i a / Q a) =
        (∑ a : α, P i a * Real.log (P i a)) - ∑ a : α, P i a * Real.log (Q a) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hPa : P i a = 0
      · simp [hPa]
      · have hQa : Q a ≠ 0 := fun h0 => hPa (habs a h0)
        rw [Real.log_div hPa hQa]; ring
    rw [hsplit] at hkl
    have h1 : shannonEntropyFin (P i) ≤ -∑ a : α, P i a * Real.log (Q a) := by
      unfold shannonEntropyFin; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hwi.le
    rw [mul_neg, Finset.mul_sum] at h2
    simpa [mul_assoc] using h2
  have hle_all : ∀ i : ι, w i * shannonEntropyFin (P i) ≤ -∑ a : α, (w i * P i a) * Real.log (Q a) := by
    intro i
    rcases lt_or_eq_of_le (hw_nn i) with hpos | h0
    · exact hkl_i i hpos
    · rw [← h0]; simp
  calc
    ∑ i : ι, w i * shannonEntropyFin (P i)
      ≤ ∑ i : ι, (-∑ a : α, (w i * P i a) * Real.log (Q a)) :=
          Finset.sum_le_sum fun i _ => hle_all i
    _ = -∑ a : α, Q a * Real.log (Q a) := by
          rw [Finset.sum_neg_distrib, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_mul]
    _ = shannonEntropyFin Q := rfl

/-- **Exact Multi-Scale Superadditivity of Shannon Entropy (`shannonEntropy_piFinTilted_superadd`):**
For every odd `q ≥ 3`, `ρ ∈ (0, 1)`, and `k, m : ℕ`: `H(π_k) + H(π_m) ≤ H(π_{k+m})`. -/
theorem shannonEntropy_piFinTilted_superadd {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k m : ℕ) :
    shannonEntropyFin (piFinTilted q ρ k) + shannonEntropyFin (piFinTilted q ρ m) ≤
      shannonEntropyFin (piFinTilted q ρ (k + m)) := by
  have : NeZero (q ^ (k + m)) := ⟨pow_ne_zero _ (by omega)⟩
  have : NeZero (q ^ m) := ⟨pow_ne_zero _ (by omega)⟩
  have : NeZero (q ^ k) := ⟨pow_ne_zero _ (by omega)⟩
  -- Decompose `H(π_{k+m}) = H(π_m) + ∑_r π_m(r) * H(Q_r)` via `digitSplitEquiv`.
  have hH_split : shannonEntropyFin (piFinTilted q ρ (k + m)) =
      shannonEntropyFin (piFinTilted q ρ m) +
        ∑ r : ZMod (q ^ m),
          if piFinTilted q ρ m r = 0 then 0
          else piFinTilted q ρ m r *
            shannonEntropyFin (fun v : ZMod (q ^ k) =>
              piFinTilted q ρ (k + m) (combineDigits q k m r v) / piFinTilted q ρ m r) := by
    unfold shannonEntropyFin
    rw [← Fintype.sum_equiv (digitSplitEquiv (by omega) k m) _ _ (fun _ => rfl),
      Fintype.sum_prod_type]
    have hfiber : ∀ r : ZMod (q ^ m),
        -(∑ v : ZMod (q ^ k),
            piFinTilted q ρ (k + m) (combineDigits q k m r v) *
              Real.log (piFinTilted q ρ (k + m) (combineDigits q k m r v))) =
        -(piFinTilted q ρ m r * Real.log (piFinTilted q ρ m r)) +
          (if piFinTilted q ρ m r = 0 then 0
           else piFinTilted q ρ m r *
             -(∑ v : ZMod (q ^ k),
               (piFinTilted q ρ (k + m) (combineDigits q k m r v) / piFinTilted q ρ m r) *
                 Real.log (piFinTilted q ρ (k + m) (combineDigits q k m r v) / piFinTilted q ρ m r))) := by
      intro r
      have hsum_r : ∑ v : ZMod (q ^ k), piFinTilted q ρ (k + m) (combineDigits q k m r v) =
          piFinTilted q ρ m r := by
        simp_rw [piFinTilted_add_eq_wordLaw_avg hq hq3 hρ0 hρ1 k m r]
        rw [Finset.sum_comm]
        have hinner : ∀ p : ZMod (q ^ (k + m)) × (ZMod (q ^ k))ˣ,
            ∑ v : ZMod (q ^ k), wordLaw hq ρ k m p *
              piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k m p.1)) =
            wordLaw hq ρ k m p := by
          intro p
          rw [← Finset.mul_sum]
          have hbij : Function.Bijective (fun v : ZMod (q ^ k) =>
              ((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k m p.1)) := by
            refine ⟨fun v₁ v₂ hv => ?_, fun x => ?_⟩
            · have := congrArg (fun t => ((p.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * t) hv
              dsimp only at this
              rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, one_mul] at this
              exact sub_left_inj.mp this
            · refine ⟨highCarryMod q k m p.1 + ((p.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x, ?_⟩
              dsimp only
              have hsub : highCarryMod q k m p.1 + ((p.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x -
                  highCarryMod q k m p.1 = ((p.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x := by ring
              rw [hsub, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          rw [Fintype.sum_bijective _ hbij _ (piFinTilted q ρ k) (fun _ => rfl),
            sum_piFinTilted hq hq3 hρ0 hρ1 k, mul_one]
        rw [Finset.sum_congr rfl (fun p _ => hinner p)]
        exact sum_wordLaw_proj hq hq3 hρ0 hρ1 k m r
      by_cases hr0 : piFinTilted q ρ m r = 0
      · have hzero : ∀ v : ZMod (q ^ k), piFinTilted q ρ (k + m) (combineDigits q k m r v) = 0 := by
          intro v
          have hle : piFinTilted q ρ (k + m) (combineDigits q k m r v) ≤ piFinTilted q ρ m r := by
            rw [← hsum_r]
            exact Finset.single_le_sum (fun _ _ => piFinTilted_nonneg _ _ _ _) (Finset.mem_univ v)
          exact le_antisymm (hle.trans hr0.le) (piFinTilted_nonneg _ _ _ _)
        simp [hr0, hzero]
      · simp only [hr0, ↓reduceIte]
        have hrew : ∀ v : ZMod (q ^ k),
            piFinTilted q ρ (k + m) (combineDigits q k m r v) *
              Real.log (piFinTilted q ρ (k + m) (combineDigits q k m r v)) =
            piFinTilted q ρ (k + m) (combineDigits q k m r v) * Real.log (piFinTilted q ρ m r) +
              piFinTilted q ρ m r *
                ((piFinTilted q ρ (k + m) (combineDigits q k m r v) / piFinTilted q ρ m r) *
                  Real.log (piFinTilted q ρ (k + m) (combineDigits q k m r v) / piFinTilted q ρ m r)) := by
          intro v
          by_cases hv : piFinTilted q ρ (k + m) (combineDigits q k m r v) = 0
          · simp [hv]
          · rw [Real.log_div hv hr0]
            field_simp [hr0]; ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_r, ← Finset.mul_sum]
        ring
    rw [← Finset.sum_neg_distrib]
    trans ∑ r : ZMod (q ^ m),
        (-(piFinTilted q ρ m r * Real.log (piFinTilted q ρ m r)) +
          if piFinTilted q ρ m r = 0 then 0
          else piFinTilted q ρ m r *
            -(∑ v : ZMod (q ^ k),
              (piFinTilted q ρ (k + m) (combineDigits q k m r v) / piFinTilted q ρ m r) *
                Real.log (piFinTilted q ρ (k + m) (combineDigits q k m r v) / piFinTilted q ρ m r)))
    · refine Finset.sum_congr rfl fun r _ => hfiber r
    · rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  -- Lower-bound each conditional fiber entropy `H(Q_r) ≥ H(π_k)` by `shannonEntropyFin_convex_comb_ge`.
  have hcond_ge : ∀ r : ZMod (q ^ m),
      piFinTilted q ρ m r * shannonEntropyFin (piFinTilted q ρ k) ≤
        if piFinTilted q ρ m r = 0 then 0
        else piFinTilted q ρ m r *
          shannonEntropyFin (fun v : ZMod (q ^ k) =>
            piFinTilted q ρ (k + m) (combineDigits q k m r v) / piFinTilted q ρ m r) := by
    intro r
    by_cases hr0 : piFinTilted q ρ m r = 0
    · simp [hr0]
    · simp only [hr0, ↓reduceIte]
      have hr_pos : 0 < piFinTilted q ρ m r :=
        lt_of_le_of_ne (piFinTilted_nonneg q ρ m r) (Ne.symm hr0)
      refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
      let F : Finset (ZMod (q ^ (k + m)) × (ZMod (q ^ k))ˣ) :=
        Finset.univ.filter (fun p => projZMod q (k + m) m (Nat.le_add_left m k) p.1 = r)
      let w : {p // p ∈ F} → ℝ := fun p => wordLaw hq ρ k m p.1 / piFinTilted q ρ m r
      let P : {p // p ∈ F} → ZMod (q ^ k) → ℝ := fun p v =>
        piFinTilted q ρ k (((p.1.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k m p.1.1))
      have hw_nn : ∀ p, 0 ≤ w p := fun p =>
        div_nonneg (wordLaw_nonneg_and_le_one hq hρ0 hρ1 k m p.1).1 hr_pos.le
      have hP_nn : ∀ p v, 0 ≤ P p v := fun _ _ => piFinTilted_nonneg _ _ _ _
      have hbij_p : ∀ p : {p // p ∈ F}, Function.Bijective (fun v : ZMod (q ^ k) =>
          ((p.1.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k m p.1.1)) := by
        intro p
        refine ⟨fun v₁ v₂ hv => ?_, fun x => ?_⟩
        · have := congrArg (fun t => ((p.1.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * t) hv
          dsimp only at this
          rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, one_mul] at this
          exact sub_left_inj.mp this
        · refine ⟨highCarryMod q k m p.1.1 + ((p.1.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x, ?_⟩
          dsimp only
          have hsub : highCarryMod q k m p.1.1 + ((p.1.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x -
              highCarryMod q k m p.1.1 = ((p.1.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x := by ring
          rw [hsub, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have hsumP : ∀ p, ∑ v : ZMod (q ^ k), P p v = 1 := fun p => by
        dsimp only [P]
        rw [Fintype.sum_bijective _ (hbij_p p) _ (piFinTilted q ρ k) (fun _ => rfl)]
        exact sum_piFinTilted hq hq3 hρ0 hρ1 k
      have hHP : ∀ p, shannonEntropyFin (P p) = shannonEntropyFin (piFinTilted q ρ k) := fun p => by
        unfold shannonEntropyFin; dsimp only [P]
        congr 1
        exact Fintype.sum_bijective _ (hbij_p p) _ (fun x => piFinTilted q ρ k x * Real.log (piFinTilted q ρ k x))
          (fun _ => rfl)
      have hsumw : ∑ p : {p // p ∈ F}, w p = 1 := by
        dsimp only [w]
        rw [← Finset.sum_div, Finset.univ_eq_attach, Finset.sum_attach F (fun p => wordLaw hq ρ k m p)]
        rw [sum_wordLaw_proj hq hq3 hρ0 hρ1 k m r, div_self hr0]
      have hcomb_eq : (fun v : ZMod (q ^ k) => ∑ p : {p // p ∈ F}, w p * P p v) =
          (fun v : ZMod (q ^ k) => piFinTilted q ρ (k + m) (combineDigits q k m r v) / piFinTilted q ρ m r) := by
        ext v
        dsimp only [w, P]
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1
        rw [Finset.univ_eq_attach, Finset.sum_attach F
          (fun p => wordLaw hq ρ k m p *
            piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k m p.1)))]
        exact (piFinTilted_add_eq_wordLaw_avg hq hq3 hρ0 hρ1 k m r v).symm
      have hconv := shannonEntropyFin_convex_comb_ge hw_nn hP_nn hsumP hsumw
      rw [hcomb_eq] at hconv
      simp_rw [hHP, ← Finset.sum_mul, hsumw, one_mul] at hconv
      exact hconv
  have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun r _ => hcond_ge r
  rw [← Finset.sum_mul, sum_piFinTilted hq hq3 hρ0 hρ1 m, one_mul] at hsum_ge
  linarith

/-- Multi-scale mixing deficit `Δ_mix(k, m) := D_k + D_m - D_{k+m} = H(π_{k+m}) - H(π_k) - H(π_m)`. -/
noncomputable def mixingDeficit (q : ℕ) [NeZero q] (ρ : ℝ) (k m : ℕ) : ℝ :=
  ringKL q k ρ + ringKL q m ρ - ringKL q (k + m) ρ

/-- **Exact Multi-Scale Fekete Subadditivity of `ringKL` (`ringKL_subadd`):**
For every odd `q ≥ 3`, `ρ ∈ (0, 1)`, and `k, m : ℕ`: `ringKL q (k + m) ρ ≤ ringKL q k ρ + ringKL q m ρ`. -/
theorem ringKL_subadd {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k m : ℕ) :
    ringKL q (k + m) ρ ≤ ringKL q k ρ + ringKL q m ρ := by
  rw [ringKL_eq_sub_shannonEntropy hq hq3 hρ0 hρ1 (k + m),
    ringKL_eq_sub_shannonEntropy hq hq3 hρ0 hρ1 k,
    ringKL_eq_sub_shannonEntropy hq hq3 hρ0 hρ1 m]
  have hsup := shannonEntropy_piFinTilted_superadd hq hq3 hρ0 hρ1 k m
  push_cast
  linarith

lemma mixingDeficit_nonneg {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k m : ℕ) :
    0 ≤ mixingDeficit q ρ k m :=
  sub_nonneg.mpr (ringKL_subadd hq hq3 hρ0 hρ1 k m)

/-- **Unconditional Fekete Entropy-Deficit Limit (`tendsto_inv_mul_ringKL`):**
For every odd `q ≥ 3` and `ρ ∈ (0, 1)`, the per-digit KL divergence `ringKL q n ρ / n`
converges unconditionally to `⨅ n : ℕ+, ringKL q n ρ / n ∈ [0, log q]`. -/
theorem tendsto_inv_mul_ringKL {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ Real.log (q : ℝ) ∧
      Filter.Tendsto (fun n : ℕ => ringKL q n ρ / (n : ℝ)) Filter.atTop (nhds L) := by
  have hsub : Subadditive (fun n : ℕ => ringKL q n ρ) :=
    fun k m => ringKL_subadd hq hq3 hρ0 hρ1 k m
  have hbdd : BddBelow (Set.range (fun n : ℕ => ringKL q n ρ / (n : ℝ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (ringKL_nonneg hq hq3 hρ0 hρ1 n) (Nat.cast_nonneg n)
  have htend := hsub.tendsto_lim hbdd
  refine ⟨hsub.lim, ?_, ?_, htend⟩
  · exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun n _ =>
      div_nonneg (ringKL_nonneg hq hq3 hρ0 hρ1 n) (Nat.cast_nonneg n)⟩)
  · refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_iff₀ hn_pos, ringKL_eq_sub_shannonEntropy hq hq3 hρ0 hρ1 n]
    have hH_nn : 0 ≤ shannonEntropyFin (piFinTilted q ρ n) := by
      unfold shannonEntropyFin
      rw [neg_nonneg]
      refine Finset.sum_nonpos fun y _ => ?_
      have hnn := piFinTilted_nonneg q ρ n y
      have hle1 : piFinTilted q ρ n y ≤ 1 := by
        have hs := sum_piFinTilted hq hq3 hρ0 hρ1 n
        rw [← hs]
        exact Finset.single_le_sum (f := piFinTilted q ρ n) (fun _ _ => piFinTilted_nonneg _ _ _ _) (Finset.mem_univ y)
      by_cases hy0 : piFinTilted q ρ n y = 0
      · simp [hy0]
      · exact mul_nonpos_of_nonneg_of_nonpos hnn (Real.log_nonpos hnn hle1)
    linarith

/-- Exact dyadic doubling identity tying `mixingDeficit` to the `M1` step deficits `δ_k`. -/
theorem ringKL_two_mul_sub_eq {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ringKL q (2 * k) ρ - ringKL q k ρ = ringKL q k ρ - mixingDeficit q ρ k k ∧
    ringKL q (2 * k) ρ - ringKL q k ρ =
      ∑ j ∈ Finset.range k, (condEntropyTGivenZ q (k + j) ρ - (geomEntropy ρ - Real.log (q : ℝ))) := by
  constructor
  · unfold mixingDeficit; rw [two_mul]; ring
  · rw [ringKL_eq_sum_condEntropy_deficit hq hq5 hW hρ0 hρ1 (2 * k),
      ringKL_eq_sum_condEntropy_deficit hq hq5 hW hρ0 hρ1 k, two_mul, Finset.sum_range_add]
    ring

/-! ## Section 2 — Wall #11-b (`W11-b`: Log-Fiber Barrier #68 & Zero-Wrapping Obstruction) -/

/-- Exact discrete Fourier transform `ĝ_n(ξ)` of `foldedGeomProb q n ρ` on `Fin (q ^ n)`. -/
noncomputable def foldedGeomDFT (q n : ℕ) (ρ : ℝ) (ξ : ℕ) : ℂ :=
  ∑ t₀ : Fin (q ^ n),
    ((foldedGeomProb q n ρ t₀ : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t₀.val : ℂ) / ((q ^ n : ℕ) : ℂ))

/-- Exact closed form of `foldedGeomDFT`: the wrapping factor `1 - θ^{q^n}` cancels identically! -/
theorem foldedGeomDFT_eq {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n ξ : ℕ) :
    foldedGeomDFT q n ρ ξ =
      ((1 - (1 - ρ) ^ dq q : ℝ) : ℂ) /
        (1 - (((1 - ρ) ^ dq q : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) / ((q ^ n : ℕ) : ℂ))) := by
  set θ : ℝ := (1 - ρ) ^ dq q
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have hθ0 : 0 < θ := pow_pos (by linarith) _
  have hθ1 : θ < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
  have hqN : 0 < q ^ n := Nat.pow_pos hq.pos
  have hqN_ne : ((q ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqN.ne'
  set ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) / ((q ^ n : ℕ) : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    have hrew : -2 * Real.pi * Complex.I * (ξ : ℂ) / ((q ^ n : ℕ) : ℂ) =
        ((-2 * Real.pi * (ξ : ℝ) / ((q ^ n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  have hζ_pow : ζ ^ (q ^ n) = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_natCast_mul]
    have harg : (q ^ n : ℕ) * (-2 * Real.pi * Complex.I * (ξ : ℂ) / ((q ^ n : ℕ) : ℂ)) =
        ((-ξ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hqN_ne]; push_cast; ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (-ξ)
  have hr_ne : (θ : ℂ) * ζ ≠ 1 := by
    intro heq
    have hnorm : ‖(θ : ℂ) * ζ‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ0, hζ_norm, mul_one] at hnorm
    linarith
  have hden_ne : (1 - θ ^ (q ^ n) : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hθ0.le hθ1 hqN.ne'))
  unfold foldedGeomDFT foldedGeomProb
  have hterm : ∀ t₀ : Fin (q ^ n),
      (((1 - θ) * θ ^ t₀.val / (1 - θ ^ (q ^ n)) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t₀.val : ℂ) / ((q ^ n : ℕ) : ℂ)) =
      (((1 - θ) / (1 - θ ^ (q ^ n)) : ℝ) : ℂ) * ((θ : ℂ) * ζ) ^ t₀.val := by
    intro t₀
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t₀.val : ℂ) / ((q ^ n : ℕ) : ℂ)) =
        ζ ^ t₀.val := by
      dsimp only [ζ]
      rw [← Complex.exp_natCast_mul]
      congr 1; ring
    rw [hexp, mul_pow]
    push_cast; ring
  rw [Finset.sum_congr rfl (fun t₀ _ => hterm t₀),
    ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun t => ((θ : ℂ) * ζ) ^ t) (q ^ n),
    geom_sum_eq hr_ne, mul_pow, hζ_pow, mul_one]
  have h1 : (1 - (θ : ℂ) ^ (q ^ n)) ≠ 0 := by exact_mod_cast hden_ne
  have h2 : (1 - (θ : ℂ) * ζ) ≠ 0 := sub_ne_zero.mpr hr_ne.symm
  push_cast
  field_simp [h1, h2]
  ring

/-- **Wall #11-b Part 1 (`wall11b_foldedGeom_fourierGap_eq`):**
Exact closed-form Fourier damping gap of the log-fiber geometric kernel `g_n` at every frequency `ξ`:
`1 - ‖ĝ_n(ξ)‖^2 = 4θ sin^2(πξ/q^n) / ((1 - θ)^2 + 4θ sin^2(πξ/q^n))`. -/
theorem wall11b_foldedGeom_fourierGap_eq {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n ξ : ℕ) :
    1 - ‖foldedGeomDFT q n ρ ξ‖ ^ 2 =
      4 * (1 - ρ) ^ dq q * (Real.sin (Real.pi * (ξ : ℝ) / ((q ^ n : ℕ) : ℝ))) ^ 2 /
        ((1 - (1 - ρ) ^ dq q) ^ 2 +
          4 * (1 - ρ) ^ dq q * (Real.sin (Real.pi * (ξ : ℝ) / ((q ^ n : ℕ) : ℝ))) ^ 2) := by
  set θ : ℝ := (1 - ρ) ^ dq q
  set φ : ℝ := 2 * Real.pi * (ξ : ℝ) / ((q ^ n : ℕ) : ℝ)
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have hθ0 : 0 < θ := pow_pos (by linarith) _
  have hθ1 : θ < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
  rw [foldedGeomDFT_eq hq hq5 hρ0 hρ1 n ξ, norm_div, div_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  have harg : -2 * Real.pi * Complex.I * (ξ : ℂ) / ((q ^ n : ℕ) : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by
    dsimp only [φ]; push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hnsq : ‖(1 : ℂ) - (θ : ℂ) * (Complex.cos ((-φ : ℝ) : ℂ) + Complex.sin ((-φ : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      (1 - θ) ^ 2 + 4 * θ * (Real.sin (Real.pi * (ξ : ℝ) / ((q ^ n : ℕ) : ℝ))) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hcos_c : Complex.cos ((-φ : ℝ) : ℂ) = (Real.cos φ : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_neg]
    have hsin_c : Complex.sin ((-φ : ℝ) : ℂ) = (-(Real.sin φ) : ℂ) := by
      rw [← Complex.ofReal_sin, Real.sin_neg, Complex.ofReal_neg]
    rw [hcos_c, hsin_c]
    have hre : ((1 : ℂ) - (θ : ℂ) * ((Real.cos φ : ℂ) + (-(Real.sin φ : ℂ)) * Complex.I)).re =
        1 - θ * Real.cos φ := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.one_re]
      ring
    have him : ((1 : ℂ) - (θ : ℂ) * ((Real.cos φ : ℂ) + (-(Real.sin φ : ℂ)) * Complex.I)).im =
        θ * Real.sin φ := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.neg_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.one_im]
      ring
    rw [Complex.normSq_apply, hre, him]
    have hhalf : φ = 2 * (Real.pi * (ξ : ℝ) / ((q ^ n : ℕ) : ℝ)) := by dsimp only [φ]; ring
    have hcos_half : Real.cos φ = 1 - 2 * (Real.sin (Real.pi * (ξ : ℝ) / ((q ^ n : ℕ) : ℝ))) ^ 2 := by
      rw [hhalf, Real.cos_two_mul]
      linarith [Real.cos_sq_add_sin_sq (Real.pi * (ξ : ℝ) / ((q ^ n : ℕ) : ℝ))]
    have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    nlinarith [hcos_half, hcs]
  rw [hnsq]
  have hden_pos : 0 < (1 - θ) ^ 2 + 4 * θ * (Real.sin (Real.pi * (ξ : ℝ) / ((q ^ n : ℕ) : ℝ))) ^ 2 := by
    positivity
  field_simp [hden_pos.ne']
  ring

/-- **Wall #11-b Part 2 (`wall11b_foldedGeom_fourierGap_one_le`):**
Exponential collapse of the worst-case log-fiber Fourier gap at `ξ = 1`:
`1 - ‖ĝ_n(1)‖^2 ≤ (4π^2 θ / (1 - θ)^2) / (q^n)^2` (`O(q^{-2n}) → 0`). -/
theorem wall11b_foldedGeom_fourierGap_one_le {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    1 - ‖foldedGeomDFT q n ρ 1‖ ^ 2 ≤
      4 * Real.pi ^ 2 * (1 - ρ) ^ dq q / (1 - (1 - ρ) ^ dq q) ^ 2 / ((q ^ n : ℕ) : ℝ) ^ 2 := by
  set θ : ℝ := (1 - ρ) ^ dq q
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have hθ0 : 0 < θ := pow_pos (by linarith) _
  have hθ1 : θ < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
  have hqN_pos : (0 : ℝ) < ((q ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hq.pos
  rw [wall11b_foldedGeom_fourierGap_eq hq hq5 hρ0 hρ1 n 1]
  have hsin_sq : (Real.sin (Real.pi * ((1 : ℕ) : ℝ) / ((q ^ n : ℕ) : ℝ))) ^ 2 ≤
      (Real.pi / ((q ^ n : ℕ) : ℝ)) ^ 2 := by
    have hpos : 0 ≤ Real.pi / ((q ^ n : ℕ) : ℝ) := div_nonneg Real.pi_pos.le hqN_pos.le
    have h1 : |Real.sin (Real.pi / ((q ^ n : ℕ) : ℝ))| ≤ Real.pi / ((q ^ n : ℕ) : ℝ) := by
      have ha := Real.abs_sin_le_abs (x := Real.pi / ((q ^ n : ℕ) : ℝ))
      rwa [abs_of_nonneg hpos] at ha
    have h2 : |Real.sin (Real.pi / ((q ^ n : ℕ) : ℝ))| ^ 2 ≤ (Real.pi / ((q ^ n : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa [sq_abs] using h2
  have hden_ge : (1 - θ) ^ 2 ≤ (1 - θ) ^ 2 + 4 * θ * (Real.sin (Real.pi * ((1 : ℕ) : ℝ) / ((q ^ n : ℕ) : ℝ))) ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  calc
    4 * θ * (Real.sin (Real.pi * ((1 : ℕ) : ℝ) / ((q ^ n : ℕ) : ℝ))) ^ 2 /
        ((1 - θ) ^ 2 + 4 * θ * (Real.sin (Real.pi * ((1 : ℕ) : ℝ) / ((q ^ n : ℕ) : ℝ))) ^ 2)
      ≤ 4 * θ * (Real.sin (Real.pi * ((1 : ℕ) : ℝ) / ((q ^ n : ℕ) : ℝ))) ^ 2 / (1 - θ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ ≤ 4 * θ * (Real.pi / ((q ^ n : ℕ) : ℝ)) ^ 2 / (1 - θ) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hsin_sq (by positivity)
    _ = 4 * Real.pi ^ 2 * θ / (1 - θ) ^ 2 / ((q ^ n : ℕ) : ℝ) ^ 2 := by
          rw [div_pow]; ring

/-- **3-Line Pure-Real Cyclic Inversion Identity (`logConv_diff_identity`):**
For any function `h : Fin (q^n) → ℝ`, convolving with `foldedGeomProb q n ρ` satisfies
`(h * g_n)(z) - θ * (h * g_n)(z + 1) = (1 - θ) * h(z)`. -/
lemma logConv_diff_identity {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) (h : Fin (q ^ n) → ℝ) (z : Fin (q ^ n)) :
    let N := q ^ n
    let hN : 0 < N := Nat.pow_pos hq.pos
    let conv : Fin N → ℝ := fun u =>
      ∑ t₀ : Fin N, h ⟨(u.val + t₀.val) % N, Nat.mod_lt _ hN⟩ * foldedGeomProb q n ρ t₀
    conv z - (1 - ρ) ^ dq q * conv ⟨(z.val + 1) % N, Nat.mod_lt _ hN⟩ =
      (1 - (1 - ρ) ^ dq q) * h z := by
  intro N hN conv
  set θ : ℝ := (1 - ρ) ^ dq q
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have hθ0 : 0 < θ := pow_pos (by linarith) _
  have hθ1 : θ < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
  have hden_ne : (1 - θ ^ N : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hθ0.le hθ1 hN.ne'))
  set c : ℝ := (1 - θ) / (1 - θ ^ N)
  have hconv_eq : ∀ u : Fin N,
      conv u = c * ∑ t ∈ Finset.range N, h ⟨(u.val + t) % N, Nat.mod_lt _ hN⟩ * θ ^ t := by
    intro u
    dsimp only [conv]; unfold foldedGeomProb
    rw [Fin.sum_univ_eq_sum_range (fun t => h ⟨(u.val + t) % N, Nat.mod_lt _ hN⟩ * ((1 - θ) * θ ^ t / (1 - θ ^ N))) N,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [c]; ring
  rw [hconv_eq z, hconv_eq ⟨(z.val + 1) % N, Nat.mod_lt _ hN⟩]
  have hshift : θ * ∑ t ∈ Finset.range N, h ⟨((z.val + 1) % N + t) % N, Nat.mod_lt _ hN⟩ * θ ^ t =
      ∑ t ∈ Finset.range N, h ⟨(z.val + (t + 1)) % N, Nat.mod_lt _ hN⟩ * θ ^ (t + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfin : (⟨((z.val + 1) % N + t) % N, Nat.mod_lt _ hN⟩ : Fin N) =
        ⟨(z.val + (t + 1)) % N, Nat.mod_lt _ hN⟩ := by
      apply Fin.ext; dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [hfin, pow_succ]; ring
  have htel : (∑ t ∈ Finset.range N, h ⟨(z.val + t) % N, Nat.mod_lt _ hN⟩ * θ ^ t) -
      (∑ t ∈ Finset.range N, h ⟨(z.val + (t + 1)) % N, Nat.mod_lt _ hN⟩ * θ ^ (t + 1)) =
      (1 - θ ^ N) * h z := by
    have h1 := Finset.sum_range_sub' (fun t => h ⟨(z.val + t) % N, Nat.mod_lt _ hN⟩ * θ ^ t) N
    rw [← Finset.sum_sub_distrib, h1]
    have h0 : (⟨(z.val + 0) % N, Nat.mod_lt _ hN⟩ : Fin N) = z :=
      Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt z.isLt])
    have hN' : (⟨(z.val + N) % N, Nat.mod_lt _ hN⟩ : Fin N) = z :=
      Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt])
    rw [h0, hN', pow_zero, mul_one]; ring
  calc
    c * (∑ t ∈ Finset.range N, h ⟨(z.val + t) % N, Nat.mod_lt _ hN⟩ * θ ^ t) -
        θ * (c * ∑ t ∈ Finset.range N, h ⟨((z.val + 1) % N + t) % N, Nat.mod_lt _ hN⟩ * θ ^ t)
      = c * ((∑ t ∈ Finset.range N, h ⟨(z.val + t) % N, Nat.mod_lt _ hN⟩ * θ ^ t) -
          θ * ∑ t ∈ Finset.range N, h ⟨((z.val + 1) % N + t) % N, Nat.mod_lt _ hN⟩ * θ ^ t) := by ring
    _ = c * ((1 - θ ^ N) * h z) := by rw [hshift, htel]
    _ = (1 - θ) * h z := by dsimp only [c]; field_simp [hden_ne]

/-- Exact equality characterization of finite KL divergence: `KL(P ‖ Q) = 0` iff `P = Q`. -/
lemma kl_eq_zero_iff_eq {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hP_nn : ∀ a, 0 ≤ P a) (hQ_nn : ∀ a, 0 ≤ Q a) (habs : ∀ a, Q a = 0 → P a = 0)
    (hsumP : ∑ a : α, P a = 1) (hsumQ : ∑ a : α, Q a = 1) :
    (∑ a : α, P a * Real.log (P a / Q a) = 0) ↔ (∀ a, P a = Q a) := by
  constructor
  · intro hkl
    -- Each summand `P a * log (P a / Q a) + Q a - P a ≥ 0` and sums to `0`.
    have hterm_nn : ∀ a : α, 0 ≤ P a * Real.log (P a / Q a) + Q a - P a := by
      intro a
      by_cases hPa : P a = 0
      · simp [hPa, hQ_nn a]
      · have hPa_pos : 0 < P a := lt_of_le_of_ne (hP_nn a) (Ne.symm hPa)
        have hQa_pos : 0 < Q a := lt_of_le_of_ne (hQ_nn a) (fun h0 => hPa (habs a h0.symm))
        have hlog := Real.log_le_sub_one_of_pos (div_pos hQa_pos hPa_pos)
        have hneg : Real.log (Q a / P a) = -Real.log (P a / Q a) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hPa_pos.le
        have hrew : P a * (Q a / P a - 1) = Q a - P a := by field_simp [hPa_pos.ne']
        linarith
    have hsum_zero : ∑ a : α, (P a * Real.log (P a / Q a) + Q a - P a) = 0 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hkl, hsumP, hsumQ]; ring
    have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hterm_nn a)).mp hsum_zero
    intro a
    have ha := heach a (Finset.mem_univ a)
    by_cases hPa : P a = 0
    · simp [hPa] at ha; linarith
    · have hPa_pos : 0 < P a := lt_of_le_of_ne (hP_nn a) (Ne.symm hPa)
      have hQa_pos : 0 < Q a := lt_of_le_of_ne (hQ_nn a) (fun h0 => hPa (habs a h0.symm))
      by_contra hne
      have hne_one : Q a / P a ≠ 1 := fun h => hne ((div_eq_one_iff_eq hPa_pos.ne').mp h).symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hQa_pos hPa_pos) hne_one
      have hneg : Real.log (Q a / P a) = -Real.log (P a / Q a) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt hPa_pos
      have hrew : P a * (Q a / P a - 1) = Q a - P a := by field_simp [hPa_pos.ne']
      linarith
  · intro heq
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hQa : Q a = 0
    · rw [heq a, hQa, zero_mul]
    · rw [heq a, div_self hQa, Real.log_one, mul_zero]

/-- **Strict Positivity of Every `M1` Deficit (`ringKL_lt_succ` & `condEntropyTGivenZ_gt_excess`):**
For every odd non-Wieferich prime `q ≥ 5`, every `ρ ∈ (0, 1)`, and every `k ≥ 1`,
`ringKL q k ρ < ringKL q (k + 1) ρ` strictly (equivalently `δ_k > 0`). -/
theorem ringKL_lt_succ {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ k : ℕ, 1 ≤ k → ringKL q k ρ < ringKL q (k + 1) ρ := by
  have hodd := prime_odd_of_three_le hq (by omega)
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have hθ0 : 0 < (1 - ρ) ^ dq q := pow_pos (by linarith) _
  have hθ1 : (1 - ρ) ^ dq q < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
  -- Helper: if `ringKL (k + 1) = ringKL k` (`k ≥ 1`), then `piFinTilted (k+1)` is invariant under
  -- shifting by `q^k`, hence `logConvProb k` is `q^{k-1}`-periodic, hence by `logConv_diff_identity`
  -- `logBaseProb k` is `q^{k-1}`-periodic!
  have hperiod : ∀ k : ℕ, 1 ≤ k → ringKL q (k + 1) ρ = ringKL q k ρ →
      ∀ w : Fin (q ^ k),
        logBaseProb q k ρ ⟨(w.val + q ^ (k - 1)) % q ^ k, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ =
          logBaseProb q k ρ w := by
    intro k hk heq
    have hqK : 0 < q ^ k := Nat.pow_pos hq.pos
    have : NeZero (q ^ k) := ⟨hqK.ne'⟩
    have : NeZero (q ^ (k + 1)) := ⟨(Nat.pow_pos hq.pos).ne'⟩
    -- Step A: `ringKL (k+1) - ringKL k = 0` gives `piFinTilted (k+1) y = q⁻¹ * piFinTilted k (proj y)`.
    have hrel := ringKL_sub_ringKL_eq_relEntropy (q := q) (m := k) (n := k + 1) (Nat.le_succ k) hρ0 hρ1
    have hkl0 : ∑ y : ZMod (q ^ (k + 1)),
        piFinTilted q ρ (k + 1) y *
          Real.log (piFinTilted q ρ (k + 1) y / ((q : ℝ)⁻¹ * piFinTilted q ρ k (projZMod q (k + 1) k (Nat.le_succ k) y))) = 0 := by
      have hsub : ringKL q (k + 1) ρ - ringKL q k ρ = 0 := sub_eq_zero.mpr heq
      rw [hsub] at hrel
      simpa [Nat.add_sub_cancel_left, pow_one] using hrel.symm
    have hQ_sum : ∑ y : ZMod (q ^ (k + 1)),
        ((q : ℝ)⁻¹ * piFinTilted q ρ k (projZMod q (k + 1) k (Nat.le_succ k) y)) = 1 := by
      rw [← Finset.mul_sum]
      have hfib : ∑ y : ZMod (q ^ (k + 1)), piFinTilted q ρ k (projZMod q (k + 1) k (Nat.le_succ k) y) =
          (q : ℝ) * ∑ z : ZMod (q ^ k), piFinTilted q ρ k z := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
          (g := projZMod q (k + 1) k (Nat.le_succ k)) (fun _ _ => Finset.mem_univ _)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hcard : (Finset.univ.filter (fun y : ZMod (q ^ (k + 1)) =>
            projZMod q (k + 1) k (Nat.le_succ k) y = z)).card = q := by
          have hbij : (Finset.univ.filter (fun y : ZMod (q ^ (k + 1)) =>
              projZMod q (k + 1) k (Nat.le_succ k) y = z)).card = (Finset.univ : Finset (Fin q)).card := by
            refine Finset.card_bij (fun y _ => ⟨y.val / q ^ k, by
                have hy : y.val < q ^ k * q := by rw [← pow_succ]; exact y.val_lt
                exact Nat.div_lt_of_lt_mul hy⟩)
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro y₁ hy₁ y₂ hy₂ hd'
              have hval_m : ∀ y ∈ Finset.univ.filter (fun y : ZMod (q ^ (k + 1)) =>
                  projZMod q (k + 1) k (Nat.le_succ k) y = z), y.val % q ^ k = z.val := by
                intro y hy
                have he := (Finset.mem_filter.mp hy).2; unfold projZMod at he
                have hcast : ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q ^ k)) y = (y.val : ZMod (q ^ k)) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val y]; rw [map_natCast]
                have hv := congrArg ZMod.val (hcast.symm.trans he); rwa [ZMod.val_natCast] at hv
              have hdiv_eq : y₁.val / q ^ k = y₂.val / q ^ k := congrArg Fin.val hd'
              apply ZMod.val_injective
              rw [← Nat.div_add_mod y₁.val (q ^ k), ← Nat.div_add_mod y₂.val (q ^ k),
                hdiv_eq, hval_m y₁ hy₁, hval_m y₂ hy₂]
            · intro t _
              have hlt : z.val + q ^ k * t.val < q ^ (k + 1) := by
                have h1 := Nat.add_lt_add_right z.val_lt (q ^ k * t.val)
                have h2 : q ^ k * (t.val + 1) ≤ q ^ k * q := Nat.mul_le_mul_left _ t.isLt
                have h3 : q ^ k * q = q ^ (k + 1) := (pow_succ q k).symm
                linarith
              refine ⟨((z.val + q ^ k * t.val : ℕ) : ZMod (q ^ (k + 1))),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · unfold projZMod; rw [map_natCast]; apply ZMod.val_injective
                rw [ZMod.val_natCast, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.val_lt]
              · apply Fin.ext; dsimp only
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
                  Nat.add_mul_div_left _ _ hqK, Nat.div_eq_of_lt z.val_lt, zero_add]
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
          Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hfib, sum_piFinTilted hodd (by omega) hρ0 hρ1 k, mul_one, inv_mul_cancel₀ (by positivity)]
    have habs : ∀ y : ZMod (q ^ (k + 1)),
        (q : ℝ)⁻¹ * piFinTilted q ρ k (projZMod q (k + 1) k (Nat.le_succ k) y) = 0 →
        piFinTilted q ρ (k + 1) y = 0 := by
      intro y h0
      have hpm : piFinTilted q ρ k (projZMod q (k + 1) k (Nat.le_succ k) y) = 0 := by
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hqpos.ne')
      exact piFinTilted_eq_zero_of_projZMod_eq_zero (Nat.le_succ k) hρ0 hρ1 hpm
    have hflat : ∀ y : ZMod (q ^ (k + 1)),
        piFinTilted q ρ (k + 1) y = (q : ℝ)⁻¹ * piFinTilted q ρ k (projZMod q (k + 1) k (Nat.le_succ k) y) :=
      (kl_eq_zero_iff_eq (fun _ => piFinTilted_nonneg _ _ _ _)
        (fun _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (piFinTilted_nonneg _ _ _ _))
        habs (sum_piFinTilted hodd (by omega) hρ0 hρ1 (k + 1)) hQ_sum).mp hkl0
    -- Step B: Shifting `z` by `q^{k-1}` preserves `projZMod (fiberCoord q k (0, z))` mod `q^k`,
    -- hence `logConvProb q k ρ` is `q^{k-1}`-periodic!
    have hconv_per : ∀ z : Fin (q ^ k),
        logConvProb q k ρ ⟨(z.val + q ^ (k - 1)) % q ^ k, Nat.mod_lt _ hqK⟩ = logConvProb q k ρ z := by
      intro z
      set z' : Fin (q ^ k) := ⟨(z.val + q ^ (k - 1)) % q ^ k, Nat.mod_lt _ hqK⟩
      have he0 : 0 < cosetWeight q ρ ⟨0, hd⟩ := by
        unfold cosetWeight
        exact div_pos (by simp [hρ0]) (sub_pos.mpr hθ1)
      have hproj_eq : projZMod q (k + 1) k (Nat.le_succ k) (fiberCoord q k (⟨0, hd⟩, z')) =
          projZMod q (k + 1) k (Nat.le_succ k) (fiberCoord q k (⟨0, hd⟩, z)) := by
        unfold projZMod fiberCoord dqBaseGen
        have hpow1 : ((2 : ZMod (q ^ k)) ^ dq q) ^ (q ^ (k - 1)) = 1 := by
          rcases eq_or_lt_of_le hk with rfl | hk2
          · simp only [Nat.sub_self, pow_zero, pow_one]
            have h1 : (2 : ZMod q) ^ dq q = 1 := pow_orderOf_eq_one (2 : ZMod q)
            have hm : 2 ^ dq q ≡ 1 [MOD q] :=
              (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact h1)
            have hm1 : 2 ^ dq q ≡ 1 [MOD q ^ 1] := by simpa only [pow_one] using hm
            have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm1
            simpa using hcast
          · have hord : orderOf ((2 : ZMod (q ^ k)) ^ dq q) = q ^ (k - 1) :=
              orderOf_two_pow_dq_zmod_prime_pow hq hq5 hW hk2
            rw [← hord]; exact pow_orderOf_eq_one _
        have hpowN : ((2 : ZMod (q ^ k)) ^ dq q) ^ (q ^ k) = 1 := by
          have hqk_eq : q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hk]
          calc
            ((2 : ZMod (q ^ k)) ^ dq q) ^ (q ^ k)
              = ((2 : ZMod (q ^ k)) ^ dq q) ^ (q ^ (k - 1) * q) := congrArg _ hqk_eq
            _ = (((2 : ZMod (q ^ k)) ^ dq q) ^ (q ^ (k - 1))) ^ q := pow_mul _ _ _
            _ = 1 := by rw [hpow1, one_pow]
        have hcast_inv : ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q ^ k))
            (inv2Mod q (k + 1)) = inv2Mod q k := by
          have h2 : (2 : ZMod (q ^ k)) * ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q ^ k))
              (inv2Mod q (k + 1)) = 1 := by
            have h := congrArg (ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q ^ k)))
              (ZAdic.two_mul_inv2Mod hodd (k + 1))
            rw [map_mul, map_ofNat, map_one] at h
            exact h
          calc
            ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q ^ k)) (inv2Mod q (k + 1))
              = (inv2Mod q k * 2) * ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q ^ k)) (inv2Mod q (k + 1)) := by
                  rw [mul_comm (inv2Mod q k), ZAdic.two_mul_inv2Mod hodd k, one_mul]
            _ = inv2Mod q k := by rw [mul_assoc, h2, mul_one]
        simp only [map_mul, map_pow, map_ofNat, hcast_inv]
        congr 1
        dsimp only [z']
        have hdiv := (Nat.div_add_mod (z.val + q ^ (k - 1)) (q ^ k)).symm
        calc
          ((2 : ZMod (q ^ k)) ^ dq q) ^ ((z.val + q ^ (k - 1)) % q ^ k)
            = ((2 : ZMod (q ^ k)) ^ dq q) ^ (q ^ k * ((z.val + q ^ (k - 1)) / q ^ k)) *
                ((2 : ZMod (q ^ k)) ^ dq q) ^ ((z.val + q ^ (k - 1)) % q ^ k) := by
                  rw [pow_mul ((2 : ZMod (q ^ k)) ^ dq q) (q ^ k), hpowN, one_pow, one_mul]
          _ = ((2 : ZMod (q ^ k)) ^ dq q) ^ (z.val + q ^ (k - 1)) := by
                  rw [← pow_add ((2 : ZMod (q ^ k)) ^ dq q), ← hdiv]
          _ = ((2 : ZMod (q ^ k)) ^ dq q) ^ z.val := by
                  rw [pow_add ((2 : ZMod (q ^ k)) ^ dq q), hpow1, mul_one]
      have h1 := piFinTilted_fiberCoord_eq_mul hq hq5 hW hρ0 hρ1 (n := k) ⟨0, hd⟩ z'
      have h2 := piFinTilted_fiberCoord_eq_mul hq hq5 hW hρ0 hρ1 (n := k) ⟨0, hd⟩ z
      have h3 : piFinTilted q ρ (k + 1) (fiberCoord q k (⟨0, hd⟩, z')) =
          piFinTilted q ρ (k + 1) (fiberCoord q k (⟨0, hd⟩, z)) := by
        rw [hflat, hflat, hproj_eq]
      rw [h1, h2] at h3
      exact mul_left_cancel₀ he0.ne' h3
    -- Step C: Apply `logConv_diff_identity` to `h(w) := logBaseProb (w + q^{k-1}) - logBaseProb w`!
    let h : Fin (q ^ k) → ℝ := fun w =>
      logBaseProb q k ρ ⟨(w.val + q ^ (k - 1)) % q ^ k, Nat.mod_lt _ hqK⟩ - logBaseProb q k ρ w
    have hconv0 : ∀ z : Fin (q ^ k),
        ∑ t₀ : Fin (q ^ k), h ⟨(z.val + t₀.val) % q ^ k, Nat.mod_lt _ hqK⟩ * foldedGeomProb q k ρ t₀ = 0 := by
      intro z
      dsimp only [h]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have hsh : ∑ t₀ : Fin (q ^ k),
          logBaseProb q k ρ ⟨((z.val + t₀.val) % q ^ k + q ^ (k - 1)) % q ^ k, Nat.mod_lt _ hqK⟩ *
            foldedGeomProb q k ρ t₀ =
          logConvProb q k ρ ⟨(z.val + q ^ (k - 1)) % q ^ k, Nat.mod_lt _ hqK⟩ := by
        unfold logConvProb
        refine Finset.sum_congr rfl fun t₀ _ => ?_
        congr 2; apply Fin.ext; dsimp only
        calc
          ((z.val + t₀.val) % q ^ k + q ^ (k - 1)) % q ^ k
            = (z.val + t₀.val + q ^ (k - 1)) % q ^ k := Nat.mod_add_mod _ _ _
          _ = (z.val + q ^ (k - 1) + t₀.val) % q ^ k := by congr 1; omega
          _ = ((z.val + q ^ (k - 1)) % q ^ k + t₀.val) % q ^ k := (Nat.mod_add_mod _ _ _).symm
      rw [hsh, hconv_per z]
      exact sub_self _
    intro w
    have hid := logConv_diff_identity hq hq5 hρ0 hρ1 k h w
    dsimp only at hid
    rw [hconv0 w, hconv0 ⟨(w.val + 1) % q ^ k, Nat.mod_lt _ hqK⟩, mul_zero, sub_zero] at hid
    have h0 : h w = 0 := (mul_eq_zero.mp hid.symm).resolve_left (sub_ne_zero.mpr hθ1.ne')
    exact sub_eq_zero.mp h0
  -- Now prove `ringKL k < ringKL (k + 1)` by induction on `k ≥ 1`!
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (ringKL_mono hodd (by omega) (Nat.le_succ (k + 1)) hρ0 hρ1) with heq | hlt
    · exfalso
      have hper := hperiod (k + 1) (by omega) heq.symm
      cases k with
      | zero =>
        -- Base `k = 1`: `logBaseProb q 1 ρ` is `q^0 = 1`-periodic, hence constant, contradicting `piFinTilted q ρ 1 0 = 0`!
        have hq1 : 0 < q ^ 1 := Nat.pow_pos hq.pos
        have hconst : ∀ w : Fin (q ^ 1), logBaseProb q 1 ρ w = logBaseProb q 1 ρ ⟨0, hq1⟩ := by
          intro ⟨m, hm⟩
          induction m with
          | zero => rfl
          | succ m ihm =>
            have hstep := hper ⟨m, Nat.lt_of_succ_lt hm⟩
            have hidx : (⟨(m + q ^ 0) % q ^ 1, Nat.mod_lt _ hq1⟩ : Fin (q ^ 1)) = ⟨m + 1, hm⟩ :=
              Fin.ext (by dsimp only; rw [pow_zero, Nat.mod_eq_of_lt hm])
            rw [hidx] at hstep
            exact hstep.trans (ihm (Nat.lt_of_succ_lt hm))
        have h0 : logBaseProb q 1 ρ ⟨0, hq1⟩ = 0 := by
          unfold logBaseProb expToLift
          have hexp0 : ((((dqBaseGen q 1 ^ 0 : ZMod (q ^ 2)).val - 1) / q : ℕ) : ZMod (q ^ 1)) = 0 := by
            have : NeZero (q ^ 2) := ⟨(Nat.pow_pos hq.pos).ne'⟩
            have h1 : (1 : ZMod (q ^ 2)).val = 1 := by
              rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by nlinarith : 1 < q ^ 2)]
            simp [pow_zero, h1]
          rw [hexp0]
          have hnot : (0 : ZMod (q ^ 1)) ∉ Set.range (fiberCoord q 0) := by
            rintro ⟨⟨e, z⟩, heq0⟩
            have h2u : IsUnit (fiberCoord q 0 (e, z)) := by
              unfold fiberCoord dqBaseGen
              have hinv : IsUnit (inv2Mod q 1) :=
                isUnit_iff_exists_inv.mpr ⟨2, by rw [mul_comm]; exact ZAdic.two_mul_inv2Mod hodd 1⟩
              exact (hinv.pow _).mul (((ZAdic.isUnit_two_zmod hodd 1).pow _).pow _)
            rw [heq0] at h2u
            have hne0 : (0 : ZMod (q ^ 1)) ≠ 1 := by
              intro h01
              have hv := congrArg ZMod.val h01
              have : Fact (1 < q ^ 1) := ⟨by rw [pow_one]; omega⟩
              rw [ZMod.val_zero, ZMod.val_one] at hv
              omega
            exact hne0 (isUnit_iff_exists_inv.mp h2u |>.elim fun u hu => by simpa using hu)
          exact piFinTilted_eq_zero_of_not_mem_range_fiberCoord hq hq5 hW hρ0 hρ1 hnot
        have hsum1 : ∑ w : Fin (q ^ 1), logBaseProb q 1 ρ w = 1 := by
          unfold logBaseProb
          rw [Fintype.sum_bijective (expToLift q 1) (expToLift_bijective hq hq5 hW) _
            (piFinTilted q ρ 1) (fun _ => rfl)]
          exact sum_piFinTilted hodd (by omega) hρ0 hρ1 1
        have hsum0 : ∑ w : Fin (q ^ 1), logBaseProb q 1 ρ w = 0 :=
          Finset.sum_eq_zero fun w _ => (hconst w).trans h0
        linarith
      | succ k' =>
        -- Inductive step `k + 1 = k' + 2`: `logBaseProb (k'+2)` is `q^{k'+1}`-periodic ⇒
        -- `piFinTilted (k'+2)` is invariant under `expToLift (w + q^{k'+1}) - expToLift w`,
        -- which translates by a unit multiple of `q^{k'+1}` in `ZMod (q^{k'+2})` ⇒ `ringKL (k'+2) = ringKL (k'+1)`!
        set n := k' + 1
        have hn1 : 1 ≤ n := by omega
        have hqn1 : 0 < q ^ (n + 1) := Nat.pow_pos hq.pos
        have : NeZero (q ^ n) := ⟨(Nat.pow_pos hq.pos).ne'⟩
        have : NeZero (q ^ (n + 1)) := ⟨hqn1.ne'⟩
        have : NeZero (q ^ (n + 2)) := ⟨(Nat.pow_pos hq.pos).ne'⟩
        -- Step 1: `expToLift q (n+1) (w + q^n)` has the SAME `projZMod` mod `q^n` as `expToLift q (n+1) w`.
        -- Even better: iterating `w ↦ w + q^n` `j` times (`j < q`) visits ALL `q` elements of the fiber
        -- over `projZMod (expToLift w)`!
        have hfib_const : ∀ x₁ x₂ : ZMod (q ^ (n + 1)),
            projZMod q (n + 1) n (Nat.le_succ n) x₁ = projZMod q (n + 1) n (Nat.le_succ n) x₂ →
            piFinTilted q ρ (n + 1) x₁ = piFinTilted q ρ (n + 1) x₂ := by
          -- First show `logBaseProb (w + j * q^n) = logBaseProb w` for all `j : ℕ`.
          have hper_mul : ∀ (w : Fin (q ^ (n + 1))) (j : ℕ),
              logBaseProb q (n + 1) ρ ⟨(w.val + j * q ^ n) % q ^ (n + 1), Nat.mod_lt _ hqn1⟩ =
                logBaseProb q (n + 1) ρ w := by
            intro w j
            induction j with
            | zero =>
              congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt w.isLt])
            | succ j ihj =>
              have hstep := hper ⟨(w.val + j * q ^ n) % q ^ (n + 1), Nat.mod_lt _ hqn1⟩
              have hidx : (⟨((w.val + j * q ^ n) % q ^ (n + 1) + q ^ (n + 1 - 1)) % q ^ (n + 1), Nat.mod_lt _ hqn1⟩ :
                  Fin (q ^ (n + 1))) =
                  ⟨(w.val + (j + 1) * q ^ n) % q ^ (n + 1), Nat.mod_lt _ hqn1⟩ := by
                apply Fin.ext; dsimp only
                rw [Nat.add_sub_cancel, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                congr 1; ring
              rw [hidx] at hstep
              exact hstep.trans ihj
          -- Check that `projZMod (expToLift q (n+1) w₁) = projZMod (expToLift q (n+1) w₂)` iff `w₁ ≡ w₂ (mod q^n)`.
          have hproj_iff : ∀ w₁ w₂ : Fin (q ^ (n + 1)),
              projZMod q (n + 1) n (Nat.le_succ n) (expToLift q (n + 1) w₁) =
                projZMod q (n + 1) n (Nat.le_succ n) (expToLift q (n + 1) w₂) →
              w₁.val % q ^ n = w₂.val % q ^ n := by
            intro w₁ w₂ hp
            have hcast_eq : ∀ w : Fin (q ^ (n + 1)),
                ((1 + q * (projZMod q (n + 1) n (Nat.le_succ n) (expToLift q (n + 1) w)).val : ℕ) :
                  ZMod (q ^ (n + 1))) = ((2 : ZMod (q ^ (n + 1))) ^ dq q) ^ w.val := by
              intro w
              have h1 := congrArg (ZMod.castHom (pow_dvd_pow q (Nat.le_succ (n + 1))) (ZMod (q ^ (n + 1))))
                (one_add_q_mul_expToLift hq (by omega) (n := n + 1) w)
              unfold dqBaseGen at h1
              simp only [map_natCast, map_pow, map_ofNat] at h1
              rw [← h1]
              have hmod : (projZMod q (n + 1) n (Nat.le_succ n) (expToLift q (n + 1) w)).val ≡
                  (expToLift q (n + 1) w).val [MOD q ^ n] := by
                have hv : ((projZMod q (n + 1) n (Nat.le_succ n) (expToLift q (n + 1) w)).val : ZMod (q ^ n)) =
                    ((expToLift q (n + 1) w).val : ZMod (q ^ n)) := by
                  rw [ZMod.natCast_zmod_val]; unfold projZMod
                  conv_lhs => rw [← ZMod.natCast_zmod_val (expToLift q (n + 1) w)]
                  rw [map_natCast]
                exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hv
              have hqmul := (hmod.mul_left' q).add_left 1
              rw [← pow_succ'] at hqmul
              exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hqmul
            have hg_eq : ((2 : ZMod (q ^ (n + 1))) ^ dq q) ^ w₁.val =
                ((2 : ZMod (q ^ (n + 1))) ^ dq q) ^ w₂.val := by
              rw [← hcast_eq w₁, ← hcast_eq w₂, hp]
            have hord : orderOf ((2 : ZMod (q ^ (n + 1))) ^ dq q) = q ^ n := by
              have h := orderOf_two_pow_dq_zmod_prime_pow (q := q) (k := n + 1) hq hq5 hW (by omega)
              simpa [dq, Nat.add_sub_cancel] using h
            have hu : IsUnit ((2 : ZMod (q ^ (n + 1))) ^ dq q) :=
              (ZAdic.isUnit_two_zmod hodd (n + 1)).pow _
            have hmod_ord_aux : ∀ a b : ℕ,
                ((2 : ZMod (q ^ (n + 1))) ^ dq q) ^ a = ((2 : ZMod (q ^ (n + 1))) ^ dq q) ^ b →
                a ≡ b [MOD orderOf ((2 : ZMod (q ^ (n + 1))) ^ dq q)] := by
              intro a b hab
              wlog hle : a ≤ b generalizing a b
              · exact (this b a hab.symm (le_of_not_ge hle)).symm
              obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hle
              rw [hd', pow_add ((2 : ZMod (q ^ (n + 1))) ^ dq q)] at hab
              have hd1 : ((2 : ZMod (q ^ (n + 1))) ^ dq q) ^ d = 1 :=
                ((hu.pow a).mul_left_cancel (by rw [mul_one]; exact hab)).symm
              have hdvd : orderOf ((2 : ZMod (q ^ (n + 1))) ^ dq q) ∣ d :=
                orderOf_dvd_of_pow_eq_one hd1
              rcases hdvd with ⟨c, rfl⟩
              rw [hd']
              exact (Nat.ModEq.add_left a (Nat.modEq_zero_iff_dvd.mpr ⟨c, rfl⟩)).symm
            have hmod_ord := hmod_ord_aux w₁.val w₂.val hg_eq
            rw [hord] at hmod_ord
            exact hmod_ord
          intro x₁ x₂ hpx
          rcases (expToLift_bijective hq hq5 hW (n := n + 1)).2 x₁ with ⟨w₁, rfl⟩
          rcases (expToLift_bijective hq hq5 hW (n := n + 1)).2 x₂ with ⟨w₂, rfl⟩
          have hmod := hproj_iff w₁ w₂ hpx
          -- Both `w₁` and `w₂` have the form `r + j * q^n` with the same `r = w₁.val % q^n < q^n`.
          have hw1 : w₁ = ⟨((w₁.val % q ^ n) + (w₁.val / q ^ n) * q ^ n) % q ^ (n + 1), Nat.mod_lt _ hqn1⟩ := by
            apply Fin.ext; dsimp only
            rw [mul_comm, Nat.mod_add_div, Nat.mod_eq_of_lt w₁.isLt]
          have hw2 : w₂ = ⟨((w₁.val % q ^ n) + (w₂.val / q ^ n) * q ^ n) % q ^ (n + 1), Nat.mod_lt _ hqn1⟩ := by
            apply Fin.ext; dsimp only
            rw [hmod, mul_comm, Nat.mod_add_div, Nat.mod_eq_of_lt w₂.isLt]
          set wr : Fin (q ^ (n + 1)) := ⟨w₁.val % q ^ n,
            lt_trans (Nat.mod_lt _ (Nat.pow_pos hq.pos)) (Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self n))⟩
          change logBaseProb q (n + 1) ρ w₁ = logBaseProb q (n + 1) ρ w₂
          rw [hw1, hw2]
          exact (hper_mul wr (w₁.val / q ^ n)).trans (hper_mul wr (w₂.val / q ^ n)).symm
        -- Step 2: Fiber-constancy implies `piFinTilted (n+1) x = piFinTilted n (proj x) / q`,
        -- hence `ringKL (n+1) - ringKL n = 0`, contradicting `ih`!
        have hflat_n : ∀ x : ZMod (q ^ (n + 1)),
            piFinTilted q ρ (n + 1) x = piFinTilted q ρ n (projZMod q (n + 1) n (Nat.le_succ n) x) / (q : ℝ) := by
          intro x
          set z := projZMod q (n + 1) n (Nat.le_succ n) x
          have hsum_z := sum_projZMod_piFinTilted (q := q) (m := n) (n := n + 1) (Nat.le_succ n) hρ0 hρ1 z
          have hconst_sum : ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ (n + 1)) =>
              projZMod q (n + 1) n (Nat.le_succ n) y = z), piFinTilted q ρ (n + 1) y =
              (q : ℝ) * piFinTilted q ρ (n + 1) x := by
            have hcard : (Finset.univ.filter (fun y : ZMod (q ^ (n + 1)) =>
                projZMod q (n + 1) n (Nat.le_succ n) y = z)).card = q := by
              have hbij : (Finset.univ.filter (fun y : ZMod (q ^ (n + 1)) =>
                  projZMod q (n + 1) n (Nat.le_succ n) y = z)).card = (Finset.univ : Finset (Fin q)).card := by
                refine Finset.card_bij (fun y _ => ⟨y.val / q ^ n, by
                    have hy : y.val < q ^ n * q := by rw [← pow_succ]; exact y.val_lt
                    exact Nat.div_lt_of_lt_mul hy⟩)
                  (fun _ _ => Finset.mem_univ _) ?_ ?_
                · intro y₁ hy₁ y₂ hy₂ hd'
                  have hval_m : ∀ y ∈ Finset.univ.filter (fun y : ZMod (q ^ (n + 1)) =>
                      projZMod q (n + 1) n (Nat.le_succ n) y = z), y.val % q ^ n = z.val := by
                    intro y hy
                    have he := (Finset.mem_filter.mp hy).2; unfold projZMod at he
                    have hcast : ZMod.castHom (pow_dvd_pow q (Nat.le_succ n)) (ZMod (q ^ n)) y = (y.val : ZMod (q ^ n)) := by
                      conv_lhs => rw [← ZMod.natCast_zmod_val y]; rw [map_natCast]
                    have hv := congrArg ZMod.val (hcast.symm.trans he); rwa [ZMod.val_natCast] at hv
                  have hdiv_eq : y₁.val / q ^ n = y₂.val / q ^ n := congrArg Fin.val hd'
                  apply ZMod.val_injective
                  rw [← Nat.div_add_mod y₁.val (q ^ n), ← Nat.div_add_mod y₂.val (q ^ n),
                    hdiv_eq, hval_m y₁ hy₁, hval_m y₂ hy₂]
                · intro t _
                  have hlt : z.val + q ^ n * t.val < q ^ (n + 1) := by
                    have h1 := Nat.add_lt_add_right z.val_lt (q ^ n * t.val)
                    have h2 : q ^ n * (t.val + 1) ≤ q ^ n * q := Nat.mul_le_mul_left _ t.isLt
                    have h3 : q ^ n * q = q ^ (n + 1) := (pow_succ q n).symm
                    linarith
                  refine ⟨((z.val + q ^ n * t.val : ℕ) : ZMod (q ^ (n + 1))),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                  · unfold projZMod; rw [map_natCast]; apply ZMod.val_injective
                    rw [ZMod.val_natCast, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.val_lt]
                  · apply Fin.ext; dsimp only
                    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
                      Nat.add_mul_div_left _ _ (Nat.pow_pos hq.pos), Nat.div_eq_of_lt z.val_lt, zero_add]
              rw [hbij, Finset.card_univ, Fintype.card_fin]
            rw [Finset.sum_congr rfl (fun y hy => hfib_const y x (Finset.mem_filter.mp hy).2),
              Finset.sum_const, hcard, nsmul_eq_mul]
          have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
          have he : (q : ℝ) * piFinTilted q ρ (n + 1) x = piFinTilted q ρ n z :=
            hconst_sum.symm.trans hsum_z
          exact (eq_div_iff hqpos.ne').mpr (by linarith)
        have hrel := ringKL_sub_ringKL_eq_relEntropy (q := q) (m := n) (n := n + 1) (Nat.le_succ n) hρ0 hρ1
        have h0 : ringKL q (n + 1) ρ - ringKL q n ρ = 0 := by
          rw [hrel]
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [Nat.add_sub_cancel_left, pow_one, ← div_eq_inv_mul, hflat_n x]
          by_cases hx : piFinTilted q ρ n (projZMod q (n + 1) n (Nat.le_succ n) x) / (q : ℝ) = 0
          · simp [hx]
          · rw [div_self hx, Real.log_one, mul_zero]
        have hlt_prev := ih hn1
        linarith
    · exact hlt

/-- **Strict Positivity of the `M1` Deficit (`condEntropyTGivenZ_gt_excess`):**
For every odd non-Wieferich prime `q ≥ 5`, `ρ ∈ (0, 1)`, and `k ≥ 1`, `δ_k > 0` strictly. -/
theorem condEntropyTGivenZ_gt_excess {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < condEntropyTGivenZ q k ρ - (geomEntropy ρ - Real.log (q : ℝ)) := by
  rw [← ringKL_succ_sub_ringKL_eq_condEntropy_sub_excess hq hq5 hW hρ0 hρ1 k]
  exact sub_pos.mpr (ringKL_lt_succ hq hq5 hW hρ0 hρ1 k hk)

/-- **Zero-Wrapping-Error Folded-Geometric Marginal Identity (`foldedGeomProb_sum_mod_pow`):**
For every `k ≤ n` and `r : Fin (q^k)`, summing `foldedGeomProb q n ρ` over the `q^{n-k}` lifts
`r + j * q^k` recovers `foldedGeomProb q k ρ r` identically (`0` wrapping error). -/
theorem foldedGeomProb_sum_mod_pow {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {k n : ℕ} (hkn : k ≤ n) (r : Fin (q ^ k)) :
    ∑ j : Fin (q ^ (n - k)),
      foldedGeomProb q n ρ
        ⟨r.val + j.val * q ^ k, by
          have h1 : r.val + j.val * q ^ k < q ^ k * (j.val + 1) := by linarith [r.isLt]
          have h2 : q ^ k * (j.val + 1) ≤ q ^ k * q ^ (n - k) := Nat.mul_le_mul_left _ j.isLt
          have h3 : q ^ k * q ^ (n - k) = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
          omega⟩ =
    foldedGeomProb q k ρ r := by
  set θ : ℝ := (1 - ρ) ^ dq q
  have hd : 0 < dq q := dq_pos_of_prime hq hq5
  have hθ0 : 0 < θ := pow_pos (by linarith) _
  have hθ1 : θ < 1 := pow_lt_one₀ (by linarith) (by linarith) hd.ne'
  have hqk_pos : 0 < q ^ k := Nat.pow_pos hq.pos
  have hqn_pos : 0 < q ^ n := Nat.pow_pos hq.pos
  have hden_k : (1 - θ ^ (q ^ k) : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hθ0.le hθ1 hqk_pos.ne'))
  have hden_n : (1 - θ ^ (q ^ n) : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hθ0.le hθ1 hqn_pos.ne'))
  unfold foldedGeomProb
  have hrew : ∀ j : Fin (q ^ (n - k)),
      (1 - θ) * θ ^ (r.val + j.val * q ^ k) / (1 - θ ^ (q ^ n)) =
        ((1 - θ) * θ ^ r.val / (1 - θ ^ (q ^ n))) * (θ ^ (q ^ k)) ^ j.val := by
    intro j
    rw [pow_add θ r.val, mul_comm j.val (q ^ k), pow_mul]; ring
  rw [Finset.sum_congr rfl (fun j _ => hrew j),
    ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => (θ ^ (q ^ k)) ^ j) (q ^ (n - k))]
  have hθk_ne : θ ^ (q ^ k) ≠ 1 := ne_of_lt (pow_lt_one₀ hθ0.le hθ1 hqk_pos.ne')
  rw [geom_sum_eq hθk_ne, ← pow_mul θ (q ^ k), ← pow_add q k, Nat.add_sub_of_le hkn]
  change ((1 - θ) * θ ^ r.val / (1 - θ ^ (q ^ n))) * ((θ ^ (q ^ n) - 1) / (θ ^ (q ^ k) - 1)) =
    (1 - θ) * θ ^ r.val / (1 - θ ^ (q ^ k))
  have hden_k' : (θ ^ (q ^ k) - 1 : ℝ) ≠ 0 := sub_ne_zero.mpr hθk_ne
  field_simp [hden_k, hden_n, hden_k']
  ring

/-- The exact `q^k`-periodic test distribution on `Fin (q^n)` (`k ≤ n`) lifting `logBaseProb q k ρ`
uniformly along `q^k Z / q^n Z` (preserving exact `mod q^k` and `mod q` coset marginals). -/
noncomputable def periodicLiftDist (q n k : ℕ) (ρ : ℝ) (w : Fin (q ^ n)) : ℝ :=
  if hq : 0 < q ^ k then
    logBaseProb q k ρ ⟨w.val % q ^ k, Nat.mod_lt _ hq⟩ / (q : ℝ) ^ (n - k)
  else 0

lemma periodicLiftDist_nonneg (q : ℕ) (ρ : ℝ) (n k : ℕ) (w : Fin (q ^ n)) :
    0 ≤ periodicLiftDist q n k ρ w := by
  unfold periodicLiftDist
  split_ifs with hqk
  · exact div_nonneg (piFinTilted_nonneg q ρ k _) (by positivity)
  · exact le_refl 0

lemma sum_periodicLiftDist_mod_pow {q : ℕ} (hq : Nat.Prime q) {ρ : ℝ}
    {k n : ℕ} (hkn : k ≤ n) (r : Fin (q ^ k)) :
    ∑ j : Fin (q ^ (n - k)),
      periodicLiftDist q n k ρ
        ⟨r.val + j.val * q ^ k, by
          have h1 : r.val + j.val * q ^ k < q ^ k * (j.val + 1) := by linarith [r.isLt]
          have h2 : q ^ k * (j.val + 1) ≤ q ^ k * q ^ (n - k) := Nat.mul_le_mul_left _ j.isLt
          have h3 : q ^ k * q ^ (n - k) = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
          omega⟩ =
    logBaseProb q k ρ r := by
  have hqk : 0 < q ^ k := Nat.pow_pos hq.pos
  have hqnk_ne : ((q : ℝ) ^ (n - k)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne_zero)
  unfold periodicLiftDist
  simp only [hqk, ↓reduceDIte]
  have hrew : ∀ j : Fin (q ^ (n - k)),
      (⟨(r.val + j.val * q ^ k) % q ^ k, Nat.mod_lt _ hqk⟩ : Fin (q ^ k)) = r := fun j =>
    Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt])
  simp_rw [hrew]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    mul_div_cancel₀ _ hqnk_ne]

lemma sum_periodicLiftDist {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k n : ℕ} (hkn : k ≤ n) :
    ∑ w : Fin (q ^ n), periodicLiftDist q n k ρ w = 1 := by
  have hodd := prime_odd_of_three_le hq (by omega)
  have hqk : 0 < q ^ k := Nat.pow_pos hq.pos
  have hqpow : q ^ k * q ^ (n - k) = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
  let splitFin : Fin (q ^ k) × Fin (q ^ (n - k)) ≃ Fin (q ^ n) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * q ^ k, by
        have h1 : p.1.val + p.2.val * q ^ k < q ^ k * (p.2.val + 1) := by linarith [p.1.isLt]
        have h2 : q ^ k * (p.2.val + 1) ≤ q ^ k * q ^ (n - k) := Nat.mul_le_mul_left _ p.2.isLt
        omega⟩
      invFun := fun w => (⟨w.val % q ^ k, Nat.mod_lt _ hqk⟩,
        ⟨w.val / q ^ k, Nat.div_lt_of_lt_mul (by rw [hqpow]; exact w.isLt)⟩)
      left_inv := fun p => Prod.ext
        (Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]))
        (Fin.ext (by dsimp only; rw [Nat.add_mul_div_right _ _ hqk, Nat.div_eq_of_lt p.1.isLt, zero_add]))
      right_inv := fun w => Fin.ext (by dsimp only; rw [mul_comm, Nat.mod_add_div]) }
  rw [← Fintype.sum_equiv splitFin _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp_rw [splitFin, Equiv.coe_fn_mk, sum_periodicLiftDist_mod_pow hq hkn]
  unfold logBaseProb
  have hbij := expToLift_bijective (n := k) hq hq5 hW
  rw [Fintype.sum_bijective (expToLift q k) hbij _ (piFinTilted q ρ k) (fun _ => rfl)]
  exact sum_piFinTilted hodd (by omega) hρ0 hρ1 k

/-- Single-step `M1` cyclic convolution of an arbitrary distribution `p : Fin (q^n) → ℝ` with
`foldedGeomProb q n ρ`. -/
noncomputable def cyclicLogConv (q n : ℕ) (ρ : ℝ) (p : Fin (q ^ n) → ℝ) (z : Fin (q ^ n)) : ℝ :=
  if hq : 0 < q ^ n then
    ∑ t₀ : Fin (q ^ n), p ⟨(z.val + t₀.val) % q ^ n, Nat.mod_lt _ hq⟩ * foldedGeomProb q n ρ t₀
  else 0

/-- Single-step `M1` entropy deficit of an arbitrary log-fiber input `p` on `Fin (q^n)`:
`(log q - H(cosetWeight)) - (H(p * g_n) - H(p))`. -/
noncomputable def singleStepM1Deficit (q n : ℕ) (ρ : ℝ) (p : Fin (q ^ n) → ℝ) : ℝ :=
  (Real.log (q : ℝ) - shannonEntropyFin (cosetWeight q ρ)) -
    (shannonEntropyFin (cyclicLogConv q n ρ p) - shannonEntropyFin p)

/-- **Wall #11-b Part 3 (`wall11b_periodicLift_deficit_eq`):**
For every odd non-Wieferich prime `q ≥ 5`, `ρ ∈ (0, 1)`, and `1 ≤ k ≤ n`, the `q^k`-periodic
lift `periodicLiftDist q n k ρ` has exact single-step `M1` entropy deficit EQUAL TO `δ_k > 0`
identically for all `n ≥ k` (obstructing every single-step or fixed-depth `mod q^k` bound). -/
theorem wall11b_periodicLift_deficit_eq {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    singleStepM1Deficit q n ρ (periodicLiftDist q n k ρ) =
      condEntropyTGivenZ q k ρ - (geomEntropy ρ - Real.log (q : ℝ)) ∧
    0 < singleStepM1Deficit q n ρ (periodicLiftDist q n k ρ) := by
  have hodd := prime_odd_of_three_le hq (by omega)
  have hqk : 0 < q ^ k := Nat.pow_pos hq.pos
  have hqn : 0 < q ^ n := Nat.pow_pos hq.pos
  have hqnk : 0 < q ^ (n - k) := Nat.pow_pos hq.pos
  have hqpow : q ^ n = q ^ k * q ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  have hqnk_r : (0 : ℝ) < (q : ℝ) ^ (n - k) := by positivity
  -- Bijection `Fin (q^k) × Fin (q^(n-k)) ≃ Fin (q^n)` via `(r, j) ↦ r + j * q^k`.
  let splitFin : Fin (q ^ k) × Fin (q ^ (n - k)) ≃ Fin (q ^ n) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * q ^ k, by
        have h1 : p.1.val + p.2.val * q ^ k < q ^ k * (p.2.val + 1) := by linarith [p.1.isLt]
        have h2 : q ^ k * (p.2.val + 1) ≤ q ^ k * q ^ (n - k) := Nat.mul_le_mul_left _ p.2.isLt
        omega⟩
      invFun := fun w => (⟨w.val % q ^ k, Nat.mod_lt _ hqk⟩,
        ⟨w.val / q ^ k, by
          have hw : w.val < q ^ k * q ^ (n - k) := by rw [← hqpow]; exact w.isLt
          exact Nat.div_lt_of_lt_mul hw⟩)
      left_inv := fun p => Prod.ext
        (Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]))
        (Fin.ext (by dsimp only; rw [Nat.add_mul_div_right _ _ hqk, Nat.div_eq_of_lt p.1.isLt, zero_add]))
      right_inv := fun w => Fin.ext (by dsimp only; rw [mul_comm, Nat.mod_add_div]) }
  -- Step 1: `cyclicLogConv` of `periodicLiftDist` is the exact `q^k`-periodic lift of `logConvProb q k ρ`!
  have hconv_lift : ∀ z : Fin (q ^ n),
      cyclicLogConv q n ρ (periodicLiftDist q n k ρ) z =
        logConvProb q k ρ ⟨z.val % q ^ k, Nat.mod_lt _ hqk⟩ / (q : ℝ) ^ (n - k) := by
    intro z
    unfold cyclicLogConv periodicLiftDist
    simp only [hqn, hqk, ↓reduceDIte]
    rw [← Fintype.sum_equiv splitFin _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hmod_term : ∀ (r : Fin (q ^ k)) (j : Fin (q ^ (n - k))),
        (⟨((z.val + (r.val + j.val * q ^ k)) % q ^ n) % q ^ k, Nat.mod_lt _ hqk⟩ : Fin (q ^ k)) =
          ⟨(z.val % q ^ k + r.val) % q ^ k, Nat.mod_lt _ hqk⟩ := by
      intro r j
      apply Fin.ext; dsimp only
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow q hkn)]
      calc
        (z.val + (r.val + j.val * q ^ k)) % q ^ k
          = (z.val + r.val + j.val * q ^ k) % q ^ k := by congr 1; omega
        _ = (z.val + r.val) % q ^ k := Nat.add_mul_mod_self_right _ _ _
        _ = (z.val % q ^ k + r.val) % q ^ k := (Nat.mod_add_mod _ _ _).symm
    simp_rw [splitFin, Equiv.coe_fn_mk, hmod_term, div_mul_eq_mul_div, ← Finset.sum_div,
      ← Finset.mul_sum]
    have hinner : ∀ r : Fin (q ^ k),
        ∑ j : Fin (q ^ (n - k)),
          foldedGeomProb q n ρ ⟨r.val + j.val * q ^ k, by
            have h1 : r.val + j.val * q ^ k < q ^ k * (j.val + 1) := by linarith [r.isLt]
            have h2 : q ^ k * (j.val + 1) ≤ q ^ k * q ^ (n - k) := Nat.mul_le_mul_left _ j.isLt
            omega⟩ =
        foldedGeomProb q k ρ r :=
      fun r => foldedGeomProb_sum_mod_pow hq hq5 hρ0 hρ1 hkn r
    simp_rw [hinner]
    rfl
  -- Step 2: Lifting any distribution `p` on `Fin (q^k)` uniformly by `q^{n-k}` adds `(n-k) log q` to its entropy.
  have hH_lift : ∀ (p : Fin (q ^ k) → ℝ), (∑ r : Fin (q ^ k), p r = 1) →
      shannonEntropyFin (fun w : Fin (q ^ n) => p ⟨w.val % q ^ k, Nat.mod_lt _ hqk⟩ / (q : ℝ) ^ (n - k)) =
        shannonEntropyFin p + ((n - k : ℕ) : ℝ) * Real.log (q : ℝ) := by
    intro p hsum1
    unfold shannonEntropyFin
    rw [← Fintype.sum_equiv splitFin _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hmod_s : ∀ (r : Fin (q ^ k)) (j : Fin (q ^ (n - k))),
        (⟨(splitFin (r, j)).val % q ^ k, Nat.mod_lt _ hqk⟩ : Fin (q ^ k)) = r := fun r j => by
      apply Fin.ext; dsimp only [splitFin, Equiv.coe_fn_mk]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hinner : ∀ r : Fin (q ^ k),
        ∑ j : Fin (q ^ (n - k)),
          (p ⟨(splitFin (r, j)).val % q ^ k, Nat.mod_lt _ hqk⟩ / (q : ℝ) ^ (n - k)) *
            Real.log (p ⟨(splitFin (r, j)).val % q ^ k, Nat.mod_lt _ hqk⟩ / (q : ℝ) ^ (n - k)) =
          p r * Real.log (p r) - p r * (((n - k : ℕ) : ℝ) * Real.log (q : ℝ)) := by
      intro r
      have hterm : ∀ j : Fin (q ^ (n - k)),
          (p ⟨(splitFin (r, j)).val % q ^ k, Nat.mod_lt _ hqk⟩ / (q : ℝ) ^ (n - k)) *
            Real.log (p ⟨(splitFin (r, j)).val % q ^ k, Nat.mod_lt _ hqk⟩ / (q : ℝ) ^ (n - k)) =
          (p r / (q : ℝ) ^ (n - k)) * Real.log (p r / (q : ℝ) ^ (n - k)) := by
        intro j; rw [hmod_s r j]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      by_cases hpr : p r = 0
      · simp [hpr]
      · rw [Real.log_div hpr hqnk_r.ne', Real.log_pow]
        field_simp [hqnk_r.ne']
    simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    ring
  have hsum_base : ∑ r : Fin (q ^ k), logBaseProb q k ρ r = 1 := by
    unfold logBaseProb
    rw [Fintype.sum_bijective (expToLift q k) (expToLift_bijective hq hq5 hW) _ (piFinTilted q ρ k) (fun _ => rfl)]
    exact sum_piFinTilted hodd (by omega) hρ0 hρ1 k
  have hsum_conv : ∑ r : Fin (q ^ k), logConvProb q k ρ r = 1 := by
    unfold logConvProb
    rw [Finset.sum_comm]
    have hshift : ∀ t₀ : Fin (q ^ k),
        ∑ z : Fin (q ^ k), logBaseProb q k ρ ⟨(z.val + t₀.val) % q ^ k, Nat.mod_lt _ hqk⟩ = 1 := by
      intro t₀
      have hbij : Function.Bijective (fun z : Fin (q ^ k) =>
          (⟨(z.val + t₀.val) % q ^ k, Nat.mod_lt _ hqk⟩ : Fin (q ^ k))) := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun z₁ z₂ hz => ?_, rfl⟩
        have hv : (z₁.val + t₀.val) % q ^ k = (z₂.val + t₀.val) % q ^ k := congrArg Fin.val hz
        have hmod : ((z₁.val + t₀.val : ℕ) : ZMod (q ^ k)) = ((z₂.val + t₀.val : ℕ) : ZMod (q ^ k)) := by
          rw [ZMod.natCast_eq_natCast_iff']; exact hv
        push_cast at hmod
        have hc := congrArg ZMod.val (add_right_cancel hmod)
        have : NeZero (q ^ k) := ⟨hqk.ne'⟩
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt z₁.isLt, Nat.mod_eq_of_lt z₂.isLt] at hc
        exact Fin.ext hc
      rw [Fintype.sum_bijective _ hbij _ (logBaseProb q k ρ) (fun _ => rfl)]
      exact hsum_base
    simp_rw [← Finset.sum_mul, hshift, one_mul]
    exact sum_foldedGeomProb hq hq5 hρ0 hρ1
  -- Step 3: Compute `singleStepM1Deficit` and match with `ringKL (k + 1) - ringKL k = δ_k`!
  have hdef_eq : singleStepM1Deficit q n ρ (periodicLiftDist q n k ρ) =
      condEntropyTGivenZ q k ρ - (geomEntropy ρ - Real.log (q : ℝ)) := by
    unfold singleStepM1Deficit
    have hH1 : shannonEntropyFin (periodicLiftDist q n k ρ) =
        shannonEntropyFin (logBaseProb q k ρ) + ((n - k : ℕ) : ℝ) * Real.log (q : ℝ) := by
      have hfun : periodicLiftDist q n k ρ =
          (fun w : Fin (q ^ n) => logBaseProb q k ρ ⟨w.val % q ^ k, Nat.mod_lt _ hqk⟩ / (q : ℝ) ^ (n - k)) := by
        ext w; unfold periodicLiftDist; simp [hqk]
      rw [hfun]
      exact hH_lift (logBaseProb q k ρ) hsum_base
    have hH2 : shannonEntropyFin (cyclicLogConv q n ρ (periodicLiftDist q n k ρ)) =
        shannonEntropyFin (logConvProb q k ρ) + ((n - k : ℕ) : ℝ) * Real.log (q : ℝ) := by
      have hfun : cyclicLogConv q n ρ (periodicLiftDist q n k ρ) =
          (fun z : Fin (q ^ n) => logConvProb q k ρ ⟨z.val % q ^ k, Nat.mod_lt _ hqk⟩ / (q : ℝ) ^ (n - k)) := by
        ext z; exact hconv_lift z
      rw [hfun]
      exact hH_lift (logConvProb q k ρ) hsum_conv
    rw [hH1, hH2]
    -- Compare `(log q - H(cw)) - (H(logConvProb k) - H(logBaseProb k))` with `δ_k` via `shannon_chain_rule_logConv`!
    have hchain := shannon_chain_rule_logConv (n := k) hq hq5 hW hρ0 hρ1
    have hH_geom : geomEntropy ρ =
        shannonEntropyFin (cosetWeight q ρ) + shannonEntropyFin (foldedGeomProb q k ρ) +
          geomEntropy (1 - ((1 - ρ) ^ dq q) ^ (q ^ k)) := by
      have h1 := geomEntropy_decomp_mod (r := 1 - ρ) (by linarith) (by linarith) (dq_pos_of_prime hq hq5)
      rw [sub_sub_cancel] at h1
      have hθ0 : 0 < (1 - ρ) ^ dq q := pow_pos (by linarith) _
      have hθ1 : (1 - ρ) ^ dq q < 1 := pow_lt_one₀ (by linarith) (by linarith) (dq_pos_of_prime hq hq5).ne'
      have h2 := geomEntropy_decomp_mod (r := (1 - ρ) ^ dq q) hθ0 hθ1 hqk
      have hcw_eq : (fun j : Fin (dq q) => ρ * (1 - ρ) ^ j.val / (1 - (1 - ρ) ^ dq q)) =
          cosetWeight q ρ := rfl
      have hfg_eq : (fun j : Fin (q ^ k) =>
          (1 - (1 - ρ) ^ dq q) * ((1 - ρ) ^ dq q) ^ j.val / (1 - ((1 - ρ) ^ dq q) ^ (q ^ k))) =
          foldedGeomProb q k ρ := rfl
      rw [hcw_eq, h2, hfg_eq] at h1
      linarith
    unfold condEntropyTGivenZ
    linarith
  exact ⟨hdef_eq, hdef_eq ▸ condEntropyTGivenZ_gt_excess hq hq5 hW hρ0 hρ1 hk⟩

/-! ## Section 3 — Wall #11-a (`W11-a`: `L1MixingQ` & Bounded `ringKL` Both Force `π_∞ ≪ μ_q`) -/

/-- Level-`n` cylinder density function on `ZAdic q`: `f_n(x) = q^n * piFinTilted q ρ n (proj q n x)`. -/
noncomputable def ringDensityZAdic (q : ℕ) (ρ : ℝ) (n : ℕ) (x : ZAdic q) : ℝ :=
  ringDensityQ q ρ n (ZAdic.proj q n x)

lemma measurable_ringDensityZAdic (q : ℕ) [NeZero q] (ρ : ℝ) (n : ℕ) :
    Measurable (ringDensityZAdic q ρ n) := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero n (NeZero.ne q)⟩
  exact (measurable_of_finite (ringDensityQ q ρ n)).comp (ZAdic.measurable_proj q n)

lemma ringDensityZAdic_nonneg (q : ℕ) (ρ : ℝ) (n : ℕ) (x : ZAdic q) :
    0 ≤ ringDensityZAdic q ρ n x := by
  unfold ringDensityZAdic ringDensityQ
  exact mul_nonneg (by positivity) (piFinTilted_nonneg q ρ n _)

lemma projZMod_proj_eq {q m n : ℕ} (hmn : m ≤ n) (x : ZAdic q) :
    projZMod q n m hmn (ZAdic.proj q n x) = ZAdic.proj q m x := by
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm0
    unfold projZMod
    rw [ZMod.castHom_self]; rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · unfold projZMod
      rw [ZMod.castHom_self]; rfl
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hstep : ZMod.castHom (pow_dvd_pow q (Nat.le_succ n)) (ZMod (q ^ n)) (ZAdic.proj q (n + 1) x) =
          ZAdic.proj q n x := x.2 n
      have hcomp : ZMod.castHom (pow_dvd_pow q hmn) (ZMod (q ^ m)) (ZAdic.proj q (n + 1) x) =
          ZMod.castHom (pow_dvd_pow q hmn') (ZMod (q ^ m))
            (ZMod.castHom (pow_dvd_pow q (Nat.le_succ n)) (ZMod (q ^ n)) (ZAdic.proj q (n + 1) x)) := by
        have hc := ZMod.castHom_comp (pow_dvd_pow q hmn') (pow_dvd_pow q (Nat.le_succ n))
        exact (congrArg (fun f : ZMod (q ^ (n + 1)) →+* ZMod (q ^ m) => f (ZAdic.proj q (n + 1) x)) hc).symm
      unfold projZMod at ih ⊢
      rw [hcomp, hstep]
      exact ih hmn'

/-- Exact Haar integral of any level-`n` cylinder function on `ZAdic q` equals its finite
`ringMeanQ` average on `ZMod (q ^ n)`. -/
lemma integral_comp_proj_haarZAdic_eq_ringMeanQ {q : ℕ} [NeZero q] (hq : 1 ≤ q) (n : ℕ)
    (g : ZMod (q ^ n) → ℝ) :
    ∫ x : ZAdic q, g (ZAdic.proj q n x) ∂(haarZAdic q) = ringMeanQ q n g := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero _ (by omega)⟩
  rw [integral_comp_proj_haarZAdic hq n g]
  unfold ringMeanQ
  rw [div_eq_inv_mul]

lemma integrable_comp_proj_haarZAdic {q : ℕ} [NeZero q] (hq : 1 ≤ q) (n : ℕ)
    (g : ZMod (q ^ n) → ℝ) :
    Integrable (fun x : ZAdic q => g (ZAdic.proj q n x)) (haarZAdic q) := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero _ (by omega)⟩
  have hpart : (fun x : ZAdic q => g (ZAdic.proj q n x)) =
      fun x => ∑ a : ZMod (q ^ n), (ZAdic.cylinder q n a).indicator (fun _ => g a) x := by
    ext x
    rw [Finset.sum_eq_single (ZAdic.proj q n x)]
    · exact (Set.indicator_of_mem
        (show x ∈ ZAdic.cylinder q n (ZAdic.proj q n x) from ZAdic.mem_cylinder.mpr rfl)
        (fun _ => g (ZAdic.proj q n x))).symm
    · intro a _ hne
      rw [Set.indicator_of_notMem (by rw [ZAdic.mem_cylinder]; exact Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpart]
  refine Finset.induction_on (Finset.univ : Finset (ZMod (q ^ n))) ?_ ?_
  · simp
  · intro a s ha ih
    have heq : (fun x => ∑ b ∈ insert a s, (ZAdic.cylinder q n b).indicator (fun _ => g b) x) =
        fun x => (ZAdic.cylinder q n a).indicator (fun _ => g a) x +
          ∑ b ∈ s, (ZAdic.cylinder q n b).indicator (fun _ => g b) x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact ((integrable_const (g a)).indicator (ZAdic.measurableSet_cylinder q n a)).add ih

/-- Exact cylinder integral of `ringDensityZAdic q ρ n` over any coarser cylinder `cylinder q m a`
(`m ≤ n`) equals `piFinTilted q ρ m a`. -/
lemma setIntegral_ringDensityZAdic_cylinder {q : ℕ} [NeZero q] (hq : 1 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m n : ℕ} (hmn : m ≤ n) (a : ZMod (q ^ m)) :
    ∫ x in ZAdic.cylinder q m a, ringDensityZAdic q ρ n x ∂(haarZAdic q) =
      piFinTilted q ρ m a := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero _ (by omega)⟩
  have : NeZero (q ^ m) := ⟨pow_ne_zero _ (by omega)⟩
  rw [← integral_indicator (ZAdic.measurableSet_cylinder q m a)]
  have hcomp : (ZAdic.cylinder q m a).indicator (ringDensityZAdic q ρ n) =
      fun x => (if projZMod q n m hmn (ZAdic.proj q n x) = a then ringDensityQ q ρ n (ZAdic.proj q n x) else 0) := by
    ext x
    have hproj : projZMod q n m hmn (ZAdic.proj q n x) = ZAdic.proj q m x := projZMod_proj_eq hmn x
    by_cases hx : x ∈ ZAdic.cylinder q m a
    · have hxm : ZAdic.proj q m x = a := (ZAdic.mem_cylinder).mp hx
      simp only [Set.indicator_of_mem hx, hproj, hxm, ↓reduceIte]; rfl
    · have hxm : ZAdic.proj q m x ≠ a := fun h => hx ((ZAdic.mem_cylinder).mpr h)
      simp only [Set.indicator_of_notMem hx, hproj, hxm, ↓reduceIte]
  rw [hcomp, integral_comp_proj_haarZAdic_eq_ringMeanQ hq n
    (fun y => if projZMod q n m hmn y = a then ringDensityQ q ρ n y else 0)]
  unfold ringMeanQ ringDensityQ
  have hqpos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  simp_rw [← Finset.sum_filter, ← Finset.mul_sum]
  rw [mul_div_cancel_left₀ _ hqpos.ne']
  exact sum_projZMod_piFinTilted hmn hρ0 hρ1 a

/-- Exact `L^1(haarZAdic q)` distance between cylinder densities `f_n` and `f_m` (`m ≤ n`) equals
`ringMeanQ q n (|ringDensityQ n - ringDensityQ m ∘ projZMod|)`. -/
lemma integral_abs_ringDensityZAdic_sub {q : ℕ} [NeZero q] (hq : 1 ≤ q) {ρ : ℝ}
    {m n : ℕ} (hmn : m ≤ n) :
    ∫ x : ZAdic q, |ringDensityZAdic q ρ n x - ringDensityZAdic q ρ m x| ∂(haarZAdic q) =
      ringMeanQ q n (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) := by
  have hcomp : (fun x : ZAdic q => |ringDensityZAdic q ρ n x - ringDensityZAdic q ρ m x|) =
      fun x => |ringDensityQ q ρ n (ZAdic.proj q n x) -
        ringDensityQ q ρ m (projZMod q n m hmn (ZAdic.proj q n x))| := by
    ext x
    have hproj : projZMod q n m hmn (ZAdic.proj q n x) = ZAdic.proj q m x := projZMod_proj_eq hmn x
    rw [hproj]; rfl
  rw [hcomp]
  exact integral_comp_proj_haarZAdic_eq_ringMeanQ hq n
    (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|)

/-- **Master `L^1`-Cauchy → Absolute Continuity Theorem (`piInfTilted_eq_withDensity_of_cauchy_ringMeanQ`):**
Whenever the level-`n` cylinder densities `ringDensityZAdic q ρ n` are Cauchy in `L^1(haarZAdic q)`,
there exists a nonnegative measurable `f : ZAdic q → ℝ` (`Integrable f (haarZAdic q)`) such that
`piInfTilted q ρ = (haarZAdic q).withDensity (fun x => ENNReal.ofReal (f x))`, and in particular
`piInfTilted q ρ ≪ haarZAdic q` (`E4`). -/
theorem piInfTilted_eq_withDensity_of_cauchy_ringMeanQ {q : ℕ} [NeZero q] (hq : 1 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → ∀ hmn : m ≤ n,
      ringMeanQ q n (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) < ε) :
    ∃ f : ZAdic q → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f (haarZAdic q) ∧
      Filter.Tendsto (fun n : ℕ => ∫ x : ZAdic q, |ringDensityZAdic q ρ n x - f x| ∂(haarZAdic q))
        Filter.atTop (nhds 0) ∧
      piInfTilted q ρ = (haarZAdic q).withDensity (fun x => ENNReal.ofReal (f x)) ∧
      piInfTilted q ρ ≪ haarZAdic q := by
  have := isProbabilityMeasure_piInfTilted q hρ0 hρ1
  -- Embed `ringDensityZAdic q ρ n` into `Lp ℝ 1 (haarZAdic q)`.
  have hint_n : ∀ n : ℕ, Integrable (ringDensityZAdic q ρ n) (haarZAdic q) :=
    fun n => integrable_comp_proj_haarZAdic hq n (ringDensityQ q ρ n)
  let F : ℕ → Lp ℝ 1 (haarZAdic q) := fun n =>
    (hint_n n).toL1 (ringDensityZAdic q ρ n)
  have hdist_F : ∀ (m n : ℕ) (hmn : m ≤ n),
      dist (F n) (F m) =
        ringMeanQ q n (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) := by
    intro m n hmn
    rw [dist_eq_norm, Lp.norm_def]
    have hae : (F n - F m : Lp ℝ 1 (haarZAdic q)) =ᵐ[haarZAdic q]
        fun x => ringDensityZAdic q ρ n x - ringDensityZAdic q ρ m x :=
      (Lp.coeFn_sub (F n) (F m)).trans
        ((Integrable.coeFn_toL1 (hint_n n)).sub (Integrable.coeFn_toL1 (hint_n m)))
    rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm]
    · have hnn : ∀ x, ‖ringDensityZAdic q ρ n x - ringDensityZAdic q ρ m x‖ₑ =
          ENNReal.ofReal |ringDensityZAdic q ρ n x - ringDensityZAdic q ρ m x| :=
        fun x => Real.eNorm_eq_ofReal_abs _
      simp_rw [hnn]
      have hmeas_abs : Measurable (fun x => |ringDensityZAdic q ρ n x - ringDensityZAdic q ρ m x|) :=
        continuous_abs.measurable.comp ((measurable_ringDensityZAdic q ρ n).sub (measurable_ringDensityZAdic q ρ m))
      rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        hmeas_abs.aestronglyMeasurable]
      exact integral_abs_ringDensityZAdic_sub hq hmn
    · exact ((measurable_ringDensityZAdic q ρ n).sub (measurable_ringDensityZAdic q ρ m)).aestronglyMeasurable
  have hCauchyF : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hcauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [dist_comm, hdist_F m n hmn]; exact hN m n hm hmn
    · rw [hdist_F n m hnm]; exact hN n m hn hnm
  rcases cauchySeq_tendsto_of_complete hCauchyF with ⟨L, hL⟩
  -- Pick a nonnegative measurable representative `f` of `L`.
  let f0 : ZAdic q → ℝ := (Lp.aestronglyMeasurable L).mk (L : ZAdic q → ℝ)
  have hf0_meas : Measurable f0 := (Lp.aestronglyMeasurable L).stronglyMeasurable_mk.measurable
  have hf0_ae : (L : ZAdic q → ℝ) =ᵐ[haarZAdic q] f0 := (Lp.aestronglyMeasurable L).ae_eq_mk
  let f : ZAdic q → ℝ := fun x => max 0 (f0 x)
  have hf_meas : Measurable f := measurable_const.max hf0_meas
  have hf_nn : ∀ x, 0 ≤ f x := fun x => le_max_left 0 _
  -- Since `F n ≥ 0` a.e. and `F n → L` in `L^1`, `0 ≤ L` a.e., hence `f =ᵐ L`.
  have hL_nn : ∀ᵐ x ∂(haarZAdic q), 0 ≤ (L : ZAdic q → ℝ) x := by
    -- Extract a.e. convergent subsequence along `F n → L`.
    have hL1_tend : Filter.Tendsto (fun n => eLpNorm (F n - L) 1 (haarZAdic q)) Filter.atTop (nhds 0) := by
      have h := tendsto_iff_norm_sub_tendsto_zero.mp hL
      have heq : ∀ n, (‖F n - L‖ : ℝ) = (eLpNorm (F n - L) 1 (haarZAdic q)).toReal := fun n => by
        rw [Lp.norm_def]
      have hfin : ∀ n, eLpNorm (F n - L) 1 (haarZAdic q) ≠ ⊤ := fun n => Lp.eLpNorm_ne_top _
      exact (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).mp (by simpa [heq] using h)
    have hconv_ae := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (by
        refine hL1_tend.congr fun n => ?_
        exact eLpNorm_congr_ae (Lp.coeFn_sub (F n) L))
    rcases hconv_ae.exists_seq_tendsto_ae with ⟨ns, hns_mono, hns_ae⟩
    have hfn_nn : ∀ᵐ x ∂(haarZAdic q), ∀ k, 0 ≤ (F (ns k) : ZAdic q → ℝ) x := by
      rw [ae_all_iff]
      intro k
      filter_upwards [Integrable.coeFn_toL1 (hint_n (ns k))] with x hx
      rw [hx]; exact ringDensityZAdic_nonneg q ρ (ns k) x
    filter_upwards [hns_ae, hfn_nn] with x hx hnn
    exact ge_of_tendsto hx (Filter.Eventually.of_forall hnn)
  have hf_ae : (L : ZAdic q → ℝ) =ᵐ[haarZAdic q] f := by
    filter_upwards [hf0_ae, hL_nn] with x hx hnn
    dsimp only [f]
    rw [← hx, max_eq_right hnn]
  have hf_int : Integrable f (haarZAdic q) := (L1.integrable_coeFn L).congr hf_ae
  -- L^1 convergence `∫ |f_n - f| → 0`.
  have hL1_int : Filter.Tendsto
      (fun n : ℕ => ∫ x : ZAdic q, |ringDensityZAdic q ρ n x - f x| ∂(haarZAdic q))
      Filter.atTop (nhds 0) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hL
    have heq : ∀ n : ℕ, ‖F n - L‖ = ∫ x : ZAdic q, |ringDensityZAdic q ρ n x - f x| ∂(haarZAdic q) := by
      intro n
      rw [Lp.norm_def]
      have hae : (F n - L : Lp ℝ 1 (haarZAdic q)) =ᵐ[haarZAdic q]
          fun x => ringDensityZAdic q ρ n x - f x :=
        (Lp.coeFn_sub (F n) L).trans ((Integrable.coeFn_toL1 (hint_n n)).sub hf_ae)
      rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm]
      · have hnn : ∀ x, ‖ringDensityZAdic q ρ n x - f x‖ₑ =
            ENNReal.ofReal |ringDensityZAdic q ρ n x - f x| := fun x => Real.eNorm_eq_ofReal_abs _
        simp_rw [hnn]
        have hmeas_abs : Measurable (fun x => |ringDensityZAdic q ρ n x - f x|) :=
          continuous_abs.measurable.comp ((measurable_ringDensityZAdic q ρ n).sub hf_meas)
        exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          hmeas_abs.aestronglyMeasurable).symm
      · exact ((measurable_ringDensityZAdic q ρ n).sub hf_meas).aestronglyMeasurable
    simpa [heq] using hnorm
  -- Identify `piInfTilted q ρ = (haarZAdic q).withDensity (ofReal ∘ f)` on every cylinder!
  have hmeas_eq : piInfTilted q ρ = (haarZAdic q).withDensity (fun x => ENNReal.ofReal (f x)) := by
    refine haarZAdic_measure_eq_of_cylinders fun m a => ?_
    rw [withDensity_apply _ (ZAdic.measurableSet_cylinder q m a)]
    have hset_tend : Filter.Tendsto
        (fun n : ℕ => ∫ x in ZAdic.cylinder q m a, ringDensityZAdic q ρ n x ∂(haarZAdic q))
        Filter.atTop (nhds (∫ x in ZAdic.cylinder q m a, f x ∂(haarZAdic q))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases Metric.tendsto_atTop.mp hL1_int ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, ← integral_sub (hint_n n).integrableOn hf_int.integrableOn]
      have hle1 : |∫ x in ZAdic.cylinder q m a, (ringDensityZAdic q ρ n x - f x) ∂(haarZAdic q)| ≤
          ∫ x in ZAdic.cylinder q m a, |ringDensityZAdic q ρ n x - f x| ∂(haarZAdic q) := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun x => ringDensityZAdic q ρ n x - f x) (μ := (haarZAdic q).restrict (ZAdic.cylinder q m a))
      have hle2 : ∫ x in ZAdic.cylinder q m a, |ringDensityZAdic q ρ n x - f x| ∂(haarZAdic q) ≤
          ∫ x : ZAdic q, |ringDensityZAdic q ρ n x - f x| ∂(haarZAdic q) :=
        setIntegral_le_integral ((hint_n n).sub hf_int).abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hlt
      exact lt_of_le_of_lt (hle1.trans hle2) hlt
    have hconst_tend : Filter.Tendsto
        (fun n : ℕ => ∫ x in ZAdic.cylinder q m a, ringDensityZAdic q ρ n x ∂(haarZAdic q))
        Filter.atTop (nhds (piFinTilted q ρ m a)) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
        ⟨m, fun n hmn => (setIntegral_ringDensityZAdic_cylinder hq hρ0 hρ1 hmn a).symm⟩)
    have hint_eq : ∫ x in ZAdic.cylinder q m a, f x ∂(haarZAdic q) = piFinTilted q ρ m a :=
      tendsto_nhds_unique hset_tend hconst_tend
    have hlint_eq : ∫⁻ x in ZAdic.cylinder q m a, ENNReal.ofReal (f x) ∂(haarZAdic q) =
        ENNReal.ofReal (∫ x in ZAdic.cylinder q m a, f x ∂(haarZAdic q)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
        (Filter.Eventually.of_forall fun x => hf_nn x)]
    rw [hlint_eq, hint_eq]
    unfold piFinTilted
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hac : piInfTilted q ρ ≪ haarZAdic q := by
    rw [hmeas_eq]
    exact withDensity_absolutelyContinuous _ _
  exact ⟨f, hf_meas, hf_nn, hf_int, hL1_int, hmeas_eq, hac⟩

/-- **Wall #11-a Part 1 (`wall11a_l1MixingQ_implies_ac`):**
`L1MixingQ` for ANY positive exponent `A > 0` (even without `SparseWordKernelQ`) unconditionally
implies `piInfTilted q (1 - lam⁻¹) ≪ haarZAdic q` (`E4` directly!). -/
theorem wall11a_l1MixingQ_implies_ac {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam A : ℝ} (hlam : 1 < lam) (hA : 0 < A)
    (hMix : L1MixingQ q (by omega) lam A) :
    piInfTilted q (1 - lam⁻¹) ≪ haarZAdic q := by
  have hρ0 : 0 < 1 - lam⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  have hρ1 : 1 - lam⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam))
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → ∀ hmn : m ≤ n,
      ringMeanQ q n (fun y =>
        |ringDensityQ q (1 - lam⁻¹) n y - ringDensityQ q (1 - lam⁻¹) m (projZMod q n m hmn y)|) < ε := by
    intro ε hε
    have htend : Filter.Tendsto (fun m : ℕ => (C1_q q lam)⁻¹ * (hMix.C / (m : ℝ) ^ A))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ => ((m : ℝ) ^ A)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hA).comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using (h1.const_mul hMix.C).const_mul (C1_q q lam)⁻¹
    rcases Filter.eventually_atTop.mp (htend.eventually (isOpen_Iio.mem_nhds hε)) with ⟨N0, hN0⟩
    refine ⟨max 1 N0, fun m n hm hmn => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_left 1 N0) hm
    have hbd := hMix.osc_le m n hm1 hmn
    rw [ringMeanQ_abs_diff_eq hq hq5 hW hm1 hmn hlam]
    calc
      (C1_q q lam)⁻¹ * baseMeanQ q n (fun i =>
          |tiltedDensity_q q n n (by omega) (by omega) lam i -
            tiltedDensity_q q m m (by omega) hm1 lam (projToQ q n m (by omega) i)|)
        ≤ (C1_q q lam)⁻¹ * (hMix.C / (m : ℝ) ^ A) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hC1.le)
      _ < ε := hN0 m (le_trans (le_max_right 1 N0) hm)
  rcases piInfTilted_eq_withDensity_of_cauchy_ringMeanQ (by omega) hρ0 hρ1 hcauchy with
    ⟨_, _, _, _, _, _, hac⟩
  exact hac

/-- **Wall #11-a Part 2 (`wall11a_bounded_ringKL_implies_ac_and_LlogL`):**
Any uniform upper bound `∀ n, ringKL q n ρ ≤ D_inf` (in particular, summability of the `M1`
deficits `δ_k`) forces `piInfTilted q ρ = (haarZAdic q).withDensity f` (`piInfTilted q ρ ≪ haarZAdic q`,
i.e. `E4`) AND `f log^+ f ∈ L^1(haarZAdic q)` with `∫ f log^+ f dμ_q ≤ D_inf + e⁻¹`! -/
theorem wall11a_bounded_ringKL_implies_ac_and_LlogL {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {ρ D_inf : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hbd : ∀ n : ℕ, ringKL q n ρ ≤ D_inf) :
    ∃ f : ZAdic q → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f (haarZAdic q) ∧
      piInfTilted q ρ = (haarZAdic q).withDensity (fun x => ENNReal.ofReal (f x)) ∧
      piInfTilted q ρ ≪ haarZAdic q ∧
      ∫⁻ x : ZAdic q, ENNReal.ofReal (f x * max 0 (Real.log (f x))) ∂(haarZAdic q) ≤
        ENNReal.ofReal (D_inf + Real.exp (-1)) := by
  have hodd := prime_odd_of_three_le hq (by omega)
  -- Step 1: Monotone bounded `ringKL q n ρ` converges, hence by `pinsker_fin` `ringDensityZAdic` is L^1-Cauchy!
  have hmono : Monotone (fun n : ℕ => ringKL q n ρ) :=
    fun _ _ hmn => ringKL_mono hodd (by omega) hmn hρ0 hρ1
  have hbdd_above : BddAbove (Set.range (fun n : ℕ => ringKL q n ρ)) :=
    ⟨D_inf, by rintro _ ⟨n, rfl⟩; exact hbd n⟩
  have hconv_kl : Filter.Tendsto (fun n : ℕ => ringKL q n ρ) Filter.atTop (nhds (⨆ n : ℕ, ringKL q n ρ)) :=
    tendsto_atTop_ciSup hmono hbdd_above
  have hCauchyKL := hconv_kl.cauchySeq
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → ∀ hmn : m ≤ n,
      ringMeanQ q n (fun y => |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)|) < ε := by
    intro ε hε
    rcases Metric.cauchySeq_iff.mp hCauchyKL (ε ^ 2 / 2) (by positivity) with ⟨N0, hN0⟩
    refine ⟨max 1 N0, fun m n hm hmn => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_left 1 N0) hm
    set lam : ℝ := (1 - ρ)⁻¹
    have hlam : 1 < lam := one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩
    have hρ_eq : 1 - lam⁻¹ = ρ := by dsimp only [lam]; rw [inv_inv]; ring
    have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
    have hpinsk := baseMeanQ_abs_diff_le_sqrt_two_ringKL_diff hq hq5 hW hm1 hmn hlam
    rw [hρ_eq] at hpinsk
    have hring := ringMeanQ_abs_diff_eq hq hq5 hW hm1 hmn hlam
    rw [hρ_eq] at hring
    rw [hring]
    have hle_sqrt : (C1_q q lam)⁻¹ * baseMeanQ q n (fun i =>
        |tiltedDensity_q q n n (by omega) (by omega) lam i -
          tiltedDensity_q q m m (by omega) hm1 lam (projToQ q n m (by omega) i)|) ≤
        Real.sqrt (2 * (ringKL q n ρ - ringKL q m ρ)) := by
      calc
        (C1_q q lam)⁻¹ * baseMeanQ q n (fun i =>
            |tiltedDensity_q q n n (by omega) (by omega) lam i -
              tiltedDensity_q q m m (by omega) hm1 lam (projToQ q n m (by omega) i)|)
          ≤ (C1_q q lam)⁻¹ * (C1_q q lam * Real.sqrt (2 * (ringKL q n ρ - ringKL q m ρ))) :=
              mul_le_mul_of_nonneg_left hpinsk (inv_nonneg.mpr hC1.le)
        _ = Real.sqrt (2 * (ringKL q n ρ - ringKL q m ρ)) := inv_mul_cancel_left₀ hC1.ne' _
    have hdiff_lt : ringKL q n ρ - ringKL q m ρ < ε ^ 2 / 2 := by
      have hd := hN0 n (le_trans (le_max_right 1 N0) (hm.trans hmn)) m (le_trans (le_max_right 1 N0) hm)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hmn))] at hd
      exact hd
    have hsqrt_lt : Real.sqrt (2 * (ringKL q n ρ - ringKL q m ρ)) < ε := by
      have h1 : 2 * (ringKL q n ρ - ringKL q m ρ) < ε ^ 2 := by linarith
      calc
        Real.sqrt (2 * (ringKL q n ρ - ringKL q m ρ)) < Real.sqrt (ε ^ 2) :=
          Real.sqrt_lt_sqrt (mul_nonneg (by norm_num) (sub_nonneg.mpr (hmono hmn))) h1
        _ = ε := Real.sqrt_sq hε.le
    exact lt_of_le_of_lt hle_sqrt hsqrt_lt
  rcases piInfTilted_eq_withDensity_of_cauchy_ringMeanQ (by omega) hρ0 hρ1 hcauchy with
    ⟨f, hf_meas, hf_nn, hf_int, hL1_int, hmeas_eq, hac⟩
  -- Step 2: Extract a.e. convergent subsequence `f_{n_j} → f` and apply Fatou to `t ↦ t log^+ t`!
  have hsubseq : ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂(haarZAdic q), Filter.Tendsto (fun j => ringDensityZAdic q ρ (ns j) x) Filter.atTop (nhds (f x)) := by
    have hL1_eLp : Filter.Tendsto
        (fun n => eLpNorm (fun x => ringDensityZAdic q ρ n x - f x) 1 (haarZAdic q))
        Filter.atTop (nhds 0) := by
      have hfin : ∀ n, eLpNorm (fun x => ringDensityZAdic q ρ n x - f x) 1 (haarZAdic q) ≠ ⊤ := by
        intro n
        exact (memLp_one_iff_integrable.mpr
          ((integrable_comp_proj_haarZAdic (by omega) n (ringDensityQ q ρ n)).sub hf_int)).eLpNorm_lt_top.ne
      have heq : ∀ n, (eLpNorm (fun x => ringDensityZAdic q ρ n x - f x) 1 (haarZAdic q)).toReal =
          ∫ x : ZAdic q, |ringDensityZAdic q ρ n x - f x| ∂(haarZAdic q) := by
        intro n
        rw [eLpNorm_one_eq_lintegral_eNorm]
        · have hnn : ∀ x, ‖ringDensityZAdic q ρ n x - f x‖ₑ =
              ENNReal.ofReal |ringDensityZAdic q ρ n x - f x| := fun x => Real.eNorm_eq_ofReal_abs _
          simp_rw [hnn]
          have hmeas_abs : Measurable (fun x => |ringDensityZAdic q ρ n x - f x|) :=
            continuous_abs.measurable.comp ((measurable_ringDensityZAdic q ρ n).sub hf_meas)
          exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            hmeas_abs.aestronglyMeasurable).symm
        · exact ((measurable_ringDensityZAdic q ρ n).sub hf_meas).aestronglyMeasurable
      exact (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).mp (by simpa [heq] using hL1_int)
    exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1_eLp).exists_seq_tendsto_ae
  rcases hsubseq with ⟨ns, _, hns_ae⟩
  -- Elementary inequality `t * max 0 (log t) ≤ t * log t + exp (-1)` for all `t ≥ 0`.
  have htlog_le : ∀ t : ℝ, 0 ≤ t → t * max 0 (Real.log t) ≤ t * Real.log t + Real.exp (-1) := by
    intro t ht
    by_cases h1 : 1 ≤ t
    · rw [max_eq_right (Real.log_nonneg h1)]
      linarith [Real.exp_pos (-1 : ℝ)]
    · push Not at h1
      rw [max_eq_left (Real.log_nonpos ht h1.le), mul_zero]
      by_cases ht0 : t = 0
      · simp [ht0, (Real.exp_pos (-1 : ℝ)).le]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have hlog2 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) ht_pos)
        rw [Real.log_div (Real.exp_pos (-1)).ne' ht_pos.ne', Real.log_exp] at hlog2
        have hmul := mul_le_mul_of_nonneg_left hlog2 ht_pos.le
        have hrew : t * (Real.exp (-1) / t - 1) = Real.exp (-1) - t := by field_simp [ht_pos.ne']
        linarith
  -- Uniform finite-level bound `∫⁻ ofReal (f_n log^+ f_n) ≤ ofReal (D_inf + exp (-1))`.
  have hlevel_le : ∀ n : ℕ,
      ∫⁻ x : ZAdic q, ENNReal.ofReal (ringDensityZAdic q ρ n x * max 0 (Real.log (ringDensityZAdic q ρ n x)))
          ∂(haarZAdic q) ≤ ENNReal.ofReal (D_inf + Real.exp (-1)) := by
    intro n
    have hnn : ∀ x : ZAdic q, 0 ≤ ringDensityZAdic q ρ n x * max 0 (Real.log (ringDensityZAdic q ρ n x)) :=
      fun x => mul_nonneg (ringDensityZAdic_nonneg q ρ n x) (le_max_left 0 _)
    have hint_pos : Integrable (fun x : ZAdic q =>
        ringDensityZAdic q ρ n x * max 0 (Real.log (ringDensityZAdic q ρ n x))) (haarZAdic q) :=
      integrable_comp_proj_haarZAdic (by omega) n (fun y => ringDensityQ q ρ n y * max 0 (Real.log (ringDensityQ q ρ n y)))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pos (Filter.Eventually.of_forall hnn)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpt : ∫ x : ZAdic q, ringDensityZAdic q ρ n x * max 0 (Real.log (ringDensityZAdic q ρ n x)) ∂(haarZAdic q) ≤
        ∫ x : ZAdic q, (ringDensityZAdic q ρ n x * Real.log (ringDensityZAdic q ρ n x) + Real.exp (-1)) ∂(haarZAdic q) :=
      integral_mono hint_pos
        (integrable_comp_proj_haarZAdic (by omega) n (fun y => ringDensityQ q ρ n y * Real.log (ringDensityQ q ρ n y) + Real.exp (-1)))
        (fun x => htlog_le _ (ringDensityZAdic_nonneg q ρ n x))
    have heval : ∫ x : ZAdic q, (ringDensityZAdic q ρ n x * Real.log (ringDensityZAdic q ρ n x) + Real.exp (-1))
        ∂(haarZAdic q) = ringKL q n ρ + Real.exp (-1) := by
      unfold ringDensityZAdic
      rw [integral_comp_proj_haarZAdic_eq_ringMeanQ (by omega) n
        (fun y => ringDensityQ q ρ n y * Real.log (ringDensityQ q ρ n y) + Real.exp (-1))]
      unfold ringMeanQ ringDensityQ ringKL
      have hqpos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
      have : NeZero (q ^ n) := ⟨(Nat.pow_pos hq.pos).ne'⟩
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        Nat.cast_pow, add_div, mul_div_cancel_left₀ _ hqpos.ne']
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold ringDensityQ
      field_simp [hqpos.ne']
    linarith [hbd n]
  -- Continuity of `t ↦ ENNReal.ofReal (max 0 (t * log t))` on `ℝ` gives Fatou!
  have hcont_phi : Continuous (fun t : ℝ => ENNReal.ofReal (max 0 (t * Real.log t))) :=
    ENNReal.continuous_ofReal.comp (continuous_const.max Real.continuous_mul_log)
  have hmax_eq : ∀ {t : ℝ}, 0 ≤ t → t * max 0 (Real.log t) = max 0 (t * Real.log t) := fun ht => by
    rw [mul_max_of_nonneg _ _ ht, mul_zero]
  refine ⟨f, hf_meas, hf_nn, hf_int, hmeas_eq, hac, ?_⟩
  have hfatou : ∫⁻ x : ZAdic q, ENNReal.ofReal (f x * max 0 (Real.log (f x))) ∂(haarZAdic q) ≤
      Filter.liminf (fun j => ∫⁻ x : ZAdic q,
        ENNReal.ofReal (ringDensityZAdic q ρ (ns j) x * max 0 (Real.log (ringDensityZAdic q ρ (ns j) x)))
          ∂(haarZAdic q)) Filter.atTop := by
    have hae_lim : (fun x => ENNReal.ofReal (f x * max 0 (Real.log (f x)))) =ᵐ[haarZAdic q]
        fun x => Filter.liminf (fun j => ENNReal.ofReal
          (ringDensityZAdic q ρ (ns j) x * max 0 (Real.log (ringDensityZAdic q ρ (ns j) x)))) Filter.atTop := by
      filter_upwards [hns_ae] with x hx
      rw [hmax_eq (hf_nn x)]
      have hrew_j : (fun j => ENNReal.ofReal
          (ringDensityZAdic q ρ (ns j) x * max 0 (Real.log (ringDensityZAdic q ρ (ns j) x)))) =
          fun j => ENNReal.ofReal (max 0 (ringDensityZAdic q ρ (ns j) x * Real.log (ringDensityZAdic q ρ (ns j) x))) := by
        ext j; rw [hmax_eq (ringDensityZAdic_nonneg q ρ (ns j) x)]
      rw [hrew_j]
      exact ((hcont_phi.tendsto (f x)).comp hx).liminf_eq.symm
    rw [lintegral_congr_ae hae_lim]
    refine lintegral_liminf_le fun j => ?_
    have hrew_j : (fun x => ENNReal.ofReal
        (ringDensityZAdic q ρ (ns j) x * max 0 (Real.log (ringDensityZAdic q ρ (ns j) x)))) =
        fun x => ENNReal.ofReal (max 0 (ringDensityZAdic q ρ (ns j) x * Real.log (ringDensityZAdic q ρ (ns j) x))) := by
      ext x; rw [hmax_eq (ringDensityZAdic_nonneg q ρ (ns j) x)]
    rw [hrew_j]
    exact hcont_phi.measurable.comp (measurable_ringDensityZAdic q ρ (ns j))
  exact hfatou.trans (Filter.liminf_le_of_frequently_le'
    (Filter.Eventually.of_forall (fun j => hlevel_le (ns j))).frequently)

private noncomputable def kakutaniMu (M : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩ => 1 / (2 * M)
  | ⟨2, _⟩ => 1 / (2 * M)
  | ⟨3, _⟩ => 1 / 2 - 1 / M

private noncomputable def kakutaniFm (M : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => M / 2
  | ⟨2, _⟩ => M / 2
  | ⟨3, _⟩ => 0

private def kakutaniFn (M : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => M
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

/-- **Kakutani–Hellinger Anti-Shortcut Counterexample (`wall11a_kakutani_not_controlling_tv`):**
For every `M ≥ 2`, there exists an explicit `4`-atom probability space `(μ, f_m, f_n)` on `Fin 4`
where `μ` is a probability measure (`0 ≤ μ`, `∑ μ = 1`), `f_m, f_n ≥ 0` are probability densities
(`∑ μ f_m = 1`, `∑ μ f_n = 1`) forming an exact `2`-level martingale with respect to the coarse
partition `{{0}, {1, 2}, {3}}` (`f_m 1 = f_m 2` and `μ 1 * f_n 1 + μ 2 * f_n 2 = (μ 1 + μ 2) * f_m 1`),
whose Kakutani–Hellinger affinities `a_m = ∑ μ √f_m` and `a_n = ∑ μ √f_n` satisfy `1/2 < a_n`,
whose total-variation distance `(1/2) ∑ μ |f_n - f_m|` is fixed at `1/4`, yet whose affinity drop
equals `(1 - 1/√2) / √(2 M) → 0` as `M → ∞`. -/
theorem wall11a_kakutani_not_controlling_tv {M : ℝ} (hM : 2 ≤ M) :
    ∃ (μ f_m f_n : Fin 4 → ℝ),
      (∀ i, 0 ≤ μ i) ∧ (∑ i : Fin 4, μ i = 1) ∧
      (∀ i, 0 ≤ f_m i) ∧ (∑ i : Fin 4, μ i * f_m i = 1) ∧
      (∀ i, 0 ≤ f_n i) ∧ (∑ i : Fin 4, μ i * f_n i = 1) ∧
      -- Exact martingale conditional expectation on coarse partition `{{0}, {1, 2}, {3}}`:
      (f_m 0 = f_n 0 ∧ f_m 3 = f_n 3 ∧ f_m 1 = f_m 2 ∧
        μ 1 * f_n 1 + μ 2 * f_n 2 = (μ 1 + μ 2) * f_m 1) ∧
      -- Exact affinity drop, lower bound `a_n > 1/2`, and fixed TV jump `= 1/4`:
      (∑ i : Fin 4, μ i * Real.sqrt (f_m i)) - (∑ i : Fin 4, μ i * Real.sqrt (f_n i)) =
        (1 - 1 / Real.sqrt 2) / Real.sqrt (2 * M) ∧
      (1 / 2 : ℝ) < ∑ i : Fin 4, μ i * Real.sqrt (f_n i) ∧
      (1 / 2 : ℝ) * ∑ i : Fin 4, μ i * |f_n i - f_m i| = 1 / 4 := by
  have hM_pos : 0 < M := by linarith
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hμ0 : kakutaniMu M 0 = 1 / 2 := rfl
  have hμ1 : kakutaniMu M 1 = 1 / (2 * M) := rfl
  have hμ2 : kakutaniMu M 2 = 1 / (2 * M) := rfl
  have hμ3 : kakutaniMu M 3 = 1 / 2 - 1 / M := rfl
  have hfm0 : kakutaniFm M 0 = 1 := rfl
  have hfm1 : kakutaniFm M 1 = M / 2 := rfl
  have hfm2 : kakutaniFm M 2 = M / 2 := rfl
  have hfm3 : kakutaniFm M 3 = 0 := rfl
  have hfn0 : kakutaniFn M 0 = 1 := rfl
  have hfn1 : kakutaniFn M 1 = M := rfl
  have hfn2 : kakutaniFn M 2 = 0 := rfl
  have hfn3 : kakutaniFn M 3 = 0 := rfl
  refine ⟨kakutaniMu M, kakutaniFm M, kakutaniFn M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 ≤ kakutaniMu M 0; rw [hμ0]; norm_num
    · change 0 ≤ kakutaniMu M 1; rw [hμ1]; positivity
    · change 0 ≤ kakutaniMu M 2; rw [hμ2]; positivity
    · change 0 ≤ kakutaniMu M 3; rw [hμ3]
      have : 1 / M ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM
      linarith
  · rw [Fin.sum_univ_four, hμ0, hμ1, hμ2, hμ3]
    field_simp [hM_pos.ne']; ring
  · intro i
    fin_cases i
    · change 0 ≤ kakutaniFm M 0; rw [hfm0]; norm_num
    · change 0 ≤ kakutaniFm M 1; rw [hfm1]; positivity
    · change 0 ≤ kakutaniFm M 2; rw [hfm2]; positivity
    · change 0 ≤ kakutaniFm M 3; rw [hfm3]
  · rw [Fin.sum_univ_four, hμ0, hμ1, hμ2, hμ3, hfm0, hfm1, hfm2, hfm3]
    field_simp [hM_pos.ne']; ring
  · intro i
    fin_cases i
    · change 0 ≤ kakutaniFn M 0; rw [hfn0]; norm_num
    · change 0 ≤ kakutaniFn M 1; rw [hfn1]; positivity
    · change 0 ≤ kakutaniFn M 2; rw [hfn2]
    · change 0 ≤ kakutaniFn M 3; rw [hfn3]
  · rw [Fin.sum_univ_four, hμ0, hμ1, hμ2, hμ3, hfn0, hfn1, hfn2, hfn3]
    field_simp [hM_pos.ne']; ring
  · refine ⟨rfl, rfl, rfl, ?_⟩
    rw [hμ1, hμ2, hfn1, hfn2, hfm1]
    field_simp [hM_pos.ne']; ring
  · rw [Fin.sum_univ_four, Fin.sum_univ_four,
      hμ0, hμ1, hμ2, hμ3, hfm0, hfm1, hfm2, hfm3, hfn0, hfn1, hfn2, hfn3,
      Real.sqrt_one, Real.sqrt_zero]
    have h1 : Real.sqrt (M / 2) = Real.sqrt M / Real.sqrt 2 := Real.sqrt_div hM_pos.le 2
    have h2 : Real.sqrt (2 * M) = Real.sqrt 2 * Real.sqrt M := Real.sqrt_mul (by norm_num) M
    have h3 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_pos.le
    have h4 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [h1, h2]
    field_simp [hM_pos.ne', hsqrt2.ne', hsqrtM.ne']
    nlinarith [h3, h4]
  · rw [Fin.sum_univ_four, hμ0, hμ1, hμ2, hμ3, hfn0, hfn1, hfn2, hfn3,
      Real.sqrt_one, Real.sqrt_zero]
    have : 0 < 1 / (2 * M) * Real.sqrt M := by positivity
    linarith
  · rw [Fin.sum_univ_four, hμ0, hμ1, hμ2, hμ3, hfm0, hfm1, hfm2, hfm3, hfn0, hfn1, hfn2, hfn3]
    have hsub1 : M - M / 2 = M / 2 := by ring
    have hsub2 : 0 - M / 2 = -(M / 2) := by ring
    rw [sub_self, sub_self, abs_zero, hsub1, hsub2, abs_neg, abs_of_pos (by linarith : 0 < M / 2)]
    field_simp [hM_pos.ne']; ring

/-! ## Section 4 — Cofinal-Sequence Strengthening of `H017`–`H021` Master Bridges -/

/-- **Cofinal `CoreWitnessQ` Convergence Bridge (`tendsto_lambdaK_q_of_cofinal_coreWitnessQ`):**
Weakens `H017`'s `tendsto_lambdaK_q_of_coreWitnessQ` from `∀ λ ∈ (1, λ_crit(q))` to a single
cofinal sequence `lamSeq j ↑ λ_crit(q)` inside `(1, λ_crit(q))`. -/
theorem tendsto_lambdaK_q_of_cofinal_coreWitnessQ {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (lamSeq : ℕ → ℝ)
    (hmem : ∀ j, lamSeq j ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)))
    (htend : Filter.Tendsto lamSeq Filter.atTop (nhds (lamCrit (q : ℝ))))
    (hwit : ∀ j, Nonempty (CoreWitnessQ q (by omega) (lamSeq j))) :
    Filter.Tendsto
      (fun k : ℕ => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      Filter.atTop (nhds (lamCrit (q : ℝ))) := by
  refine tendsto_lambdaK_q_of_coldPointExclusion hq hq5 hW lamSeq hmem htend fun j => ?_
  rcases hwit j with ⟨W⟩
  rcases persistent_cylinder_of_coreWitnessQ hq hq5 hW (hmem j).1 W with ⟨N0, u0, hpers⟩
  have hfl := (uniform_floor_iff_persistent_cylinder hq hq5 hW (hmem j).1).mpr
    ⟨W.depth N0, W.depth_pos N0, u0, W.mark / 2, hpers⟩
  -- A uniform positive floor `c > 0` on `normMinDens` implies `lambdaUnif ≥ 0 > log(phiBalance)`!
  have hunif_nn : 0 ≤ lambdaUnif q (by omega) (lamSeq j) := by
    rcases hfl with ⟨c, hc_pos, hcf⟩
    have hlog_ge : ∀ n : ℕ, 1 ≤ n → (n : ℝ)⁻¹ * Real.log (c / C1_q q (lamSeq j)) ≤
        (n : ℝ)⁻¹ * Real.log (normMinDens q n (by omega) (lamSeq j)) := by
      intro n hn
      have hC1 : 0 < C1_q q (lamSeq j) := C1_q_pos hq (by omega) (hmem j).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hc_pos hC1) ?_) (inv_nonneg.mpr hn_pos.le)
      unfold normMinDens
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hC1.le)
      unfold minTiltedDensity_q
      exact Finset.le_inf' _ _ fun i _ => hcf (n + 1) (Nat.succ_pos n) i
    have htend0 : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (c / C1_q q (lamSeq j)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (Real.log (c / C1_q q (lamSeq j)))
    exact le_of_tendsto_of_tendsto htend0 (tendsto_inv_mul_log_normMinDens hq hq5 hW (hmem j).1)
      (Filter.eventually_atTop.mpr ⟨1, hlog_ge⟩)
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (show 4 < q by omega)
  have hphi_lt1 : phiBalance (q : ℝ) (lamSeq j) < 1 :=
    phiBalance_lt_one_of_mem_Ioo hq4 (hmem j).1 (hmem j).2
  have hphi_pos : 0 < phiBalance (q : ℝ) (lamSeq j) := by
    unfold phiBalance
    exact mul_pos (mul_pos (by exact_mod_cast hq.pos) (sub_pos.mpr (hmem j).1))
      (inv_pos.mpr (Real.rpow_pos_of_pos (lt_trans zero_lt_one (hmem j).1) _))
  rw [(lambdaPt_eq_lambdaUnif hq hq5 hW (hmem j).1).2]
  exact lt_of_lt_of_le (Real.log_neg hphi_pos hphi_lt1) hunif_nn

/-- **Cofinal `SparseWordKernelQ` + `L1MixingQ` Bridge (`tendsto_lambdaK_q_of_cofinal_sparseWordKernelQ_and_l1MixingQ`):**
Weakens `H018`'s master convergence bridge to a cofinal sequence `lamSeq j ↑ λ_crit(q)`. -/
theorem tendsto_lambdaK_q_of_cofinal_sparseWordKernelQ_and_l1MixingQ {q : ℕ} (hq : Nat.Prime q)
    (hq5 : 5 ≤ q) (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (lamSeq : ℕ → ℝ)
    (hmem : ∀ j, lamSeq j ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)))
    (htend : Filter.Tendsto lamSeq Filter.atTop (nhds (lamCrit (q : ℝ))))
    (h_inputs : ∀ j, ∃ S : ℕ, 4 ≤ S ∧ ∀ b₀ : ℕ, 4 * S ≤ b₀ →
      ∃ (hK : SparseWordKernelQ q (lamSeq j) S b₀) (A : ℝ), hK.κ < A ∧
        Nonempty (L1MixingQ q (by omega) (lamSeq j) A)) :
    Filter.Tendsto
      (fun k : ℕ => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      Filter.atTop (nhds (lamCrit (q : ℝ))) := by
  refine tendsto_lambdaK_q_of_cofinal_coreWitnessQ hq hq5 hW lamSeq hmem htend fun j => ?_
  have hρ0 : 0 < 1 - (lamSeq j)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (hmem j).1)
  have hρ1 : 1 - (lamSeq j)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one (hmem j).1))
  rcases h_inputs j with ⟨S, hS, hKM⟩
  rcases exists_schedule_prefixProb_ge_half hρ0 hρ1 hS with ⟨b₀, c_ρ, hb₀, hc, hch, hprob⟩
  rcases hKM b₀ hb₀ with ⟨hK, A, hA, ⟨hM⟩⟩
  exact coreWitnessQ_of_sparseWordKernelQ_and_l1MixingQ hq hq5 hW (hmem j).1 hS hb₀ hc hch hprob hK hA hM

/-- **Cofinal `M1` Conditional-Entropy Deficit Bridge (`tendsto_lambdaK_q_of_cofinal_sparseWordKernelQ_and_condEntropy_deficit`):**
Weakens `H021`'s end-to-end `M1` + `SparseWordKernelQ` bridge to a cofinal sequence `lamSeq j ↑ λ_crit(q)`. -/
theorem tendsto_lambdaK_q_of_cofinal_sparseWordKernelQ_and_condEntropy_deficit {q : ℕ} [NeZero q]
    (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (lamSeq : ℕ → ℝ)
    (hmem : ∀ j, lamSeq j ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)))
    (htend : Filter.Tendsto lamSeq Filter.atTop (nhds (lamCrit (q : ℝ))))
    (h_inputs : ∀ j, ∃ S : ℕ, 4 ≤ S ∧ ∀ b₀ : ℕ, 4 * S ≤ b₀ →
      ∃ (hK : SparseWordKernelQ q (lamSeq j) S b₀) (A : ℝ), hK.κ < A ∧
        ∃ C : ℝ, 0 ≤ C ∧
          Summable (fun k : ℕ =>
            condEntropyTGivenZ q k (1 - (lamSeq j)⁻¹) - (geomEntropy (1 - (lamSeq j)⁻¹) - Real.log (q : ℝ))) ∧
          ∀ m : ℕ, 1 ≤ m →
            (∑' i : ℕ, (condEntropyTGivenZ q (m + i) (1 - (lamSeq j)⁻¹) -
              (geomEntropy (1 - (lamSeq j)⁻¹) - Real.log (q : ℝ)))) ≤ C / (m : ℝ) ^ (2 * A)) :
    Filter.Tendsto
      (fun k : ℕ => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      Filter.atTop (nhds (lamCrit (q : ℝ))) := by
  refine tendsto_lambdaK_q_of_cofinal_sparseWordKernelQ_and_l1MixingQ hq hq5 hW lamSeq hmem htend fun j => ?_
  rcases h_inputs j with ⟨S, hS, hKM⟩
  refine ⟨S, hS, fun b₀ hb₀ => ?_⟩
  rcases hKM b₀ hb₀ with ⟨hK, A, hA, C, hC, hsumm, htail⟩
  exact ⟨hK, A, hA, l1MixingQ_of_condEntropy_deficit_tail hq hq5 hW (hmem j).1 hC hsumm htail⟩

end CollatzAnalytic
