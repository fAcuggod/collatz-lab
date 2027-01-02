module

public import CollatzAnalytic.H023FixedSumESCAndHarnack

@[expose] public section

/-!
# H023 (Module 2): Prime-Digit Compactness, Multiscale Zero-Carry Convolution & Unconditional Tilted Entropy Dimension (`q ≥ 3` Prime)

This module formalizes Pillars 2A, 2B, and 2C of Hypothesis `H023` completely self-contained in
`Mathlib4 v4.37.1` (`0` holes, standard Lean foundations only, `0` warnings):

1. **Section 1 (Pillar 2A — Prime-Digit Compactness Lemma):**
   - `shannonEntropyFin_convZMod_eq_iff_prime`: for prime `q`, `H(σ ⋆ τ) = H(σ)` on `ZMod q` iff
     `τ` is a Dirac mass or `σ` is uniform `1 / q`.
   - `prime_conv_shannonH_gap`: by compactness of `Δ(ZMod q) × Δ(ZMod q)` and continuity of
     `shannonEntropyFin` / `convZMod`, `∀ α > 0, ∀ δ > 0, ∃ η > 0` such that `H(σ) ≤ log q - δ`
     and `H(τ) ≥ α` imply `H(σ ⋆ τ) ≥ H(σ) + η`.

2. **Section 2 (Pillar 2B — Multiscale Zero-Carry Digit Convolution Inequality):**
   - `multiscale_zero_carry_conv_entropy_ge`: for independent finite distributions `X, Y` on
     `ZMod (q^n)`, conditioning on `(X mod q^j, Y mod q^j)` makes the base-`q` carry into digit `j`
     deterministic, yielding `H(X ⋆ Y) - H(Y) ≥ ∑_{j < n} E_{x₀, y₀}[H(σ_{j, y₀} ⋆ τ_{j, x₀}) - H(σ_{j, y₀})]`.
   - `multiscale_linear_entropy_boost`: combining with Markov's inequality on `σ_{j, y₀}`
     (uniformly across all `j < n`) and `τ_{j, x₀}` plus `prime_conv_shannonH_gap` yields a uniform
     linear entropy gain `H(X ⋆ Y) - H(Y) ≥ c' * n`.

3. **Section 3 (Pillar 2C — Master Theorems & Unconditional Corollaries):**
   - Fixed-sum disintegration bridge `fixedSum_disintegration_entropy_ge` linking
     `H023FixedSumESCAndHarnack` to Pillar 2B (with high-conditioning expected entropy bound
     assembled directly inside `tendsto_inv_mul_ringKL_eq_max`).
   - `tendsto_inv_mul_ringKL_eq_max`: `ringKL q n ρ / n → max 0 (log q - geomEntropy ρ)`.
   - `tendsto_ringKL_step_deficit_eq_max`: `ringKL q (n + 1) ρ - ringKL q n ρ → max 0 (log q - geomEntropy ρ)`.
   - `tendsto_entropy_dim_tilted_eq_min`: `H(π_n) / (n log q) → min 1 (geomEntropy ρ / log q)`.
   - `tendsto_condEntropy_deficit_zero_supercritical`: for non-Wieferich prime `q ≥ 5` and
     `0 < ρ ≤ rhoH q` (including `ρ = rhoCrit q`), pointwise `δ_n = condEntropyTGivenZ q n ρ - (geomEntropy ρ - log q) → 0`
     and `ringKL q n ρ / n → 0`.
   - `typical_coldPoint_exclusion_supercritical`: unconditional full-dimension good-set coverage
     `(1 / n) * log (goodSetHaar q n ρ ε) → 0` for every `ε > 0`.
-/

noncomputable section

open Filter Topology Set MeasureTheory Finset BigOperators
open scoped ENNReal NNReal Classical

namespace CollatzAnalytic

open ZAdic

/-! ## Section 1 — Pillar 2A: Prime-Digit Compactness Lemma (`prime_conv_shannonH_gap`) -/

/-- Predicate for a finite probability distribution on `α`. -/
def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x : α, p x = 1

/-- Additive convolution `(σ ⋆ τ)(y) = ∑ x, σ (y - x) * τ x` on `ZMod m`. -/
def convZMod {m : ℕ} [NeZero m] (σ τ : ZMod m → ℝ) (y : ZMod m) : ℝ :=
  ∑ x : ZMod m, σ (y - x) * τ x

lemma convZMod_comm {m : ℕ} [NeZero m] (σ τ : ZMod m → ℝ) :
    convZMod σ τ = convZMod τ σ := by
  ext y
  unfold convZMod
  have hbij : Function.Bijective (fun x : ZMod m => y - x) :=
    ⟨fun x₁ x₂ h => by
      have h1 : y - (y - x₁) = y - (y - x₂) := congrArg (y - ·) h
      simpa [sub_sub_cancel] using h1,
     fun z => ⟨y - z, by ring⟩⟩
  rw [← Fintype.sum_bijective (fun x : ZMod m => y - x) hbij _
    (fun z => τ (y - z) * σ z) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsub : y - (y - x) = x := by ring
  rw [hsub, mul_comm]

lemma isProbDist_convZMod {m : ℕ} [NeZero m] {σ τ : ZMod m → ℝ}
    (hσ : IsProbDist σ) (hτ : IsProbDist τ) :
    IsProbDist (convZMod σ τ) := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hσ.1 _) (hτ.1 _), ?_⟩
  unfold convZMod
  rw [Finset.sum_comm]
  have hinner : ∀ x : ZMod m, ∑ y : ZMod m, σ (y - x) * τ x = τ x := by
    intro x
    rw [← Finset.sum_mul]
    have hbij : Function.Bijective (fun y : ZMod m => y - x) :=
      ⟨fun y₁ y₂ h => by have := congrArg (· + x) h; simpa using this,
       fun z => ⟨z + x, by ring⟩⟩
    rw [Fintype.sum_bijective _ hbij _ σ (fun _ => rfl), hσ.2, one_mul]
  simp_rw [hinner]
  exact hτ.2

lemma shannonEntropyFin_translate {m : ℕ} [NeZero m] (σ : ZMod m → ℝ) (a : ZMod m) :
    shannonEntropyFin (fun y : ZMod m => σ (y - a)) = shannonEntropyFin σ := by
  unfold shannonEntropyFin
  congr 1
  have hbij : Function.Bijective (fun y : ZMod m => y - a) :=
    ⟨fun y₁ y₂ h => by have := congrArg (· + a) h; simpa using this,
     fun z => ⟨z + a, by ring⟩⟩
  exact Fintype.sum_bijective _ hbij _ (fun z => σ z * Real.log (σ z)) (fun _ => rfl)

/-- Exact KL identity for convolution entropy gain:
`H(σ ⋆ τ) - H(σ) = ∑ x, τ x * D_KL(σ(· - x) ‖ σ ⋆ τ)`. -/
lemma shannonEntropyFin_convZMod_sub_eq_sum_kl {m : ℕ} [NeZero m] {σ τ : ZMod m → ℝ}
    (hσ : IsProbDist σ) (hτ : IsProbDist τ) :
    shannonEntropyFin (convZMod σ τ) - shannonEntropyFin σ =
      ∑ x : ZMod m, τ x * ∑ y : ZMod m, σ (y - x) * Real.log (σ (y - x) / convZMod σ τ y) := by
  have hterm : ∀ x : ZMod m,
      τ x * ∑ y : ZMod m, σ (y - x) * Real.log (σ (y - x) / convZMod σ τ y) =
        τ x * (-shannonEntropyFin σ) - ∑ y : ZMod m, (σ (y - x) * τ x) * Real.log (convZMod σ τ y) := by
    intro x
    by_cases hτx : τ x = 0
    · simp [hτx]
    · have hτx_pos : 0 < τ x := lt_of_le_of_ne (hτ.1 x) (Ne.symm hτx)
      have hsplit : ∀ y : ZMod m,
          σ (y - x) * Real.log (σ (y - x) / convZMod σ τ y) =
            σ (y - x) * Real.log (σ (y - x)) - σ (y - x) * Real.log (convZMod σ τ y) := by
        intro y
        by_cases hσyx : σ (y - x) = 0
        · simp [hσyx]
        · have hσ_pos : 0 < σ (y - x) := lt_of_le_of_ne (hσ.1 _) (Ne.symm hσyx)
          have hconv_pos : 0 < convZMod σ τ y := by
            unfold convZMod
            exact lt_of_lt_of_le (mul_pos hσ_pos hτx_pos)
              (Finset.single_le_sum (f := fun x' => σ (y - x') * τ x')
                (fun x' _ => mul_nonneg (hσ.1 _) (hτ.1 _)) (Finset.mem_univ x))
          rw [Real.log_div hσyx hconv_pos.ne']; ring
      simp_rw [hsplit, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
      have htr : ∑ y : ZMod m, σ (y - x) * Real.log (σ (y - x)) = -shannonEntropyFin σ := by
        have h := shannonEntropyFin_translate σ x
        unfold shannonEntropyFin at h ⊢
        linarith
      rw [← Finset.mul_sum, htr]
      congr 1
      refine Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hτ.2, one_mul]
  rw [Finset.sum_comm]
  have hQ : ∑ y : ZMod m, ∑ x : ZMod m, (σ (y - x) * τ x) * Real.log (convZMod σ τ y) =
      -shannonEntropyFin (convZMod σ τ) := by
    unfold shannonEntropyFin convZMod
    rw [neg_neg]
    refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
  rw [hQ]
  ring

lemma shannonEntropyFin_convZMod_ge {m : ℕ} [NeZero m] {σ τ : ZMod m → ℝ}
    (hσ : IsProbDist σ) (hτ : IsProbDist τ) :
    shannonEntropyFin σ ≤ shannonEntropyFin (convZMod σ τ) := by
  have hQ := isProbDist_convZMod hσ hτ
  have hid := shannonEntropyFin_convZMod_sub_eq_sum_kl hσ hτ
  have hnn : 0 ≤ ∑ x : ZMod m, τ x * ∑ y : ZMod m, σ (y - x) * Real.log (σ (y - x) / convZMod σ τ y) := by
    refine Finset.sum_nonneg fun x _ => ?_
    by_cases hτx : τ x = 0
    · simp [hτx]
    · have hτx_pos : 0 < τ x := lt_of_le_of_ne (hτ.1 x) (Ne.symm hτx)
      refine mul_nonneg hτx_pos.le ?_
      have hsum_tr : ∑ y : ZMod m, σ (y - x) = 1 := by
        have hbij : Function.Bijective (fun y : ZMod m => y - x) :=
          ⟨fun y₁ y₂ h => by have := congrArg (· + x) h; simpa using this,
           fun z => ⟨z + x, by ring⟩⟩
        rw [Fintype.sum_bijective _ hbij _ σ (fun _ => rfl), hσ.2]
      refine kl_nonneg_fin (fun y => hσ.1 (y - x)) hQ.1 ?_ (hsum_tr.trans hQ.2.symm)
      intro y hQy
      have hle : σ (y - x) * τ x ≤ convZMod σ τ y :=
        Finset.single_le_sum (f := fun x' => σ (y - x') * τ x')
          (fun x' _ => mul_nonneg (hσ.1 _) (hτ.1 _)) (Finset.mem_univ x)
      have h0 : σ (y - x) * τ x = 0 :=
        le_antisymm (hle.trans hQy.le) (mul_nonneg (hσ.1 _) hτx_pos.le)
      exact (mul_eq_zero.mp h0).resolve_right hτx_pos.ne'
  linarith

/-- **Prime-Digit Equality Characterization (`shannonEntropyFin_convZMod_eq_iff_prime`):**
For prime `q` and probability distributions `σ, τ` on `ZMod q`, `H(σ ⋆ τ) = H(σ)` iff either
`τ` is a Dirac mass (`∃ a, τ a = 1`) or `σ` is uniform (`∀ y, σ y = 1 / q`). -/
theorem shannonEntropyFin_convZMod_eq_iff_prime {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {σ τ : ZMod q → ℝ} (hσ : IsProbDist σ) (hτ : IsProbDist τ) :
    shannonEntropyFin (convZMod σ τ) = shannonEntropyFin σ ↔
      (∃ a : ZMod q, τ a = 1) ∨ (∀ y : ZMod q, σ y = 1 / (q : ℝ)) := by
  have hQ := isProbDist_convZMod hσ hτ
  constructor
  · intro heq
    by_cases hdirac : ∃ a : ZMod q, τ a = 1
    · exact Or.inl hdirac
    · right
      -- Extract two distinct support points `a ≠ b` with `τ a > 0` and `τ b > 0`.
      have hex_a : ∃ a : ZMod q, 0 < τ a := by
        by_contra hall
        push Not at hall
        have h0 : ∑ x : ZMod q, τ x = 0 :=
          Finset.sum_eq_zero fun x _ => le_antisymm (hall x) (hτ.1 x)
        linarith [hτ.2]
      rcases hex_a with ⟨a, ha_pos⟩
      have ha_lt1 : τ a < 1 := by
        have hle1 : τ a ≤ 1 := by
          rw [← hτ.2]
          exact Finset.single_le_sum (fun x _ => hτ.1 x) (Finset.mem_univ a)
        exact lt_of_le_of_ne hle1 fun h => hdirac ⟨a, h⟩
      have hex_b : ∃ b : ZMod q, b ≠ a ∧ 0 < τ b := by
        by_contra hall
        push Not at hall
        have hsum_a : ∑ x : ZMod q, τ x = τ a := by
          rw [Finset.sum_eq_single a]
          · intro x _ hxa; exact le_antisymm (hall x hxa) (hτ.1 x)
          · intro h; exact absurd (Finset.mem_univ a) h
        linarith [hτ.2]
      rcases hex_b with ⟨b, hba, hb_pos⟩
      -- By `shannonEntropyFin_convZMod_sub_eq_sum_kl` and `kl_eq_zero_iff_eq`, `σ(y - x) = Q(y)` for `τ x > 0`.
      have hkl_sum0 : ∑ x : ZMod q, τ x * ∑ y : ZMod q, σ (y - x) * Real.log (σ (y - x) / convZMod σ τ y) = 0 := by
        rw [← shannonEntropyFin_convZMod_sub_eq_sum_kl hσ hτ, heq, sub_self]
      have hkl_nn : ∀ x : ZMod q,
          0 ≤ τ x * ∑ y : ZMod q, σ (y - x) * Real.log (σ (y - x) / convZMod σ τ y) := by
        intro x
        by_cases hτx : τ x = 0
        · simp [hτx]
        · have hτx_pos : 0 < τ x := lt_of_le_of_ne (hτ.1 x) (Ne.symm hτx)
          refine mul_nonneg hτx_pos.le ?_
          have hsum_tr : ∑ y : ZMod q, σ (y - x) = 1 := by
            have hbij : Function.Bijective (fun y : ZMod q => y - x) :=
              ⟨fun y₁ y₂ h => by have := congrArg (· + x) h; simpa using this,
               fun z => ⟨z + x, by ring⟩⟩
            rw [Fintype.sum_bijective _ hbij _ σ (fun _ => rfl), hσ.2]
          refine kl_nonneg_fin (fun y => hσ.1 (y - x)) hQ.1 ?_ (hsum_tr.trans hQ.2.symm)
          intro y hQy
          have hle : σ (y - x) * τ x ≤ convZMod σ τ y :=
            Finset.single_le_sum (f := fun x' => σ (y - x') * τ x')
              (fun x' _ => mul_nonneg (hσ.1 _) (hτ.1 _)) (Finset.mem_univ x)
          have h0 : σ (y - x) * τ x = 0 :=
            le_antisymm (hle.trans hQy.le) (mul_nonneg (hσ.1 _) hτx_pos.le)
          exact (mul_eq_zero.mp h0).resolve_right hτx_pos.ne'
      have heach0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hkl_nn x).mp hkl_sum0
      have htr_eq : ∀ x : ZMod q, 0 < τ x → ∀ y : ZMod q, σ (y - x) = convZMod σ τ y := by
        intro x hτx_pos
        have h0 := heach0 x (Finset.mem_univ x)
        have hkl0 : ∑ y : ZMod q, σ (y - x) * Real.log (σ (y - x) / convZMod σ τ y) = 0 :=
          (mul_eq_zero.mp h0).resolve_left hτx_pos.ne'
        have hsum_tr : ∑ y : ZMod q, σ (y - x) = 1 := by
          have hbij : Function.Bijective (fun y : ZMod q => y - x) :=
            ⟨fun y₁ y₂ h => by have := congrArg (· + x) h; simpa using this,
             fun z => ⟨z + x, by ring⟩⟩
          rw [Fintype.sum_bijective _ hbij _ σ (fun _ => rfl), hσ.2]
        have habs : ∀ y : ZMod q, convZMod σ τ y = 0 → σ (y - x) = 0 := by
          intro y hQy
          have hle : σ (y - x) * τ x ≤ convZMod σ τ y :=
            Finset.single_le_sum (f := fun x' => σ (y - x') * τ x')
              (fun x' _ => mul_nonneg (hσ.1 _) (hτ.1 _)) (Finset.mem_univ x)
          have hz : σ (y - x) * τ x = 0 :=
            le_antisymm (hle.trans hQy.le) (mul_nonneg (hσ.1 _) hτx_pos.le)
          exact (mul_eq_zero.mp hz).resolve_right hτx_pos.ne'
        exact (kl_eq_zero_iff_eq (fun y => hσ.1 (y - x)) hQ.1 habs hsum_tr hQ.2).mp hkl0
      -- Deduce periodicity `σ (w + d) = σ w` for `d = a - b ≠ 0`, hence constancy by primality of `q`.
      set d : ZMod q := a - b
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hba.symm
      have hshift : ∀ w : ZMod q, σ (w + d) = σ w := by
        intro w
        have h1 := htr_eq a ha_pos (w + a)
        have h2 := htr_eq b hb_pos (w + a)
        have hwa : w + a - a = w := by ring
        have hwb : w + a - b = w + d := by dsimp only [d]; ring
        rw [hwa] at h1
        rw [hwb] at h2
        exact h2.trans h1.symm
      have hshift_nat : ∀ k : ℕ, σ ((k : ZMod q) * d) = σ 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, add_mul, one_mul, hshift, ih]
      -- Since `q` is prime and `d ≠ 0`, `d` is a unit in `ZMod q`.
      have hd_unit : IsUnit d := by
        have hd_val_pos : 0 < d.val := Nat.pos_of_ne_zero fun h0 =>
          hd_ne (ZMod.val_injective q (by simpa using h0))
        have hndvd : ¬ q ∣ d.val := Nat.not_dvd_of_pos_of_lt hd_val_pos d.val_lt
        have hcop : Nat.Coprime d.val q := (hq.coprime_iff_not_dvd.mpr hndvd).symm
        have hu := (ZMod.isUnit_iff_coprime d.val q).mpr hcop
        simpa [ZMod.natCast_zmod_val] using hu
      have hconst : ∀ y : ZMod q, σ y = σ 0 := by
        intro y
        set u := hd_unit.unit
        set k : ℕ := (y * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)).val
        have hkd : (k : ZMod q) * d = y := by
          dsimp only [k]
          rw [ZMod.natCast_zmod_val, mul_assoc, ← hd_unit.unit_spec, ← Units.val_mul,
            inv_mul_cancel, Units.val_one, mul_one]
        rw [← hkd]
        exact hshift_nat k
      have hsum_c : (q : ℝ) * σ 0 = 1 := by
        have hs := hσ.2
        simp_rw [hconst] at hs
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
        exact hs
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
      intro y
      rw [hconst y]
      have h0 : σ 0 = 1 / (q : ℝ) := by
        rw [eq_div_iff hq_pos.ne', mul_comm]
        exact hsum_c
      exact h0
  · rintro (⟨a, ha1⟩ | hunif)
    · have hτ0 : ∀ x : ZMod q, x ≠ a → τ x = 0 := by
        intro x hxa
        have hsum_rest : ∑ z ∈ Finset.univ.erase a, τ z = 0 := by
          have hs := Finset.add_sum_erase Finset.univ τ (Finset.mem_univ a)
          linarith [hτ.2, ha1]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hτ.1 z).mp hsum_rest x
          (Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩)
      have hconv_eq : convZMod σ τ = fun y => σ (y - a) := by
        ext y; unfold convZMod
        rw [Finset.sum_eq_single a]
        · rw [ha1, mul_one]
        · intro x _ hxa; rw [hτ0 x hxa, mul_zero]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hconv_eq, shannonEntropyFin_translate]
    · have hconv_eq : convZMod σ τ = σ := by
        ext y; unfold convZMod
        simp_rw [hunif, ← Finset.mul_sum, hτ.2, mul_one]
      rw [hconv_eq]

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_shannonEntropyFin {α : Type*} [Fintype α] :
    Continuous (shannonEntropyFin (α := α)) :=
  (continuous_sum_finset Finset.univ fun x _ =>
    Real.continuous_mul_log.comp (continuous_apply x)).neg

lemma continuous_convZMod {m : ℕ} [NeZero m] :
    Continuous (fun p : (ZMod m → ℝ) × (ZMod m → ℝ) => convZMod p.1 p.2) :=
  continuous_pi fun y =>
    continuous_sum_finset Finset.univ fun x _ =>
      ((continuous_apply (y - x)).comp continuous_fst).mul ((continuous_apply x).comp continuous_snd)

/-- **Pillar 2A Main Theorem (`prime_conv_shannonH_gap`):**
For every prime `q`, `α > 0`, and `δ > 0`, there exists a uniform entropy gap `η > 0` such that
for all probability distributions `σ, τ` on `ZMod q` with `H(σ) ≤ log q - δ` and `H(τ) ≥ α`,
`H(σ ⋆ τ) ≥ H(σ) + η`. -/
theorem prime_conv_shannonH_gap {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (σ τ : ZMod q → ℝ),
      IsProbDist σ → IsProbDist τ →
      shannonEntropyFin σ ≤ Real.log (q : ℝ) - δ →
      α ≤ shannonEntropyFin τ →
      shannonEntropyFin σ + η ≤ shannonEntropyFin (convZMod σ τ) := by
  let K : Set ((ZMod q → ℝ) × (ZMod q → ℝ)) :=
    {p | IsProbDist p.1 ∧ IsProbDist p.2 ∧
      shannonEntropyFin p.1 ≤ Real.log (q : ℝ) - δ ∧
      α ≤ shannonEntropyFin p.2}
  let box : Set ((ZMod q → ℝ) × (ZMod q → ℝ)) :=
    Set.univ.pi (fun _ : ZMod q => Set.Icc (0 : ℝ) 1) ×ˢ
      Set.univ.pi (fun _ : ZMod q => Set.Icc (0 : ℝ) 1)
  have hbox_compact : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hK_sub : K ⊆ box := by
    rintro ⟨σ, τ⟩ ⟨hσ, hτ, _, _⟩
    refine ⟨fun x _ => ⟨hσ.1 x, ?_⟩, fun x _ => ⟨hτ.1 x, ?_⟩⟩
    · rw [← hσ.2]; exact Finset.single_le_sum (fun y _ => hσ.1 y) (Finset.mem_univ x)
    · rw [← hτ.2]; exact Finset.single_le_sum (fun y _ => hτ.1 y) (Finset.mem_univ x)
  have hclosed_prob : IsClosed {p : ZMod q → ℝ | IsProbDist p} := by
    have h1 : IsClosed {p : ZMod q → ℝ | ∀ x, 0 ≤ p x} := by
      have heq : {p : ZMod q → ℝ | ∀ x, 0 ≤ p x} = ⋂ x : ZMod q, {p : ZMod q → ℝ | 0 ≤ p x} := by
        ext p; simp
      rw [heq]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {p : ZMod q → ℝ | ∑ x : ZMod q, p x = 1} :=
      isClosed_eq (continuous_sum_finset Finset.univ fun x _ => continuous_apply x) continuous_const
    exact h1.inter h2
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {p : (ZMod q → ℝ) × (ZMod q → ℝ) | IsProbDist p.1} :=
      hclosed_prob.preimage continuous_fst
    have h2 : IsClosed {p : (ZMod q → ℝ) × (ZMod q → ℝ) | IsProbDist p.2} :=
      hclosed_prob.preimage continuous_snd
    have h3 : IsClosed {p : (ZMod q → ℝ) × (ZMod q → ℝ) | shannonEntropyFin p.1 ≤ Real.log (q : ℝ) - δ} :=
      isClosed_le (continuous_shannonEntropyFin.comp continuous_fst) continuous_const
    have h4 : IsClosed {p : (ZMod q → ℝ) × (ZMod q → ℝ) | α ≤ shannonEntropyFin p.2} :=
      isClosed_le continuous_const (continuous_shannonEntropyFin.comp continuous_snd)
    exact h1.inter (h2.inter (h3.inter h4))
  have hK_compact : IsCompact K := hbox_compact.of_isClosed_subset hK_closed hK_sub
  let f : (ZMod q → ℝ) × (ZMod q → ℝ) → ℝ :=
    fun p => shannonEntropyFin (convZMod p.1 p.2) - shannonEntropyFin p.1
  have hf_cont : Continuous f :=
    (continuous_shannonEntropyFin.comp continuous_convZMod).sub
      (continuous_shannonEntropyFin.comp continuous_fst)
  rcases K.eq_empty_or_nonempty with hEmpty | hNonempty
  · refine ⟨1, one_pos, fun σ τ hσ hτ hHσ hHτ => ?_⟩
    exfalso
    have hmem : (σ, τ) ∈ K := ⟨hσ, hτ, hHσ, hHτ⟩
    rw [hEmpty] at hmem; exact hmem
  · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_compact.exists_isMinOn hNonempty hf_cont.continuousOn
    have hf_nn : 0 ≤ f p₀ :=
      sub_nonneg.mpr (shannonEntropyFin_convZMod_ge hp₀_mem.1 hp₀_mem.2.1)
    have hf_ne0 : f p₀ ≠ 0 := by
      intro hf0
      have heq : shannonEntropyFin (convZMod p₀.1 p₀.2) = shannonEntropyFin p₀.1 :=
        sub_eq_zero.mp hf0
      rcases (shannonEntropyFin_convZMod_eq_iff_prime hq hp₀_mem.1 hp₀_mem.2.1).mp heq with
        ⟨a, ha1⟩ | hunif
      · -- `τ = δ_a` implies `H(τ) = 0`, contradicting `0 < α ≤ H(τ)`.
        have hτ0 : ∀ x : ZMod q, x ≠ a → p₀.2 x = 0 := by
          intro x hxa
          have hsum_rest : ∑ z ∈ Finset.univ.erase a, p₀.2 z = 0 := by
            have hs := Finset.add_sum_erase Finset.univ p₀.2 (Finset.mem_univ a)
            linarith [hp₀_mem.2.1.2, ha1]
          exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hp₀_mem.2.1.1 z).mp hsum_rest x
            (Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩)
        have hH0 : shannonEntropyFin p₀.2 = 0 := by
          unfold shannonEntropyFin
          rw [neg_eq_zero, Finset.sum_eq_single a]
          · simp [ha1]
          · intro x _ hxa; simp [hτ0 x hxa]
          · intro h; exact absurd (Finset.mem_univ a) h
        linarith [hp₀_mem.2.2.2]
      · -- `σ = 1/q` implies `H(σ) = log q`, contradicting `H(σ) ≤ log q - δ`.
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
        have hHlog : shannonEntropyFin p₀.1 = Real.log (q : ℝ) := by
          unfold shannonEntropyFin
          simp_rw [hunif, one_div, Real.log_inv, mul_neg, Finset.sum_neg_distrib, neg_neg,
            Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hq_pos.ne', one_mul]
        linarith [hp₀_mem.2.2.1]
    have hf_pos : 0 < f p₀ := lt_of_le_of_ne hf_nn (Ne.symm hf_ne0)
    refine ⟨f p₀, hf_pos, fun σ τ hσ hτ hHσ hHτ => ?_⟩
    have hle : f p₀ ≤ f (σ, τ) := hp₀_min (show (σ, τ) ∈ K from ⟨hσ, hτ, hHσ, hHτ⟩)
    dsimp only [f] at hle
    linarith

/-! ## Section 2 — Pillar 2B: Multiscale Zero-Carry Digit Convolution Inequality -/

/-- Recombine low `n` digits `r : ZMod (q ^ n)` and top digit `d : ZMod q` into `ZMod (q ^ (n + 1))`. -/
def topDigitCombine (q n : ℕ) (r : ZMod (q ^ n)) (d : ZMod q) : ZMod (q ^ (n + 1)) :=
  ((r.val + q ^ n * d.val : ℕ) : ZMod (q ^ (n + 1)))

/-- Top base-`q` digit `y.val / q^n mod q` of `y : ZMod (q ^ (n + 1))`. -/
def topDigit (q n : ℕ) (y : ZMod (q ^ (n + 1))) : ZMod q :=
  ((y.val / q ^ n : ℕ) : ZMod q)

lemma topDigitCombine_val {q : ℕ} [NeZero q] (n : ℕ) (r : ZMod (q ^ n)) (d : ZMod q) :
    (topDigitCombine q n r d).val = r.val + q ^ n * d.val := by
  have hq0 : 0 < q := NeZero.pos q
  have : NeZero (q ^ n) := ⟨pow_ne_zero n hq0.ne'⟩
  have : NeZero (q ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hq0.ne'⟩
  have hlt : r.val + q ^ n * d.val < q ^ (n + 1) := by
    have h1 := Nat.add_lt_add_right r.val_lt (q ^ n * d.val)
    have h2 : q ^ n * (d.val + 1) ≤ q ^ n * q := Nat.mul_le_mul_left _ d.val_lt
    have h3 : q ^ n * q = q ^ (n + 1) := (pow_succ q n).symm
    linarith
  unfold topDigitCombine
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

lemma projZMod_topDigitCombine {q : ℕ} [NeZero q] (n : ℕ) (r : ZMod (q ^ n)) (d : ZMod q) :
    projZMod q (n + 1) n (Nat.le_succ n) (topDigitCombine q n r d) = r := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero n (NeZero.ne q)⟩
  unfold projZMod topDigitCombine
  rw [map_natCast]
  apply ZMod.val_injective
  rw [ZMod.val_natCast, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.val_lt]

lemma topDigit_topDigitCombine {q : ℕ} [NeZero q] (n : ℕ) (r : ZMod (q ^ n)) (d : ZMod q) :
    topDigit q n (topDigitCombine q n r d) = d := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero n (NeZero.ne q)⟩
  unfold topDigit
  rw [topDigitCombine_val n r d, Nat.add_mul_div_left _ _ (Nat.pow_pos (NeZero.pos q)),
    Nat.div_eq_of_lt r.val_lt, zero_add]
  exact ZMod.natCast_zmod_val d

lemma topDigitCombine_proj_topDigit {q : ℕ} [NeZero q] (n : ℕ) (y : ZMod (q ^ (n + 1))) :
    topDigitCombine q n (projZMod q (n + 1) n (Nat.le_succ n) y) (topDigit q n y) = y := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero n (NeZero.ne q)⟩
  have : NeZero (q ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (NeZero.ne q)⟩
  have hmod : (projZMod q (n + 1) n (Nat.le_succ n) y).val = y.val % q ^ n := by
    unfold projZMod
    have hcast : ZMod.castHom (pow_dvd_pow q (Nat.le_succ n)) (ZMod (q ^ n)) y = (y.val : ZMod (q ^ n)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      rw [map_natCast]
    rw [hcast, ZMod.val_natCast]
  have hdiv : (topDigit q n y).val = y.val / q ^ n := by
    unfold topDigit
    have hlt : y.val / q ^ n < q := by
      have hy : y.val < q ^ n * q := by rw [← pow_succ]; exact y.val_lt
      exact Nat.div_lt_of_lt_mul hy
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  apply ZMod.val_injective
  rw [topDigitCombine_val n, hmod, hdiv, Nat.mod_add_div]

/-- Exact 1-digit split equivalence `ZMod (q ^ n) × ZMod q ≃ ZMod (q ^ (n + 1))`. -/
def topDigitEquiv {q : ℕ} [NeZero q] (n : ℕ) :
    ZMod (q ^ n) × ZMod q ≃ ZMod (q ^ (n + 1)) where
  toFun p := topDigitCombine q n p.1 p.2
  invFun y := (projZMod q (n + 1) n (Nat.le_succ n) y, topDigit q n y)
  left_inv p := Prod.ext (projZMod_topDigitCombine n p.1 p.2) (topDigit_topDigitCombine n p.1 p.2)
  right_inv y := topDigitCombine_proj_topDigit n y

/-- Deterministic top-digit carry formula in `ZMod (q ^ (n + 1))`:
adding `x₀ + q^n a` and `y₀ + q^n b` produces low part `x₀ + y₀` and top digit
`a + b + carry(x₀, y₀)` where `carry(x₀, y₀) = (x₀.val + y₀.val) / q^n`. -/
lemma topDigitCombine_add {q : ℕ} [NeZero q] (n : ℕ)
    (x₀ y₀ : ZMod (q ^ n)) (a b : ZMod q) :
    topDigitCombine q n x₀ a + topDigitCombine q n y₀ b =
      topDigitCombine q n (x₀ + y₀) (a + b + (((x₀.val + y₀.val) / q ^ n : ℕ) : ZMod q)) := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero n (NeZero.ne q)⟩
  have : NeZero (q ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (NeZero.ne q)⟩
  set c : ℕ := (x₀.val + y₀.val) / q ^ n
  have hxy_val : (x₀ + y₀).val + q ^ n * c = x₀.val + y₀.val := by
    have hv : (x₀ + y₀).val = (x₀.val + y₀.val) % q ^ n := ZMod.val_add x₀ y₀
    rw [hv]; exact Nat.mod_add_div (x₀.val + y₀.val) (q ^ n)
  have habc_mod : (a + b + (c : ZMod q)).val ≡ a.val + b.val + c [MOD q] := by
    have hv : ((a + b + (c : ZMod q)).val : ZMod q) = ((a.val + b.val + c : ℕ) : ZMod q) := by
      simp
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hv
  have hmul : q ^ n * (a + b + (c : ZMod q)).val ≡ q ^ n * (a.val + b.val + c) [MOD q ^ (n + 1)] := by
    rw [pow_succ]
    exact habc_mod.mul_left' (q ^ n)
  have hadd := hmul.add_left (x₀ + y₀).val
  have heq_nat : (x₀ + y₀).val + q ^ n * (a.val + b.val + c) =
      (x₀.val + q ^ n * a.val) + (y₀.val + q ^ n * b.val) := by
    linarith [hxy_val]
  rw [heq_nat] at hadd
  unfold topDigitCombine
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hadd.symm
  push_cast at hcast ⊢
  exact hcast

/-- Projective marginal of a distribution `P : ZMod (q ^ n) → ℝ` onto `ZMod (q ^ m)` (`m ≤ n`). -/
def projMarginal {q n m : ℕ} [NeZero q] (hmn : m ≤ n) (P : ZMod (q ^ n) → ℝ) (z : ZMod (q ^ m)) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z), P y

lemma projMarginal_refl {q n : ℕ} [NeZero q] (P : ZMod (q ^ n) → ℝ) (z : ZMod (q ^ n)) :
    projMarginal le_rfl P z = P z := by
  unfold projMarginal
  have hproj : ∀ y : ZMod (q ^ n), projZMod q n n le_rfl y = y := fun y => by
    unfold projZMod; simp
  simp_rw [hproj]
  rw [Finset.filter_eq' Finset.univ z]
  simp

private lemma projZMod_comp_eq {q n m₁ m₂ : ℕ} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ n) (y : ZMod (q ^ n)) :
    projZMod q m₂ m₁ h₁ (projZMod q n m₂ h₂ y) = projZMod q n m₁ (h₁.trans h₂) y := by
  unfold projZMod
  rw [← RingHom.comp_apply, ZMod.castHom_comp (pow_dvd_pow q h₁) (pow_dvd_pow q h₂)]

lemma projMarginal_projMarginal {q n m₁ m₂ : ℕ} [NeZero q] (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ n)
    (P : ZMod (q ^ n) → ℝ) (z : ZMod (q ^ m₁)) :
    projMarginal h₁ (projMarginal h₂ P) z = projMarginal (h₁.trans h₂) P z := by
  unfold projMarginal
  rw [← Finset.sum_biUnion]
  · congr 1
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hwz, hyw⟩; rw [← hwz, ← hyw, projZMod_comp_eq]
    · intro hyz; exact ⟨projZMod q n m₂ h₂ y, by rw [projZMod_comp_eq, hyz], rfl⟩
  · intro w₁ _ w₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)

lemma projMarginal_succ_eq_sum_topDigit {q n : ℕ} [NeZero q]
    (P : ZMod (q ^ (n + 1)) → ℝ) (r : ZMod (q ^ n)) :
    projMarginal (Nat.le_succ n) P r = ∑ d : ZMod q, P (topDigitCombine q n r d) := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero n (NeZero.ne q)⟩
  have : NeZero (q ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (NeZero.ne q)⟩
  unfold projMarginal
  symm
  refine Finset.sum_nbij (fun d : ZMod q => topDigitCombine q n r d) ?_ ?_ ?_ ?_
  · intro d _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, projZMod_topDigitCombine n r d⟩
  · intro d₁ _ d₂ _ h
    have := congrArg (topDigit q n) h
    rwa [topDigit_topDigitCombine, topDigit_topDigitCombine] at this
  · intro y hy
    have hpr : projZMod q (n + 1) n (Nat.le_succ n) y = r := (Finset.mem_filter.mp hy).2
    refine ⟨topDigit q n y, Finset.mem_univ _, ?_⟩
    rw [← hpr]; exact topDigitCombine_proj_topDigit n y
  · intro _ _; rfl

lemma isProbDist_projMarginal {q n m : ℕ} [NeZero q] (hmn : m ≤ n) {P : ZMod (q ^ n) → ℝ}
    (hP : IsProbDist P) :
    IsProbDist (projMarginal hmn P) := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero n (NeZero.ne q)⟩
  have : NeZero (q ^ m) := ⟨pow_ne_zero m (NeZero.ne q)⟩
  refine ⟨fun z => Finset.sum_nonneg fun y _ => hP.1 y, ?_⟩
  unfold projMarginal
  rw [Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := projZMod q n m hmn)
    (fun _ _ => Finset.mem_univ _)]
  exact hP.2

lemma projMarginal_piFinTilted {q n m : ℕ} [NeZero q] (hmn : m ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    projMarginal hmn (piFinTilted q ρ n) = piFinTilted q ρ m := by
  ext z
  exact sum_projZMod_piFinTilted hmn hρ0 hρ1 z

lemma projMarginal_convZMod {q n m : ℕ} [NeZero q] (hmn : m ≤ n)
    (X Y : ZMod (q ^ n) → ℝ) :
    projMarginal hmn (convZMod X Y) = convZMod (projMarginal hmn X) (projMarginal hmn Y) := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero n (NeZero.ne q)⟩
  have : NeZero (q ^ m) := ⟨pow_ne_zero m (NeZero.ne q)⟩
  ext z₀
  unfold projMarginal convZMod
  rw [Finset.sum_comm]
  -- Partition `x : ZMod (q ^ n)` by `x₀ = projZMod x`.
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := projZMod q n m hmn)
    (fun _ _ => Finset.mem_univ _)]
  -- Match each `x₀` summand with `projMarginal X x₀ * projMarginal Y (z₀ - x₀)`.
  have hcomm : ∑ x₀ : ZMod (q ^ m),
      (∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ n) => projZMod q n m hmn x = x₀),
        ∑ z ∈ Finset.univ.filter (fun z : ZMod (q ^ n) => projZMod q n m hmn z = z₀),
          X (z - x) * Y x) =
      ∑ y₀ : ZMod (q ^ m),
        (∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z₀ - y₀), X y) *
          (∑ x ∈ Finset.univ.filter (fun x : ZMod (q ^ n) => projZMod q n m hmn x = y₀), Y x) := by
    refine Finset.sum_congr rfl fun y₀ _ => ?_
    have hinner : ∀ x ∈ Finset.univ.filter (fun x : ZMod (q ^ n) => projZMod q n m hmn x = y₀),
        ∑ z ∈ Finset.univ.filter (fun z : ZMod (q ^ n) => projZMod q n m hmn z = z₀),
          X (z - x) * Y x =
        (∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n m hmn y = z₀ - y₀), X y) * Y x := by
      intro x hx
      have hpx : projZMod q n m hmn x = y₀ := (Finset.mem_filter.mp hx).2
      rw [← Finset.sum_mul]
      congr 1
      refine Finset.sum_nbij (fun z : ZMod (q ^ n) => z - x) ?_ ?_ ?_ ?_
      · intro z hz
        have hpz : projZMod q n m hmn z = z₀ := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold projZMod at hpz hpx ⊢
        rw [map_sub, hpz, hpx]
      · intro z₁ _ z₂ _ h; exact sub_left_inj.mp h
      · intro y hy
        have hpy : projZMod q n m hmn y = z₀ - y₀ := (Finset.mem_filter.mp hy).2
        refine ⟨y + x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
        unfold projZMod at hpy hpx ⊢
        rw [map_add, hpy, hpx]; ring
      · intro _ _; rfl
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  exact hcomm

/-- Conditional distribution of the `j`-th base-`q` digit of `P : ZMod (q ^ n) → ℝ` given
`projZMod q n j y = x₀` (defaulting to uniform `1 / q` when the marginal probability is `0`). -/
def condDigitDist {q n : ℕ} [NeZero q] (P : ZMod (q ^ n) → ℝ) (j : Fin n)
    (x₀ : ZMod (q ^ j.val)) (d : ZMod q) : ℝ :=
  let m := projMarginal (Nat.le_of_lt j.isLt) P x₀
  if m = 0 then ((q : ℝ))⁻¹
  else projMarginal (Nat.succ_le_of_lt j.isLt) P (topDigitCombine q j.val x₀ d) / m

lemma isProbDist_condDigitDist {q n : ℕ} [NeZero q] {P : ZMod (q ^ n) → ℝ}
    (hP : IsProbDist P) (j : Fin n) (x₀ : ZMod (q ^ j.val)) :
    IsProbDist (condDigitDist P j x₀) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hP_j := isProbDist_projMarginal (Nat.le_of_lt j.isLt) hP
  have hP_j1 := isProbDist_projMarginal (Nat.succ_le_of_lt j.isLt) hP
  unfold condDigitDist
  dsimp only
  split_ifs with hm0
  · refine ⟨fun _ => inv_nonneg.mpr hq_pos.le, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ hq_pos.ne']
  · refine ⟨fun d => div_nonneg (hP_j1.1 _) (hP_j.1 x₀), ?_⟩
    rw [← Finset.sum_div, ← projMarginal_succ_eq_sum_topDigit, projMarginal_projMarginal, div_self hm0]

lemma condDigitDist_projMarginal_succ {q n : ℕ} [NeZero q] (P : ZMod (q ^ (n + 1)) → ℝ)
    (j : Fin n) (x₀ : ZMod (q ^ j.val)) :
    condDigitDist (projMarginal (Nat.le_succ n) P) j x₀ = condDigitDist P j.castSucc x₀ := by
  ext d
  unfold condDigitDist
  simp only [Fin.val_castSucc, projMarginal_projMarginal]

/-- Single-step Shannon chain rule on `ZMod (q ^ (n + 1)) ≃ ZMod (q ^ n) × ZMod q`:
`H(P) - H(P_n) = ∑ r, P_n(r) * H(condDigitDist P (Fin.last n) r)`. -/
lemma shannonEntropyFin_sub_projMarginal_succ {q n : ℕ} [NeZero q]
    {P : ZMod (q ^ (n + 1)) → ℝ} (hP : IsProbDist P) :
    shannonEntropyFin P - shannonEntropyFin (projMarginal (Nat.le_succ n) P) =
      ∑ r : ZMod (q ^ n), projMarginal (Nat.le_succ n) P r *
        shannonEntropyFin (condDigitDist P (Fin.last n) r) := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero n (NeZero.ne q)⟩
  have : NeZero (q ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (NeZero.ne q)⟩
  set Pm := projMarginal (Nat.le_succ n) P
  have hPm_nn : ∀ r, 0 ≤ Pm r := (isProbDist_projMarginal (Nat.le_succ n) hP).1
  unfold shannonEntropyFin
  rw [← Fintype.sum_equiv (topDigitEquiv n) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hfiber : ∀ r : ZMod (q ^ n),
      -(∑ d : ZMod q, P (topDigitCombine q n r d) * Real.log (P (topDigitCombine q n r d))) -
        (-(Pm r * Real.log (Pm r))) =
      Pm r * -(∑ d : ZMod q, condDigitDist P (Fin.last n) r d * Real.log (condDigitDist P (Fin.last n) r d)) := by
    intro r
    have hsum_r : ∑ d : ZMod q, P (topDigitCombine q n r d) = Pm r :=
      (projMarginal_succ_eq_sum_topDigit P r).symm
    by_cases hr0 : Pm r = 0
    · have hall : ∀ d : ZMod q, P (topDigitCombine q n r d) = 0 := fun d =>
        (Finset.sum_eq_zero_iff_of_nonneg fun d' _ => hP.1 _).mp (hsum_r.trans hr0) d (Finset.mem_univ d)
      simp [hr0, hall]
    · have hcond : ∀ d : ZMod q, condDigitDist P (Fin.last n) r d = P (topDigitCombine q n r d) / Pm r := by
        intro d
        unfold condDigitDist
        dsimp only [Fin.val_last]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hr0), projMarginal_refl]
      simp_rw [hcond]
      have hrew : ∀ d : ZMod q,
          P (topDigitCombine q n r d) * Real.log (P (topDigitCombine q n r d)) =
            P (topDigitCombine q n r d) * Real.log (Pm r) +
              Pm r * ((P (topDigitCombine q n r d) / Pm r) * Real.log (P (topDigitCombine q n r d) / Pm r)) := by
        intro d
        by_cases hd0 : P (topDigitCombine q n r d) = 0
        · simp [hd0]
        · rw [Real.log_div hd0 hr0]; field_simp [hr0]; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_r, ← Finset.mul_sum]
      ring
  have hlhs : -(∑ r : ZMod (q ^ n), ∑ d : ZMod q, P (topDigitCombine q n r d) * Real.log (P (topDigitCombine q n r d))) -
      (-(∑ r : ZMod (q ^ n), Pm r * Real.log (Pm r))) =
      ∑ r : ZMod (q ^ n), (-(∑ d : ZMod q, P (topDigitCombine q n r d) * Real.log (P (topDigitCombine q n r d))) -
        (-(Pm r * Real.log (Pm r)))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  change -(∑ r : ZMod (q ^ n), ∑ d : ZMod q, P (topDigitCombine q n r d) * Real.log (P (topDigitCombine q n r d))) -
      (-(∑ r : ZMod (q ^ n), Pm r * Real.log (Pm r))) = _
  rw [hlhs]
  exact Finset.sum_congr rfl fun r _ => hfiber r

/-- Full multiscale chain rule on `ZMod (q ^ n)`:
`H(P) = ∑_{j : Fin n} (H(P_{j+1}) - H(P_j)) = ∑_{j : Fin n} ∑_{x₀} P_j(x₀) * H(condDigitDist P j x₀)`. -/
lemma shannonEntropyFin_eq_sum_condDigitDist {q : ℕ} [NeZero q] :
    ∀ (n : ℕ) {P : ZMod (q ^ n) → ℝ} (_hP : IsProbDist P),
      shannonEntropyFin P =
        ∑ j : Fin n, ∑ x₀ : ZMod (q ^ j.val),
          projMarginal (Nat.le_of_lt j.isLt) P x₀ * shannonEntropyFin (condDigitDist P j x₀) := by
  intro n
  induction n with
  | zero =>
    intro P hP
    have h0 : shannonEntropyFin P = 0 := by
      have hsub : ∀ x : ZMod (q ^ 0), x = 0 := fun x =>
        ZMod.val_injective _ (by have hlt := x.val_lt; simp only [pow_zero] at hlt; simp only [ZMod.val_zero]; omega)
      have h0val : P 0 = 1 := by
        have hs := hP.2
        rw [Finset.sum_eq_single 0] at hs
        · exact hs
        · intro x _ hx; exact absurd (hsub x) hx
        · intro h; exact absurd (Finset.mem_univ 0) h
      unfold shannonEntropyFin
      rw [neg_eq_zero, Finset.sum_eq_single 0]
      · simp [h0val]
      · intro x _ hx; exact absurd (hsub x) hx
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [h0]; simp
  | succ n ih =>
    intro P hP
    have hstep := shannonEntropyFin_sub_projMarginal_succ hP
    have hPm := isProbDist_projMarginal (Nat.le_succ n) hP
    have hih := ih hPm
    rw [Fin.sum_univ_castSucc]
    have hcast_eq : ∑ j : Fin n, ∑ x₀ : ZMod (q ^ j.val),
        projMarginal (Nat.le_of_lt j.isLt) (projMarginal (Nat.le_succ n) P) x₀ *
          shannonEntropyFin (condDigitDist (projMarginal (Nat.le_succ n) P) j x₀) =
        ∑ j : Fin n, ∑ x₀ : ZMod (q ^ j.castSucc.val),
          projMarginal (Nat.le_of_lt j.castSucc.isLt) P x₀ *
            shannonEntropyFin (condDigitDist P j.castSucc x₀) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x₀ _ => ?_
      rw [projMarginal_projMarginal, condDigitDist_projMarginal_succ]
    rw [hcast_eq] at hih
    change shannonEntropyFin P =
      (∑ j : Fin n, ∑ x₀ : ZMod (q ^ j.castSucc.val),
        projMarginal (Nat.le_of_lt j.castSucc.isLt) P x₀ * shannonEntropyFin (condDigitDist P j.castSucc x₀)) +
      (∑ r : ZMod (q ^ n), projMarginal (Nat.le_succ n) P r * shannonEntropyFin (condDigitDist P (Fin.last n) r))
    rw [← hih, ← hstep]
    ring

/-- One-step zero-carry digit convolution inequality at the top base-`q` digit of `ZMod (q ^ (n + 1))`. -/
lemma topDigit_conv_entropy_step_ge {q n : ℕ} [NeZero q]
    {X Y : ZMod (q ^ (n + 1)) → ℝ} (hX : IsProbDist X) (hY : IsProbDist Y) :
    ∑ x₀ : ZMod (q ^ n), ∑ y₀ : ZMod (q ^ n),
      projMarginal (Nat.le_succ n) X x₀ * projMarginal (Nat.le_succ n) Y y₀ *
        (shannonEntropyFin (convZMod (condDigitDist Y (Fin.last n) y₀) (condDigitDist X (Fin.last n) x₀)) -
          shannonEntropyFin (condDigitDist Y (Fin.last n) y₀)) ≤
    (shannonEntropyFin (convZMod X Y) - shannonEntropyFin Y) -
      (shannonEntropyFin (convZMod (projMarginal (Nat.le_succ n) X) (projMarginal (Nat.le_succ n) Y)) -
        shannonEntropyFin (projMarginal (Nat.le_succ n) Y)) := by
  have : NeZero (q ^ n) := ⟨pow_ne_zero n (NeZero.ne q)⟩
  have : NeZero (q ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (NeZero.ne q)⟩
  set Xm := projMarginal (Nat.le_succ n) X
  set Ym := projMarginal (Nat.le_succ n) Y
  set Z := convZMod X Y
  set Zm := projMarginal (Nat.le_succ n) Z
  have hZ : IsProbDist Z := isProbDist_convZMod hX hY
  have hXm : IsProbDist Xm := isProbDist_projMarginal (Nat.le_succ n) hX
  have hYm : IsProbDist Ym := isProbDist_projMarginal (Nat.le_succ n) hY
  have hZm_eq : Zm = convZMod Xm Ym := projMarginal_convZMod (Nat.le_succ n) X Y
  have hstepZ := shannonEntropyFin_sub_projMarginal_succ hZ
  have hstepY := shannonEntropyFin_sub_projMarginal_succ hY
  -- For each `z₀ : ZMod (q^n)`, express `condDigitDist Z (Fin.last n) z₀` as a convex combination
  -- over `x₀ : ZMod (q^n)` of carry-shifted convolutions `convZMod (σ_{z₀ - x₀}) (τ_{x₀})`.
  have hcond_ge : ∀ z₀ : ZMod (q ^ n),
      ∑ x₀ : ZMod (q ^ n), Xm x₀ * Ym (z₀ - x₀) *
        shannonEntropyFin (convZMod (condDigitDist Y (Fin.last n) (z₀ - x₀)) (condDigitDist X (Fin.last n) x₀)) ≤
      Zm z₀ * shannonEntropyFin (condDigitDist Z (Fin.last n) z₀) := by
    intro z₀
    by_cases hz0 : Zm z₀ = 0
    · have hsum_z : ∑ x₀ : ZMod (q ^ n), Xm x₀ * Ym (z₀ - x₀) = 0 := by
        have hconv : convZMod Xm Ym z₀ = 0 := by rw [← hZm_eq]; exact hz0
        rw [convZMod_comm] at hconv
        unfold convZMod at hconv
        simpa [mul_comm] using hconv
      have heach0 : ∀ x₀ : ZMod (q ^ n), Xm x₀ * Ym (z₀ - x₀) = 0 := fun x₀ =>
        (Finset.sum_eq_zero_iff_of_nonneg fun x₀' _ => mul_nonneg (hXm.1 x₀') (hYm.1 _)).mp hsum_z x₀ (Finset.mem_univ x₀)
      simp [hz0, heach0]
    · have hz_pos : 0 < Zm z₀ := lt_of_le_of_ne ((isProbDist_projMarginal (Nat.le_succ n) hZ).1 z₀) (Ne.symm hz0)
      let w : ZMod (q ^ n) → ℝ := fun x₀ => Xm x₀ * Ym (z₀ - x₀) / Zm z₀
      let carry : ZMod (q ^ n) → ZMod q := fun x₀ => (((x₀.val + (z₀ - x₀).val) / q ^ n : ℕ) : ZMod q)
      let P : ZMod (q ^ n) → ZMod q → ℝ := fun x₀ d =>
        convZMod (condDigitDist Y (Fin.last n) (z₀ - x₀)) (condDigitDist X (Fin.last n) x₀) (d - carry x₀)
      have hw_nn : ∀ x₀, 0 ≤ w x₀ := fun x₀ => div_nonneg (mul_nonneg (hXm.1 x₀) (hYm.1 _)) hz_pos.le
      have hsum_w : ∑ x₀ : ZMod (q ^ n), w x₀ = 1 := by
        dsimp only [w]
        rw [← Finset.sum_div]
        have hnum : ∑ x₀ : ZMod (q ^ n), Xm x₀ * Ym (z₀ - x₀) = Zm z₀ := by
          rw [hZm_eq, convZMod_comm]
          unfold convZMod
          refine Finset.sum_congr rfl fun x₀ _ => mul_comm _ _
        rw [hnum, div_self hz0]
      have hP_prob : ∀ x₀, IsProbDist (P x₀) := by
        intro x₀
        have hc := isProbDist_convZMod (isProbDist_condDigitDist hY (Fin.last n) (z₀ - x₀))
          (isProbDist_condDigitDist hX (Fin.last n) x₀)
        refine ⟨fun d => hc.1 _, ?_⟩
        have hbij : Function.Bijective (fun d : ZMod q => d - carry x₀) :=
          ⟨fun d₁ d₂ h => by have := congrArg (· + carry x₀) h; simpa using this,
           fun u => ⟨u + carry x₀, by ring⟩⟩
        exact (Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)).trans hc.2
      -- Exact algebraic match: `∑ x₀, w x₀ * P x₀ d = condDigitDist Z (Fin.last n) z₀ d`.
      have hcomb_eq : (fun d : ZMod q => ∑ x₀ : ZMod (q ^ n), w x₀ * P x₀ d) =
          condDigitDist Z (Fin.last n) z₀ := by
        ext d
        dsimp only [w, P]
        have hcondZ : condDigitDist Z (Fin.last n) z₀ d = Z (topDigitCombine q n z₀ d) / Zm z₀ := by
          unfold condDigitDist; dsimp only [Fin.val_last]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hz0), projMarginal_refl]
        rw [hcondZ]
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1
        -- Expand `Z (topDigitCombine q n z₀ d) = ∑ y, X (topDigitCombine z₀ d - y) * Y y` via `topDigitEquiv`.
        symm
        change convZMod X Y (topDigitCombine q n z₀ d) = _
        rw [convZMod_comm]
        unfold convZMod
        rw [← Fintype.sum_equiv (topDigitEquiv n) _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x₀ _ => ?_
        -- Compute `topDigitCombine z₀ d - topDigitCombine x₀ a = topDigitCombine (z₀ - x₀) (d - a - carry x₀)`!
        have hsub_comb : ∀ a : ZMod q,
            topDigitCombine q n z₀ d - topDigitCombine q n x₀ a =
              topDigitCombine q n (z₀ - x₀) (d - carry x₀ - a) := by
          intro a
          have hadd := topDigitCombine_add n x₀ (z₀ - x₀) a (d - carry x₀ - a)
          have h1 : x₀ + (z₀ - x₀) = z₀ := by ring
          have h2 : a + (d - carry x₀ - a) + (((x₀.val + (z₀ - x₀).val) / q ^ n : ℕ) : ZMod q) = d := by
            dsimp only [carry]; ring
          rw [h1, h2] at hadd
          have h3 := congrArg (· - topDigitCombine q n x₀ a) hadd.symm
          simpa using h3
        have hprod_eq : ∀ a : ZMod q,
            Y (topDigitCombine q n (z₀ - x₀) (d - carry x₀ - a)) * X (topDigitCombine q n x₀ a) =
              Xm x₀ * Ym (z₀ - x₀) *
                (condDigitDist Y (Fin.last n) (z₀ - x₀) (d - carry x₀ - a) *
                  condDigitDist X (Fin.last n) x₀ a) := by
          intro a
          by_cases hx0 : Xm x₀ = 0
          · have hX0 : X (topDigitCombine q n x₀ a) = 0 := by
              have hs := projMarginal_succ_eq_sum_topDigit X x₀
              exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hX.1 _).mp (hs.symm.trans hx0) a (Finset.mem_univ a)
            simp [hx0, hX0]
          · by_cases hy0 : Ym (z₀ - x₀) = 0
            · have hY0 : Y (topDigitCombine q n (z₀ - x₀) (d - carry x₀ - a)) = 0 := by
                have hs := projMarginal_succ_eq_sum_topDigit Y (z₀ - x₀)
                exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hY.1 _).mp (hs.symm.trans hy0) _ (Finset.mem_univ _)
              simp [hy0, hY0]
            · have hcx : condDigitDist X (Fin.last n) x₀ a = X (topDigitCombine q n x₀ a) / Xm x₀ := by
                unfold condDigitDist; dsimp only [Fin.val_last]
                rw [ite_eq_right_iff.mpr (fun h => absurd h hx0), projMarginal_refl]
              have hcy : condDigitDist Y (Fin.last n) (z₀ - x₀) (d - carry x₀ - a) =
                  Y (topDigitCombine q n (z₀ - x₀) (d - carry x₀ - a)) / Ym (z₀ - x₀) := by
                unfold condDigitDist; dsimp only [Fin.val_last]
                rw [ite_eq_right_iff.mpr (fun h => absurd h hy0), projMarginal_refl]
              rw [hcx, hcy]; field_simp [hx0, hy0]
        change ∑ a : ZMod q,
            Y (topDigitCombine q n z₀ d - topDigitCombine q n x₀ a) * X (topDigitCombine q n x₀ a) = _
        simp_rw [hsub_comb, hprod_eq, ← Finset.mul_sum]
      have hconv := shannonEntropyFin_convex_comb_ge hw_nn (fun x₀ d => (hP_prob x₀).1 d)
        (fun x₀ => (hP_prob x₀).2) hsum_w
      rw [hcomb_eq] at hconv
      have hHP : ∀ x₀ : ZMod (q ^ n),
          shannonEntropyFin (P x₀) =
            shannonEntropyFin (convZMod (condDigitDist Y (Fin.last n) (z₀ - x₀)) (condDigitDist X (Fin.last n) x₀)) :=
        fun x₀ => shannonEntropyFin_translate _ (carry x₀)
      simp_rw [hHP] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv hz_pos.le
      rw [Finset.mul_sum] at hmul
      refine le_trans ?_ hmul
      refine le_of_eq (Finset.sum_congr rfl fun x₀ _ => ?_)
      dsimp only [w]
      field_simp [hz0]
  -- Sum `hcond_ge` over `z₀ : ZMod (q ^ n)` and reindex `(z₀, x₀) ↔ (x₀, y₀)` with `y₀ = z₀ - x₀`.
  have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun z₀ _ => hcond_ge z₀
  have hreindex : ∑ z₀ : ZMod (q ^ n), ∑ x₀ : ZMod (q ^ n),
      Xm x₀ * Ym (z₀ - x₀) *
        shannonEntropyFin (convZMod (condDigitDist Y (Fin.last n) (z₀ - x₀)) (condDigitDist X (Fin.last n) x₀)) =
      ∑ x₀ : ZMod (q ^ n), ∑ y₀ : ZMod (q ^ n),
        Xm x₀ * Ym y₀ *
          shannonEntropyFin (convZMod (condDigitDist Y (Fin.last n) y₀) (condDigitDist X (Fin.last n) x₀)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    have hbij : Function.Bijective (fun z₀ : ZMod (q ^ n) => z₀ - x₀) :=
      ⟨fun a b h => by have := congrArg (· + x₀) h; simpa using this,
       fun y₀ => ⟨y₀ + x₀, by ring⟩⟩
    exact Fintype.sum_bijective _ hbij _
      (fun y₀ => Xm x₀ * Ym y₀ *
        shannonEntropyFin (convZMod (condDigitDist Y (Fin.last n) y₀) (condDigitDist X (Fin.last n) x₀)))
      (fun _ => rfl)
  have hY_expand : ∑ y₀ : ZMod (q ^ n), Ym y₀ * shannonEntropyFin (condDigitDist Y (Fin.last n) y₀) =
      ∑ x₀ : ZMod (q ^ n), ∑ y₀ : ZMod (q ^ n),
        Xm x₀ * Ym y₀ * shannonEntropyFin (condDigitDist Y (Fin.last n) y₀) := by
    have h1 : ∑ x₀ : ZMod (q ^ n), ∑ y₀ : ZMod (q ^ n),
        Xm x₀ * Ym y₀ * shannonEntropyFin (condDigitDist Y (Fin.last n) y₀) =
        (∑ x₀ : ZMod (q ^ n), Xm x₀) *
          ∑ y₀ : ZMod (q ^ n), Ym y₀ * shannonEntropyFin (condDigitDist Y (Fin.last n) y₀) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₀ _ => by ring
    rw [h1, hXm.2, one_mul]
  rw [hreindex] at hsum_ge
  rw [← hZm_eq]
  have hdiff : ∑ x₀ : ZMod (q ^ n), ∑ y₀ : ZMod (q ^ n),
      Xm x₀ * Ym y₀ *
        (shannonEntropyFin (convZMod (condDigitDist Y (Fin.last n) y₀) (condDigitDist X (Fin.last n) x₀)) -
          shannonEntropyFin (condDigitDist Y (Fin.last n) y₀)) =
      (∑ x₀ : ZMod (q ^ n), ∑ y₀ : ZMod (q ^ n),
        Xm x₀ * Ym y₀ *
          shannonEntropyFin (convZMod (condDigitDist Y (Fin.last n) y₀) (condDigitDist X (Fin.last n) x₀))) -
      (∑ x₀ : ZMod (q ^ n), ∑ y₀ : ZMod (q ^ n),
        Xm x₀ * Ym y₀ * shannonEntropyFin (condDigitDist Y (Fin.last n) y₀)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  change _ ≤ shannonEntropyFin Z - shannonEntropyFin Y - (shannonEntropyFin Zm - shannonEntropyFin Ym)
  have hstepZ' : shannonEntropyFin Z - shannonEntropyFin Zm =
      ∑ r : ZMod (q ^ n), Zm r * shannonEntropyFin (condDigitDist Z (Fin.last n) r) := hstepZ
  have hstepY' : shannonEntropyFin Y - shannonEntropyFin Ym =
      ∑ r : ZMod (q ^ n), Ym r * shannonEntropyFin (condDigitDist Y (Fin.last n) r) := hstepY
  linarith

/-- **Pillar 2B Main Theorem (`multiscale_zero_carry_conv_entropy_ge`):**
For any independent finite distributions `X, Y` on `ZMod (q ^ n)`,
`H(X ⋆ Y) - H(Y) ≥ ∑_{j < n} E_{x₀, y₀}[H(σ_{j, y₀} ⋆ τ_{j, x₀}) - H(σ_{j, y₀})]`. -/
theorem multiscale_zero_carry_conv_entropy_ge {q : ℕ} [NeZero q] :
    ∀ (n : ℕ) {X Y : ZMod (q ^ n) → ℝ}, IsProbDist X → IsProbDist Y →
      ∑ j : Fin n, ∑ x₀ : ZMod (q ^ j.val), ∑ y₀ : ZMod (q ^ j.val),
        projMarginal (Nat.le_of_lt j.isLt) X x₀ * projMarginal (Nat.le_of_lt j.isLt) Y y₀ *
          (shannonEntropyFin (convZMod (condDigitDist Y j y₀) (condDigitDist X j x₀)) -
            shannonEntropyFin (condDigitDist Y j y₀)) ≤
      shannonEntropyFin (convZMod X Y) - shannonEntropyFin Y := by
  intro n
  induction n with
  | zero =>
    intro X Y hX hY
    have hge := shannonEntropyFin_convZMod_ge hY hX
    rw [convZMod_comm] at hge
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact sub_nonneg.mpr hge
  | succ n ih =>
    intro X Y hX hY
    have hstep := topDigit_conv_entropy_step_ge hX hY
    have hXm := isProbDist_projMarginal (Nat.le_succ n) hX
    have hYm := isProbDist_projMarginal (Nat.le_succ n) hY
    have hih := ih hXm hYm
    rw [Fin.sum_univ_castSucc]
    have hcast_eq : ∑ j : Fin n, ∑ x₀ : ZMod (q ^ j.val), ∑ y₀ : ZMod (q ^ j.val),
        projMarginal (Nat.le_of_lt j.isLt) (projMarginal (Nat.le_succ n) X) x₀ *
          projMarginal (Nat.le_of_lt j.isLt) (projMarginal (Nat.le_succ n) Y) y₀ *
          (shannonEntropyFin (convZMod (condDigitDist (projMarginal (Nat.le_succ n) Y) j y₀)
              (condDigitDist (projMarginal (Nat.le_succ n) X) j x₀)) -
            shannonEntropyFin (condDigitDist (projMarginal (Nat.le_succ n) Y) j y₀)) =
        ∑ j : Fin n, ∑ x₀ : ZMod (q ^ j.castSucc.val), ∑ y₀ : ZMod (q ^ j.castSucc.val),
          projMarginal (Nat.le_of_lt j.castSucc.isLt) X x₀ *
            projMarginal (Nat.le_of_lt j.castSucc.isLt) Y y₀ *
            (shannonEntropyFin (convZMod (condDigitDist Y j.castSucc y₀)
                (condDigitDist X j.castSucc x₀)) -
              shannonEntropyFin (condDigitDist Y j.castSucc y₀)) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun y₀ _ => ?_
      rw [projMarginal_projMarginal, projMarginal_projMarginal,
        condDigitDist_projMarginal_succ, condDigitDist_projMarginal_succ]
    rw [hcast_eq] at hih
    have hadd := add_le_add hih hstep
    exact hadd.trans_eq (by ring)

/-- **Multiscale Linear Entropy Boost (`multiscale_linear_entropy_boost`):**
For prime `q`, `c > 0`, and `δ > 0`, there exists a uniform constant `c' > 0` (independent of `n`)
such that whenever `X, Y` are distributions on `ZMod (q ^ n)` with EVERY digit increment of `Y`
satisfying `H(Y_{j+1}) - H(Y_j) ≤ log q - δ` and `H(X) ≥ c * n`, we have
`H(X ⋆ Y) - H(Y) ≥ c' * n`. -/
theorem multiscale_linear_entropy_boost {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (n : ℕ) (X Y : ZMod (q ^ n) → ℝ),
      IsProbDist X → IsProbDist Y →
      (∀ j : Fin n,
        shannonEntropyFin (projMarginal (Nat.succ_le_of_lt j.isLt) Y) -
          shannonEntropyFin (projMarginal (Nat.le_of_lt j.isLt) Y) ≤ Real.log (q : ℝ) - δ) →
      c * (n : ℝ) ≤ shannonEntropyFin X →
      c' * (n : ℝ) ≤ shannonEntropyFin (convZMod X Y) - shannonEntropyFin Y := by
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨η, hη_pos, hgap⟩ := prime_conv_shannonH_gap hq (half_pos hc) (half_pos hδ)
  set c' : ℝ := c * δ * η / (4 * (Real.log (q : ℝ)) ^ 2)
  have hc'_pos : 0 < c' := by positivity
  refine ⟨c', hc'_pos, fun n X Y hX hY hY_inc hX_ent => ?_⟩
  have hmulti := multiscale_zero_carry_conv_entropy_ge n hX hY
  -- For each `j : Fin n`, define good `y₀`-set `G_j` and high-entropy `x₀`-set `B_j`.
  let G : ∀ j : Fin n, Finset (ZMod (q ^ j.val)) := fun j =>
    have : NeZero (q ^ j.val) := ⟨pow_ne_zero _ hq.ne_zero⟩
    Finset.univ.filter fun y₀ => shannonEntropyFin (condDigitDist Y j y₀) ≤ Real.log (q : ℝ) - δ / 2
  let B : ∀ j : Fin n, Finset (ZMod (q ^ j.val)) := fun j =>
    have : NeZero (q ^ j.val) := ⟨pow_ne_zero _ hq.ne_zero⟩
    Finset.univ.filter fun x₀ => c / 2 ≤ shannonEntropyFin (condDigitDist X j x₀)
  -- Step 1: Markov lower bound on `Y_j(G j) ≥ δ / (2 log q)` for EVERY `j : Fin n`.
  have hG_ge : ∀ j : Fin n,
      δ / (2 * Real.log (q : ℝ)) ≤
        ∑ y₀ ∈ G j, projMarginal (Nat.le_of_lt j.isLt) Y y₀ := by
    intro j
    have : NeZero (q ^ j.val) := ⟨pow_ne_zero _ hq.ne_zero⟩
    have : NeZero (q ^ (j.val + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
    set Yj := projMarginal (Nat.le_of_lt j.isLt) Y
    set Yj1 := projMarginal (Nat.succ_le_of_lt j.isLt) Y
    have hYj : IsProbDist Yj := isProbDist_projMarginal (Nat.le_of_lt j.isLt) hY
    have hYj1 : IsProbDist Yj1 := isProbDist_projMarginal (Nat.succ_le_of_lt j.isLt) hY
    have hinc_eq : shannonEntropyFin Yj1 - shannonEntropyFin Yj =
        ∑ y₀ : ZMod (q ^ j.val), Yj y₀ * shannonEntropyFin (condDigitDist Y j y₀) := by
      have h1 := shannonEntropyFin_sub_projMarginal_succ hYj1
      have hproj_eq : projMarginal (Nat.le_succ j.val) Yj1 = Yj := by
        ext y₀; exact projMarginal_projMarginal (Nat.le_succ j.val) (Nat.succ_le_of_lt j.isLt) Y y₀
      have hcond_eq : ∀ y₀ : ZMod (q ^ j.val),
          condDigitDist Yj1 (Fin.last j.val) y₀ = condDigitDist Y j y₀ := by
        intro y₀; ext d
        unfold condDigitDist; dsimp only [Fin.val_last]
        rw [projMarginal_projMarginal, projMarginal_refl]
      rw [hproj_eq] at h1
      simp_rw [hcond_eq] at h1
      exact h1
    have hdef_ge : δ ≤ ∑ y₀ : ZMod (q ^ j.val),
        Yj y₀ * (Real.log (q : ℝ) - shannonEntropyFin (condDigitDist Y j y₀)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hYj.2, one_mul]
      linarith [hY_inc j, hinc_eq]
    have hsplit : ∑ y₀ : ZMod (q ^ j.val),
        Yj y₀ * (Real.log (q : ℝ) - shannonEntropyFin (condDigitDist Y j y₀)) =
        (∑ y₀ ∈ G j, Yj y₀ * (Real.log (q : ℝ) - shannonEntropyFin (condDigitDist Y j y₀))) +
        (∑ y₀ ∈ Finset.univ \ G j, Yj y₀ * (Real.log (q : ℝ) - shannonEntropyFin (condDigitDist Y j y₀))) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ (G j))]
    have hpart1 : ∑ y₀ ∈ G j, Yj y₀ * (Real.log (q : ℝ) - shannonEntropyFin (condDigitDist Y j y₀)) ≤
        (∑ y₀ ∈ G j, Yj y₀) * Real.log (q : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y₀ _ => mul_le_mul_of_nonneg_left ?_ (hYj.1 y₀)
      have hnn := shannonEntropyFin_nonneg (isProbDist_condDigitDist hY j y₀).1 (isProbDist_condDigitDist hY j y₀).2
      linarith
    have hpart2 : ∑ y₀ ∈ Finset.univ \ G j, Yj y₀ * (Real.log (q : ℝ) - shannonEntropyFin (condDigitDist Y j y₀)) ≤
        δ / 2 := by
      calc
        ∑ y₀ ∈ Finset.univ \ G j, Yj y₀ * (Real.log (q : ℝ) - shannonEntropyFin (condDigitDist Y j y₀))
          ≤ ∑ y₀ ∈ Finset.univ \ G j, Yj y₀ * (δ / 2) := by
              refine Finset.sum_le_sum fun y₀ hy₀ => mul_le_mul_of_nonneg_left ?_ (hYj.1 y₀)
              have hnot : y₀ ∉ G j := (Finset.mem_sdiff.mp hy₀).2
              have hgt : Real.log (q : ℝ) - δ / 2 < shannonEntropyFin (condDigitDist Y j y₀) := by
                by_contra hle; push Not at hle
                exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hle⟩)
              linarith
        _ = (∑ y₀ ∈ Finset.univ \ G j, Yj y₀) * (δ / 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (δ / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (half_pos hδ).le
              rw [← hYj.2]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hYj.1 _
        _ = δ / 2 := one_mul _
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Step 2: Markov lower bound on `∑_j X_j(B j) ≥ (c / (2 log q)) * n`.
  have hB_ge : (c / (2 * Real.log (q : ℝ))) * (n : ℝ) ≤
      ∑ j : Fin n, ∑ x₀ ∈ B j, projMarginal (Nat.le_of_lt j.isLt) X x₀ := by
    have hX_chain := shannonEntropyFin_eq_sum_condDigitDist n hX
    have hj_le : ∀ j : Fin n,
        ∑ x₀ : ZMod (q ^ j.val), projMarginal (Nat.le_of_lt j.isLt) X x₀ *
          shannonEntropyFin (condDigitDist X j x₀) ≤
        (∑ x₀ ∈ B j, projMarginal (Nat.le_of_lt j.isLt) X x₀) * Real.log (q : ℝ) + c / 2 := by
      intro j
      have : NeZero (q ^ j.val) := ⟨pow_ne_zero _ hq.ne_zero⟩
      set Xj := projMarginal (Nat.le_of_lt j.isLt) X
      have hXj : IsProbDist Xj := isProbDist_projMarginal (Nat.le_of_lt j.isLt) hX
      have hsplit : ∑ x₀ : ZMod (q ^ j.val), Xj x₀ * shannonEntropyFin (condDigitDist X j x₀) =
          (∑ x₀ ∈ B j, Xj x₀ * shannonEntropyFin (condDigitDist X j x₀)) +
          (∑ x₀ ∈ Finset.univ \ B j, Xj x₀ * shannonEntropyFin (condDigitDist X j x₀)) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ (B j))]
      have hp1 : ∑ x₀ ∈ B j, Xj x₀ * shannonEntropyFin (condDigitDist X j x₀) ≤
          (∑ x₀ ∈ B j, Xj x₀) * Real.log (q : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun x₀ _ => mul_le_mul_of_nonneg_left ?_ (hXj.1 x₀)
        have hle := shannonEntropyFin_le_log_card (isProbDist_condDigitDist hX j x₀).1
          (isProbDist_condDigitDist hX j x₀).2
        simpa [ZMod.card] using hle
      have hp2 : ∑ x₀ ∈ Finset.univ \ B j, Xj x₀ * shannonEntropyFin (condDigitDist X j x₀) ≤ c / 2 := by
        calc
          ∑ x₀ ∈ Finset.univ \ B j, Xj x₀ * shannonEntropyFin (condDigitDist X j x₀)
            ≤ ∑ x₀ ∈ Finset.univ \ B j, Xj x₀ * (c / 2) := by
                refine Finset.sum_le_sum fun x₀ hx₀ => mul_le_mul_of_nonneg_left ?_ (hXj.1 x₀)
                have hnot : x₀ ∉ B j := (Finset.mem_sdiff.mp hx₀).2
                have hlt : shannonEntropyFin (condDigitDist X j x₀) < c / 2 := by
                  by_contra hge; push Not at hge
                  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hge⟩)
                exact hlt.le
          _ = (∑ x₀ ∈ Finset.univ \ B j, Xj x₀) * (c / 2) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (c / 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (half_pos hc).le
                rw [← hXj.2]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hXj.1 _
          _ = c / 2 := one_mul _
      linarith
    have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ => hj_le j
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_le
    have h2 : c / 2 * (n : ℝ) ≤
        (∑ j : Fin n, ∑ x₀ ∈ B j, projMarginal (Nat.le_of_lt j.isLt) X x₀) * Real.log (q : ℝ) := by
      linarith
    have h3 := (div_le_iff₀ hlogq_pos).mpr h2
    calc
      (c / (2 * Real.log (q : ℝ))) * (n : ℝ) = (c / 2 * (n : ℝ)) / Real.log (q : ℝ) := by ring
      _ ≤ _ := h3
  -- Step 3: Lower-bound each `j` summand in `hmulti` by `X_j(B j) * Y_j(G j) * η`.
  have hterm_ge : ∀ j : Fin n,
      (∑ x₀ ∈ B j, projMarginal (Nat.le_of_lt j.isLt) X x₀) *
        (∑ y₀ ∈ G j, projMarginal (Nat.le_of_lt j.isLt) Y y₀) * η ≤
      ∑ x₀ : ZMod (q ^ j.val), ∑ y₀ : ZMod (q ^ j.val),
        projMarginal (Nat.le_of_lt j.isLt) X x₀ * projMarginal (Nat.le_of_lt j.isLt) Y y₀ *
          (shannonEntropyFin (convZMod (condDigitDist Y j y₀) (condDigitDist X j x₀)) -
            shannonEntropyFin (condDigitDist Y j y₀)) := by
    intro j
    have : NeZero (q ^ j.val) := ⟨pow_ne_zero _ hq.ne_zero⟩
    set Xj := projMarginal (Nat.le_of_lt j.isLt) X
    set Yj := projMarginal (Nat.le_of_lt j.isLt) Y
    have hXj_nn : ∀ x₀, 0 ≤ Xj x₀ := (isProbDist_projMarginal (Nat.le_of_lt j.isLt) hX).1
    have hYj_nn : ∀ y₀, 0 ≤ Yj y₀ := (isProbDist_projMarginal (Nat.le_of_lt j.isLt) hY).1
    have hgap_nn : ∀ x₀ y₀, 0 ≤
        shannonEntropyFin (convZMod (condDigitDist Y j y₀) (condDigitDist X j x₀)) -
          shannonEntropyFin (condDigitDist Y j y₀) := fun x₀ y₀ =>
      sub_nonneg.mpr (shannonEntropyFin_convZMod_ge (isProbDist_condDigitDist hY j y₀)
        (isProbDist_condDigitDist hX j x₀))
    calc
      (∑ x₀ ∈ B j, Xj x₀) * (∑ y₀ ∈ G j, Yj y₀) * η
        = ∑ x₀ ∈ B j, ∑ y₀ ∈ G j, Xj x₀ * Yj y₀ * η := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₀ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ x₀ ∈ B j, ∑ y₀ ∈ G j,
            Xj x₀ * Yj y₀ *
              (shannonEntropyFin (convZMod (condDigitDist Y j y₀) (condDigitDist X j x₀)) -
                shannonEntropyFin (condDigitDist Y j y₀)) := by
            refine Finset.sum_le_sum fun x₀ hx₀ => Finset.sum_le_sum fun y₀ hy₀ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hXj_nn x₀) (hYj_nn y₀))
            have hB_mem : c / 2 ≤ shannonEntropyFin (condDigitDist X j x₀) := (Finset.mem_filter.mp hx₀).2
            have hG_mem : shannonEntropyFin (condDigitDist Y j y₀) ≤ Real.log (q : ℝ) - δ / 2 :=
              (Finset.mem_filter.mp hy₀).2
            have hg := hgap (condDigitDist Y j y₀) (condDigitDist X j x₀)
              (isProbDist_condDigitDist hY j y₀) (isProbDist_condDigitDist hX j x₀) hG_mem hB_mem
            linarith
      _ ≤ ∑ x₀ : ZMod (q ^ j.val), ∑ y₀ : ZMod (q ^ j.val),
            Xj x₀ * Yj y₀ *
              (shannonEntropyFin (convZMod (condDigitDist Y j y₀) (condDigitDist X j x₀)) -
                shannonEntropyFin (condDigitDist Y j y₀)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (B j))
              (fun x₀ _ _ => Finset.sum_nonneg fun y₀ _ =>
                mul_nonneg (mul_nonneg (hXj_nn x₀) (hYj_nn y₀)) (hgap_nn x₀ y₀)) |>.trans ?_
            refine Finset.sum_le_sum fun x₀ _ => ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (G j))
              (fun y₀ _ _ => mul_nonneg (mul_nonneg (hXj_nn x₀) (hYj_nn y₀)) (hgap_nn x₀ y₀))
  -- Step 4: Combine Steps 1, 2, 3!
  calc
    c' * (n : ℝ)
      = ((c / (2 * Real.log (q : ℝ))) * (n : ℝ)) * (δ / (2 * Real.log (q : ℝ)) * η) := by
          dsimp only [c']; ring
    _ ≤ (∑ j : Fin n, ∑ x₀ ∈ B j, projMarginal (Nat.le_of_lt j.isLt) X x₀) *
          (δ / (2 * Real.log (q : ℝ)) * η) :=
          mul_le_mul_of_nonneg_right hB_ge (by positivity)
    _ = ∑ j : Fin n, (∑ x₀ ∈ B j, projMarginal (Nat.le_of_lt j.isLt) X x₀) *
          (δ / (2 * Real.log (q : ℝ))) * η := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j : Fin n, (∑ x₀ ∈ B j, projMarginal (Nat.le_of_lt j.isLt) X x₀) *
          (∑ y₀ ∈ G j, projMarginal (Nat.le_of_lt j.isLt) Y y₀) * η := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hB_nn : 0 ≤ ∑ x₀ ∈ B j, projMarginal (Nat.le_of_lt j.isLt) X x₀ :=
            Finset.sum_nonneg fun x₀ _ => (isProbDist_projMarginal (Nat.le_of_lt j.isLt) hX).1 x₀
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG_ge j) hB_nn) hη_pos.le
    _ ≤ ∑ j : Fin n, ∑ x₀ : ZMod (q ^ j.val), ∑ y₀ : ZMod (q ^ j.val),
          projMarginal (Nat.le_of_lt j.isLt) X x₀ * projMarginal (Nat.le_of_lt j.isLt) Y y₀ *
            (shannonEntropyFin (convZMod (condDigitDist Y j y₀) (condDigitDist X j x₀)) -
              shannonEntropyFin (condDigitDist Y j y₀)) :=
          Finset.sum_le_sum fun j _ => hterm_ge j
    _ ≤ shannonEntropyFin (convZMod X Y) - shannonEntropyFin Y := hmulti

/-! ## Section 3 — Pillar 2C: Fixed-Sum Disintegration Bridge, Master Theorems & Corollaries -/

/-- Exact pushforward distribution `ν_S` of uniform words `u ∈ fixedSumWords L S` under
`syrWordOffset q k L : (Fin L → ℕ) → ZMod (q ^ (k + L))`. -/
def fixedSumOffsetDist (q k L S : ℕ) (b : ZMod (q ^ (k + L))) : ℝ :=
  (((fixedSumWords L S).filter (fun u => syrWordOffset q k L u = b)).card : ℝ) /
    ((fixedSumWords L S).card : ℝ)

/-- Low-`L` marginal `R_S` of `fixedSumOffsetDist q k L S` on `ZMod (q ^ L)`. -/
def fixedSumLowMarg (q k L S : ℕ) [NeZero q] (r : ZMod (q ^ L)) : ℝ :=
  ∑ c : ZMod (q ^ k), fixedSumOffsetDist q k L S (combineDigits q k L r c)

/-- Rescaled conditional distribution `μ̃_{S, r}` of `2^{S + L} * highCarry(B_L(u))` on `ZMod (q ^ k)`
conditioned on `projZMod(B_L(u)) = r` (defaulting to uniform when `R_S r = 0`). -/
def fixedSumHighCond {q : ℕ} [NeZero q] (hq : Odd q) (k L S : ℕ)
    (r : ZMod (q ^ L)) (x : ZMod (q ^ k)) : ℝ :=
  let m := fixedSumLowMarg q k L S r
  if m = 0 then ((q : ℝ) ^ k)⁻¹
  else fixedSumOffsetDist q k L S
    (combineDigits q k L r (((inv2UnitPow hq k ^ (S + L) : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x)) / m

lemma card_fixedSumWords_pos {L : ℕ} (hL : 1 ≤ L) (S : ℕ) :
    0 < (fixedSumWords L S).card := by
  rw [card_fixedSumWords L hL S]
  exact Nat.choose_pos (by omega)

lemma isProbDist_fixedSumOffsetDist {q k L S : ℕ} [NeZero q] (hL : 1 ≤ L) :
    IsProbDist (fixedSumOffsetDist q k L S) := by
  have hcard_pos : (0 : ℝ) < ((fixedSumWords L S).card : ℝ) :=
    Nat.cast_pos.mpr (card_fixedSumWords_pos hL S)
  refine ⟨fun b => by unfold fixedSumOffsetDist; positivity, ?_⟩
  unfold fixedSumOffsetDist
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have hpart := Finset.sum_card_fiberwise_eq_card_filter (s := fixedSumWords L S)
    (t := (Finset.univ : Finset (ZMod (q ^ (k + L))))) (g := syrWordOffset q k L)
  simp only [Finset.mem_univ, Finset.filter_true] at hpart
  rw [hpart, div_self hcard_pos.ne']

lemma isProbDist_fixedSumLowMarg {q k L S : ℕ} [NeZero q] (hL : 1 ≤ L) :
    IsProbDist (fixedSumLowMarg q k L S) := by
  have hν := isProbDist_fixedSumOffsetDist (q := q) (k := k) (S := S) hL
  refine ⟨fun r => Finset.sum_nonneg fun c _ => hν.1 _, ?_⟩
  unfold fixedSumLowMarg
  rw [← Fintype.sum_prod_type',
    Fintype.sum_equiv (digitSplitEquiv (NeZero.pos q) k L)
      (fun p => fixedSumOffsetDist q k L S (combineDigits q k L p.1 p.2))
      (fixedSumOffsetDist q k L S) (fun _ => rfl)]
  exact hν.2

lemma isProbDist_fixedSumHighCond {q : ℕ} [NeZero q] (hq : Odd q) {k L S : ℕ} (hL : 1 ≤ L)
    (r : ZMod (q ^ L)) :
    IsProbDist (fixedSumHighCond hq k L S r) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hq_pos k
  have hν := isProbDist_fixedSumOffsetDist (q := q) (k := k) (S := S) hL
  have hR := isProbDist_fixedSumLowMarg (q := q) (k := k) (S := S) hL
  unfold fixedSumHighCond
  dsimp only
  split_ifs with hm0
  · refine ⟨fun _ => inv_nonneg.mpr hqk_pos.le, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
      mul_inv_cancel₀ hqk_pos.ne']
  · refine ⟨fun x => div_nonneg (hν.1 _) (hR.1 r), ?_⟩
    rw [← Finset.sum_div]
    set γ : (ZMod (q ^ k))ˣ := inv2UnitPow hq k ^ (S + L)
    have hbij : Function.Bijective (fun x : ZMod (q ^ k) => ((γ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x) :=
      ⟨fun x₁ x₂ h => by
        have h' := congrArg (((γ⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * ·) h
        dsimp only at h'
        rwa [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, one_mul] at h',
       fun c => ⟨((γ⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * c, by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩⟩
    rw [Fintype.sum_bijective _ hbij _ (fun c => fixedSumOffsetDist q k L S (combineDigits q k L r c))
      (fun _ => rfl)]
    exact div_self hm0

/-- Exact entropy of `fixedSumOffsetDist` under `ESC` (`2^(S + L) ≤ q^k`):
`H(ν_S) = log (choose (S + L - 1) (L - 1))`. -/
lemma shannonEntropyFin_fixedSumOffsetDist_of_le {q : ℕ} [NeZero q] (hq : Odd q)
    {k L S : ℕ} (hL : 1 ≤ L) (hk : 2 ^ (S + L) ≤ q ^ k) :
    shannonEntropyFin (fixedSumOffsetDist q k L S) =
      Real.log (Nat.choose (S + L - 1) (L - 1) : ℝ) := by
  set N : ℕ := (fixedSumWords L S).card
  have hN_eq : N = Nat.choose (S + L - 1) (L - 1) := card_fixedSumWords L hL S
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (card_fixedSumWords_pos hL S)
  let img : Finset (ZMod (q ^ (k + L))) := (fixedSumWords L S).image (syrWordOffset q k L)
  have hinj : Set.InjOn (syrWordOffset q k L) (fixedSumWords L S : Set (Fin L → ℕ)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    exact syrWordOffset_injective_of_le hq (NeZero.pos q) hk
      ((mem_fixedSumWords L S u₁).mp hu₁) ((mem_fixedSumWords L S u₂).mp hu₂) heq
  have himg_card : img.card = N := Finset.card_image_of_injOn hinj
  have hval : ∀ b : ZMod (q ^ (k + L)),
      fixedSumOffsetDist q k L S b = if b ∈ img then ((N : ℝ))⁻¹ else 0 := by
    intro b
    unfold fixedSumOffsetDist
    by_cases hb : b ∈ img
    · rw [ite_eq_left_iff.mpr (fun h => absurd hb h)]
      rcases Finset.mem_image.mp hb with ⟨u₀, hu₀, rfl⟩
      have hfilt : (fixedSumWords L S).filter (fun u => syrWordOffset q k L u = syrWordOffset q k L u₀) = {u₀} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hu, heq⟩ => hinj hu hu₀ heq, fun h => by subst h; exact ⟨hu₀, rfl⟩⟩
      rw [hfilt, Finset.card_singleton, Nat.cast_one, one_div]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hb)]
      have hfilt : (fixedSumWords L S).filter (fun u => syrWordOffset q k L u = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u hu heq
        exact hb (Finset.mem_image.mpr ⟨u, hu, heq⟩)
      rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
  unfold shannonEntropyFin
  simp_rw [hval]
  have hsum : ∑ b : ZMod (q ^ (k + L)),
      (if b ∈ img then (N : ℝ)⁻¹ else 0) * Real.log (if b ∈ img then (N : ℝ)⁻¹ else 0) =
      ∑ _b ∈ img, ((N : ℝ)⁻¹ * Real.log ((N : ℝ)⁻¹)) := by
    rw [← Finset.sum_subset (Finset.subset_univ img) (fun b _ hb => by simp [hb])]
    refine Finset.sum_congr rfl fun b hb => by simp [hb]
  rw [hsum, Finset.sum_const, himg_card, nsmul_eq_mul, Real.log_inv, mul_neg, mul_neg, neg_neg,
    ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul, hN_eq]

/-- Exact chain rule for `fixedSumOffsetDist` under `digitSplitEquiv`:
`H(ν_S) = H(R_S) + ∑ r, R_S(r) * H(μ̃_{S, r})`. -/
lemma shannonEntropyFin_fixedSumOffsetDist_chain {q : ℕ} [NeZero q] (hq : Odd q)
    {k L S : ℕ} (hL : 1 ≤ L) :
    shannonEntropyFin (fixedSumOffsetDist q k L S) =
      shannonEntropyFin (fixedSumLowMarg q k L S) +
        ∑ r : ZMod (q ^ L), fixedSumLowMarg q k L S r *
          shannonEntropyFin (fixedSumHighCond hq k L S r) := by
  have hν := isProbDist_fixedSumOffsetDist (q := q) (k := k) (S := S) hL
  set γ : (ZMod (q ^ k))ˣ := inv2UnitPow hq k ^ (S + L)
  have hbij : Function.Bijective (fun x : ZMod (q ^ k) => ((γ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x) :=
    ⟨fun x₁ x₂ h => by
      have h' := congrArg (((γ⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * ·) h
      dsimp only at h'
      rwa [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, one_mul] at h',
     fun c => ⟨((γ⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * c, by
      dsimp only
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩⟩
  unfold shannonEntropyFin
  rw [← Fintype.sum_equiv (digitSplitEquiv (NeZero.pos q) k L) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hfiber : ∀ r : ZMod (q ^ L),
      -(∑ c : ZMod (q ^ k),
          fixedSumOffsetDist q k L S (combineDigits q k L r c) *
            Real.log (fixedSumOffsetDist q k L S (combineDigits q k L r c))) =
      -(fixedSumLowMarg q k L S r * Real.log (fixedSumLowMarg q k L S r)) +
        fixedSumLowMarg q k L S r *
          -(∑ x : ZMod (q ^ k), fixedSumHighCond hq k L S r x * Real.log (fixedSumHighCond hq k L S r x)) := by
    intro r
    by_cases hr0 : fixedSumLowMarg q k L S r = 0
    · have hall : ∀ c : ZMod (q ^ k), fixedSumOffsetDist q k L S (combineDigits q k L r c) = 0 := fun c =>
        (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => hν.1 _).mp hr0 c (Finset.mem_univ c)
      simp [hr0, hall]
    · have hcond : ∀ x : ZMod (q ^ k),
          fixedSumHighCond hq k L S r x =
            fixedSumOffsetDist q k L S (combineDigits q k L r (((γ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x)) /
              fixedSumLowMarg q k L S r := by
        intro x; unfold fixedSumHighCond; dsimp only
        rw [ite_eq_right_iff.mpr (fun h => absurd h hr0)]
      simp_rw [hcond]
      rw [Fintype.sum_bijective _ hbij _
        (fun c => (fixedSumOffsetDist q k L S (combineDigits q k L r c) / fixedSumLowMarg q k L S r) *
          Real.log (fixedSumOffsetDist q k L S (combineDigits q k L r c) / fixedSumLowMarg q k L S r))
        (fun _ => rfl)]
      have hrew : ∀ c : ZMod (q ^ k),
          fixedSumOffsetDist q k L S (combineDigits q k L r c) *
            Real.log (fixedSumOffsetDist q k L S (combineDigits q k L r c)) =
          fixedSumOffsetDist q k L S (combineDigits q k L r c) * Real.log (fixedSumLowMarg q k L S r) +
            fixedSumLowMarg q k L S r *
              ((fixedSumOffsetDist q k L S (combineDigits q k L r c) / fixedSumLowMarg q k L S r) *
                Real.log (fixedSumOffsetDist q k L S (combineDigits q k L r c) / fixedSumLowMarg q k L S r)) := by
        intro c
        by_cases hc0 : fixedSumOffsetDist q k L S (combineDigits q k L r c) = 0
        · simp [hc0]
        · rw [Real.log_div hc0 hr0]; field_simp [hr0]; ring
      have hsum_r : ∑ c : ZMod (q ^ k), fixedSumOffsetDist q k L S (combineDigits q k L r c) =
          fixedSumLowMarg q k L S r := rfl
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_r, ← Finset.mul_sum]
      ring
  have hlhs : -(∑ r : ZMod (q ^ L), ∑ c : ZMod (q ^ k),
      fixedSumOffsetDist q k L S (combineDigits q k L r c) *
        Real.log (fixedSumOffsetDist q k L S (combineDigits q k L r c))) =
      ∑ r : ZMod (q ^ L), -(∑ c : ZMod (q ^ k),
        fixedSumOffsetDist q k L S (combineDigits q k L r c) *
          Real.log (fixedSumOffsetDist q k L S (combineDigits q k L r c))) := by
    rw [Finset.sum_neg_distrib]
  change -(∑ r : ZMod (q ^ L), ∑ c : ZMod (q ^ k),
      fixedSumOffsetDist q k L S (combineDigits q k L r c) *
        Real.log (fixedSumOffsetDist q k L S (combineDigits q k L r c))) = _
  rw [hlhs]
  trans ∑ r : ZMod (q ^ L),
      (-(fixedSumLowMarg q k L S r * Real.log (fixedSumLowMarg q k L S r)) +
        fixedSumLowMarg q k L S r *
          -(∑ x : ZMod (q ^ k), fixedSumHighCond hq k L S r x * Real.log (fixedSumHighCond hq k L S r x)))
  · exact Finset.sum_congr rfl fun r _ => hfiber r
  · rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-- **Finite Fixed-Sum Disintegration Bridge (`fixedSum_disintegration_entropy_ge`):**
For every odd `q ≥ 3`, `ρ ∈ (0, 1)`, `k : ℕ`, `L ≥ 1`, and cutoff `S_max : ℕ`:
1. `H(π_L) + H(π_k) - log (S_max + 2) + ∑_{S ≤ S_max} P_L(S) ∑_r R_S(r) (H(μ̃_{S,r} ⋆ π_k) - H(π_k)) ≤ H(π_{k+L})`;
2. `∑_{S ≤ S_max} P_L(S) * H(R_S) ≤ H(π_L)`. -/
theorem fixedSum_disintegration_entropy_ge {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) {L : ℕ} (hL : 1 ≤ L) (S_max : ℕ) :
    shannonEntropyFin (piFinTilted q ρ L) + shannonEntropyFin (piFinTilted q ρ k) -
      Real.log ((S_max + 2 : ℕ) : ℝ) +
      ∑ S : Fin (S_max + 1), negBinPMF L ρ S.val *
        ∑ r : ZMod (q ^ L), fixedSumLowMarg q k L S.val r *
          (shannonEntropyFin (convZMod (fixedSumHighCond hq k L S.val r) (piFinTilted q ρ k)) -
            shannonEntropyFin (piFinTilted q ρ k)) ≤
      shannonEntropyFin (piFinTilted q ρ (k + L)) ∧
    ∑ S : Fin (S_max + 1), negBinPMF L ρ S.val * shannonEntropyFin (fixedSumLowMarg q k L S.val) ≤
      shannonEntropyFin (piFinTilted q ρ L) := by
  -- Finite bucket partition `ι := Option (Fin (S_max + 1))` of `wordLaw hq ρ k L`.
  let ι := Option (Fin (S_max + 1))
  let W : ι → ZMod (q ^ (k + L)) × (ZMod (q ^ k))ˣ → ℝ := fun t p =>
    match t with
    | some S => fixedSumWordLaw hq ρ k L S.val p
    | none => wordLaw hq ρ k L p - ∑ S : Fin (S_max + 1), fixedSumWordLaw hq ρ k L S.val p
  have hW_nn : ∀ t p, 0 ≤ W t p := by
    intro t p
    cases t with
    | some S => exact fixedSumWordLaw_nonneg hq hρ0 hρ1 k L S.val p
    | none =>
      dsimp only [W]
      have hhs := hasSum_fixedSumWordLaw hq hq3 hρ0 hρ1 k L p
      have hle := hhs.summable.sum_le_tsum (Finset.range (S_max + 1))
        (fun S _ => fixedSumWordLaw_nonneg hq hρ0 hρ1 k L S p)
      rw [hhs.tsum_eq, ← Fin.sum_univ_eq_sum_range (fun S => fixedSumWordLaw hq ρ k L S p)] at hle
      linarith
  have hW_sum : ∀ p, ∑ t : ι, W t p = wordLaw hq ρ k L p := by
    intro p
    rw [Fintype.sum_option]
    dsimp only [W]; ring
  let pT : ι → ℝ := fun t => ∑ p : ZMod (q ^ (k + L)) × (ZMod (q ^ k))ˣ, W t p
  have hpT_nn : ∀ t, 0 ≤ pT t := fun t => Finset.sum_nonneg fun p _ => hW_nn t p
  have hpT_some : ∀ S : Fin (S_max + 1), pT (some S) = negBinPMF L ρ S.val := fun S =>
    sum_fixedSumWordLaw hq ρ k L S.val
  have hpT_sum : ∑ t : ι, pT t = 1 := by
    dsimp only [pT]
    rw [Finset.sum_comm]
    simp_rw [hW_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (ZMod (q ^ (k + L)) × (ZMod (q ^ k))ˣ)))
      (t := (Finset.univ : Finset (ZMod (q ^ L))))
      (g := fun p => projZMod q (k + L) L (Nat.le_add_left L k) p.1)
      (f := wordLaw hq ρ k L) (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    simp_rw [sum_wordLaw_proj hq hq3 hρ0 hρ1 k L]
    exact sum_piFinTilted hq hq3 hρ0 hρ1 L
  -- Define unnormalized joint mass `J t y` and marginal `M t r` for each bucket `t`.
  let J : ι → ZMod (q ^ (k + L)) → ℝ := fun t y =>
    ∑ p ∈ Finset.univ.filter (fun p : ZMod (q ^ (k + L)) × (ZMod (q ^ k))ˣ =>
        projZMod q (k + L) L (Nat.le_add_left L k) p.1 = projZMod q (k + L) L (Nat.le_add_left L k) y),
      W t p * piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) *
        (highCarryMod q k L y - highCarryMod q k L p.1))
  let M : ι → ZMod (q ^ L) → ℝ := fun t r =>
    ∑ p ∈ Finset.univ.filter (fun p : ZMod (q ^ (k + L)) × (ZMod (q ^ k))ˣ =>
        projZMod q (k + L) L (Nat.le_add_left L k) p.1 = r), W t p
  have hJ_nn : ∀ t y, 0 ≤ J t y := fun t y =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hW_nn t p) (piFinTilted_nonneg _ _ _ _)
  have hM_nn : ∀ t r, 0 ≤ M t r := fun t r => Finset.sum_nonneg fun p _ => hW_nn t p
  have hJ_sum_v : ∀ t r, ∑ v : ZMod (q ^ k), J t (combineDigits q k L r v) = M t r := by
    intro t r
    dsimp only [J, M]
    simp_rw [projZMod_combineDigits (NeZero.pos q) k L r, highCarryMod_combineDigits (NeZero.pos q) k L r]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum]
    have hbij : Function.Bijective (fun v : ZMod (q ^ k) =>
        ((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k L p.1)) :=
      ⟨fun v₁ v₂ h => by
        have h' := congrArg (((p.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * ·) h
        dsimp only at h'
        rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, one_mul] at h'
        exact sub_left_inj.mp h',
       fun x => ⟨highCarryMod q k L p.1 + ((p.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x, by
        dsimp only
        have hs : highCarryMod q k L p.1 + ((p.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x -
            highCarryMod q k L p.1 = ((p.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x := by ring
        rw [hs, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]⟩⟩
    rw [Fintype.sum_bijective _ hbij _ (piFinTilted q ρ k) (fun _ => rfl),
      sum_piFinTilted hq hq3 hρ0 hρ1 k, mul_one]
  have hM_sum_r : ∀ t, ∑ r : ZMod (q ^ L), M t r = pT t := fun t => by
    dsimp only [M, pT]
    exact Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (f := W t)
      (g := fun p : ZMod (q ^ (k + L)) × (ZMod (q ^ k))ˣ =>
        projZMod q (k + L) L (Nat.le_add_left L k) p.1) (fun _ _ => Finset.mem_univ _)
  have hJ_sum_y : ∀ t, ∑ y : ZMod (q ^ (k + L)), J t y = pT t := fun t => by
    rw [← Fintype.sum_equiv (digitSplitEquiv (NeZero.pos q) k L) _ _ (fun _ => rfl),
      Fintype.sum_prod_type]
    simp_rw [digitSplitEquiv, Equiv.coe_fn_mk, hJ_sum_v t]
    exact hM_sum_r t
  have hsum_J_t : ∀ y, ∑ t : ι, J t y = piFinTilted q ρ (k + L) y := by
    intro y
    set r := projZMod q (k + L) L (Nat.le_add_left L k) y
    set v := highCarryMod q k L y
    have hy : y = combineDigits q k L r v := (combineDigits_proj_highCarry (NeZero.pos q) k L y).symm
    conv_rhs => rw [hy, piFinTilted_add_eq_wordLaw_avg hq hq3 hρ0 hρ1 k L r v]
    dsimp only [J]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul, hW_sum p]
  have hsum_M_t : ∀ r, ∑ t : ι, M t r = piFinTilted q ρ L r := by
    intro r
    dsimp only [M]
    rw [Finset.sum_comm]
    simp_rw [hW_sum]
    exact sum_wordLaw_proj hq hq3 hρ0 hρ1 k L r
  -- Normalized conditional distributions `Q t` on `ZMod (q^(k+L))` and `R t` on `ZMod (q^L)`.
  let Q : ι → ZMod (q ^ (k + L)) → ℝ := fun t y =>
    if pT t = 0 then ((q : ℝ) ^ (k + L))⁻¹ else J t y / pT t
  let R : ι → ZMod (q ^ L) → ℝ := fun t r =>
    if pT t = 0 then ((q : ℝ) ^ L)⁻¹ else M t r / pT t
  have hQ_prob : ∀ t, IsProbDist (Q t) := by
    intro t; dsimp only [Q]; split_ifs with h0
    · refine ⟨fun _ => by positivity, ?_⟩
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
        mul_inv_cancel₀ (by positivity)]
    · refine ⟨fun y => div_nonneg (hJ_nn t y) (hpT_nn t), ?_⟩
      rw [← Finset.sum_div, hJ_sum_y t, div_self h0]
  have hR_prob : ∀ t, IsProbDist (R t) := by
    intro t; dsimp only [R]; split_ifs with h0
    · refine ⟨fun _ => by positivity, ?_⟩
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
        mul_inv_cancel₀ (by positivity)]
    · refine ⟨fun r => div_nonneg (hM_nn t r) (hpT_nn t), ?_⟩
      rw [← Finset.sum_div, hM_sum_r t, div_self h0]
  have hmix_Q : (fun y => ∑ t : ι, pT t * Q t y) = piFinTilted q ρ (k + L) := by
    ext y; rw [← hsum_J_t y]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [Q]; split_ifs with h0
    · have hJ0 : J t y = 0 := by
        have hle : J t y ≤ pT t := by
          rw [← hJ_sum_y t]
          exact Finset.single_le_sum (f := J t) (fun _ _ => hJ_nn t _) (Finset.mem_univ y)
        exact le_antisymm (hle.trans h0.le) (hJ_nn t y)
      rw [h0, zero_mul, hJ0]
    · exact mul_div_cancel₀ _ h0
  have hmix_R : (fun r => ∑ t : ι, pT t * R t r) = piFinTilted q ρ L := by
    ext r; rw [← hsum_M_t r]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [R]; split_ifs with h0
    · have hM0 : M t r = 0 := by
        have hle : M t r ≤ pT t := by
          rw [← hM_sum_r t]
          exact Finset.single_le_sum (f := M t) (fun _ _ => hM_nn t _) (Finset.mem_univ r)
        exact le_antisymm (hle.trans h0.le) (hM_nn t r)
      rw [h0, zero_mul, hM0]
    · exact mul_div_cancel₀ _ h0
  -- Identify `R (some S)` with `fixedSumLowMarg q k L S.val`.
  have hM_some : ∀ (S : Fin (S_max + 1)) (r : ZMod (q ^ L)),
      M (some S) r = negBinPMF L ρ S.val * fixedSumLowMarg q k L S.val r := by
    intro S r
    dsimp only [M, W]; unfold fixedSumLowMarg fixedSumOffsetDist negBinPMF
    have hcard_pos : (0 : ℝ) < ((fixedSumWords L S.val).card : ℝ) :=
      Nat.cast_pos.mpr (card_fixedSumWords_pos hL S.val)
    rw [Finset.mul_sum]
    -- Reindex `p` with `proj p.1 = r` by `c = highCarryMod p.1` and `γ = p.2`.
    let F : Finset (ZMod (q ^ (k + L)) × (ZMod (q ^ k))ˣ) :=
      Finset.univ.filter fun p => projZMod q (k + L) L (Nat.le_add_left L k) p.1 = r
    have hbij : ∑ p ∈ F, fixedSumWordLaw hq ρ k L S.val p =
        ∑ c : ZMod (q ^ k), ∑ γ : (ZMod (q ^ k))ˣ,
          fixedSumWordLaw hq ρ k L S.val (combineDigits q k L r c, γ) := by
      rw [← Fintype.sum_prod_type']
      symm
      refine Finset.sum_nbij (fun q' : ZMod (q ^ k) × (ZMod (q ^ k))ˣ => (combineDigits q k L r q'.1, q'.2))
        ?_ ?_ ?_ ?_
      · intro q' _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, projZMod_combineDigits (NeZero.pos q) k L r q'.1⟩
      · intro q₁ _ q₂ _ h
        have h1 := congrArg (fun p => highCarryMod q k L p.1) h
        rw [highCarryMod_combineDigits (NeZero.pos q), highCarryMod_combineDigits (NeZero.pos q)] at h1
        exact Prod.ext h1 (by simpa using congrArg Prod.snd h)
      · intro p hp
        have hpr : projZMod q (k + L) L (Nat.le_add_left L k) p.1 = r := (Finset.mem_filter.mp hp).2
        refine ⟨(highCarryMod q k L p.1, p.2), Finset.mem_univ _, Prod.ext ?_ rfl⟩
        rw [← hpr]; exact combineDigits_proj_highCarry (NeZero.pos q) k L p.1
      · intro _ _; rfl
    rw [hbij]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold fixedSumWordLaw
    rw [Finset.sum_ite_eq' Finset.univ (inv2UnitPow hq k ^ (S.val + L))]
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [hcard_pos.ne']
  have hR_some : ∀ (S : Fin (S_max + 1)), R (some S) = fixedSumLowMarg q k L S.val := by
    intro S; ext r
    have hpos : 0 < negBinPMF L ρ S.val := by
      unfold negBinPMF
      have hcp : 0 < (fixedSumWords L S.val).card := card_fixedSumWords_pos hL S.val
      positivity
    dsimp only [R]
    rw [hpT_some S, ite_eq_right_iff.mpr (fun h => absurd h hpos.ne'), hM_some S r,
      mul_div_cancel_left₀ _ hpos.ne']
  -- Chain-rule entropy decomposition for `Q t`: `H(Q t) = H(R t) + ∑_r R t r * H(Q_t(· | r))`.
  have hQ_chain : ∀ t : ι, pT t ≠ 0 →
      shannonEntropyFin (Q t) = shannonEntropyFin (R t) +
        ∑ r : ZMod (q ^ L),
          if R t r = 0 then 0
          else R t r * shannonEntropyFin (fun v : ZMod (q ^ k) => Q t (combineDigits q k L r v) / R t r) := by
    intro t ht0
    unfold shannonEntropyFin
    rw [← Fintype.sum_equiv (digitSplitEquiv (NeZero.pos q) k L) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hfib : ∀ r : ZMod (q ^ L),
        -(∑ v : ZMod (q ^ k), Q t (combineDigits q k L r v) * Real.log (Q t (combineDigits q k L r v))) =
        -(R t r * Real.log (R t r)) +
          if R t r = 0 then 0
          else R t r * -(∑ v : ZMod (q ^ k), (Q t (combineDigits q k L r v) / R t r) *
            Real.log (Q t (combineDigits q k L r v) / R t r)) := by
      intro r
      have hsum_v : ∑ v : ZMod (q ^ k), Q t (combineDigits q k L r v) = R t r := by
        dsimp only [Q, R]
        simp_rw [ite_eq_right_iff.mpr (fun h => absurd h ht0)]
        rw [← Finset.sum_div, hJ_sum_v t r]
      by_cases hr0 : R t r = 0
      · have hall : ∀ v : ZMod (q ^ k), Q t (combineDigits q k L r v) = 0 := fun v =>
          (Finset.sum_eq_zero_iff_of_nonneg fun v' _ => (hQ_prob t).1 _).mp (hsum_v.trans hr0) v (Finset.mem_univ v)
        simp [hr0, hall]
      · simp only [hr0, ↓reduceIte]
        have hrew : ∀ v : ZMod (q ^ k),
            Q t (combineDigits q k L r v) * Real.log (Q t (combineDigits q k L r v)) =
            Q t (combineDigits q k L r v) * Real.log (R t r) +
              R t r * ((Q t (combineDigits q k L r v) / R t r) *
                Real.log (Q t (combineDigits q k L r v) / R t r)) := by
          intro v
          by_cases hv : Q t (combineDigits q k L r v) = 0
          · simp [hv]
          · rw [Real.log_div hv hr0]; field_simp [hr0]; ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_v, ← Finset.mul_sum]
        ring
    rw [← Finset.sum_neg_distrib]
    trans ∑ r : ZMod (q ^ L),
        (-(R t r * Real.log (R t r)) +
          if R t r = 0 then 0
          else R t r * -(∑ v : ZMod (q ^ k), (Q t (combineDigits q k L r v) / R t r) *
            Real.log (Q t (combineDigits q k L r v) / R t r)))
    · exact Finset.sum_congr rfl fun r _ => hfib r
    · rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  -- Lower bound for `t = none`: `H(Q none) ≥ H(R none) + H(π_k)` when `pT none ≠ 0`.
  have hQ_none_ge : pT none * (shannonEntropyFin (R none) + shannonEntropyFin (piFinTilted q ρ k)) ≤
      pT none * shannonEntropyFin (Q none) := by
    by_cases h0 : pT none = 0
    · simp [h0]
    · have hp_pos : 0 < pT none := lt_of_le_of_ne (hpT_nn none) (Ne.symm h0)
      refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
      rw [hQ_chain none h0]
      suffices h : shannonEntropyFin (piFinTilted q ρ k) ≤
          ∑ r : ZMod (q ^ L), if R none r = 0 then 0
            else R none r * shannonEntropyFin (fun v => Q none (combineDigits q k L r v) / R none r) by
        linarith
      have hfib_ge : ∀ r : ZMod (q ^ L),
          R none r * shannonEntropyFin (piFinTilted q ρ k) ≤
            if R none r = 0 then 0
            else R none r * shannonEntropyFin (fun v => Q none (combineDigits q k L r v) / R none r) := by
        intro r
        by_cases hr0 : R none r = 0
        · simp [hr0]
        · simp only [hr0, ↓reduceIte]
          have hr_pos : 0 < R none r := lt_of_le_of_ne ((hR_prob none).1 r) (Ne.symm hr0)
          refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
          have hMr_pos : 0 < M none r := by
            dsimp only [R] at hr_pos
            rw [ite_eq_right_iff.mpr (fun h => absurd h h0)] at hr_pos
            exact pos_of_mul_pos_left (by rwa [div_eq_mul_inv] at hr_pos) (inv_nonneg.mpr hp_pos.le)
          let F : Finset (ZMod (q ^ (k + L)) × (ZMod (q ^ k))ˣ) :=
            Finset.univ.filter fun p => projZMod q (k + L) L (Nat.le_add_left L k) p.1 = r
          let wF : {p // p ∈ F} → ℝ := fun p => W none p.1 / M none r
          let PF : {p // p ∈ F} → ZMod (q ^ k) → ℝ := fun p v =>
            piFinTilted q ρ k (((p.1.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k L p.1.1))
          have hbij_p : ∀ p : {p // p ∈ F}, Function.Bijective (fun v : ZMod (q ^ k) =>
              ((p.1.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * (v - highCarryMod q k L p.1.1)) := by
            intro p
            refine ⟨fun v₁ v₂ h => ?_, fun x => ⟨highCarryMod q k L p.1.1 + ((p.1.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x, ?_⟩⟩
            · have h' := congrArg (((p.1.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * ·) h
              dsimp only at h'
              rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, one_mul] at h'
              exact sub_left_inj.mp h'
            · dsimp only
              have hs : highCarryMod q k L p.1.1 + ((p.1.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x -
                  highCarryMod q k L p.1.1 = ((p.1.2 : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x := by ring
              rw [hs, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          have hsum_wF : ∑ p : {p // p ∈ F}, wF p = 1 := by
            dsimp only [wF]
            rw [← Finset.sum_div, Finset.univ_eq_attach, Finset.sum_attach F (fun p => W none p)]
            exact div_self hMr_pos.ne'
          have hcomb_eq : (fun v : ZMod (q ^ k) => ∑ p : {p // p ∈ F}, wF p * PF p v) =
              (fun v : ZMod (q ^ k) => Q none (combineDigits q k L r v) / R none r) := by
            ext v; dsimp only [wF, PF, Q, R]
            rw [ite_eq_right_iff.mpr (fun h => absurd h h0), ite_eq_right_iff.mpr (fun h => absurd h h0),
              div_div_div_cancel_right₀ h0]
            simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
            congr 1
            rw [Finset.univ_eq_attach, Finset.sum_attach F
              (fun p => W none p * piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) *
                (v - highCarryMod q k L p.1)))]
            dsimp only [J]
            simp_rw [projZMod_combineDigits (NeZero.pos q) k L r, highCarryMod_combineDigits (NeZero.pos q) k L r]
            rfl
          have hconv := shannonEntropyFin_convex_comb_ge (w := wF) (P := PF)
            (fun p => div_nonneg (hW_nn none p.1) hMr_pos.le)
            (fun _ _ => piFinTilted_nonneg _ _ _ _)
            (fun p => by
              dsimp only [PF]
              rw [Fintype.sum_bijective _ (hbij_p p) _ (piFinTilted q ρ k) (fun _ => rfl)]
              exact sum_piFinTilted hq hq3 hρ0 hρ1 k)
            hsum_wF
          rw [hcomb_eq] at hconv
          have hHP : ∀ p : {p // p ∈ F}, shannonEntropyFin (PF p) = shannonEntropyFin (piFinTilted q ρ k) := by
            intro p; unfold shannonEntropyFin; dsimp only [PF]; congr 1
            exact Fintype.sum_bijective _ (hbij_p p) _ (fun x => piFinTilted q ρ k x * Real.log (piFinTilted q ρ k x))
              (fun _ => rfl)
          simp_rw [hHP, ← Finset.sum_mul, hsum_wF, one_mul] at hconv
          exact hconv
      have hs := Finset.sum_le_sum (s := Finset.univ) fun r _ => hfib_ge r
      rwa [← Finset.sum_mul, (hR_prob none).2, one_mul] at hs
  -- Exact entropy formula for `t = some S`: `H(Q (some S)) = H(R_S) + ∑_r R_S(r) * H(μ̃_{S, r} ⋆ π_k)`.
  have hQ_some_eq : ∀ S : Fin (S_max + 1),
      shannonEntropyFin (Q (some S)) =
        shannonEntropyFin (fixedSumLowMarg q k L S.val) +
          ∑ r : ZMod (q ^ L), fixedSumLowMarg q k L S.val r *
            shannonEntropyFin (convZMod (fixedSumHighCond hq k L S.val r) (piFinTilted q ρ k)) := by
    intro S
    have hpos : 0 < negBinPMF L ρ S.val := by
      unfold negBinPMF
      have hcp : 0 < (fixedSumWords L S.val).card := card_fixedSumWords_pos hL S.val
      positivity
    have ht0 : pT (some S) ≠ 0 := by rw [hpT_some S]; exact hpos.ne'
    rw [hQ_chain (some S) ht0, hR_some S]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr0 : fixedSumLowMarg q k L S.val r = 0
    · simp [hr0]
    · simp only [hr0, ↓reduceIte]
      congr 1
      set γ : (ZMod (q ^ k))ˣ := inv2UnitPow hq k ^ (S.val + L)
      have hbij_γ : Function.Bijective (fun v' : ZMod (q ^ k) => ((γ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * v') :=
        ⟨fun a b h => by
          have h' := congrArg (((γ⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * ·) h
          dsimp only at h'
          rwa [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, one_mul] at h',
         fun v => ⟨((γ⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * v, by
          dsimp only
          rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩⟩
      -- Show `Q (some S) (combineDigits r (γ * v')) / R_S r = convZMod (piFinTilted k) (fixedSumHighCond S r) v'`.
      have hmatch : ∀ v' : ZMod (q ^ k),
          Q (some S) (combineDigits q k L r (((γ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * v')) /
              fixedSumLowMarg q k L S.val r =
            convZMod (piFinTilted q ρ k) (fixedSumHighCond hq k L S.val r) v' := by
        intro v'
        have hcard_pos : (0 : ℝ) < ((fixedSumWords L S.val).card : ℝ) :=
          Nat.cast_pos.mpr (card_fixedSumWords_pos hL S.val)
        dsimp only [Q]
        rw [ite_eq_right_iff.mpr (fun h => absurd h ht0), hpT_some S]
        -- Compute `J (some S) (combineDigits r (γ * v'))`.
        have hJ_val : J (some S) (combineDigits q k L r (((γ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * v')) =
            negBinPMF L ρ S.val *
              ∑ x : ZMod (q ^ k),
                fixedSumOffsetDist q k L S.val
                  (combineDigits q k L r (((γ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x)) *
                piFinTilted q ρ k (v' - x) := by
          dsimp only [J, W]
          simp_rw [projZMod_combineDigits (NeZero.pos q) k L r, highCarryMod_combineDigits (NeZero.pos q) k L r]
          let F : Finset (ZMod (q ^ (k + L)) × (ZMod (q ^ k))ˣ) :=
            Finset.univ.filter fun p => projZMod q (k + L) L (Nat.le_add_left L k) p.1 = r
          have hbij_F : ∑ p ∈ F, fixedSumWordLaw hq ρ k L S.val p *
                piFinTilted q ρ k (((p.2⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) *
                  (((γ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * v' - highCarryMod q k L p.1)) =
              ∑ c : ZMod (q ^ k), ∑ u : (ZMod (q ^ k))ˣ,
                fixedSumWordLaw hq ρ k L S.val (combineDigits q k L r c, u) *
                  piFinTilted q ρ k (((u⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) *
                    (((γ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * v' - c)) := by
            rw [← Fintype.sum_prod_type']
            symm
            refine Finset.sum_nbij (fun q' : ZMod (q ^ k) × (ZMod (q ^ k))ˣ => (combineDigits q k L r q'.1, q'.2))
              ?_ ?_ ?_ ?_
            · intro q' _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, projZMod_combineDigits (NeZero.pos q) k L r q'.1⟩
            · intro q₁ _ q₂ _ h
              have h1 := congrArg (fun p => highCarryMod q k L p.1) h
              rw [highCarryMod_combineDigits (NeZero.pos q), highCarryMod_combineDigits (NeZero.pos q)] at h1
              exact Prod.ext h1 (by simpa using congrArg Prod.snd h)
            · intro p hp
              have hpr : projZMod q (k + L) L (Nat.le_add_left L k) p.1 = r := (Finset.mem_filter.mp hp).2
              refine ⟨(highCarryMod q k L p.1, p.2), Finset.mem_univ _, Prod.ext ?_ rfl⟩
              rw [← hpr]; exact combineDigits_proj_highCarry (NeZero.pos q) k L p.1
            · intro q' _
              rw [highCarryMod_combineDigits (NeZero.pos q) k L r q'.1]
          rw [hbij_F]
          rw [← Fintype.sum_bijective _ hbij_γ _
            (fun c => ∑ u : (ZMod (q ^ k))ˣ,
              fixedSumWordLaw hq ρ k L S.val (combineDigits q k L r c, u) *
                piFinTilted q ρ k (((u⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) *
                  (((γ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * v' - c)))
            (fun _ => rfl)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          unfold fixedSumWordLaw
          simp_rw [ite_mul, zero_mul]
          rw [Finset.sum_ite_eq' Finset.univ γ]
          simp only [Finset.mem_univ, ↓reduceIte]
          have harg : ((γ⁻¹ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) *
              (((γ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * v' -
                ((γ : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) * x) = v' - x := by
            rw [← mul_sub, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          rw [harg]
          unfold negBinPMF fixedSumOffsetDist
          field_simp [hcard_pos.ne']
        rw [hJ_val, mul_div_cancel_left₀ _ hpos.ne', Finset.sum_div]
        unfold convZMod fixedSumHighCond
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only
        rw [ite_eq_right_iff.mpr (fun h => absurd h hr0)]
        ring
      have hH_eq : shannonEntropyFin (fun v : ZMod (q ^ k) =>
            Q (some S) (combineDigits q k L r v) / fixedSumLowMarg q k L S.val r) =
          shannonEntropyFin (convZMod (piFinTilted q ρ k) (fixedSumHighCond hq k L S.val r)) := by
        unfold shannonEntropyFin
        congr 1
        rw [← Fintype.sum_bijective _ hbij_γ _
          (fun v => (Q (some S) (combineDigits q k L r v) / fixedSumLowMarg q k L S.val r) *
            Real.log (Q (some S) (combineDigits q k L r v) / fixedSumLowMarg q k L S.val r))
          (fun _ => rfl)]
        exact Finset.sum_congr rfl fun v' _ => by rw [hmatch v']
      rw [hH_eq, convZMod_comm]
  -- Assemble BOTH bounds via `shannonEntropyFin_convex_comb_ge` and `shannonEntropyFin_convex_comb_le`!
  have hconv_Q := shannonEntropyFin_convex_comb_ge hpT_nn (fun t y => (hQ_prob t).1 y)
    (fun t => (hQ_prob t).2) hpT_sum
  rw [hmix_Q] at hconv_Q
  have hconv_R_lo := shannonEntropyFin_convex_comb_ge hpT_nn (fun t r => (hR_prob t).1 r)
    (fun t => (hR_prob t).2) hpT_sum
  rw [hmix_R] at hconv_R_lo
  have hconv_R_hi := shannonEntropyFin_convex_comb_le hpT_nn (fun t r => (hR_prob t).1 r)
    (fun t => (hR_prob t).2)
  rw [hmix_R] at hconv_R_hi
  have hpT_ent : shannonEntropyFin pT ≤ Real.log ((S_max + 2 : ℕ) : ℝ) := by
    have hle := shannonEntropyFin_le_log_card hpT_nn hpT_sum
    have hcard : Fintype.card ι = S_max + 2 := by
      dsimp only [ι]; rw [Fintype.card_option, Fintype.card_fin]
    rwa [hcard] at hle
  -- Part 2: `∑_{S : Fin (S_max + 1)} P_L(S) H(R_S) ≤ H(π_L)`.
  have hpart2 : ∑ S : Fin (S_max + 1), negBinPMF L ρ S.val * shannonEntropyFin (fixedSumLowMarg q k L S.val) ≤
      shannonEntropyFin (piFinTilted q ρ L) := by
    rw [Fintype.sum_option] at hconv_R_lo
    simp_rw [hpT_some, hR_some] at hconv_R_lo
    have hnone_nn : 0 ≤ pT none * shannonEntropyFin (R none) :=
      mul_nonneg (hpT_nn none) (shannonEntropyFin_nonneg (hR_prob none).1 (hR_prob none).2)
    linarith
  -- Part 1: expand `∑_t pT t * H(Q t)` using `hQ_none_ge` and `hQ_some_eq`.
  have hpart1 : shannonEntropyFin (piFinTilted q ρ L) + shannonEntropyFin (piFinTilted q ρ k) -
      Real.log ((S_max + 2 : ℕ) : ℝ) +
      ∑ S : Fin (S_max + 1), negBinPMF L ρ S.val *
        ∑ r : ZMod (q ^ L), fixedSumLowMarg q k L S.val r *
          (shannonEntropyFin (convZMod (fixedSumHighCond hq k L S.val r) (piFinTilted q ρ k)) -
            shannonEntropyFin (piFinTilted q ρ k)) ≤
      shannonEntropyFin (piFinTilted q ρ (k + L)) := by
    have hsum_R_ge : shannonEntropyFin (piFinTilted q ρ L) - Real.log ((S_max + 2 : ℕ) : ℝ) ≤
        ∑ t : ι, pT t * shannonEntropyFin (R t) := by linarith
    have hQ_expand : ∑ t : ι, pT t * shannonEntropyFin (R t) +
        shannonEntropyFin (piFinTilted q ρ k) +
        ∑ S : Fin (S_max + 1), negBinPMF L ρ S.val *
          ∑ r : ZMod (q ^ L), fixedSumLowMarg q k L S.val r *
            (shannonEntropyFin (convZMod (fixedSumHighCond hq k L S.val r) (piFinTilted q ρ k)) -
              shannonEntropyFin (piFinTilted q ρ k)) ≤
        ∑ t : ι, pT t * shannonEntropyFin (Q t) := by
      rw [Fintype.sum_option, Fintype.sum_option]
      have hsome_rew : ∀ S : Fin (S_max + 1),
          pT (some S) * shannonEntropyFin (Q (some S)) =
            pT (some S) * shannonEntropyFin (R (some S)) +
              pT (some S) * shannonEntropyFin (piFinTilted q ρ k) +
              negBinPMF L ρ S.val *
                ∑ r : ZMod (q ^ L), fixedSumLowMarg q k L S.val r *
                  (shannonEntropyFin (convZMod (fixedSumHighCond hq k L S.val r) (piFinTilted q ρ k)) -
                    shannonEntropyFin (piFinTilted q ρ k)) := by
        intro S
        rw [hQ_some_eq S, hpT_some S, hR_some S]
        have hRsum := (isProbDist_fixedSumLowMarg (q := q) (k := k) (S := S.val) hL).2
        have hsub : ∑ r : ZMod (q ^ L), fixedSumLowMarg q k L S.val r *
            (shannonEntropyFin (convZMod (fixedSumHighCond hq k L S.val r) (piFinTilted q ρ k)) -
              shannonEntropyFin (piFinTilted q ρ k)) =
            (∑ r : ZMod (q ^ L), fixedSumLowMarg q k L S.val r *
              shannonEntropyFin (convZMod (fixedSumHighCond hq k L S.val r) (piFinTilted q ρ k))) -
            shannonEntropyFin (piFinTilted q ρ k) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hRsum, one_mul]
        rw [hsub]; ring
      simp_rw [hsome_rew, Finset.sum_add_distrib]
      have hpT_split : pT none * shannonEntropyFin (piFinTilted q ρ k) +
          ∑ S : Fin (S_max + 1), pT (some S) * shannonEntropyFin (piFinTilted q ρ k) =
          shannonEntropyFin (piFinTilted q ρ k) := by
        rw [← Fintype.sum_option (fun t => pT t * shannonEntropyFin (piFinTilted q ρ k)),
          ← Finset.sum_mul, hpT_sum, one_mul]
      linarith [hQ_none_ge]
    linarith
  exact ⟨hpart1, hpart2⟩

/-- **Master Theorem 1 (`tendsto_inv_mul_ringKL_eq_max`):**
For every odd prime `q ≥ 3` and every geometric tilt `ρ ∈ (0, 1)`:
`lim_{n → ∞} ringKL q n ρ / n = max 0 (log q - geomEntropy ρ)`. -/
theorem tendsto_inv_mul_ringKL_eq_max {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (fun n : ℕ => ringKL q n ρ / (n : ℝ)) Filter.atTop
      (nhds (max 0 (Real.log (q : ℝ) - geomEntropy ρ))) := by
  have hodd : Odd q := prime_odd_of_three_le hq hq3
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨L_lim, hL0, hLq, hδ_ge, hδ_tend, hfek⟩ :=
    tendsto_ringKL_step_deficit_eq_fekete hodd hq3 hρ0 hρ1
  -- Lower bound `max 0 (log q - geomEntropy ρ) ≤ L_lim` from Pillar 1A.
  have hlow : max 0 (Real.log (q : ℝ) - geomEntropy ρ) ≤ L_lim :=
    ge_of_tendsto hfek (Filter.eventually_atTop.mpr ⟨1, fun n hn =>
      max_sub_geomEntropy_le_inv_mul_ringKL hodd hq3 hρ0 hρ1 hn⟩)
  -- Upper bound `L_lim ≤ max 0 (log q - geomEntropy ρ)` by contradiction via Pillars 1A, 1B, 2A, 2B!
  have hhigh : L_lim ≤ max 0 (Real.log (q : ℝ) - geomEntropy ρ) := by
    by_contra hlt
    push Not at hlt
    have hL_pos : 0 < L_lim := lt_of_le_of_lt (le_max_left _ _) hlt
    set h : ℝ := Real.log (q : ℝ) - L_lim
    have h_nn : 0 ≤ h := by dsimp only [h]; linarith
    set δ : ℝ := L_lim
    have hδ_pos : 0 < δ := hL_pos
    set γ : ℝ := geomEntropy ρ - h
    have hγ_pos : 0 < γ := by
      have h1 : Real.log (q : ℝ) - geomEntropy ρ < L_lim := lt_of_le_of_lt (le_max_right _ _) hlt
      dsimp only [γ, h]; linarith
    -- Every single-step entropy increment of `π` satisfies `ΔH_j ≤ log q - δ = h`.
    have hH_inc : ∀ j : ℕ,
        shannonEntropyFin (piFinTilted q ρ (j + 1)) - shannonEntropyFin (piFinTilted q ρ j) ≤
          Real.log (q : ℝ) - δ := by
      intro j
      have h1 := hδ_ge j
      rw [ringKL_eq_sub_shannonEntropy hodd hq3 hρ0 hρ1 (j + 1),
        ringKL_eq_sub_shannonEntropy hodd hq3 hρ0 hρ1 j] at h1
      push_cast at h1; linarith
    have hH_le_mul : ∀ n : ℕ, shannonEntropyFin (piFinTilted q ρ n) ≤ (n : ℝ) * h := by
      intro n
      have hkl_ge : (n : ℝ) * L_lim ≤ ringKL q n ρ := by
        rw [ringKL_eq_sum_step_deficit q hρ0 hρ1 n]
        calc
          (n : ℝ) * L_lim = ∑ _j ∈ Finset.range n, L_lim := by simp
          _ ≤ ∑ j ∈ Finset.range n, (ringKL q (j + 1) ρ - ringKL q j ρ) :=
              Finset.sum_le_sum fun j _ => hδ_ge j
      rw [ringKL_eq_sub_shannonEntropy hodd hq3 hρ0 hρ1 n] at hkl_ge
      dsimp only [h]; linarith
    -- Uniform binomial entropy rate within `γ / 4` on `|S - μ L| ≤ ε L`.
    set μ : ℝ := (1 - ρ) / ρ
    have hμ_pos : 0 < μ := div_pos (by linarith) hρ0
    obtain ⟨ε, L₁, hε_pos, hε1, _, hL₁_2, hbinom⟩ :=
      exists_binomial_entropy_rate_uniform hρ0 hρ1 (show 0 < γ / 4 by linarith)
    set C : ℕ := Nat.ceil (μ + 2)
    have hC_ge : μ + 2 ≤ (C : ℝ) := Nat.le_ceil (μ + 2)
    have hC_pos : 1 ≤ C := by
      have : (1 : ℝ) < (C : ℝ) := by linarith
      exact_mod_cast this.le
    have hC_r : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
    set c₀ : ℝ := γ / (4 * (C : ℝ))
    have hc₀_pos : 0 < c₀ := by positivity
    obtain ⟨c₁, hc₁_pos, hboost⟩ := multiscale_linear_entropy_boost hq hc₀_pos hδ_pos
    set p₀ : ℝ := γ / (4 * (C : ℝ) * Real.log (q : ℝ))
    have hp₀_pos : 0 < p₀ := by positivity
    -- Pick `L₂ ≥ L₁` so that Chebyshev typical probability `P(Typ_L) ≥ 1 - γ / (4 * geomEntropy ρ)`.
    have hHgeom_pos : 0 < geomEntropy ρ := geomEntropy_pos hρ0 hρ1
    obtain ⟨L₂, hL₂⟩ := exists_nat_gt (4 * geomEntropy ρ * (1 - ρ) / (ρ ^ 2 * ε ^ 2 * γ))
    -- Main asymptotic inequality for all `L ≥ max L₁ L₂` with `K = C * L` and `S_max = ⌊(μ + 1) * L⌋`.
    have hmain_ge : ∀ L : ℕ, max L₁ L₂ ≤ L →
        p₀ * c₁ * (C : ℝ) ≤
          shannonEntropyFin (piFinTilted q ρ (C * L + L)) / (L : ℝ) -
            shannonEntropyFin (piFinTilted q ρ L) / (L : ℝ) -
            shannonEntropyFin (piFinTilted q ρ (C * L)) / (L : ℝ) +
            Real.log (((C * L + 2 : ℕ) : ℝ)) / (L : ℝ) := by
      intro L hL_ge
      have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL_ge
      have hL2 : L₂ ≤ L := le_trans (le_max_right _ _) hL_ge
      have hL_pos_nat : 1 ≤ L := by omega
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      set K : ℕ := C * L
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      set S_max : ℕ := Nat.ceil ((μ + 1) * (L : ℝ))
      have hSmax_ge : (L : ℝ) * μ + ε * (L : ℝ) ≤ (S_max : ℝ) := by
        have h1 : (L : ℝ) * μ + ε * (L : ℝ) ≤ (μ + 1) * (L : ℝ) := by nlinarith
        exact h1.trans (Nat.le_ceil _)
      have hSmax_le : S_max ≤ C * L := by
        have h1 : (μ + 1) * (L : ℝ) ≤ (C * L : ℕ) := by
          push_cast; nlinarith
        exact Nat.ceil_le.mpr h1
      have : NeZero (q ^ L) := ⟨pow_ne_zero _ hq.ne_zero⟩
      have : NeZero (q ^ K) := ⟨pow_ne_zero _ hq.ne_zero⟩
      have : NeZero (q ^ (K + L)) := ⟨pow_ne_zero _ hq.ne_zero⟩
      obtain ⟨hdisint, hR_sum_le⟩ :=
        fixedSum_disintegration_entropy_ge hodd hq3 hρ0 hρ1 K hL_pos_nat S_max
      -- Typical set `typFin : Finset (Fin (S_max + 1))`.
      let typFin : Finset (Fin (S_max + 1)) :=
        Finset.univ.filter fun S : Fin (S_max + 1) => |(S.val : ℝ) - (L : ℝ) * μ| ≤ ε * (L : ℝ)
      let typNat : Finset ℕ :=
        (Finset.range (S_max + 1)).filter fun S : ℕ => |(S : ℝ) - (L : ℝ) * μ| ≤ ε * (L : ℝ)
      have htyp_prob_eq : ∑ S ∈ typFin, negBinPMF L ρ S.val = ∑ S ∈ typNat, negBinPMF L ρ S := by
        refine Finset.sum_nbij (fun S : Fin (S_max + 1) => S.val) ?_ ?_ ?_ ?_
        · intro S hS
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr S.isLt, (Finset.mem_filter.mp hS).2⟩
        · intro S₁ _ S₂ _ h; exact Fin.ext h
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSr, hSabs⟩
          exact ⟨⟨S, Finset.mem_range.mp hSr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSabs⟩, rfl⟩
        · intro _ _; rfl
      have htyp_prob_ge : 1 - γ / (4 * geomEntropy ρ) ≤ ∑ S ∈ typFin, negBinPMF L ρ S.val := by
        rw [htyp_prob_eq]
        have hcheb := negBinProb_typical_ge hρ0 hρ1 hε_pos hL_pos_nat hSmax_ge
        have hL_gt : 4 * geomEntropy ρ * (1 - ρ) / (ρ ^ 2 * ε ^ 2 * γ) < (L : ℝ) :=
          lt_of_lt_of_le hL₂ (by exact_mod_cast hL2)
        have htail_le : (1 - ρ) / (ρ ^ 2 * ε ^ 2 * (L : ℝ)) ≤ γ / (4 * geomEntropy ρ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 := (div_lt_iff₀ (by positivity)).mp hL_gt
          nlinarith
        linarith
      -- For every `S ∈ typFin`: `2^(S + L) ≤ q^K` and `H(ν_S) ≥ (geomEntropy ρ - γ/4) * L`.
      have hν_ge : ∀ S ∈ typFin, (geomEntropy ρ - γ / 4) * (L : ℝ) ≤
          shannonEntropyFin (fixedSumOffsetDist q K L S.val) := by
        intro S hS
        have hSabs : |(S.val : ℝ) - (L : ℝ) * μ| ≤ ε * (L : ℝ) := (Finset.mem_filter.mp hS).2
        have hSL_le_K : S.val + L ≤ K := by
          have hS_le : (S.val : ℝ) ≤ (μ + 1) * (L : ℝ) := by
            have := (abs_le.mp hSabs).2; nlinarith
          have hSL_r : ((S.val + L : ℕ) : ℝ) ≤ (K : ℝ) := by
            dsimp only [K]; push_cast; nlinarith
          exact_mod_cast hSL_r
        have h2pow : 2 ^ (S.val + L) ≤ q ^ K := by
          calc
            2 ^ (S.val + L) ≤ q ^ (S.val + L) := Nat.pow_le_pow_left (by omega) _
            _ ≤ q ^ K := Nat.pow_le_pow_right (by omega) hSL_le_K
        rw [shannonEntropyFin_fixedSumOffsetDist_of_le hodd hL_pos_nat h2pow]
        have hb := hbinom L S.val hL1 hSabs
        have hlo := (abs_le.mp hb).1
        have := (le_div_iff₀ hL_pos).mp (show geomEntropy ρ - γ / 4 ≤
          Real.log (Nat.choose (S.val + L - 1) (L - 1) : ℝ) / (L : ℝ) by linarith)
        exact this
      -- Expected entropy of `μ̃_{S, r}` over `S ∈ typFin` is at least `(γ / 2) * L = (γ / (2 C)) * K`.
      have hexp_ge : (γ / (2 * (C : ℝ))) * (K : ℝ) ≤
          ∑ S ∈ typFin, negBinPMF L ρ S.val *
            ∑ r : ZMod (q ^ L), fixedSumLowMarg q K L S.val r *
              shannonEntropyFin (fixedSumHighCond hodd K L S.val r) := by
        have hchain_sum : ∑ S ∈ typFin, negBinPMF L ρ S.val *
            ∑ r : ZMod (q ^ L), fixedSumLowMarg q K L S.val r *
              shannonEntropyFin (fixedSumHighCond hodd K L S.val r) =
            (∑ S ∈ typFin, negBinPMF L ρ S.val * shannonEntropyFin (fixedSumOffsetDist q K L S.val)) -
            (∑ S ∈ typFin, negBinPMF L ρ S.val * shannonEntropyFin (fixedSumLowMarg q K L S.val)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [shannonEntropyFin_fixedSumOffsetDist_chain hodd (k := K) (S := S.val) hL_pos_nat]; ring
        have hR_typ_le : ∑ S ∈ typFin, negBinPMF L ρ S.val * shannonEntropyFin (fixedSumLowMarg q K L S.val) ≤
            (L : ℝ) * h := by
          have h1 : ∑ S ∈ typFin, negBinPMF L ρ S.val * shannonEntropyFin (fixedSumLowMarg q K L S.val) ≤
              ∑ S : Fin (S_max + 1), negBinPMF L ρ S.val * shannonEntropyFin (fixedSumLowMarg q K L S.val) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ typFin) fun S _ _ =>
              mul_nonneg (negBinPMF_nonneg L hρ0 hρ1 S.val)
                (shannonEntropyFin_nonneg (isProbDist_fixedSumLowMarg (q := q) (k := K) (S := S.val) hL_pos_nat).1
                  (isProbDist_fixedSumLowMarg (q := q) (k := K) (S := S.val) hL_pos_nat).2)
          exact (h1.trans hR_sum_le).trans (hH_le_mul L)
        have hν_sum_ge : (h + γ / 2) * (L : ℝ) ≤
            ∑ S ∈ typFin, negBinPMF L ρ S.val * shannonEntropyFin (fixedSumOffsetDist q K L S.val) := by
          have hcoeff : 0 ≤ geomEntropy ρ - γ / 4 := by dsimp only [γ]; linarith
          calc
            (h + γ / 2) * (L : ℝ)
              = (geomEntropy ρ - γ / 2) * (L : ℝ) := by dsimp only [γ]; ring
            _ ≤ (1 - γ / (4 * geomEntropy ρ)) * ((geomEntropy ρ - γ / 4) * (L : ℝ)) := by
                  have h1 : (1 - γ / (4 * geomEntropy ρ)) * (geomEntropy ρ - γ / 4) =
                      geomEntropy ρ - γ / 2 + γ ^ 2 / (16 * geomEntropy ρ) := by
                    field_simp [hHgeom_pos.ne']; ring
                  have h2 : 0 ≤ γ ^ 2 / (16 * geomEntropy ρ) := by positivity
                  nlinarith
            _ ≤ (∑ S ∈ typFin, negBinPMF L ρ S.val) * ((geomEntropy ρ - γ / 4) * (L : ℝ)) :=
                  mul_le_mul_of_nonneg_right htyp_prob_ge (mul_nonneg hcoeff hL_pos.le)
            _ = ∑ S ∈ typFin, negBinPMF L ρ S.val * ((geomEntropy ρ - γ / 4) * (L : ℝ)) :=
                  Finset.sum_mul _ _ _
            _ ≤ ∑ S ∈ typFin, negBinPMF L ρ S.val * shannonEntropyFin (fixedSumOffsetDist q K L S.val) :=
                  Finset.sum_le_sum fun S hS =>
                    mul_le_mul_of_nonneg_left (hν_ge S hS) (negBinPMF_nonneg L hρ0 hρ1 S.val)
        have hK_eq : (γ / (2 * (C : ℝ))) * (K : ℝ) = (γ / 2) * (L : ℝ) := by
          dsimp only [K]; push_cast; field_simp [hC_r.ne']
        linarith
      -- Markov on `(S, r)` with `S ∈ typFin` and `H(μ̃_{S, r}) ≥ c₀ * K`.
      let GoodR : Fin (S_max + 1) → Finset (ZMod (q ^ L)) := fun S =>
        Finset.univ.filter fun r => c₀ * (K : ℝ) ≤ shannonEntropyFin (fixedSumHighCond hodd K L S.val r)
      have hgood_prob : p₀ ≤
          ∑ S ∈ typFin, negBinPMF L ρ S.val * ∑ r ∈ GoodR S, fixedSumLowMarg q K L S.val r := by
        have hprob_le1 : ∑ S ∈ typFin, negBinPMF L ρ S.val ≤ 1 := by
          have hhs := hasSum_negBinPMF hodd hq3 hρ0 hρ1 L
          rw [htyp_prob_eq]
          exact (hhs.summable.sum_le_tsum typNat fun S _ => negBinPMF_nonneg L hρ0 hρ1 S).trans_eq hhs.tsum_eq
        have hupper_S : ∀ S ∈ typFin,
            ∑ r : ZMod (q ^ L), fixedSumLowMarg q K L S.val r *
              shannonEntropyFin (fixedSumHighCond hodd K L S.val r) ≤
            (∑ r ∈ GoodR S, fixedSumLowMarg q K L S.val r) * ((K : ℝ) * Real.log (q : ℝ)) +
              c₀ * (K : ℝ) := by
          intro S _
          have hR := isProbDist_fixedSumLowMarg (q := q) (k := K) (S := S.val) hL_pos_nat
          have hsplit : ∑ r : ZMod (q ^ L), fixedSumLowMarg q K L S.val r *
              shannonEntropyFin (fixedSumHighCond hodd K L S.val r) =
              (∑ r ∈ GoodR S, fixedSumLowMarg q K L S.val r *
                shannonEntropyFin (fixedSumHighCond hodd K L S.val r)) +
              (∑ r ∈ Finset.univ \ GoodR S, fixedSumLowMarg q K L S.val r *
                shannonEntropyFin (fixedSumHighCond hodd K L S.val r)) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ (GoodR S))]
          have hp1 : ∑ r ∈ GoodR S, fixedSumLowMarg q K L S.val r *
              shannonEntropyFin (fixedSumHighCond hodd K L S.val r) ≤
              (∑ r ∈ GoodR S, fixedSumLowMarg q K L S.val r) * ((K : ℝ) * Real.log (q : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hR.1 r)
            have hle := shannonEntropyFin_le_log_card
              (isProbDist_fixedSumHighCond (k := K) (S := S.val) hodd hL_pos_nat r).1
              (isProbDist_fixedSumHighCond (k := K) (S := S.val) hodd hL_pos_nat r).2
            rw [ZMod.card, Nat.cast_pow, Real.log_pow] at hle
            exact hle
          have hp2 : ∑ r ∈ Finset.univ \ GoodR S, fixedSumLowMarg q K L S.val r *
              shannonEntropyFin (fixedSumHighCond hodd K L S.val r) ≤ c₀ * (K : ℝ) := by
            calc
              ∑ r ∈ Finset.univ \ GoodR S, fixedSumLowMarg q K L S.val r *
                  shannonEntropyFin (fixedSumHighCond hodd K L S.val r)
                ≤ ∑ r ∈ Finset.univ \ GoodR S, fixedSumLowMarg q K L S.val r * (c₀ * (K : ℝ)) := by
                    refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (hR.1 r)
                    have hnot : r ∉ GoodR S := (Finset.mem_sdiff.mp hr).2
                    have hlt : shannonEntropyFin (fixedSumHighCond hodd K L S.val r) < c₀ * (K : ℝ) := by
                      by_contra hge; push Not at hge
                      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hge⟩)
                    exact hlt.le
              _ = (∑ r ∈ Finset.univ \ GoodR S, fixedSumLowMarg q K L S.val r) * (c₀ * (K : ℝ)) :=
                    (Finset.sum_mul _ _ _).symm
              _ ≤ 1 * (c₀ * (K : ℝ)) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    rw [← hR.2]
                    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hR.1 _
              _ = c₀ * (K : ℝ) := one_mul _
          linarith
        have hsum_up : ∑ S ∈ typFin, negBinPMF L ρ S.val *
            ∑ r : ZMod (q ^ L), fixedSumLowMarg q K L S.val r *
              shannonEntropyFin (fixedSumHighCond hodd K L S.val r) ≤
            (∑ S ∈ typFin, negBinPMF L ρ S.val * ∑ r ∈ GoodR S, fixedSumLowMarg q K L S.val r) *
              ((K : ℝ) * Real.log (q : ℝ)) + c₀ * (K : ℝ) := by
          calc
            ∑ S ∈ typFin, negBinPMF L ρ S.val *
                ∑ r : ZMod (q ^ L), fixedSumLowMarg q K L S.val r *
                  shannonEntropyFin (fixedSumHighCond hodd K L S.val r)
              ≤ ∑ S ∈ typFin, negBinPMF L ρ S.val *
                  ((∑ r ∈ GoodR S, fixedSumLowMarg q K L S.val r) * ((K : ℝ) * Real.log (q : ℝ)) +
                    c₀ * (K : ℝ)) :=
                  Finset.sum_le_sum fun S hS =>
                    mul_le_mul_of_nonneg_left (hupper_S S hS) (negBinPMF_nonneg L hρ0 hρ1 S.val)
            _ = (∑ S ∈ typFin, negBinPMF L ρ S.val * ∑ r ∈ GoodR S, fixedSumLowMarg q K L S.val r) *
                  ((K : ℝ) * Real.log (q : ℝ)) +
                (∑ S ∈ typFin, negBinPMF L ρ S.val) * (c₀ * (K : ℝ)) := by
                  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
                  congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => by ring
            _ ≤ (∑ S ∈ typFin, negBinPMF L ρ S.val * ∑ r ∈ GoodR S, fixedSumLowMarg q K L S.val r) *
                  ((K : ℝ) * Real.log (q : ℝ)) + 1 * (c₀ * (K : ℝ)) := by
                  gcongr
            _ = _ := by rw [one_mul]
        have hdiff : (γ / (4 * (C : ℝ))) * (K : ℝ) ≤
            (∑ S ∈ typFin, negBinPMF L ρ S.val * ∑ r ∈ GoodR S, fixedSumLowMarg q K L S.val r) *
              ((K : ℝ) * Real.log (q : ℝ)) := by
          dsimp only [c₀] at hsum_up
          have hhalf : γ / (2 * (C : ℝ)) * (K : ℝ) - γ / (4 * (C : ℝ)) * (K : ℝ) =
              γ / (4 * (C : ℝ)) * (K : ℝ) := by ring
          linarith
        have hdiv := (div_le_iff₀ (mul_pos hK_pos hlogq_pos)).mpr hdiff
        calc
          p₀ = ((γ / (4 * (C : ℝ))) * (K : ℝ)) / ((K : ℝ) * Real.log (q : ℝ)) := by
                dsimp only [p₀]; field_simp [hK_pos.ne', hC_r.ne', hlogq_pos.ne']
          _ ≤ _ := hdiv
      -- Apply `hboost` to every `(S, r)` with `S ∈ typFin` and `r ∈ GoodR S`!
      have hπK_prob : IsProbDist (piFinTilted q ρ K) :=
        ⟨fun y => piFinTilted_nonneg q ρ K y, sum_piFinTilted hodd hq3 hρ0 hρ1 K⟩
      have hπK_inc : ∀ j : Fin K,
          shannonEntropyFin (projMarginal (Nat.succ_le_of_lt j.isLt) (piFinTilted q ρ K)) -
            shannonEntropyFin (projMarginal (Nat.le_of_lt j.isLt) (piFinTilted q ρ K)) ≤
            Real.log (q : ℝ) - δ := by
        intro j
        rw [projMarginal_piFinTilted (Nat.succ_le_of_lt j.isLt) hρ0 hρ1,
          projMarginal_piFinTilted (Nat.le_of_lt j.isLt) hρ0 hρ1]
        exact hH_inc j.val
      have hboost_sum : p₀ * (c₁ * (K : ℝ)) ≤
          ∑ S : Fin (S_max + 1), negBinPMF L ρ S.val *
            ∑ r : ZMod (q ^ L), fixedSumLowMarg q K L S.val r *
              (shannonEntropyFin (convZMod (fixedSumHighCond hodd K L S.val r) (piFinTilted q ρ K)) -
                shannonEntropyFin (piFinTilted q ρ K)) := by
        have hnn_term : ∀ (S : Fin (S_max + 1)) (r : ZMod (q ^ L)),
            0 ≤ shannonEntropyFin (convZMod (fixedSumHighCond hodd K L S.val r) (piFinTilted q ρ K)) -
              shannonEntropyFin (piFinTilted q ρ K) := by
          intro S r
          have hge := shannonEntropyFin_convZMod_ge hπK_prob
            (isProbDist_fixedSumHighCond (k := K) (S := S.val) hodd hL_pos_nat r)
          rw [convZMod_comm] at hge; linarith
        calc
          p₀ * (c₁ * (K : ℝ))
            ≤ (∑ S ∈ typFin, negBinPMF L ρ S.val * ∑ r ∈ GoodR S, fixedSumLowMarg q K L S.val r) *
                (c₁ * (K : ℝ)) :=
                mul_le_mul_of_nonneg_right hgood_prob (by positivity)
          _ = ∑ S ∈ typFin, negBinPMF L ρ S.val *
                ∑ r ∈ GoodR S, fixedSumLowMarg q K L S.val r * (c₁ * (K : ℝ)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun S _ => ?_
                rw [mul_assoc, Finset.sum_mul]
          _ ≤ ∑ S ∈ typFin, negBinPMF L ρ S.val *
                ∑ r ∈ GoodR S, fixedSumLowMarg q K L S.val r *
                  (shannonEntropyFin (convZMod (fixedSumHighCond hodd K L S.val r) (piFinTilted q ρ K)) -
                    shannonEntropyFin (piFinTilted q ρ K)) := by
                refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (negBinPMF_nonneg L hρ0 hρ1 S.val)
                refine Finset.sum_le_sum fun r hr => ?_
                refine mul_le_mul_of_nonneg_left ?_
                  ((isProbDist_fixedSumLowMarg (q := q) (k := K) (S := S.val) hL_pos_nat).1 r)
                exact hboost K (fixedSumHighCond hodd K L S.val r) (piFinTilted q ρ K)
                  (isProbDist_fixedSumHighCond (k := K) (S := S.val) hodd hL_pos_nat r) hπK_prob hπK_inc
                  (Finset.mem_filter.mp hr).2
          _ ≤ ∑ S : Fin (S_max + 1), negBinPMF L ρ S.val *
                ∑ r : ZMod (q ^ L), fixedSumLowMarg q K L S.val r *
                  (shannonEntropyFin (convZMod (fixedSumHighCond hodd K L S.val r) (piFinTilted q ρ K)) -
                    shannonEntropyFin (piFinTilted q ρ K)) := by
                refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ typFin) fun S _ _ =>
                  mul_nonneg (negBinPMF_nonneg L hρ0 hρ1 S.val) (Finset.sum_nonneg fun r _ =>
                    mul_nonneg ((isProbDist_fixedSumLowMarg (q := q) (k := K) (S := S.val) hL_pos_nat).1 r)
                      (hnn_term S r))).trans ?_
                refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (negBinPMF_nonneg L hρ0 hρ1 S.val)
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (GoodR S)) fun r _ _ =>
                  mul_nonneg ((isProbDist_fixedSumLowMarg (q := q) (k := K) (S := S.val) hL_pos_nat).1 r)
                    (hnn_term S r)
      have hlog_le : Real.log ((S_max + 2 : ℕ) : ℝ) ≤ Real.log ((C * L + 2 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hSmax_le 2)
      have hcomb : p₀ * c₁ * (C : ℝ) * (L : ℝ) ≤
          shannonEntropyFin (piFinTilted q ρ (K + L)) -
            shannonEntropyFin (piFinTilted q ρ L) -
            shannonEntropyFin (piFinTilted q ρ K) +
            Real.log ((C * L + 2 : ℕ) : ℝ) := by
        have hK_r : (K : ℝ) = (C : ℝ) * (L : ℝ) := by dsimp only [K]; push_cast; rfl
        rw [hK_r] at hboost_sum
        linarith
      have hdiv := (le_div_iff₀ hL_pos).mpr hcomb
      have hrhs_eq : (shannonEntropyFin (piFinTilted q ρ (C * L + L)) -
            shannonEntropyFin (piFinTilted q ρ L) -
            shannonEntropyFin (piFinTilted q ρ (C * L)) +
            Real.log ((C * L + 2 : ℕ) : ℝ)) / (L : ℝ) =
          shannonEntropyFin (piFinTilted q ρ (C * L + L)) / (L : ℝ) -
            shannonEntropyFin (piFinTilted q ρ L) / (L : ℝ) -
            shannonEntropyFin (piFinTilted q ρ (C * L)) / (L : ℝ) +
            Real.log ((C * L + 2 : ℕ) : ℝ) / (L : ℝ) := by ring
      rwa [hrhs_eq] at hdiv
    -- Pass to the limit as `L → ∞`: RHS → `(C + 1) * h - h - C * h + 0 = 0`, contradicting `p₀ * c₁ * C > 0`!
    have hH_tend : Filter.Tendsto (fun n : ℕ => shannonEntropyFin (piFinTilted q ρ n) / (n : ℝ))
        Filter.atTop (nhds h) := by
      have hsub := tendsto_const_nhds (x := Real.log (q : ℝ)) |>.sub hfek
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [ringKL_eq_sub_shannonEntropy hodd hq3 hρ0 hρ1 n]
      field_simp [hn_pos.ne']; ring
    have hmul_tend : ∀ m : ℕ, 1 ≤ m →
        Filter.Tendsto (fun L : ℕ => shannonEntropyFin (piFinTilted q ρ (m * L)) / (L : ℝ))
          Filter.atTop (nhds ((m : ℝ) * h)) := by
      intro m hm
      have hcomp := (hH_tend.comp (Filter.tendsto_atTop_atTop_of_monotone
        (fun a b hab => Nat.mul_le_mul_left m hab) (fun b => ⟨b, Nat.le_mul_of_pos_left b (by omega)⟩))).const_mul (m : ℝ)
      refine hcomp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Function.comp_apply]
      push_cast
      field_simp [hm_ne, hL_ne]
    have h1_tend : Filter.Tendsto (fun L : ℕ => shannonEntropyFin (piFinTilted q ρ (C * L + L)) / (L : ℝ))
        Filter.atTop (nhds (((C + 1 : ℕ) : ℝ) * h)) := by
      have h := hmul_tend (C + 1) (by omega)
      refine h.congr fun L => ?_
      have heq : (C + 1) * L = C * L + L := by ring
      rw [heq]
    have h2_tend : Filter.Tendsto (fun L : ℕ => shannonEntropyFin (piFinTilted q ρ (C * L)) / (L : ℝ))
        Filter.atTop (nhds ((C : ℝ) * h)) := hmul_tend C hC_pos
    have hlog_tend : Filter.Tendsto (fun L : ℕ => Real.log ((C * L + 2 : ℕ) : ℝ) / (L : ℝ))
        Filter.atTop (nhds 0) := by
      have hlog_div : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hlin : Filter.Tendsto (fun L : ℕ => ((C * L + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_atTop.mpr fun b => ?_
        obtain ⟨N, hN⟩ := exists_nat_gt b
        refine ⟨N, fun L hL => ?_⟩
        have h1 : N ≤ C * L + 2 := by
          have : L ≤ C * L := Nat.le_mul_of_pos_left L (by omega)
          omega
        exact hN.le.trans (by exact_mod_cast h1)
      have hrat : Filter.Tendsto (fun L : ℕ => ((C * L + 2 : ℕ) : ℝ) / (L : ℝ)) Filter.atTop (nhds (C : ℝ)) := by
        have h0 : Filter.Tendsto (fun L : ℕ => (C : ℝ) + 2 / (L : ℝ)) Filter.atTop (nhds ((C : ℝ) + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at h0
        refine h0.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with L hL
        have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hL_ne]
      have hprod := (hlog_div.comp hlin).mul hrat
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      have hCL2_ne : ((C * L + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [Function.comp_apply]
      field_simp [hCL2_ne]
    have hrhs_tend : Filter.Tendsto (fun L : ℕ =>
        shannonEntropyFin (piFinTilted q ρ (C * L + L)) / (L : ℝ) -
          shannonEntropyFin (piFinTilted q ρ L) / (L : ℝ) -
          shannonEntropyFin (piFinTilted q ρ (C * L)) / (L : ℝ) +
          Real.log ((C * L + 2 : ℕ) : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) := by
      have htot := ((h1_tend.sub hH_tend).sub h2_tend).add hlog_tend
      have hzero : ((C + 1 : ℕ) : ℝ) * h - h - (C : ℝ) * h + 0 = 0 := by push_cast; ring
      rwa [hzero] at htot
    have hcontra : p₀ * c₁ * (C : ℝ) ≤ 0 :=
      ge_of_tendsto hrhs_tend (Filter.eventually_atTop.mpr ⟨max L₁ L₂, hmain_ge⟩)
    have hpos_prod : 0 < p₀ * c₁ * (C : ℝ) := by positivity
    linarith
  have hLeq : L_lim = max 0 (Real.log (q : ℝ) - geomEntropy ρ) := le_antisymm hhigh hlow
  rwa [← hLeq]

/-- **Master Theorem 2 (`tendsto_ringKL_step_deficit_eq_max`):**
For every odd prime `q ≥ 3` and every `ρ ∈ (0, 1)`, the pointwise single-step KL deficit converges:
`lim_{n → ∞} (ringKL q (n + 1) ρ - ringKL q n ρ) = max 0 (log q - geomEntropy ρ)`. -/
theorem tendsto_ringKL_step_deficit_eq_max {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (fun n : ℕ => ringKL q (n + 1) ρ - ringKL q n ρ) Filter.atTop
      (nhds (max 0 (Real.log (q : ℝ) - geomEntropy ρ))) :=
  (tendsto_ringKL_step_deficit_iff_tendsto_inv_mul (prime_odd_of_three_le hq hq3) hq3 hρ0 hρ1).mpr
    (tendsto_inv_mul_ringKL_eq_max hq hq3 hρ0 hρ1)

/-- **Master Theorem 3 (`tendsto_entropy_dim_tilted_eq_min`):**
For every odd prime `q ≥ 3` and every `ρ ∈ (0, 1)`, the tilted entropy dimension equals:
`lim_{n → ∞} H(π_n) / (n * log q) = min 1 (geomEntropy ρ / log q)`. -/
theorem tendsto_entropy_dim_tilted_eq_min {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (fun n : ℕ => shannonEntropyFin (piFinTilted q ρ n) / ((n : ℝ) * Real.log (q : ℝ)))
      Filter.atTop (nhds (min 1 (geomEntropy ρ / Real.log (q : ℝ)))) := by
  have hodd := prime_odd_of_three_le hq hq3
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hfek := tendsto_inv_mul_ringKL_eq_max hq hq3 hρ0 hρ1
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hfek.div_const (Real.log (q : ℝ)))
  have hlim_eq : 1 - max 0 (Real.log (q : ℝ) - geomEntropy ρ) / Real.log (q : ℝ) =
      min 1 (geomEntropy ρ / Real.log (q : ℝ)) := by
    rcases le_or_gt (Real.log (q : ℝ)) (geomEntropy ρ) with hle | hgt
    · rw [max_eq_left (by linarith), zero_div, sub_zero, min_eq_left ((one_le_div hlogq_pos).mpr hle)]
    · rw [max_eq_right (by linarith), min_eq_right ((div_lt_one hlogq_pos).mpr hgt).le]
      field_simp [hlogq_pos.ne']; ring
  rw [hlim_eq] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [ringKL_eq_sub_shannonEntropy hodd hq3 hρ0 hρ1 n]
  field_simp [hn_pos.ne', hlogq_pos.ne']; ring

/-- **Supercritical Zero-Deficit Corollary (`tendsto_condEntropy_deficit_zero_supercritical`):**
For every odd non-Wieferich prime `q ≥ 5` and every supercritical tilt `0 < ρ ≤ rhoH q`
(breaking `Wall #11-b` across scales), BOTH the pointwise `M1` log-fiber conditional-entropy
deficit `δ_n = condEntropyTGivenZ q n ρ - (geomEntropy ρ - log q)` AND the Fekete rate
`ringKL q n ρ / n` converge unconditionally to `0`. -/
theorem tendsto_condEntropy_deficit_zero_supercritical {q : ℕ} [NeZero q]
    (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρH : ρ ≤ rhoH (q : ℝ)) :
    Filter.Tendsto (fun n : ℕ => condEntropyTGivenZ q n ρ - (geomEntropy ρ - Real.log (q : ℝ)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => ringKL q n ρ / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (show 4 < q by omega)
  have hrH := rhoH_mem_Ioo hq4
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρH (lt_trans hrH.2 (by norm_num))
  have hlog_le : Real.log (q : ℝ) ≤ geomEntropy ρ := by
    rcases eq_or_lt_of_le hρH with rfl | hlt
    · exact (geomEntropy_rhoH hq4).symm.le
    · exact (log_lt_geomEntropy_of_lt_rhoH hq4 hρ0 hlt).le
  have hmax0 : max 0 (Real.log (q : ℝ) - geomEntropy ρ) = 0 := max_eq_left (by linarith)
  have hfek := tendsto_inv_mul_ringKL_eq_max hq (by omega) hρ0 hρ1
  have hstep := tendsto_ringKL_step_deficit_eq_max hq (by omega) hρ0 hρ1
  rw [hmax0] at hfek hstep
  refine ⟨?_, hfek⟩
  refine hstep.congr fun n => ?_
  exact ringKL_succ_sub_ringKL_eq_condEntropy_sub_excess hq hq5 hW hρ0 hρ1 n

/-- Specialization of `tendsto_condEntropy_deficit_zero_supercritical` to the critical KL tilt
`ρ = rhoCrit q`. -/
theorem tendsto_condEntropy_deficit_zero_rhoCrit {q : ℕ} [NeZero q]
    (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) :
    Filter.Tendsto (fun n : ℕ => condEntropyTGivenZ q n (rhoCrit (q : ℝ)) -
        (geomEntropy (rhoCrit (q : ℝ)) - Real.log (q : ℝ))) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => ringKL q n (rhoCrit (q : ℝ)) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (show 4 < q by omega)
  have hchain := four_threshold_chain hq4
  exact tendsto_condEntropy_deficit_zero_supercritical hq hq5 hW
    (rhoCrit_mem_Ioo hq4).1 hchain.2.1.le

/-- **Unconditional Typical Cold-Point Exclusion (General Odd Prime `q ≥ 3`):**
For every odd prime `q ≥ 3`, every `ρ ∈ (0, 1)` with `log q ≤ geomEntropy ρ`, and every `ε > 0`,
the uniform Haar measure of the good set `G_n = {y | q^n * π_n(y) ≥ exp(-ε * n)}` has zero
exponential decay rate: `(1 / n) * log (goodSetHaar q n ρ ε) → 0`. -/
theorem typical_coldPoint_exclusion_of_log_le_geomEntropy {q : ℕ} [NeZero q]
    (hq : Nat.Prime q) (hq3 : 3 ≤ q) {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hlog_le : Real.log (q : ℝ) ≤ geomEntropy ρ) (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log (goodSetHaar q n ρ ε))
      Filter.atTop (nhds 0) := by
  have hodd := prime_odd_of_three_le hq hq3
  have hfek := tendsto_inv_mul_ringKL_eq_max hq hq3 hρ0 hρ1
  rw [max_eq_left (by linarith)] at hfek
  -- Lower bound sequence `-(ringKL n / n + log 2 / n) / (1 - exp (-ε * n)) → 0`.
  have hden_tend : Filter.Tendsto (fun n : ℕ => 1 - Real.exp (-ε * (n : ℝ))) Filter.atTop (nhds 1) := by
    have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (-ε * (n : ℝ))) Filter.atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h1 : Filter.Tendsto (fun n : ℕ => ε * (n : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hε
      have h2 := tendsto_neg_atTop_atBot.comp h1
      refine h2.congr fun n => ?_
      dsimp only [Function.comp_apply]; ring
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  have hnum_tend : Filter.Tendsto (fun n : ℕ => -(ringKL q n ρ / (n : ℝ) + Real.log 2 / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hlog2 : Filter.Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (hfek.add hlog2).neg
  have hlo_tend : Filter.Tendsto
      (fun n : ℕ => -(ringKL q n ρ / (n : ℝ) + Real.log 2 / (n : ℝ)) / (1 - Real.exp (-ε * (n : ℝ))))
      Filter.atTop (nhds 0) := by
    have h := hnum_tend.div hden_tend one_ne_zero
    rw [zero_div] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hden_pos : 0 < 1 - Real.exp (-ε * (n : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hkl := goodSet_haar_ge_of_ringKL hodd hq3 hρ0 hρ1 hε hn
    have hlog_inv : Real.log (1 / goodSetHaar q n ρ ε) = -Real.log (goodSetHaar q n ρ ε) := by
      rw [one_div, Real.log_inv]
    rw [hlog_inv] at hkl
    have h1 : -(ringKL q n ρ + Real.log 2) ≤ (1 - Real.exp (-ε * (n : ℝ))) * Real.log (goodSetHaar q n ρ ε) := by
      linarith
    have h2 : -(ringKL q n ρ + Real.log 2) / (1 - Real.exp (-ε * (n : ℝ))) ≤ Real.log (goodSetHaar q n ρ ε) :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one hn_pos.le)
    refine le_trans (le_of_eq ?_) h3
    field_simp [hn_pos.ne', hden_pos.ne']
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hb := goodSetHaar_pos_and_le_one hodd hq3 hρ0 hρ1 hε hn
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hn_pos.le)
      (Real.log_nonpos hb.1.le hb.2)

/-- **Unconditional Supercritical Good-Set Full-Dimension Coverage (`typical_coldPoint_exclusion_supercritical`):**
For every odd prime `q ≥ 5`, every supercritical tilt `0 < ρ ≤ rhoH q`, and every `ε > 0`:
`(1 / n) * log (goodSetHaar q n ρ ε) → 0`. -/
theorem typical_coldPoint_exclusion_supercritical {q : ℕ} [NeZero q]
    (hq : Nat.Prime q) (hq5 : 5 ≤ q) {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρH : ρ ≤ rhoH (q : ℝ)) (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log (goodSetHaar q n ρ ε))
      Filter.atTop (nhds 0) := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (show 4 < q by omega)
  have hrH := rhoH_mem_Ioo hq4
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρH (lt_trans hrH.2 (by norm_num))
  have hlog_le : Real.log (q : ℝ) ≤ geomEntropy ρ := by
    rcases eq_or_lt_of_le hρH with rfl | hlt
    · exact (geomEntropy_rhoH hq4).symm.le
    · exact (log_lt_geomEntropy_of_lt_rhoH hq4 hρ0 hlt).le
  exact typical_coldPoint_exclusion_of_log_le_geomEntropy hq (by omega) hρ0 hρ1 hlog_le hε

end CollatzAnalytic
