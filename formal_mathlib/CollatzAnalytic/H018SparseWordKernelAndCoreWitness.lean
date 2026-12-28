module

public import CollatzAnalytic.H014ProjectiveSingularity
public import CollatzAnalytic.H015PrimeKLHierarchy
public import CollatzAnalytic.H016GoldenBridgeAndBarrier
public import CollatzAnalytic.H017SpineSpreadingAndCoreWitness
public import CollatzAnalytic.H018EntropicPhaseAndDarkBand
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# H018 (Module 2) — Tilted `SelectedPrefixesQ` Smoothing Engine & `SparseWordKernelQ → CoreWitnessQ`

This module establishes **Pillar B4-R** of Hypothesis `H018` for odd non-Wieferich primes `q ≥ 5`
and supercritical tilts `λ ∈ (1, λ_crit(q))` (`ρ = 1 - λ⁻¹ < ρ_crit(q) < ρ_H(q)`):

1. **Exact `ZMod (q^k)` Syracuse Word Algebra & Base-Coset Bridge (`stepZMod`, `wordStepZMod`,
   `familyTransportZMod`, `familyKernelMassZMod`):**
   - Defines the exact 1-step `q`-adic Syracuse pullback `stepZMod q n a : ZMod (q^(n+1)) → Option (ZMod (q^n))`
     matching `piFinTilted_recurrence` from Module 1, and proves exact bijectivity against the affine
     inverse `invStepZMod q n a`, exact 1-step `HasSum` expansion of `piFinTilted`, exact ring-mean
     preservation, exact concatenation `familyTransportZMod_concat`, exact projection compatibility,
     exact sub-density domination `familyTransportZMod_le_ringDensityQ`, and the exact `L¹ → L^∞`
     kernel bound `abs_familyTransportZMod_le`.
   - Proves the exact base-coset bridge `ringMeanQ_abs_diff_eq`: full-ring `L¹` projective oscillation
     of `ringDensityQ` equals `(C1_q q lam)⁻¹` times the base-coset `L¹` oscillation of `tiltedDensity_q`.
   - Proves that every word starting with `0` (`w = 0 :: u`) has its transport supported strictly on
     the base coset `resQ`, linking base-coset averages directly to `ringMeanQ`.
2. **MGF Chernoff Block Acceptance (`geom_block_chernoff_rejection`):**
   - Proves the explicit quadratic cumulant bound `log M_ρ(t) - t / ρ ≤ (2 / ρ^2) t^2` and two-sided
     Chernoff rejection tail `1 - ∑ w ∈ balancedBlockQ ρ b, wordProbQ ρ w ≤ 2 * exp(-c_ρ * b^(1/5))`.
3. **Geometric Nested Block Schedule & Non-Circular Master Reduction (`Pillar B4-R`):**
   - Constructs geometric block lengths `b_{N+1} = b_N + b_N / S`, cumulative prefix depths
     `d_0 = 1`, `d_{N+1} = d_N + b_N`, terminal depths `m_N = b_N / (4 * S)`, and nested balanced
     prefixes `s_0 = {[0]}`, `s_{N+1} = s_N · B_N`, enforcing the entropy-excess window
     `q_N := b_N + m_{N+1} ≤ (3 / S) * d_N` for `N ≥ N_win` and uniform mass `ρ / 2 ≤ ∑ P_ρ(w)`.
   - Defines non-circular interfaces `SparseWordKernelQ` (polynomial `L¹ → L^∞` kernel bound
     `C * (d_N + 1)^κ` matching the exact fiber kernel `q^{m+d} ∑_{ψ_w(z)=y} P_ρ(w)`) and
     `L1MixingQ` (projective base-coset `L¹` oscillation `≤ C / m^A`).
   - Proves that for ANY `A > κ`, `SparseWordKernelQ` + `L1MixingQ` constructs an explicit
     `CoreWitnessQ` (`H017`) and therefore proves `lambdaK_q q k → lamCrit q` unconditionally via
     `H017` `tendsto_lambdaK_q_of_coreWitnessQ` and `H016` Corollary `G3A`.
-/

noncomputable section

open scoped BigOperators Topology

namespace CollatzAnalytic

open Filter MeasureTheory ZAdic

/-! ## 1. Exact `ZMod (q^k)` Syracuse Pullback, Word Transport & Base-Coset Bridge -/

/-- Base-coset mean of a function `f : Fin (q^(k-1)) → ℝ`. -/
def baseMeanQ (q k : Nat) (f : Fin (q ^ (k - 1)) → ℝ) : ℝ :=
  (∑ i : Fin (q ^ (k - 1)), f i) / (q : ℝ) ^ (k - 1)

lemma baseMeanQ_nonneg {q k : Nat} {f : Fin (q ^ (k - 1)) → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ baseMeanQ q k f :=
  div_nonneg (Finset.sum_nonneg fun i _ => hf i) (by positivity)

lemma baseMeanQ_tiltedDensity_q {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 1 ≤ k) {lam : ℝ} (hlam : 1 < lam) :
    baseMeanQ q k (tiltedDensity_q q k k (by omega) hk lam) = C1_q q lam := by
  unfold baseMeanQ
  rw [tiltedDensity_q_sum hq hq5 hW hk hlam]
  have hpos : (0 : ℝ) < (q : ℝ) ^ (k - 1) := by positivity
  field_simp [hpos.ne']

/-- Full-ring normalized tilted density `D_k(y) = q^k * piFinTilted q ρ k y` on `ZMod (q^k)`. -/
def ringDensityQ (q : Nat) (ρ : ℝ) (k : Nat) (y : ZMod (q ^ k)) : ℝ :=
  (q : ℝ) ^ k * piFinTilted q ρ k y

/-- Full-ring mean of a function `g : ZMod (q^k) → ℝ`. -/
def ringMeanQ (q k : Nat) [NeZero q] (g : ZMod (q ^ k) → ℝ) : ℝ :=
  (∑ y : ZMod (q ^ k), g y) / (q : ℝ) ^ k

lemma ringMeanQ_add {q k : Nat} [NeZero q] (f g : ZMod (q ^ k) → ℝ) :
    ringMeanQ q k (fun y => f y + g y) = ringMeanQ q k f + ringMeanQ q k g := by
  unfold ringMeanQ
  rw [Finset.sum_add_distrib, add_div]

lemma ringMeanQ_sub {q k : Nat} [NeZero q] (f g : ZMod (q ^ k) → ℝ) :
    ringMeanQ q k (fun y => f y - g y) = ringMeanQ q k f - ringMeanQ q k g := by
  unfold ringMeanQ
  rw [Finset.sum_sub_distrib, sub_div]

/-- Equality cast ring hom `ZMod (q^a) →+* ZMod (q^b)` for `a = b`. -/
def castZModPow {q a b : Nat} (h : a = b) : ZMod (q ^ a) →+* ZMod (q ^ b) :=
  ZMod.castHom (dvd_of_eq (by rw [h])) (ZMod (q ^ b))

@[simp] lemma castZModPow_rfl {q a : Nat} (y : ZMod (q ^ a)) :
    castZModPow (q := q) rfl y = y := by
  unfold castZModPow
  exact congrArg (fun f => f y) (ZMod.castHom_self (n := q ^ a))

@[simp] lemma castZModPow_self {q a : Nat} (h : a = a) (y : ZMod (q ^ a)) :
    castZModPow (q := q) h y = y := castZModPow_rfl y

lemma castZModPow_comp {q a b c : Nat} (h1 : a = b) (h2 : b = c) (y : ZMod (q ^ a)) :
    castZModPow h2 (castZModPow h1 y) = castZModPow (h1.trans h2) y := by
  subst h1; subst h2; simp

lemma val_castZModPow {q a b : Nat} (h : a = b) (y : ZMod (q ^ a)) :
    (castZModPow h y).val = y.val := by
  subst h; simp

/-- Canonical projection ring hom `ZMod (q^n) →+* ZMod (q^m)` for `m ≤ n`. -/
def projZMod (q n m : Nat) (hmn : m ≤ n) : ZMod (q ^ n) →+* ZMod (q ^ m) :=
  ZMod.castHom (Nat.pow_dvd_pow q hmn) (ZMod (q ^ m))

lemma val_projZMod {q n m : Nat} (hq : 1 ≤ q) (hmn : m ≤ n) (y : ZMod (q ^ n)) :
    (projZMod q n m hmn y).val = y.val % q ^ m := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le hq n
  have : NeZero (q ^ m) := neZero_pow_of_one_le hq m
  unfold projZMod
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

lemma projZMod_castZModPow {q a b m : Nat} (hab : a = b) (hmb : m ≤ b) (y : ZMod (q ^ a)) :
    projZMod q b m hmb (castZModPow hab y) = projZMod q a m (hab ▸ hmb) y := by
  subst hab; simp

/-- Exact 1-step `q`-adic Syracuse pullback on `ZMod (q^(n+1))` indexed by `a : ℕ`
(representing gap `g = a + 1 ≥ 1`): succeeds iff `(2^(a+1) * y).val % q = 1`. -/
def stepZMod (q n : Nat) (a : Nat) (y : ZMod (q ^ (n + 1))) : Option (ZMod (q ^ n)) :=
  let u : ZMod (q ^ (n + 1)) := (2 : ZMod (q ^ (n + 1))) ^ (a + 1) * y
  if u.val % q = 1 then some (((u.val - 1) / q : Nat) : ZMod (q ^ n)) else none

/-- Exact affine inverse of `stepZMod q n a`: `z ↦ 2^{-(a+1)} * (1 + q * z.val) mod q^(n+1)`. -/
def invStepZMod (q n : Nat) (a : Nat) (z : ZMod (q ^ n)) : ZMod (q ^ (n + 1)) :=
  (inv2Mod q (n + 1)) ^ (a + 1) * ((1 + q * z.val : Nat) : ZMod (q ^ (n + 1)))

/-- Exact equivalence `stepZMod q n a y = some z ↔ y = invStepZMod q n a z`. -/
lemma stepZMod_eq_some_iff {q n : Nat} (hq : Odd q) (hq3 : 3 ≤ q) (a : Nat)
    (y : ZMod (q ^ (n + 1))) (z : ZMod (q ^ n)) :
    stepZMod q n a y = some z ↔ y = invStepZMod q n a z := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
  have : NeZero (q ^ (n + 1)) := neZero_pow_of_one_le (by omega) (n + 1)
  have h2_mul : (2 : ZMod (q ^ (n + 1))) ^ (a + 1) * (inv2Mod q (n + 1)) ^ (a + 1) = 1 := by
    rw [← mul_pow, two_mul_inv2Mod hq (n + 1), one_pow]
  have hinv_mul : (inv2Mod q (n + 1)) ^ (a + 1) * (2 : ZMod (q ^ (n + 1))) ^ (a + 1) = 1 := by
    rw [← mul_pow, inv2Mod_mul_two hq (n + 1), one_pow]
  have hz_lt : 1 + q * z.val < q ^ (n + 1) := by
    have hlt : z.val < q ^ n := z.val_lt
    have h1 : q * (z.val + 1) ≤ q * q ^ n := Nat.mul_le_mul_left q hlt
    have h2 : q * z.val + q ≤ q * q ^ n := by simpa [Nat.mul_add] using h1
    rw [pow_succ']
    omega
  constructor
  · intro h
    unfold stepZMod at h
    dsimp only at h
    split_ifs at h with hmod
    injection h with hz_eq
    set u : ZMod (q ^ (n + 1)) := (2 : ZMod (q ^ (n + 1))) ^ (a + 1) * y
    have hu_lt : u.val < q ^ n * q := by
      have hlt := u.val_lt
      simpa [pow_succ] using hlt
    have hdiv_lt : (u.val - 1) / q < q ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < q)]
      omega
    have hzval : z.val = (u.val - 1) / q := by
      rw [← hz_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    have hu_eq : 1 + q * z.val = u.val := by
      rw [hzval]
      have hdm := Nat.div_add_mod u.val q
      have hq_eq : (u.val - 1) / q = u.val / q := by
        have : u.val - 1 = q * (u.val / q) := by omega
        rw [this, Nat.mul_div_right _ (by omega : 0 < q)]
      rw [hq_eq]
      omega
    have hcast : ((1 + q * z.val : Nat) : ZMod (q ^ (n + 1))) = u := by
      rw [hu_eq, ZMod.natCast_zmod_val]
    unfold invStepZMod
    rw [hcast]
    dsimp only [u]
    rw [← mul_assoc, hinv_mul, one_mul]
  · rintro rfl
    unfold stepZMod invStepZMod
    dsimp only
    rw [← mul_assoc, h2_mul, one_mul]
    have hval : (((1 + q * z.val : Nat) : ZMod (q ^ (n + 1))).val) = 1 + q * z.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hz_lt]
    rw [hval]
    have hmod : (1 + q * z.val) % q = 1 := by
      rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
    simp only [hmod, ↓reduceIte, Option.some.injEq]
    have hdiv : (1 + q * z.val - 1) / q = z.val := by
      rw [Nat.add_sub_cancel_left, Nat.mul_div_right _ (by omega : 0 < q)]
    rw [hdiv, ZMod.natCast_zmod_val]

/-- Exact sum preservation of `stepZMod` over `ZMod (q^(n+1))`. -/
lemma sum_stepZMod {q n : Nat} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) (a : Nat)
    (g : ZMod (q ^ n) → ℝ) :
    ∑ y : ZMod (q ^ (n + 1)), Option.elim' 0 g (stepZMod q n a y) =
      ∑ z : ZMod (q ^ n), g z := by
  have hpt : ∀ y : ZMod (q ^ (n + 1)),
      Option.elim' 0 g (stepZMod q n a y) =
        ∑ z : ZMod (q ^ n), if y = invStepZMod q n a z then g z else 0 := by
    intro y
    cases hs : stepZMod q n a y with
    | none =>
      symm
      refine Finset.sum_eq_zero fun z _ => ?_
      have hne : y ≠ invStepZMod q n a z := fun h => by
        have := (stepZMod_eq_some_iff hq hq3 a y z).mpr h
        rw [hs] at this; simp at this
      simp [hne]
    | some z₀ =>
      have hiff : ∀ z : ZMod (q ^ n), y = invStepZMod q n a z ↔ z = z₀ := fun z => by
        rw [← stepZMod_eq_some_iff hq hq3 a y z, hs, Option.some.injEq, eq_comm]
      simp_rw [hiff]
      simp
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (invStepZMod q n a z)]
  simp

/-- Exact projection compatibility of `stepZMod`. -/
lemma projZMod_stepZMod {q n m : Nat} (hq : 3 ≤ q) (hmn : m ≤ n) (a : Nat)
    (y : ZMod (q ^ (n + 1))) :
    Option.map (projZMod q n m hmn) (stepZMod q n a y) =
      stepZMod q m a (projZMod q (n + 1) (m + 1) (Nat.add_le_add_right hmn 1) y) := by
  have : NeZero (q ^ n) := neZero_pow_of_one_le (by omega) n
  have : NeZero (q ^ m) := neZero_pow_of_one_le (by omega) m
  have : NeZero (q ^ (n + 1)) := neZero_pow_of_one_le (by omega) (n + 1)
  have : NeZero (q ^ (m + 1)) := neZero_pow_of_one_le (by omega) (m + 1)
  unfold stepZMod
  dsimp only
  set u : ZMod (q ^ (n + 1)) := (2 : ZMod (q ^ (n + 1))) ^ (a + 1) * y
  have hproj_u : (2 : ZMod (q ^ (m + 1))) ^ (a + 1) *
      projZMod q (n + 1) (m + 1) (Nat.add_le_add_right hmn 1) y =
      projZMod q (n + 1) (m + 1) (Nat.add_le_add_right hmn 1) u := by
    dsimp only [u]
    rw [map_mul, map_pow, map_ofNat]
  rw [hproj_u, val_projZMod (by omega) _ u]
  have hdvd : q ∣ q ^ (m + 1) := ⟨q ^ m, by rw [pow_succ']⟩
  have hmod_eq : (u.val % q ^ (m + 1)) % q = u.val % q := Nat.mod_mod_of_dvd u.val hdvd
  rw [hmod_eq]
  split_ifs with hmod
  · simp only [Option.map_some, Option.some.injEq]
    have hdiv_eq : (u.val % q ^ (m + 1) - 1) / q = ((u.val - 1) / q) % q ^ m := by
      set k : Nat := (u.val - 1) / q
      have hu_eq : u.val = q * k + 1 := by
        have hdm := Nat.div_add_mod u.val q
        have hk : k = u.val / q := by
          dsimp only [k]
          have : u.val - 1 = q * (u.val / q) := by omega
          rw [this, Nat.mul_div_right _ (by omega : 0 < q)]
        rw [hk]; linarith
      have hqm_pos : 0 < q ^ m := Nat.pow_pos (by omega)
      have hrem_lt : q * (k % q ^ m) + 1 < q ^ (m + 1) := by
        have h1 : k % q ^ m < q ^ m := Nat.mod_lt k hqm_pos
        have h2 : q * (k % q ^ m + 1) ≤ q * q ^ m := Nat.mul_le_mul_left q h1
        have h2' : q * (k % q ^ m) + q ≤ q * q ^ m := by simpa [Nat.mul_add] using h2
        rw [pow_succ']; omega
      have hmod_u : u.val % q ^ (m + 1) = q * (k % q ^ m) + 1 := by
        have hdk := Nat.div_add_mod k (q ^ m)
        have heq : u.val = (q * (k % q ^ m) + 1) + (k / q ^ m) * q ^ (m + 1) := by
          rw [hu_eq, pow_succ']
          have : q * k = q * (q ^ m * (k / q ^ m) + k % q ^ m) := by rw [hdk]
          linarith
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      rw [hmod_u, Nat.add_sub_cancel, Nat.mul_div_right _ (by omega : 0 < q)]
    rw [hdiv_eq]
    unfold projZMod
    rw [map_natCast, ZMod.natCast_mod]
  · simp

/-- Exact 1-step geometric `HasSum` expansion of `piFinTilted` along `stepZMod`. -/
lemma piFinTilted_one_step_tsum {q : Nat} (hq : Odd q) (hq3 : 3 ≤ q) (n : Nat)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (y : ZMod (q ^ (n + 1))) :
    HasSum (fun a : Nat => ρ * (1 - ρ) ^ a * Option.elim' 0 (piFinTilted q ρ n) (stepZMod q n a y))
      (piFinTilted q ρ (n + 1) y) := by
  have := isProbabilityMeasure_piInfTilted q hρ0 hρ1
  have h1ρ : 0 < 1 - ρ := by linarith
  have hpi_nn : ∀ z : ZMod (q ^ n), 0 ≤ piFinTilted q ρ n z :=
    fun _ => ENNReal.toReal_nonneg
  have hpi_le1 : ∀ z : ZMod (q ^ n), piFinTilted q ρ n z ≤ 1 := fun z => by
    unfold piFinTilted
    have hle : piInfTilted q ρ (cylinder q n z) ≤ 1 := by
      simpa [measure_univ] using measure_mono (μ := piInfTilted q ρ) (Set.subset_univ (cylinder q n z))
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hle
  have hsumm : ∀ z : ZMod (q ^ (n + 1)),
      Summable (fun a : Nat => ρ * (1 - ρ) ^ a * Option.elim' 0 (piFinTilted q ρ n) (stepZMod q n a z)) := by
    intro z
    have hg : Summable (fun a : Nat => ρ * (1 - ρ) ^ a) :=
      (summable_geometric_of_lt_one h1ρ.le (by linarith)).mul_left ρ
    refine hg.of_nonneg_of_le (fun a => ?_) (fun a => ?_)
    · refine mul_nonneg (mul_nonneg hρ0.le (pow_nonneg h1ρ.le a)) ?_
      cases stepZMod q n a z <;> simp [hpi_nn]
    · calc
        ρ * (1 - ρ) ^ a * Option.elim' 0 (piFinTilted q ρ n) (stepZMod q n a z)
          ≤ ρ * (1 - ρ) ^ a * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hρ0.le (pow_nonneg h1ρ.le a))
            cases stepZMod q n a z with
            | none => norm_num
            | some w => exact hpi_le1 w
        _ = ρ * (1 - ρ) ^ a := mul_one _
  let F : ZMod (q ^ (n + 1)) → ℝ := fun z =>
    ∑' a : Nat, ρ * (1 - ρ) ^ a * Option.elim' 0 (piFinTilted q ρ n) (stepZMod q n a z)
  have hF_rec : ∀ z : ZMod (q ^ (n + 1)),
      F z = (1 - ρ) * F (2 * z) +
        if (2 * z).val % q = 1 then
          ρ * piFinTilted q ρ n ((((2 * z).val - 1) / q : Nat) : ZMod (q ^ n))
        else 0 := by
    intro z
    dsimp only [F]
    rw [(hsumm z).tsum_eq_zero_add]
    have h0 : ρ * (1 - ρ) ^ 0 * Option.elim' 0 (piFinTilted q ρ n) (stepZMod q n 0 z) =
        if (2 * z).val % q = 1 then
          ρ * piFinTilted q ρ n ((((2 * z).val - 1) / q : Nat) : ZMod (q ^ n))
        else 0 := by
      unfold stepZMod
      simp only [pow_zero, mul_one, zero_add, pow_one]
      split_ifs <;> simp
    have htail :
        (∑' a : Nat, ρ * (1 - ρ) ^ (a + 1) * Option.elim' 0 (piFinTilted q ρ n) (stepZMod q n (a + 1) z)) =
        (1 - ρ) * (∑' a : Nat, ρ * (1 - ρ) ^ a * Option.elim' 0 (piFinTilted q ρ n) (stepZMod q n a (2 * z))) := by
      rw [← tsum_mul_left]
      congr 1; ext a
      have hstep_shift : stepZMod q n (a + 1) z = stepZMod q n a (2 * z) := by
        unfold stepZMod
        have h2pow : (2 : ZMod (q ^ (n + 1))) ^ (a + 1 + 1) * z =
            (2 : ZMod (q ^ (n + 1))) ^ (a + 1) * (2 * z) := by
          rw [pow_succ (2 : ZMod (q ^ (n + 1)))]; ring
        rw [h2pow]
      rw [hstep_shift, pow_succ]
      ring
    rw [h0, htail, add_comm]
  have hdiff : ∀ z : ZMod (q ^ (n + 1)),
      (F z - piFinTilted q ρ (n + 1) z) = (1 - ρ) * (F (2 * z) - piFinTilted q ρ (n + 1) (2 * z)) := by
    intro z
    have h1 := hF_rec z
    have h2 : piFinTilted q ρ (n + 1) z =
        (1 - ρ) * piFinTilted q ρ (n + 1) (2 * z) +
          if (2 * z).val % q = 1 then
            ρ * piFinTilted q ρ n ((((2 * z).val - 1) / q : Nat) : ZMod (q ^ n))
          else 0 :=
      piFinTilted_recurrence hq hq3 (by omega : 1 ≤ n + 1) hρ0 hρ1 z
    linarith
  have hFeq : F y = piFinTilted q ρ (n + 1) y :=
    sub_eq_zero.mp (eq_zero_of_mul_two_contraction_tilted hq hq3 (n + 1) hρ0 hρ1 _ hdiff y)
  rw [← hFeq]
  exact (hsumm y).hasSum

/-- Exact 1-step `HasSum` expansion of `ringDensityQ`. -/
lemma ringDensityQ_one_step_tsum {q : Nat} (hq : Odd q) (hq3 : 3 ≤ q) (n : Nat)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (y : ZMod (q ^ (n + 1))) :
    HasSum (fun a : Nat =>
      (q : ℝ) * (ρ * (1 - ρ) ^ a) * Option.elim' 0 (ringDensityQ q ρ n) (stepZMod q n a y))
      (ringDensityQ q ρ (n + 1) y) := by
  have h1 := (piFinTilted_one_step_tsum hq hq3 n hρ0 hρ1 y).mul_left ((q : ℝ) ^ (n + 1))
  refine h1.congr_fun fun a => ?_
  unfold ringDensityQ
  cases stepZMod q n a y with
  | none => simp
  | some z =>
    simp only [Option.elim'_some, pow_succ]
    ring

/-- Exact ring mean of `ringDensityQ` equals `1` for every `k ≥ 0`. -/
lemma ringMeanQ_ringDensityQ {q : Nat} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ k : Nat, ringMeanQ q k (ringDensityQ q ρ k) = 1
  | 0 => by
    unfold ringMeanQ ringDensityQ
    have h1 : ∀ y : ZMod (q ^ 0), piFinTilted q ρ 0 y = 1 := piFinTilted_zero q hρ0 hρ1
    simp only [h1, pow_zero, div_one, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, Nat.cast_one]
  | n + 1 => by
    have hsum_y : HasSum (fun a : Nat =>
        ∑ y : ZMod (q ^ (n + 1)),
          (q : ℝ) * (ρ * (1 - ρ) ^ a) * Option.elim' 0 (ringDensityQ q ρ n) (stepZMod q n a y))
        (∑ y : ZMod (q ^ (n + 1)), ringDensityQ q ρ (n + 1) y) :=
      hasSum_sum fun y _ => ringDensityQ_one_step_tsum hq hq3 n hρ0 hρ1 y
    have hterm : ∀ a : Nat,
        (∑ y : ZMod (q ^ (n + 1)),
          (q : ℝ) * (ρ * (1 - ρ) ^ a) * Option.elim' 0 (ringDensityQ q ρ n) (stepZMod q n a y)) =
        (q : ℝ) ^ (n + 1) * (ρ * (1 - ρ) ^ a) := by
      intro a
      rw [← Finset.mul_sum, sum_stepZMod hq hq3 a (ringDensityQ q ρ n)]
      have ih := ringMeanQ_ringDensityQ hq hq3 hρ0 hρ1 n
      unfold ringMeanQ at ih
      have hpos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
      have hsum_n : ∑ z : ZMod (q ^ n), ringDensityQ q ρ n z = (q : ℝ) ^ n := by
        have := (div_eq_iff hpos.ne').mp ih
        linarith
      rw [hsum_n, pow_succ]
      ring
    have hsum_geom : HasSum (fun a : Nat => (q : ℝ) ^ (n + 1) * (ρ * (1 - ρ) ^ a)) ((q : ℝ) ^ (n + 1)) := by
      have hg : HasSum (fun a : Nat => ρ * (1 - ρ) ^ a) 1 := by
        have hs : Summable (fun a : Nat => ρ * (1 - ρ) ^ a) :=
          (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left ρ
        simpa [tsum_geom_tilted_real hρ0 hρ1] using hs.hasSum
      simpa [mul_one] using hg.mul_left ((q : ℝ) ^ (n + 1))
    simp_rw [hterm] at hsum_y
    have htot : ∑ y : ZMod (q ^ (n + 1)), ringDensityQ q ρ (n + 1) y = (q : ℝ) ^ (n + 1) :=
      hsum_y.unique hsum_geom
    unfold ringMeanQ
    rw [htot, div_self (pow_pos (by positivity : (0 : ℝ) < q) (n + 1)).ne']

/-- Exact slice identification: `ringDensityQ` on the base coset `resQ` equals `q * tiltedDensity_q`. -/
lemma ringDensityQ_resQ {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 1 ≤ k) {lam : ℝ} (hlam : 1 < lam)
    (i : Fin (q ^ (k - 1))) :
    ringDensityQ q (1 - lam⁻¹) k ((resQ q k i : Nat) : ZMod (q ^ k)) =
      (q : ℝ) * tiltedDensity_q q k k (by omega) hk lam i := by
  have hρ0 : 0 < 1 - lam⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  have hρ1 : 1 - lam⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam))
  unfold ringDensityQ tiltedDensity_q
  rw [piFinTilted_resQ_eq_rhoTilted hq hq5 hW hk hρ0 hρ1 i, projToQ_self]
  have hqpow : (q : ℝ) ^ k = (q : ℝ) * (q : ℝ) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [hqpow]
  ring

/-- **Exact Full-Ring ↔ Base-Coset `L¹` Oscillation Bridge (`ringMeanQ_abs_diff_eq`):**
For every non-Wieferich prime `q ≥ 5`, `1 ≤ m ≤ n`, and `λ > 1`, the full-ring projective `L¹`
oscillation of `ringDensityQ` equals `(C1_q q lam)⁻¹` times the base-coset `L¹` oscillation of
`tiltedDensity_q`. -/
theorem ringMeanQ_abs_diff_eq {q m n : Nat} [NeZero q] (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hm : 1 ≤ m) (hmn : m ≤ n)
    {lam : ℝ} (hlam : 1 < lam) :
    ringMeanQ q n (fun y =>
        |ringDensityQ q (1 - lam⁻¹) n y -
          ringDensityQ q (1 - lam⁻¹) m (projZMod q n m hmn y)|) =
      (C1_q q lam)⁻¹ * baseMeanQ q n (fun i =>
        |tiltedDensity_q q n n (by omega) (by omega) lam i -
          tiltedDensity_q q m m (by omega) hm lam (projToQ q n m (by omega) i)|) := by
  set ρ : ℝ := 1 - lam⁻¹
  have hρ0 : 0 < ρ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  have hρ1 : ρ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam))
  have h1ρ : 1 - ρ = lam⁻¹ := by dsimp only [ρ]; ring
  have hn1 : 1 ≤ n := hm.trans hmn
  -- Transfer sum from `ZMod (q^n)` to `Fin (q^n)`.
  let eqvFin : Fin (q ^ n) ≃ ZMod (q ^ n) :=
    { toFun := fun y => (y.val : ZMod (q ^ n))
      invFun := fun y => ⟨y.val, y.val_lt⟩
      left_inv := fun y => Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt y.isLt])
      right_inv := fun y => ZMod.natCast_zmod_val y }
  have hsum_fin :
      ∑ y : ZMod (q ^ n),
          |ringDensityQ q ρ n y - ringDensityQ q ρ m (projZMod q n m hmn y)| =
        ∑ y : Fin (q ^ n),
          match cosetExpQ q y.val with
          | some e =>
            (q : ℝ) * (1 - ρ) ^ e.val *
              |tiltedDensity_q q n n (by omega) hn1 lam
                  ⟨((2 ^ e.val * y.val) % q ^ n) / q,
                    div_q_lt_pow_pred hq.pos hn1 (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩ -
                tiltedDensity_q q m m (by omega) hm lam
                  (projToQ q n m (by omega)
                    ⟨((2 ^ e.val * y.val) % q ^ n) / q,
                      div_q_lt_pow_pred hq.pos hn1 (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩)|
          | none => 0 := by
    rw [← Fintype.sum_equiv eqvFin _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hy_val : (eqvFin y).val = y.val := by
      change ((y.val : ZMod (q ^ n)).val) = y.val
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt y.isLt]
    have hpy_val : (projZMod q n m hmn (eqvFin y)).val = y.val % q ^ m := by
      rw [val_projZMod (by omega) hmn, hy_val]
    have hpi_n : piFinTilted q ρ n (eqvFin y) = piTilted q (by omega) ρ n hn1 y := by
      rw [piFinTilted_eq_piTilted hq hq5 hW hρ0 hρ1 n hn1]
      congr 1; exact Fin.ext hy_val
    have hpi_m : piFinTilted q ρ m (projZMod q n m hmn (eqvFin y)) =
        piTilted q (by omega) ρ m hm ⟨y.val % q ^ m, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ := by
      rw [piFinTilted_eq_piTilted hq hq5 hW hρ0 hρ1 m hm]
      congr 1; exact Fin.ext hpy_val
    unfold ringDensityQ
    rw [hpi_n, hpi_m]
    unfold piTilted
    have hdvd_q : q ∣ q ^ m := ⟨q ^ (m - 1), by rw [← pow_succ', Nat.sub_add_cancel hm]⟩
    have hcos_eq : cosetExpQ q (y.val % q ^ m) = cosetExpQ q y.val := by
      rw [← cosetExpQ_mod, Nat.mod_mod_of_dvd y.val hdvd_q, cosetExpQ_mod]
    dsimp only
    rw [hcos_eq]
    cases hce : cosetExpQ q y.val with
    | none => simp
    | some e =>
      dsimp only
      have hidx_eq :
          (⟨((2 ^ e.val * (y.val % q ^ m)) % q ^ m) / q,
            div_q_lt_pow_pred hq.pos hm (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩ : Fin (q ^ (m - 1))) =
          projToQ q n m (by omega)
            ⟨((2 ^ e.val * y.val) % q ^ n) / q,
              div_q_lt_pow_pred hq.pos hn1 (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩ := by
        apply Fin.ext
        simp only [projToQ]
        have hmul_mod : (2 ^ e.val * (y.val % q ^ m)) % q ^ m = (2 ^ e.val * y.val) % q ^ m := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [hmul_mod]
        set X : Nat := (2 ^ e.val * y.val) % q ^ n
        have hX_mod : X % q ^ m = (2 ^ e.val * y.val) % q ^ m :=
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow q hmn)
        rw [← hX_mod]
        have hqm : q ^ m = q * q ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
        rw [hqm]
        -- `(X % (q * M)) / q = (X / q) % M`
        have hdiv_mod : (X % (q * q ^ (m - 1))) / q = (X / q) % q ^ (m - 1) := by
          have h1 := Nat.div_add_mod X q
          have h2 := Nat.div_add_mod (X / q) (q ^ (m - 1))
          have hrem_lt : q * ((X / q) % q ^ (m - 1)) + X % q < q * q ^ (m - 1) := by
            have ha : (X / q) % q ^ (m - 1) < q ^ (m - 1) := Nat.mod_lt _ (Nat.pow_pos hq.pos)
            have hb : X % q < q := Nat.mod_lt _ hq.pos
            have hc : q * ((X / q) % q ^ (m - 1) + 1) ≤ q * q ^ (m - 1) := Nat.mul_le_mul_left q ha
            have hc' : q * ((X / q) % q ^ (m - 1)) + q ≤ q * q ^ (m - 1) := by
              simpa [Nat.mul_add] using hc
            omega
          have hX_split : X = (q * ((X / q) % q ^ (m - 1)) + X % q) +
              ((X / q) / q ^ (m - 1)) * (q * q ^ (m - 1)) := by
            have : q * (X / q) = q * (q ^ (m - 1) * ((X / q) / q ^ (m - 1)) + (X / q) % q ^ (m - 1)) := by
              rw [h2]
            linarith
          conv_lhs => rw [hX_split]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt,
            Nat.mul_add_div hq.pos, Nat.div_eq_of_lt (Nat.mod_lt X hq.pos), add_zero]
        exact hdiv_mod
      rw [hidx_eq]
      unfold tiltedDensity_q
      simp only [projToQ_self]
      have hqn : (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn1]
      have hqm : (q : ℝ) ^ m = (q : ℝ) * (q : ℝ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      rw [hqn, hqm]
      have hfac :
          (q : ℝ) * (q : ℝ) ^ (n - 1) *
              ((1 - ρ) ^ e.val * rhoTilted q (by omega) ρ n hn1
                ⟨((2 ^ e.val * y.val) % q ^ n) / q,
                  div_q_lt_pow_pred hq.pos hn1 (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩) -
            (q : ℝ) * (q : ℝ) ^ (m - 1) *
              ((1 - ρ) ^ e.val * rhoTilted q (by omega) ρ m hm
                (projToQ q n m (by omega)
                  ⟨((2 ^ e.val * y.val) % q ^ n) / q,
                    div_q_lt_pow_pred hq.pos hn1 (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩)) =
          ((q : ℝ) * (1 - ρ) ^ e.val) *
            ((q : ℝ) ^ (n - 1) * rhoTilted q (by omega) ρ n hn1
                ⟨((2 ^ e.val * y.val) % q ^ n) / q,
                  div_q_lt_pow_pred hq.pos hn1 (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩ -
              (q : ℝ) ^ (m - 1) * rhoTilted q (by omega) ρ m hm
                (projToQ q n m (by omega)
                  ⟨((2 ^ e.val * y.val) % q ^ n) / q,
                    div_q_lt_pow_pred hq.pos hn1 (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) e.val))]
  -- Split the `Fin (q^n)` sum by `cosetExpQ q y.val`.
  let baseOsc : Fin (q ^ (n - 1)) → ℝ := fun i =>
    |tiltedDensity_q q n n (by omega) hn1 lam i -
      tiltedDensity_q q m m (by omega) hm lam (projToQ q n m (by omega) i)|
  have hsum_coset :
      (∑ y : Fin (q ^ n),
          match cosetExpQ q y.val with
          | some e =>
            (q : ℝ) * (1 - ρ) ^ e.val *
              baseOsc ⟨((2 ^ e.val * y.val) % q ^ n) / q,
                div_q_lt_pow_pred hq.pos hn1 (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩
          | none => 0) =
        (∑ e : Fin (dq q), (q : ℝ) * (1 - ρ) ^ e.val) * ∑ i : Fin (q ^ (n - 1)), baseOsc i := by
    rw [Finset.sum_mul]
    have hsplit : ∀ y : Fin (q ^ n),
        (match cosetExpQ q y.val with
        | some e =>
          (q : ℝ) * (1 - ρ) ^ e.val *
            baseOsc ⟨((2 ^ e.val * y.val) % q ^ n) / q,
              div_q_lt_pow_pred hq.pos hn1 (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩
        | none => 0) =
        ∑ e : Fin (dq q),
          if cosetExpQ q y.val = some e then
            (q : ℝ) * (1 - ρ) ^ e.val *
              baseOsc ⟨((2 ^ e.val * y.val) % q ^ n) / q,
                div_q_lt_pow_pred hq.pos hn1 (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩
          else 0 := by
      intro y
      cases hce : cosetExpQ q y.val with
      | none => simp
      | some e₀ =>
        simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hsub :
        ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ n) => cosetExpQ q y.val = some e),
            (q : ℝ) * (1 - ρ) ^ e.val *
              baseOsc ⟨((2 ^ e.val * y.val) % q ^ n) / q,
                div_q_lt_pow_pred hq.pos hn1 (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩ =
        ∑ x : {y : Fin (q ^ n) // cosetExpQ q y.val = some e},
            (q : ℝ) * (1 - ρ) ^ e.val *
              baseOsc ⟨((2 ^ e.val * x.1.val) % q ^ n) / q,
                div_q_lt_pow_pred hq.pos hn1 (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩ :=
      Finset.sum_subtype _ (p := fun y : Fin (q ^ n) => cosetExpQ q y.val = some e)
        (fun _ => by simp) _
    rw [hsub]
    exact Fintype.sum_bijective _ (coset_mul_pow2_bijective hq (by omega) hn1 e) _ _ (fun _ => rfl)
  -- Evaluate `∑ e : Fin (dq q), (1 - ρ)^e = (C1_q q lam)⁻¹`.
  have hgeom_dq : ∑ e : Fin (dq q), (1 - ρ) ^ e.val = (C1_q q lam)⁻¹ := by
    have hsr : ∑ e : Fin (dq q), (1 - ρ) ^ e.val = ∑ k ∈ Finset.range (dq q), (1 - ρ) ^ k :=
      Fin.sum_univ_eq_sum_range (fun k => (1 - ρ) ^ k) (dq q)
    rw [hsr, geom_sum_eq (ne_of_lt (by linarith : 1 - ρ < 1))]
    have hC1_eq : C1_q q lam = ρ / (1 - (1 - ρ) ^ dq q) := by
      unfold C1_q; rw [h1ρ, inv_pow]
    rw [hC1_eq, inv_div]
    have hden1 : (1 - ρ) - 1 = -ρ := by ring
    rw [hden1, div_neg, ← neg_div, neg_sub]
  unfold ringMeanQ baseMeanQ
  rw [hsum_fin]
  change ((∑ y : Fin (q ^ n),
      match cosetExpQ q y.val with
      | some e =>
        (q : ℝ) * (1 - ρ) ^ e.val *
          baseOsc ⟨((2 ^ e.val * y.val) % q ^ n) / q,
            div_q_lt_pow_pred hq.pos hn1 (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩
      | none => 0) / (q : ℝ) ^ n) =
    (C1_q q lam)⁻¹ * ((∑ i : Fin (q ^ (n - 1)), baseOsc i) / (q : ℝ) ^ (n - 1))
  rw [hsum_coset, ← Finset.mul_sum, hgeom_dq]
  have hqn : (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn1]
  rw [hqn]
  have hqne : (q : ℝ) ≠ 0 := by positivity
  have hqpow_ne : (q : ℝ) ^ (n - 1) ≠ 0 := by positivity
  field_simp [hqne, hqpow_ne]

/-- Word probability `P_ρ(w) = ρ^{|w|} (1 - ρ)^{∑ w}` on `List ℕ` (each entry `a` represents
gap `g = a + 1 ≥ 1`, so total gap is `w.sum + w.length`). -/
def wordProbQ (ρ : ℝ) (w : List ℕ) : ℝ :=
  ρ ^ w.length * (1 - ρ) ^ w.sum

lemma wordProbQ_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (w : List ℕ) :
    0 ≤ wordProbQ ρ w :=
  mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg (by linarith) _)

@[simp] lemma wordProbQ_nil (ρ : ℝ) : wordProbQ ρ [] = 1 := by simp [wordProbQ]

lemma wordProbQ_cons (ρ : ℝ) (a : ℕ) (w : List ℕ) :
    wordProbQ ρ (a :: w) = (ρ * (1 - ρ) ^ a) * wordProbQ ρ w := by
  unfold wordProbQ
  simp only [List.length_cons, List.sum_cons, pow_succ, pow_add]
  ring

lemma wordProbQ_append (ρ : ℝ) (u v : List ℕ) :
    wordProbQ ρ (u ++ v) = wordProbQ ρ u * wordProbQ ρ v := by
  unfold wordProbQ
  simp only [List.length_append, List.sum_append, pow_add]
  ring

/-- Multi-step `q`-adic Syracuse word pullback on `ZMod (q^(m + w.length))` (zero dependent casts!). -/
def wordStepZMod (q : Nat) : (w : List ℕ) → (m : Nat) →
    ZMod (q ^ (m + w.length)) → Option (ZMod (q ^ m))
  | [], _, y => some y
  | a :: w, m, y => (stepZMod q (m + w.length) a y).bind (wordStepZMod q w m)

lemma stepZMod_castZModPow {q n₁ n₂ : Nat} (h : n₁ = n₂) (a : Nat)
    (y : ZMod (q ^ (n₁ + 1))) :
    Option.map (castZModPow h) (stepZMod q n₁ a y) =
      stepZMod q n₂ a (castZModPow (congrArg (· + 1) h) y) := by
  subst h
  cases h1 : stepZMod q n₁ a y <;> simp [h1]

lemma wordStepZMod_append (q : Nat) (u v : List ℕ) (m : Nat)
    (y : ZMod (q ^ (m + (u ++ v).length))) :
    wordStepZMod q (u ++ v) m y =
      (wordStepZMod q u (m + v.length)
        (castZModPow (by rw [List.length_append, Nat.add_assoc, Nat.add_comm u.length v.length,
          ← Nat.add_assoc]) y)).bind (wordStepZMod q v m) := by
  induction u with
  | nil =>
    simp only [List.nil_append, wordStepZMod, Option.bind_some]
    congr 1
    exact (castZModPow_rfl y).symm
  | cons a u ih =>
    simp only [List.cons_append, wordStepZMod, Option.bind_assoc]
    have hlen : m + (u ++ v).length = m + v.length + u.length := by
      rw [List.length_append]; omega
    have hs2 := stepZMod_castZModPow (q := q) hlen a y
    cases hs : stepZMod q (m + (u ++ v).length) a y with
    | none =>
      rw [hs, Option.map_none] at hs2
      rw [← hs2]; rfl
    | some y' =>
      rw [hs, Option.map_some] at hs2
      rw [← hs2, Option.bind_some, Option.bind_some]
      exact ih y'

lemma projZMod_wordStepZMod {q : Nat} (hq : 3 ≤ q) (w : List ℕ) {n m : Nat} (hmn : m ≤ n)
    (y : ZMod (q ^ (n + w.length))) :
    Option.map (projZMod q n m hmn) (wordStepZMod q w n y) =
      wordStepZMod q w m (projZMod q (n + w.length) (m + w.length) (Nat.add_le_add_right hmn _) y) := by
  induction w with
  | nil => simp [wordStepZMod]
  | cons a w ih =>
    dsimp only [wordStepZMod]
    have hstep :
        Option.map (projZMod q (n + w.length) (m + w.length) (Nat.add_le_add_right hmn w.length))
          (stepZMod q (n + w.length) a y) =
        stepZMod q (m + w.length) a
          (projZMod q (n + (a :: w).length) (m + (a :: w).length)
            (Nat.add_le_add_right hmn (a :: w).length) y) :=
      projZMod_stepZMod hq (Nat.add_le_add_right hmn w.length) a y
    cases hs : stepZMod q (n + w.length) a y with
    | none =>
      rw [hs, Option.map_none] at hstep
      rw [← hstep]; rfl
    | some y' =>
      rw [hs, Option.map_some] at hstep
      rw [← hstep, Option.bind_some, Option.bind_some]
      exact ih y'

/-- Single-word transport operator on `ZMod (q^(m + w.length))`. -/
def wordTransportZMod (q : Nat) (ρ : ℝ) (w : List ℕ) (m : Nat)
    (g : ZMod (q ^ m) → ℝ) (y : ZMod (q ^ (m + w.length))) : ℝ :=
  (q : ℝ) ^ w.length * wordProbQ ρ w * Option.elim' 0 g (wordStepZMod q w m y)

/-- Exact ring-mean preservation of `wordTransportZMod`. -/
lemma ringMeanQ_wordTransportZMod {q : Nat} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) (ρ : ℝ)
    (w : List ℕ) (m : Nat) (g : ZMod (q ^ m) → ℝ) :
    ringMeanQ q (m + w.length) (wordTransportZMod q ρ w m g) =
      wordProbQ ρ w * ringMeanQ q m g := by
  induction w with
  | nil =>
    change (∑ y : ZMod (q ^ m), (q : ℝ) ^ 0 * wordProbQ ρ [] * g y) / (q : ℝ) ^ m =
      wordProbQ ρ [] * ((∑ y : ZMod (q ^ m), g y) / (q : ℝ) ^ m)
    simp [wordProbQ_nil]
  | cons a w ih =>
    unfold ringMeanQ wordTransportZMod
    simp only [List.length_cons, wordProbQ_cons, wordStepZMod]
    have hstep : ∀ y : ZMod (q ^ (m + (w.length + 1))),
        (q : ℝ) ^ (w.length + 1) * (ρ * (1 - ρ) ^ a * wordProbQ ρ w) *
            Option.elim' 0 g ((stepZMod q (m + w.length) a y).bind (wordStepZMod q w m)) =
        (q : ℝ) * (ρ * (1 - ρ) ^ a) *
          Option.elim' 0 (wordTransportZMod q ρ w m g) (stepZMod q (m + w.length) a y) := by
      intro y
      cases stepZMod q (m + w.length) a y with
      | none => simp
      | some y' =>
        unfold wordTransportZMod
        simp only [Option.bind_some, Option.elim'_some, pow_succ]
        ring
    have hsum_step :
        ∑ i : ZMod (q ^ (m + (w.length + 1))),
            Option.elim' 0 (wordTransportZMod q ρ w m g) (stepZMod q (m + w.length) a i) =
          ∑ z : ZMod (q ^ (m + w.length)), wordTransportZMod q ρ w m g z :=
      sum_stepZMod hq hq3 a (wordTransportZMod q ρ w m g)
    rw [Finset.sum_congr rfl fun y _ => hstep y, ← Finset.mul_sum, hsum_step]
    change (∑ y' : ZMod (q ^ (m + w.length)), wordTransportZMod q ρ w m g y') /
        (q : ℝ) ^ (m + w.length) = wordProbQ ρ w * ringMeanQ q m g at ih
    have hpos : (0 : ℝ) < (q : ℝ) ^ (m + w.length) := by positivity
    have hsum_w : ∑ y' : ZMod (q ^ (m + w.length)), wordTransportZMod q ρ w m g y' =
        (q : ℝ) ^ (m + w.length) * (wordProbQ ρ w * ringMeanQ q m g) := by
      have := (div_eq_iff hpos.ne').mp ih
      linarith
    have hqpow : (q : ℝ) ^ (m + (w.length + 1)) = (q : ℝ) * (q : ℝ) ^ (m + w.length) := by
      rw [← Nat.add_assoc, pow_succ']
    rw [hsum_w, hqpow]
    unfold ringMeanQ
    have hqne : (q : ℝ) ≠ 0 := by positivity
    field_simp [hqne, hpos.ne']

/-- Exact characterization of the base coset `resQ`: `(2 * y).val % q = 1 ↔ ∃ i, y = resQ i`. -/
lemma two_mul_val_mod_q_eq_one_iff_resQ {q n : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    (y : ZMod (q ^ (n + 1))) :
    (2 * y).val % q = 1 ↔
      ∃ i : Fin (q ^ n), y = ((resQ q (n + 1) i : Nat) : ZMod (q ^ (n + 1))) := by
  have : NeZero (q ^ (n + 1)) := neZero_pow_of_one_le (by omega) (n + 1)
  have hodd := prime_odd_of_three_le hq hq3
  have hdvd : q ∣ q ^ (n + 1) := ⟨q ^ n, by rw [pow_succ']⟩
  have h2val : (2 * y).val % q = (2 * y.val) % q := by
    have h1 : (2 * y).val = (2 * y.val) % q ^ (n + 1) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ZMod.val_natCast]
    rw [h1, Nat.mod_mod_of_dvd _ hdvd]
  rw [h2val]
  constructor
  · intro h1
    have h1' : (2 * (y.val % q)) % q = 1 := by
      rw [Nat.mul_mod 2 (y.val % q) q, Nat.mod_mod, ← Nat.mul_mod 2 y.val q]; exact h1
    have hlt : y.val % q < q := Nat.mod_lt y.val hq.pos
    have hy_mod : y.val % q = (q + 1) / 2 := by
      have h2h := two_mul_halfMod hodd
      by_cases hsm : 2 * (y.val % q) < q
      · rw [Nat.mod_eq_of_lt hsm] at h1'; omega
      · have hsub : (2 * (y.val % q)) % q = 2 * (y.val % q) - q := by
          have heq : 2 * (y.val % q) = (2 * (y.val % q) - q) + 1 * q := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h1'; omega
    let i : Fin (q ^ n) := ⟨y.val / q, div_q_lt_pow_pred hq.pos (Nat.succ_pos n) y.val_lt⟩
    refine ⟨i, ?_⟩
    have hres : resQ q (n + 1) i = y.val := by
      unfold resQ; dsimp only [i]
      have hdm := Nat.div_add_mod y.val q
      omega
    rw [hres, ZMod.natCast_zmod_val]
  · rintro ⟨i, rfl⟩
    have hlt : resQ q (n + 1) i < q ^ (n + 1) := resQ_lt hq3 (Nat.succ_pos n) i
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact two_mul_resQ_mod_q (k := n + 1) hq hq3 i

/-- Base-coset mean of `q⁻¹ * wordTransportZMod (0 :: u)` equals `wordProbQ (0 :: u) * ringMeanQ g`
because `stepZMod _ 0` is supported strictly on the `resQ` coset! -/
lemma baseMeanQ_wordTransportZMod_zeroHead {q : Nat} [NeZero q] (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    (ρ : ℝ) (u : List ℕ) (m : Nat) (g : ZMod (q ^ m) → ℝ) :
    baseMeanQ q (m + (0 :: u).length)
      (fun i => (q : ℝ)⁻¹ * wordTransportZMod q ρ (0 :: u) m g
        ((resQ q (m + (0 :: u).length) i : Nat) : ZMod (q ^ (m + (0 :: u).length)))) =
      wordProbQ ρ (0 :: u) * ringMeanQ q m g := by
  have hodd := prime_odd_of_three_le hq hq3
  set n : Nat := m + u.length
  have hsum_eq :
      ∑ i : Fin (q ^ n), wordTransportZMod q ρ (0 :: u) m g
          ((resQ q (n + 1) i : Nat) : ZMod (q ^ (n + 1))) =
        ∑ y : ZMod (q ^ (n + 1)), wordTransportZMod q ρ (0 :: u) m g y := by
    let emb : Fin (q ^ n) → ZMod (q ^ (n + 1)) := fun i =>
      ((resQ q (n + 1) i : Nat) : ZMod (q ^ (n + 1)))
    have hemb_inj : Function.Injective emb := by
      intro i j hij
      have h1 := congrArg ZMod.val hij
      dsimp only [emb] at h1
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (resQ_lt hq3 (Nat.succ_pos n) i),
        Nat.mod_eq_of_lt (resQ_lt hq3 (Nat.succ_pos n) j)] at h1
      exact resQ_injective hq3 h1
    rw [← Finset.sum_image (f := wordTransportZMod q ρ (0 :: u) m g)
      (fun i _ j _ h => hemb_inj h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy_not => ?_
    have hnot_mod : (2 * y).val % q ≠ 1 := by
      intro hmod
      rcases (two_mul_val_mod_q_eq_one_iff_resQ hq hq3 y).mp hmod with ⟨i, rfl⟩
      exact hy_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    unfold wordTransportZMod wordStepZMod stepZMod
    simp only [zero_add, pow_one, hnot_mod, ↓reduceIte, Option.bind_none, Option.elim'_none,
      mul_zero]
  unfold baseMeanQ
  simp only [List.length_cons]
  rw [← Finset.mul_sum]
  change ((q : ℝ)⁻¹ * ∑ i : Fin (q ^ n),
      wordTransportZMod q ρ (0 :: u) m g ((resQ q (n + 1) i : Nat) : ZMod (q ^ (n + 1)))) /
      (q : ℝ) ^ n = wordProbQ ρ (0 :: u) * ringMeanQ q m g
  rw [hsum_eq]
  have hrm : (∑ y : ZMod (q ^ (n + 1)), wordTransportZMod q ρ (0 :: u) m g y) / (q : ℝ) ^ (n + 1) =
      wordProbQ ρ (0 :: u) * ringMeanQ q m g :=
    ringMeanQ_wordTransportZMod hodd hq3 ρ (0 :: u) m g
  rw [← hrm]
  have hqpow : (q : ℝ) ^ (n + 1) = (q : ℝ) * (q : ℝ) ^ n := by rw [pow_succ']
  have hqne : (q : ℝ) ≠ 0 := by positivity
  have hqn_ne : (q : ℝ) ^ n ≠ 0 := by positivity
  rw [hqpow]
  field_simp [hqne, hqn_ne]

/-- Finite-family transport operator on `ZMod (q^(m + d))` for uniform-length `s : Finset (List ℕ)`. -/
def familyTransportZMod (q : Nat) (ρ : ℝ) (s : Finset (List ℕ)) (d m : Nat)
    (g : ZMod (q ^ m) → ℝ) (y : ZMod (q ^ (m + d))) : ℝ :=
  ∑ w ∈ s, if hw : w.length = d then
    wordTransportZMod q ρ w m g (castZModPow (by rw [hw]) y)
  else 0

lemma ringMeanQ_familyTransportZMod {q : Nat} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) (ρ : ℝ)
    (s : Finset (List ℕ)) (d m : Nat) (hlen : ∀ w ∈ s, w.length = d)
    (g : ZMod (q ^ m) → ℝ) :
    ringMeanQ q (m + d) (familyTransportZMod q ρ s d m g) =
      (∑ w ∈ s, wordProbQ ρ w) * ringMeanQ q m g := by
  unfold ringMeanQ familyTransportZMod
  rw [Finset.sum_comm, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hwd : w.length = d := hlen w hw
  simp only [hwd, ↓reduceDIte]
  subst d
  simp_rw [castZModPow_rfl]
  exact ringMeanQ_wordTransportZMod hq hq3 ρ w m g

lemma baseMeanQ_familyTransportZMod_zeroHead {q : Nat} [NeZero q] (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    (ρ : ℝ) (s : Finset (List ℕ)) (d m : Nat)
    (hlen : ∀ w ∈ s, w.length = d) (hzero : ∀ w ∈ s, w.head? = some 0)
    (g : ZMod (q ^ m) → ℝ) :
    baseMeanQ q (m + d)
      (fun i => (q : ℝ)⁻¹ * familyTransportZMod q ρ s d m g
        ((resQ q (m + d) i : Nat) : ZMod (q ^ (m + d)))) =
      (∑ w ∈ s, wordProbQ ρ w) * ringMeanQ q m g := by
  unfold baseMeanQ familyTransportZMod
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hwd : w.length = d := hlen w hw
  have hwh : w.head? = some 0 := hzero w hw
  cases w with
  | nil => simp at hwh
  | cons a u =>
    simp only [List.head?_cons, Option.some.injEq] at hwh
    subst a
    simp only [hwd, ↓reduceDIte]
    subst d
    simp_rw [castZModPow_rfl]
    exact baseMeanQ_wordTransportZMod_zeroHead hq hq3 ρ u m g

/-- Exact sub-density domination on `ZMod (q^(m + d))`: for ANY finite family `s` of length-`d`
words, `familyTransportZMod s d m (ringDensityQ m) y ≤ ringDensityQ (m + d) y`. -/
theorem familyTransportZMod_le_ringDensityQ {q : Nat} (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (s : Finset (List ℕ)) (d m : Nat)
    (hlen : ∀ w ∈ s, w.length = d) (y : ZMod (q ^ (m + d))) :
    familyTransportZMod q ρ s d m (ringDensityQ q ρ m) y ≤ ringDensityQ q ρ (m + d) y := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hrd_nn : ∀ k z, 0 ≤ ringDensityQ q ρ k z := fun _ _ =>
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  induction d generalizing s with
  | zero =>
    unfold familyTransportZMod
    by_cases hnil : ([] : List ℕ) ∈ s
    · have hsub : s = {[]} := by
        ext w; simp only [Finset.mem_singleton]
        exact ⟨fun hw => List.eq_nil_of_length_eq_zero (hlen w hw), fun h => h ▸ hnil⟩
      rw [hsub, Finset.sum_singleton]
      simp [wordTransportZMod, wordStepZMod]
    · have hempty : s = ∅ := by
        ext w; simp only [Finset.notMem_empty, iff_false]
        intro hw; exact hnil (List.eq_nil_of_length_eq_zero (hlen w hw) ▸ hw)
      rw [hempty, Finset.sum_empty]
      exact hrd_nn _ _
  | succ d ih =>
    let heads : Finset ℕ := s.image (fun w => w.headD 0)
    let tailSet (a : ℕ) : Finset (List ℕ) :=
      (s.filter fun w => w.head? = some a).image List.tail
    have htail_len : ∀ a, ∀ u ∈ tailSet a, u.length = d := by
      intro a u hu
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨hws, hwh⟩
      have hlw := hlen w hws
      cases w with
      | nil => simp at hwh
      | cons b u' => simp at hlw ⊢; exact hlw
    have hsplit :
        familyTransportZMod q ρ s (d + 1) m (ringDensityQ q ρ m) y =
          ∑ a ∈ heads,
            (q : ℝ) * (ρ * (1 - ρ) ^ a) *
              Option.elim' 0
                (familyTransportZMod q ρ (tailSet a) d m (ringDensityQ q ρ m))
                (stepZMod q (m + d) a y) := by
      have hfib :
          familyTransportZMod q ρ s (d + 1) m (ringDensityQ q ρ m) y =
            ∑ a ∈ heads, ∑ w ∈ s.filter (fun w => w.headD 0 = a),
              if hw : w.length = d + 1 then
                wordTransportZMod q ρ w m (ringDensityQ q ρ m) (castZModPow (by rw [hw]) y)
              else 0 := by
        unfold familyTransportZMod
        exact (Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem _ hw) _).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinj : Set.InjOn List.tail ((s.filter fun w => w.headD 0 = a) : Set (List ℕ)) := by
        intro w1 hw1 w2 hw2 htail
        rcases Finset.mem_filter.mp hw1 with ⟨hw1s, hw1h⟩
        rcases Finset.mem_filter.mp hw2 with ⟨hw2s, hw2h⟩
        have h1 := hlen w1 hw1s
        have h2 := hlen w2 hw2s
        cases w1 with
        | nil => simp at h1
        | cons b1 u1 =>
          cases w2 with
          | nil => simp at h2
          | cons b2 u2 =>
            simp only [List.headD_cons] at hw1h hw2h
            simp only [List.tail_cons] at htail
            rw [hw1h, hw2h, htail]
      have hsub_img : (s.filter fun w => w.headD 0 = a).image List.tail = tailSet a := by
        ext u
        simp only [tailSet, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨w, ⟨hws, hwh⟩, rfl⟩
          have h1 := hlen w hws
          cases w with
          | nil => simp at h1
          | cons b u' =>
            simp only [List.headD_cons] at hwh
            exact ⟨b :: u', ⟨hws, by simp [hwh]⟩, rfl⟩
        · rintro ⟨w, ⟨hws, hwh⟩, rfl⟩
          cases w with
          | nil => simp at hwh
          | cons b u' =>
            simp only [List.head?_cons, Option.some.injEq] at hwh
            exact ⟨b :: u', ⟨hws, by simp [hwh]⟩, rfl⟩
      cases hs : stepZMod q (m + d) a y with
      | none =>
        simp only [Option.elim'_none, mul_zero]
        refine Finset.sum_eq_zero fun w hw => ?_
        rcases Finset.mem_filter.mp hw with ⟨hws, hwh⟩
        have hlw := hlen w hws
        cases w with
        | nil => simp at hlw
        | cons b u =>
          simp only [List.headD_cons] at hwh
          subst b
          have hu_len : u.length = d := by simpa using hlw
          simp only [hlw, ↓reduceDIte]
          unfold wordTransportZMod wordStepZMod
          have hstep_cast : stepZMod q (m + u.length) a (castZModPow (by rw [hu_len]; omega) y) = none := by
            subst d; rw [castZModPow_rfl]; exact hs
          rw [hstep_cast]; simp
      | some y' =>
        simp only [Option.elim'_some]
        unfold familyTransportZMod
        rw [Finset.mul_sum, ← hsub_img, Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun w hw => ?_
        rcases Finset.mem_filter.mp hw with ⟨hws, hwh⟩
        have hlw := hlen w hws
        cases w with
        | nil => simp at hlw
        | cons b u =>
          simp only [List.headD_cons] at hwh
          subst b
          have hu_len : u.length = d := by simpa using hlw
          subst d
          dsimp only [List.tail_cons]
          simp only [hlw, ↓reduceDIte, castZModPow_self]
          unfold wordTransportZMod
          simp only [List.length_cons, wordProbQ_cons, wordStepZMod, hs, Option.bind_some]
          have h_eq : ∀ z : ZMod (q ^ (m + u.length)), z = y' →
              (q : ℝ) ^ (u.length + 1) * (ρ * (1 - ρ) ^ a * wordProbQ ρ u) *
                  Option.elim' 0 (ringDensityQ q ρ m) (wordStepZMod q u m y') =
                (q : ℝ) * (ρ * (1 - ρ) ^ a) *
                  ((q : ℝ) ^ u.length * wordProbQ ρ u *
                    Option.elim' 0 (ringDensityQ q ρ m) (wordStepZMod q u m z)) := by
            rintro _ rfl; rw [pow_succ]; ring
          exact h_eq _ (castZModPow_self _ y')
    rw [hsplit]
    have hstep_le :
        ∑ a ∈ heads,
            (q : ℝ) * (ρ * (1 - ρ) ^ a) *
              Option.elim' 0
                (familyTransportZMod q ρ (tailSet a) d m (ringDensityQ q ρ m))
                (stepZMod q (m + d) a y) ≤
          ∑ a ∈ heads,
            (q : ℝ) * (ρ * (1 - ρ) ^ a) *
              Option.elim' 0 (ringDensityQ q ρ (m + d)) (stepZMod q (m + d) a y) := by
      refine Finset.sum_le_sum fun a _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (mul_nonneg hρ0.le (pow_nonneg h1ρ.le a)))
      cases stepZMod q (m + d) a y with
      | none => exact le_rfl
      | some y' => exact ih (tailSet a) (htail_len a) y'
    refine hstep_le.trans ?_
    have hhs := ringDensityQ_one_step_tsum hq hq3 (m + d) hρ0 hρ1 y
    have hterm_nn : ∀ a : Nat,
        0 ≤ (q : ℝ) * (ρ * (1 - ρ) ^ a) *
          Option.elim' 0 (ringDensityQ q ρ (m + d)) (stepZMod q (m + d) a y) := fun a => by
      refine mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hρ0.le (pow_nonneg h1ρ.le a))) ?_
      cases stepZMod q (m + d) a y with
      | none => exact le_rfl
      | some y' => exact hrd_nn _ _
    have hsum_le := hhs.summable.sum_le_tsum heads (fun a _ => hterm_nn a)
    rwa [hhs.tsum_eq] at hsum_le

/-- Concatenation product of two finite word families `s₁ · s₂ := {u ++ v | u ∈ s₁, v ∈ s₂}`. -/
def concatFamilies (s₁ s₂ : Finset (List ℕ)) : Finset (List ℕ) :=
  (s₁ ×ˢ s₂).image fun p => p.1 ++ p.2

lemma concatFamilies_len {s₁ s₂ : Finset (List ℕ)} {d₁ d₂ : Nat}
    (h₁ : ∀ u ∈ s₁, u.length = d₁) (h₂ : ∀ v ∈ s₂, v.length = d₂) :
    ∀ w ∈ concatFamilies s₁ s₂, w.length = d₁ + d₂ := by
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨⟨u, v⟩, huv, rfl⟩
  rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
  rw [List.length_append, h₁ u hu, h₂ v hv]

lemma concatFamilies_head {s₁ s₂ : Finset (List ℕ)} {a : ℕ}
    (h₁ : ∀ u ∈ s₁, u.head? = some a) :
    ∀ w ∈ concatFamilies s₁ s₂, w.head? = some a := by
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨⟨u, v⟩, huv, rfl⟩
  rcases Finset.mem_product.mp huv with ⟨hu, _⟩
  have h := h₁ u hu
  cases u with
  | nil => simp at h
  | cons b u' => simpa using h

lemma concatFamilies_inj {s₁ s₂ : Finset (List ℕ)} {d₁ : Nat}
    (h₁ : ∀ u ∈ s₁, u.length = d₁) :
    Set.InjOn (fun p : List ℕ × List ℕ => p.1 ++ p.2) ((s₁ ×ˢ s₂ : Finset _) : Set _) := by
  rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
  rcases Finset.mem_product.mp h1 with ⟨hu1, _⟩
  rcases Finset.mem_product.mp h2 with ⟨hu2, _⟩
  have hlen : u₁.length = u₂.length := (h₁ u₁ hu1).trans (h₁ u₂ hu2).symm
  rcases List.append_inj heq hlen with ⟨rfl, rfl⟩
  rfl

lemma sum_wordProbQ_concatFamilies (ρ : ℝ) {s₁ s₂ : Finset (List ℕ)} {d₁ : Nat}
    (h₁ : ∀ u ∈ s₁, u.length = d₁) :
    ∑ w ∈ concatFamilies s₁ s₂, wordProbQ ρ w =
      (∑ u ∈ s₁, wordProbQ ρ u) * (∑ v ∈ s₂, wordProbQ ρ v) := by
  unfold concatFamilies
  rw [Finset.sum_image (concatFamilies_inj h₁), Finset.sum_product]
  simp_rw [wordProbQ_append, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Exact operator composition identity `T_{s₁ · s₂} g = T_{s₁} (T_{s₂} g)` on `ZMod`. -/
theorem familyTransportZMod_concat (q : Nat) (ρ : ℝ)
    (s₁ s₂ : Finset (List ℕ)) (d₁ d₂ m : Nat)
    (h₁ : ∀ u ∈ s₁, u.length = d₁) (h₂ : ∀ v ∈ s₂, v.length = d₂)
    (g : ZMod (q ^ m) → ℝ) (y : ZMod (q ^ (m + (d₁ + d₂)))) :
    familyTransportZMod q ρ (concatFamilies s₁ s₂) (d₁ + d₂) m g y =
      familyTransportZMod q ρ s₁ d₁ (m + d₂)
        (familyTransportZMod q ρ s₂ d₂ m g)
        (castZModPow (by omega) y) := by
  unfold familyTransportZMod concatFamilies
  rw [Finset.sum_image (concatFamilies_inj h₁), Finset.sum_product]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu_len : u.length = d₁ := h₁ u hu
  simp only [hu_len, ↓reduceDIte]
  unfold wordTransportZMod
  cases hstep : wordStepZMod q u (m + d₂) (castZModPow (by rw [hu_len]) (castZModPow (by omega) y)) with
  | none =>
    simp only [Option.elim'_none, mul_zero]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hv_len : v.length = d₂ := h₂ v hv
    have huv_len : (u ++ v).length = d₁ + d₂ := by rw [List.length_append, hu_len, hv_len]
    simp only [huv_len, ↓reduceDIte]
    rw [wordStepZMod_append]
    have hstep' : wordStepZMod q u (m + v.length)
        (castZModPow (by rw [List.length_append, Nat.add_assoc, Nat.add_comm u.length v.length,
          ← Nat.add_assoc]) (castZModPow (b := m + (u ++ v).length) (by rw [huv_len]) y)) = none := by
      subst d₁; subst d₂
      simpa [castZModPow_comp] using hstep
    rw [hstep']; simp
  | some y' =>
    simp only [Option.elim'_some]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_len : v.length = d₂ := h₂ v hv
    have huv_len : (u ++ v).length = d₁ + d₂ := by rw [List.length_append, hu_len, hv_len]
    simp only [huv_len, hv_len, ↓reduceDIte]
    rw [wordStepZMod_append, wordProbQ_append, pow_add]
    have hstep' : wordStepZMod q u (m + v.length)
        (castZModPow (by rw [List.length_append, Nat.add_assoc, Nat.add_comm u.length v.length,
          ← Nat.add_assoc]) (castZModPow (b := m + (u ++ v).length) (by rw [huv_len]) y)) =
        some (castZModPow (by rw [hv_len]) y') := by
      subst d₁; subst d₂
      simpa [castZModPow_comp] using hstep
    rw [hstep', Option.bind_some, hu_len]
    ring

/-- Projection compatibility of `familyTransportZMod`: `T_s(g ∘ proj) = (T_s g) ∘ proj`. -/
lemma familyTransportZMod_comp_proj {q : Nat} (hq : 3 ≤ q) (ρ : ℝ)
    (s : Finset (List ℕ)) (d n m : Nat) (hmn : m ≤ n)
    (hlen : ∀ w ∈ s, w.length = d) (g : ZMod (q ^ m) → ℝ)
    (y : ZMod (q ^ (n + d))) :
    familyTransportZMod q ρ s d n (fun z => g (projZMod q n m hmn z)) y =
      familyTransportZMod q ρ s d m g
        (projZMod q (n + d) (m + d) (Nat.add_le_add_right hmn d) y) := by
  unfold familyTransportZMod
  refine Finset.sum_congr rfl fun w hw => ?_
  have hwd : w.length = d := hlen w hw
  simp only [hwd, ↓reduceDIte]
  unfold wordTransportZMod
  congr 1
  have hproj := projZMod_wordStepZMod hq w hmn (castZModPow (by rw [hwd]) y)
  have hcast :
      projZMod q (n + w.length) (m + w.length) (Nat.add_le_add_right hmn w.length)
        (castZModPow (by rw [hwd]) y) =
      castZModPow (by rw [hwd]) (projZMod q (n + d) (m + d) (Nat.add_le_add_right hmn d) y) := by
    subst d; simp
  rw [hcast] at hproj
  rw [← hproj]
  cases wordStepZMod q w n (castZModPow (by rw [hwd]) y) <;> rfl

lemma ringDensityQ_castZModPow {q m₁ m₂ : Nat} (ρ : ℝ) (hm : m₁ = m₂) (z : ZMod (q ^ m₁)) :
    ringDensityQ q ρ m₁ z = ringDensityQ q ρ m₂ (castZModPow hm z) := by
  subst hm; simp

lemma familyTransportZMod_eq_of_eq {q : Nat} {ρ : ℝ} {s₁ s₂ : Finset (List ℕ)}
    {d₁ d₂ m₁ m₂ : Nat} (hs : s₁ = s₂) (hd : d₁ = d₂) (hm : m₁ = m₂)
    (g₁ : ZMod (q ^ m₁) → ℝ) (g₂ : ZMod (q ^ m₂) → ℝ)
    (hg : ∀ z, g₁ z = g₂ (castZModPow hm z)) (y : ZMod (q ^ (m₁ + d₁))) :
    familyTransportZMod q ρ s₁ d₁ m₁ g₁ y =
      familyTransportZMod q ρ s₂ d₂ m₂ g₂ (castZModPow (by rw [hm, hd]) y) := by
  subst hs; subst hd; subst hm
  have hgeq : g₁ = g₂ := funext fun z => by simpa using hg z
  subst hgeq; simp

/-- Linearity of `familyTransportZMod` in the target function `g`. -/
lemma familyTransportZMod_sub (q : Nat) (ρ : ℝ)
    (s : Finset (List ℕ)) (d m : Nat)
    (g₁ g₂ : ZMod (q ^ m) → ℝ) (y : ZMod (q ^ (m + d))) :
    familyTransportZMod q ρ s d m (fun z => g₁ z - g₂ z) y =
      familyTransportZMod q ρ s d m g₁ y - familyTransportZMod q ρ s d m g₂ y := by
  unfold familyTransportZMod
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · unfold wordTransportZMod
    cases wordStepZMod q w m _ with
    | none => simp
    | some z => simp; ring
  · ring

/-- Exact `ZMod` fiber-kernel mass of `s` at output `y ∈ ZMod (q^(m+d))` and target `z ∈ ZMod (q^m)`:
`q^{m+d} * ∑_{w ∈ s, |w| = d, wordStepZMod w y = some z} P_ρ(w)` — identical to `K_true(d, m)`. -/
def familyKernelMassZMod (q : Nat) (ρ : ℝ) (s : Finset (List ℕ)) (d m : Nat)
    (y : ZMod (q ^ (m + d))) (z : ZMod (q ^ m)) : ℝ :=
  (q : ℝ) ^ (m + d) *
    ∑ w ∈ s, if hw : w.length = d then
      if wordStepZMod q w m (castZModPow (by rw [hw]) y) = some z then wordProbQ ρ w else 0
    else 0

/-- Exact `L¹ → L^∞` kernel bound for `familyTransportZMod`. -/
theorem abs_familyTransportZMod_le {q : Nat} [NeZero q] (hq : 3 ≤ q) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (s : Finset (List ℕ)) (d m : Nat) (hlen : ∀ w ∈ s, w.length = d)
    (K : ℝ) (hK : ∀ (y : ZMod (q ^ (m + d))) (z : ZMod (q ^ m)),
      familyKernelMassZMod q ρ s d m y z ≤ K)
    (g : ZMod (q ^ m) → ℝ) (y : ZMod (q ^ (m + d))) :
    |familyTransportZMod q ρ s d m g y| ≤ K * ringMeanQ q m (fun z => |g z|) := by
  have hqpos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  have hqsplit : (q : ℝ) ^ m * (q : ℝ) ^ d = (q : ℝ) ^ (m + d) := (pow_add (q : ℝ) m d).symm
  have htri : |familyTransportZMod q ρ s d m g y| ≤
      ∑ w ∈ s, if hw : w.length = d then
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
  refine htri.trans ?_
  have hfib :
      (∑ w ∈ s, if hw : w.length = d then
          (q : ℝ) ^ d * wordProbQ ρ w *
            Option.elim' 0 (fun z => |g z|) (wordStepZMod q w m (castZModPow (by rw [hw]) y))
        else 0) =
      ∑ z : ZMod (q ^ m),
        (familyKernelMassZMod q ρ s d m y z / (q : ℝ) ^ m) * |g z| := by
    have h1 : ∀ w ∈ s,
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
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold familyKernelMassZMod
    rw [← hqsplit]
    have hdiv : ((q : ℝ) ^ m * (q : ℝ) ^ d *
        ∑ w ∈ s, if hw : w.length = d then
          if wordStepZMod q w m (castZModPow (by rw [hw]) y) = some z then wordProbQ ρ w else 0
        else 0) / (q : ℝ) ^ m * |g z| =
      (q : ℝ) ^ d *
        (∑ w ∈ s, if hw : w.length = d then
          if wordStepZMod q w m (castZModPow (by rw [hw]) y) = some z then wordProbQ ρ w else 0
        else 0) * |g z| := by
      field_simp [hqpos.ne']
    rw [hdiv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  rw [hfib]
  unfold ringMeanQ
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun z _ => ?_
  have hKr := hK y z
  have hdiv : familyKernelMassZMod q ρ s d m y z / (q : ℝ) ^ m * |g z| ≤
      K / (q : ℝ) ^ m * |g z| :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hKr hqpos.le) (abs_nonneg _)
  linarith [show K / (q : ℝ) ^ m * |g z| = K * |g z| / (q : ℝ) ^ m by ring]

/-! ## 2. MGF Chernoff Block Acceptance for I.i.d. `Geom(ρ)` Words -/

/-- Product `HasSum` over `Fin b → ℕ` for a nonnegative summable sequence `f : ℕ → ℝ`. -/
lemma hasSum_fin_pi {f : ℕ → ℝ} {s : ℝ} (hf : HasSum f s) :
    ∀ b : ℕ, HasSum (fun g : Fin b → ℕ => ∏ i : Fin b, f (g i)) (s ^ b)
  | 0 => by
    have hfun : (fun g : Fin 0 → ℕ => ∏ i : Fin 0, f (g i)) = fun _ => 1 := by ext; simp
    rw [hfun, pow_zero]
    simp
  | b + 1 => by
    have ih := hasSum_fin_pi hf b
    have hprod := hf.mul ih (summable_mul_of_summable_norm hf.summable.norm ih.summable.norm)
    rw [← pow_succ'] at hprod
    let e : (ℕ × (Fin b → ℕ)) ≃ (Fin (b + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun g => (g 0, Fin.tail g)
        left_inv := fun ⟨a, g⟩ => Prod.ext rfl (by ext i; simp [Fin.tail])
        right_inv := fun g => by ext i; exact Fin.cases rfl (fun _ => rfl) i }
    rw [← e.hasSum_iff]
    refine hprod.congr_fun fun ⟨a, g⟩ => ?_
    simp [e, Fin.prod_univ_succ]

/-- Exact MGF of `Geom(ρ)` (`g = a + 1 ≥ 1`): `M_ρ(t) = ρ e^t / (1 - (1 - ρ) e^t)` for `(1-ρ)e^t < 1`. -/
lemma hasSum_geom_mgf {ρ t : ℝ} (_hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht : (1 - ρ) * Real.exp t < 1) :
    HasSum (fun a : ℕ => ρ * (1 - ρ) ^ a * Real.exp (t * ((a : ℝ) + 1)))
      (ρ * Real.exp t / (1 - (1 - ρ) * Real.exp t)) := by
  have hrew : (fun a : ℕ => ρ * (1 - ρ) ^ a * Real.exp (t * ((a : ℝ) + 1))) =
      fun a => (ρ * Real.exp t) * ((1 - ρ) * Real.exp t) ^ a := by
    ext a
    rw [mul_pow, ← Real.exp_natCast_mul]
    have hexp : Real.exp (t * ((a : ℝ) + 1)) = Real.exp t * Real.exp ((a : ℝ) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hrew]
  have hnn : 0 ≤ (1 - ρ) * Real.exp t := mul_nonneg (by linarith) (Real.exp_pos t).le
  have hg := hasSum_geometric_of_lt_one hnn ht
  simpa [div_eq_mul_inv] using hg.mul_left (ρ * Real.exp t)

/-- Elementary quadratic cumulant bound: whenever `(1 - ρ) e^t ≤ 1 - ρ / 2`,
`log M_ρ(t) - t / ρ ≤ (2 / ρ^2) * t^2`. -/
lemma geom_cumulant_quadratic_bound {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht_hi : (1 - ρ) * Real.exp t ≤ 1 - ρ / 2) :
    Real.log (ρ * Real.exp t / (1 - (1 - ρ) * Real.exp t)) - t / ρ ≤ (2 / ρ ^ 2) * t ^ 2 := by
  let f : ℝ → ℝ := fun u => Real.log (ρ * Real.exp u / (1 - (1 - ρ) * Real.exp u)) - u / ρ
  let df : ℝ → ℝ := fun u => 1 / (1 - (1 - ρ) * Real.exp u) - 1 / ρ
  have hf0 : f 0 = 0 := by simp [f, div_self hρ0.ne']
  have hdf0 : df 0 = 0 := by simp [df]
  have hbound_exp : ∀ u : ℝ, u ≤ max 0 t → (1 - ρ) * Real.exp u ≤ 1 - ρ / 2 := by
    intro u hu
    rcases le_max_iff.mp hu with hu0 | hut
    · have hexp : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0
      have := mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ 1 - ρ)
      linarith
    · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hut) (by linarith : 0 ≤ 1 - ρ)).trans ht_hi
  have hderiv_f : ∀ u : ℝ, u ≤ max 0 t → HasDerivAt f (df u) u := by
    intro u hu
    have hdu : 0 < 1 - (1 - ρ) * Real.exp u := by linarith [hbound_exp u hu]
    have hrew : f =ᶠ[𝓝 u] fun x => Real.log ρ + x - Real.log (1 - (1 - ρ) * Real.exp x) - x / ρ := by
      have hopen : IsOpen {x : ℝ | 0 < 1 - (1 - ρ) * Real.exp x} :=
        isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul Real.continuous_exp))
      filter_upwards [hopen.mem_nhds hdu] with x (hx : 0 < 1 - (1 - ρ) * Real.exp x)
      dsimp only [f]
      rw [Real.log_div (mul_pos hρ0 (Real.exp_pos x)).ne' hx.ne',
        Real.log_mul hρ0.ne' (Real.exp_pos x).ne', Real.log_exp]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
    have h1 : HasDerivAt (fun x : ℝ => Real.log ρ + x) 1 u := by
      simpa using (hasDerivAt_id u).const_add (Real.log ρ)
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - (1 - ρ) * Real.exp x))
        ((1 - (1 - ρ) * Real.exp u)⁻¹ * (-(1 - ρ) * Real.exp u)) u := by
      have hi : HasDerivAt (fun x : ℝ => 1 - (1 - ρ) * Real.exp x) (-(1 - ρ) * Real.exp u) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub ((Real.hasDerivAt_exp u).const_mul (1 - ρ)) using 1
        ring
      exact (Real.hasDerivAt_log hdu.ne').comp u hi
    have h3 : HasDerivAt (fun x : ℝ => x / ρ) (1 / ρ) u := by
      simpa using (hasDerivAt_id u).div_const ρ
    convert (h1.sub h2).sub h3 using 1
    dsimp only [df]
    field_simp [hdu.ne', hρ0.ne']
    ring
  have hderiv_df : ∀ u : ℝ, u ≤ max 0 t →
      HasDerivAt df ((1 - ρ) * Real.exp u / (1 - (1 - ρ) * Real.exp u) ^ 2) u := by
    intro u hu
    have hdu : 0 < 1 - (1 - ρ) * Real.exp u := by linarith [hbound_exp u hu]
    have hi : HasDerivAt (fun x : ℝ => 1 - (1 - ρ) * Real.exp x) (-(1 - ρ) * Real.exp u) u := by
      convert (hasDerivAt_const u (1 : ℝ)).sub ((Real.hasDerivAt_exp u).const_mul (1 - ρ)) using 1
      ring
    have hinv : HasDerivAt (fun x : ℝ => (1 - (1 - ρ) * Real.exp x)⁻¹)
        (-(-(1 - ρ) * Real.exp u) / (1 - (1 - ρ) * Real.exp u) ^ 2) u := hi.inv hdu.ne'
    convert hinv.sub (hasDerivAt_const u (1 / ρ)) using 1
    · ext x; simp [df]
    · ring
  have hddf_le : ∀ u : ℝ, u ≤ max 0 t →
      (1 - ρ) * Real.exp u / (1 - (1 - ρ) * Real.exp u) ^ 2 ≤ 4 / ρ ^ 2 := by
    intro u hu
    have hb := hbound_exp u hu
    have hnum : (1 - ρ) * Real.exp u ≤ 1 := by linarith
    have hden_lb : ρ / 2 ≤ 1 - (1 - ρ) * Real.exp u := by linarith
    have hsq_lb : (ρ / 2) ^ 2 ≤ (1 - (1 - ρ) * Real.exp u) ^ 2 := by nlinarith
    have hpos1 : 0 < (ρ / 2) ^ 2 := by positivity
    calc
      (1 - ρ) * Real.exp u / (1 - (1 - ρ) * Real.exp u) ^ 2
        ≤ 1 / (ρ / 2) ^ 2 := div_le_div₀ zero_le_one hnum hpos1 hsq_lb
      _ = 4 / ρ ^ 2 := by field_simp [hρ0.ne']; ring
  let h : ℝ → ℝ := fun u => f u - (2 / ρ ^ 2) * u ^ 2
  have hh0 : h 0 = 0 := by simp [h, hf0]
  have hderiv_h : ∀ u : ℝ, u ≤ max 0 t → HasDerivAt h (df u - (4 / ρ ^ 2) * u) u := by
    intro u hu
    have h2 : HasDerivAt (fun x : ℝ => (2 / ρ ^ 2) * x ^ 2) ((4 / ρ ^ 2) * u) u := by
      convert ((hasDerivAt_pow 2 u).const_mul (2 / ρ ^ 2)) using 1; ring
    exact (hderiv_f u hu).sub h2
  have hderiv_dh : ∀ u : ℝ, u ≤ max 0 t →
      HasDerivAt (fun x => df x - (4 / ρ ^ 2) * x)
        ((1 - ρ) * Real.exp u / (1 - (1 - ρ) * Real.exp u) ^ 2 - 4 / ρ ^ 2) u := by
    intro u hu
    have hlin : HasDerivAt (fun x : ℝ => (4 / ρ ^ 2) * x) (4 / ρ ^ 2) u := by
      simpa using (hasDerivAt_id u).const_mul (4 / ρ ^ 2)
    exact (hderiv_df u hu).sub hlin
  have hdh_nonpos : ∀ u : ℝ, 0 ≤ u → u ≤ max 0 t → df u - (4 / ρ ^ 2) * u ≤ 0 := by
    intro u hu0 humax
    have hanti : AntitoneOn (fun x => df x - (4 / ρ ^ 2) * x) (Set.Icc 0 u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) ?_ ?_ ?_
      · intro x hx
        exact (hderiv_dh x (hx.2.trans humax)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv_dh x (hx.2.le.trans humax)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxm : x ≤ max 0 t := hx.2.le.trans humax
        rw [(hderiv_dh x hxm).deriv]
        linarith [hddf_le x hxm]
    have hle := hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simpa [hdf0] using hle
  have hdh_nonneg : ∀ u : ℝ, u ≤ 0 → 0 ≤ df u - (4 / ρ ^ 2) * u := by
    intro u hu0
    have hanti : AntitoneOn (fun x => df x - (4 / ρ ^ 2) * x) (Set.Icc u 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u 0) ?_ ?_ ?_
      · intro x hx
        exact (hderiv_dh x (hx.2.trans (le_max_left 0 t))).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv_dh x (hx.2.le.trans (le_max_left 0 t))).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxm : x ≤ max 0 t := hx.2.le.trans (le_max_left 0 t)
        rw [(hderiv_dh x hxm).deriv]
        linarith [hddf_le x hxm]
    have hle := hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simpa [hdf0] using hle
  suffices hh_le : h t ≤ 0 by dsimp only [h] at hh_le; linarith
  rcases le_total 0 t with ht0 | ht0
  · have hanti : AntitoneOn h (Set.Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
      · intro x hx; exact (hderiv_h x (hx.2.trans (le_max_right 0 t))).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv_h x (hx.2.le.trans (le_max_right 0 t))).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv_h x (hx.2.le.trans (le_max_right 0 t))).deriv]
        exact hdh_nonpos x hx.1.le (hx.2.le.trans (le_max_right 0 t))
    simpa [hh0] using hanti ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  · have hmono : MonotoneOn h (Set.Icc t 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t 0) ?_ ?_ ?_
      · intro x hx; exact (hderiv_h x (hx.2.trans (le_max_left 0 t))).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv_h x (hx.2.le.trans (le_max_left 0 t))).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv_h x (hx.2.le.trans (le_max_left 0 t))).deriv]
        exact hdh_nonneg x hx.2.le
    simpa [hh0] using hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0

/-- Explicit balanced block of length `b` with `|totalGap(w) - b / ρ| ≤ b^(3/5)`. -/
def balancedBlockQ (ρ : ℝ) (b : ℕ) : Finset (List ℕ) :=
  let maxGap : ℕ := Nat.ceil ((b : ℝ) / ρ + (b : ℝ) ^ (3 / 5 : ℝ)) + 1
  ((Fintype.piFinset fun _ : Fin b => Finset.range maxGap).image List.ofFn).filter
    (fun w => |((w.sum + w.length : ℕ) : ℝ) - (b : ℝ) / ρ| ≤ (b : ℝ) ^ (3 / 5 : ℝ))

lemma balancedBlockQ_len {ρ : ℝ} {b : ℕ} {w : List ℕ} (hw : w ∈ balancedBlockQ ρ b) :
    w.length = b := by
  unfold balancedBlockQ at hw
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hw).1 with ⟨f, _, rfl⟩
  simp

lemma balancedBlockQ_sum_le_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (b : ℕ) :
    ∑ w ∈ balancedBlockQ ρ b, wordProbQ ρ w ≤ 1 := by
  let maxGap : ℕ := Nat.ceil ((b : ℝ) / ρ + (b : ℝ) ^ (3 / 5 : ℝ)) + 1
  have hsub : balancedBlockQ ρ b ⊆
      (Fintype.piFinset fun _ : Fin b => Finset.range maxGap).image List.ofFn :=
    Finset.filter_subset _ _
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ =>
    wordProbQ_nonneg hρ0.le hρ1.le w).trans ?_
  rw [Finset.sum_image (fun f _ g _ h => List.ofFn_injective h)]
  have hterm : ∀ f : Fin b → ℕ,
      wordProbQ ρ (List.ofFn f) = ∏ i : Fin b, (ρ * (1 - ρ) ^ f i) := by
    intro f
    unfold wordProbQ
    rw [List.length_ofFn, List.sum_ofFn, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  rw [← Finset.prod_univ_sum (t := fun _ : Fin b => Finset.range maxGap)
    (f := fun (_ : Fin b) (a : ℕ) => ρ * (1 - ρ) ^ a), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hs : Summable (fun a : ℕ => ρ * (1 - ρ) ^ a) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left ρ
  have heach : ∑ a ∈ Finset.range maxGap, ρ * (1 - ρ) ^ a ≤ 1 :=
    (hs.sum_le_tsum (Finset.range maxGap) fun a _ =>
      mul_nonneg hρ0.le (pow_nonneg (by linarith) a)).trans_eq (tsum_geom_tilted_real hρ0 hρ1)
  exact pow_le_one₀ (Finset.sum_nonneg fun a _ => mul_nonneg hρ0.le (pow_nonneg (by linarith) a)) heach

/-- **MGF Chernoff Block-Rejection Tail (`geom_block_chernoff_rejection`):**
For every `ρ ∈ (0, 1)`, there exist explicit `c_ρ > 0` and `B_min : ℕ` such that for all `b ≥ B_min`,
`1 - ∑ w ∈ balancedBlockQ ρ b, wordProbQ ρ w ≤ 2 * exp(-c_ρ * b^(1/5))`. -/
theorem geom_block_chernoff_rejection {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (c_ρ : ℝ) (B_min : ℕ), 0 < c_ρ ∧ 1 ≤ B_min ∧
      ∀ b : ℕ, B_min ≤ b →
        1 - ∑ w ∈ balancedBlockQ ρ b, wordProbQ ρ w ≤
          2 * Real.exp (-c_ρ * (b : ℝ) ^ (1 / 5 : ℝ)) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hratio_gt : 1 < (1 - ρ / 2) / (1 - ρ) := by
    rw [one_lt_div h1ρ]; linarith
  set t₀ : ℝ := Real.log ((1 - ρ / 2) / (1 - ρ))
  have ht₀ : 0 < t₀ := Real.log_pos hratio_gt
  set c_ρ : ℝ := ρ ^ 2 / 8
  have hc_ρ : 0 < c_ρ := by positivity
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (((ρ ^ 2 / 4) / t₀) ^ (5 / 2 : ℝ))
  refine ⟨c_ρ, max 1 B₀, hc_ρ, le_max_left 1 B₀, ?_⟩
  intro b hb
  have hb1 : 1 ≤ b := le_trans (le_max_left 1 B₀) hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  set t : ℝ := (ρ ^ 2 / 4) * (b : ℝ) ^ (-(2 / 5 : ℝ))
  have ht_pos : 0 < t := by positivity
  have ht_le_t₀ : t ≤ t₀ := by
    have hB_le : ((ρ ^ 2 / 4) / t₀) ^ (5 / 2 : ℝ) < (b : ℝ) :=
      lt_of_lt_of_le hB₀ (by exact_mod_cast le_trans (le_max_right 1 B₀) hb)
    have h1 := Real.rpow_le_rpow (by positivity) hB_le.le (by norm_num : (0 : ℝ) ≤ 2 / 5)
    rw [← Real.rpow_mul (by positivity), show (5 / 2 : ℝ) * (2 / 5 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h1
    have hinv : (b : ℝ) ^ (-(2 / 5 : ℝ)) = ((b : ℝ) ^ (2 / 5 : ℝ))⁻¹ :=
      Real.rpow_neg hb_pos.le (2 / 5)
    dsimp only [t]
    rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hb_pos _)]
    have := (div_le_iff₀ ht₀).mp h1
    linarith
  have ht_exp_hi : (1 - ρ) * Real.exp t ≤ 1 - ρ / 2 := by
    have h1 := Real.exp_le_exp.mpr ht_le_t₀
    dsimp only [t₀] at h1
    rw [Real.exp_log (div_pos (by linarith) h1ρ)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h1ρ.le
    rw [mul_div_cancel₀ _ h1ρ.ne'] at h2
    exact h2
  have hneg_t_exp_hi : (1 - ρ) * Real.exp (-t) ≤ 1 - ρ / 2 := by
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 h1ρ.le
    linarith
  have hsum_all : HasSum (fun f : Fin b → ℕ => ∏ i : Fin b, (ρ * (1 - ρ) ^ f i)) 1 := by
    have h1 : HasSum (fun a : ℕ => ρ * (1 - ρ) ^ a) 1 := by
      have hs : Summable (fun a : ℕ => ρ * (1 - ρ) ^ a) :=
        (summable_geometric_of_lt_one h1ρ.le (by linarith)).mul_left ρ
      simpa [tsum_geom_tilted_real hρ0 hρ1] using hs.hasSum
    simpa using hasSum_fin_pi h1 b
  have hmgf_sum : ∀ s : ℝ, (1 - ρ) * Real.exp s ≤ 1 - ρ / 2 →
      HasSum (fun f : Fin b → ℕ =>
        (∏ i : Fin b, (ρ * (1 - ρ) ^ f i)) *
          Real.exp (s * ((∑ i : Fin b, ((f i : ℝ) + 1)) - (b : ℝ) / ρ)))
        ((ρ * Real.exp s / (1 - (1 - ρ) * Real.exp s)) ^ b * Real.exp (-s * ((b : ℝ) / ρ))) := by
    intro s hs_hi
    have h1 := hasSum_geom_mgf hρ0 hρ1 (by linarith)
    have hp := hasSum_fin_pi h1 b
    have hmul := hp.mul_right (Real.exp (-s * ((b : ℝ) / ρ)))
    refine hmul.congr_fun fun f => ?_
    have hprod_split :
        (∏ i : Fin b, (ρ * (1 - ρ) ^ f i * Real.exp (s * ((f i : ℝ) + 1)))) =
          (∏ i : Fin b, (ρ * (1 - ρ) ^ f i)) * ∏ i : Fin b, Real.exp (s * ((f i : ℝ) + 1)) :=
      Finset.prod_mul_distrib
    rw [hprod_split, ← Real.exp_sum, mul_assoc, ← Real.exp_add]
    congr 2
    rw [← Finset.mul_sum]; ring
  let maxGap : ℕ := Nat.ceil ((b : ℝ) / ρ + (b : ℝ) ^ (3 / 5 : ℝ)) + 1
  let goodF : Finset (Fin b → ℕ) :=
    (Fintype.piFinset fun _ : Fin b => Finset.range maxGap).filter
      (fun f => |(∑ i : Fin b, ((f i : ℝ) + 1)) - (b : ℝ) / ρ| ≤ (b : ℝ) ^ (3 / 5 : ℝ))
  have hgood_eq : ∑ w ∈ balancedBlockQ ρ b, wordProbQ ρ w =
      ∑ f ∈ goodF, ∏ i : Fin b, (ρ * (1 - ρ) ^ f i) := by
    have himg : balancedBlockQ ρ b = goodF.image List.ofFn := by
      ext w
      unfold balancedBlockQ
      simp only [Finset.mem_filter, Finset.mem_image, goodF]
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, hbal⟩
        refine ⟨f, ⟨hf, ?_⟩, rfl⟩
        simpa [List.length_ofFn, List.sum_ofFn, Finset.sum_add_distrib] using hbal
      · rintro ⟨f, ⟨hf, hbal⟩, rfl⟩
        refine ⟨⟨f, hf, rfl⟩, ?_⟩
        simpa [List.length_ofFn, List.sum_ofFn, Finset.sum_add_distrib] using hbal
    rw [himg, Finset.sum_image (fun f _ g _ h => List.ofFn_injective h)]
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold wordProbQ
    rw [List.length_ofFn, List.sum_ofFn, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  rw [hgood_eq]
  have hnot_good : ∀ f : Fin b → ℕ, f ∉ goodF →
      (b : ℝ) ^ (3 / 5 : ℝ) < |(∑ i : Fin b, ((f i : ℝ) + 1)) - (b : ℝ) / ρ| := by
    intro f hf
    by_contra hle
    push Not at hle
    apply hf
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hle⟩
    have hsum_le : ∑ j : Fin b, ((f j : ℝ) + 1) ≤ (b : ℝ) / ρ + (b : ℝ) ^ (3 / 5 : ℝ) := by
      linarith [(abs_le.mp hle).2]
    have hi_le : (f i : ℝ) + 1 ≤ ∑ j : Fin b, ((f j : ℝ) + 1) :=
      Finset.single_le_sum (f := fun j : Fin b => (f j : ℝ) + 1)
        (fun j _ => by positivity) (Finset.mem_univ i)
    have hceil : (b : ℝ) / ρ + (b : ℝ) ^ (3 / 5 : ℝ) ≤
        (Nat.ceil ((b : ℝ) / ρ + (b : ℝ) ^ (3 / 5 : ℝ)) : ℝ) :=
      Nat.le_ceil _
    have hltR : (f i : ℝ) < (maxGap : ℝ) := by
      dsimp only [maxGap]; push_cast; linarith
    exact_mod_cast hltR
  have hpt : ∀ f : Fin b → ℕ,
      (if f ∈ goodF then (0 : ℝ) else ∏ i : Fin b, (ρ * (1 - ρ) ^ f i)) ≤
        Real.exp (-t * (b : ℝ) ^ (3 / 5 : ℝ)) *
          ((∏ i : Fin b, (ρ * (1 - ρ) ^ f i)) *
              Real.exp (t * ((∑ i : Fin b, ((f i : ℝ) + 1)) - (b : ℝ) / ρ)) +
            (∏ i : Fin b, (ρ * (1 - ρ) ^ f i)) *
              Real.exp ((-t) * ((∑ i : Fin b, ((f i : ℝ) + 1)) - (b : ℝ) / ρ))) := by
    intro f
    have hPf : 0 ≤ ∏ i : Fin b, (ρ * (1 - ρ) ^ f i) :=
      Finset.prod_nonneg fun i _ => mul_nonneg hρ0.le (pow_nonneg h1ρ.le _)
    split_ifs with hfg
    · positivity
    · have hgt := hnot_good f hfg
      rcases lt_abs.mp hgt with hpos | hneg
      · have h1 : 1 ≤ Real.exp (-t * (b : ℝ) ^ (3 / 5 : ℝ)) *
            Real.exp (t * ((∑ i : Fin b, ((f i : ℝ) + 1)) - (b : ℝ) / ρ)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        have h2 : 0 ≤ Real.exp (-t * (b : ℝ) ^ (3 / 5 : ℝ)) *
            ((∏ i : Fin b, (ρ * (1 - ρ) ^ f i)) *
              Real.exp ((-t) * ((∑ i : Fin b, ((f i : ℝ) + 1)) - (b : ℝ) / ρ))) := by positivity
        nlinarith
      · have h1 : 1 ≤ Real.exp (-t * (b : ℝ) ^ (3 / 5 : ℝ)) *
            Real.exp ((-t) * ((∑ i : Fin b, ((f i : ℝ) + 1)) - (b : ℝ) / ρ)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        have h2 : 0 ≤ Real.exp (-t * (b : ℝ) ^ (3 / 5 : ℝ)) *
            ((∏ i : Fin b, (ρ * (1 - ρ) ^ f i)) *
              Real.exp (t * ((∑ i : Fin b, ((f i : ℝ) + 1)) - (b : ℝ) / ρ))) := by positivity
        nlinarith
  have hcompl_sum : HasSum (fun f : Fin b → ℕ =>
      if f ∈ goodF then (0 : ℝ) else ∏ i : Fin b, (ρ * (1 - ρ) ^ f i))
      (1 - ∑ f ∈ goodF, ∏ i : Fin b, (ρ * (1 - ρ) ^ f i)) := by
    have hfin_good : HasSum (fun f : Fin b → ℕ =>
        if f ∈ goodF then ∏ i : Fin b, (ρ * (1 - ρ) ^ f i) else 0)
        (∑ f ∈ goodF, ∏ i : Fin b, (ρ * (1 - ρ) ^ f i)) := by
      have h : HasSum (fun f : Fin b → ℕ => if f ∈ goodF then ∏ i : Fin b, (ρ * (1 - ρ) ^ f i) else 0)
          (∑ f ∈ goodF, if f ∈ goodF then ∏ i : Fin b, (ρ * (1 - ρ) ^ f i) else 0) :=
        hasSum_sum_of_ne_finset_zero (fun f hf => by simp [hf])
      have hsum_eq : ∑ f ∈ goodF, (if f ∈ goodF then ∏ i : Fin b, (ρ * (1 - ρ) ^ f i) else 0) =
          ∑ f ∈ goodF, ∏ i : Fin b, (ρ * (1 - ρ) ^ f i) :=
        Finset.sum_congr rfl fun f hf => by simp [hf]
      rwa [hsum_eq] at h
    convert hsum_all.sub hfin_good using 1
    ext f; split_ifs <;> ring
  have hpos_sum := hmgf_sum t ht_exp_hi
  have hneg_sum := hmgf_sum (-t) hneg_t_exp_hi
  have hrhs_sum := (hpos_sum.add hneg_sum).mul_left (Real.exp (-t * (b : ℝ) ^ (3 / 5 : ℝ)))
  have hle_tot := hasSum_le hpt hcompl_sum hrhs_sum
  have hfac_le : ∀ s : ℝ, |s| = t → (1 - ρ) * Real.exp s ≤ 1 - ρ / 2 →
      Real.exp (-t * (b : ℝ) ^ (3 / 5 : ℝ)) *
        ((ρ * Real.exp s / (1 - (1 - ρ) * Real.exp s)) ^ b * Real.exp (-s * ((b : ℝ) / ρ))) ≤
      Real.exp (-c_ρ * (b : ℝ) ^ (1 / 5 : ℝ)) := by
    intro s hs_abs hs_hi
    have hM_pos : 0 < ρ * Real.exp s / (1 - (1 - ρ) * Real.exp s) :=
      div_pos (mul_pos hρ0 (Real.exp_pos s)) (by linarith)
    have hpow_exp : (ρ * Real.exp s / (1 - (1 - ρ) * Real.exp s)) ^ b *
        Real.exp (-s * ((b : ℝ) / ρ)) =
        Real.exp ((b : ℝ) * (Real.log (ρ * Real.exp s / (1 - (1 - ρ) * Real.exp s)) - s / ρ)) := by
      rw [mul_sub, Real.exp_sub, Real.exp_natCast_mul, Real.exp_log hM_pos]
      rw [show Real.exp (-s * ((b : ℝ) / ρ)) = (Real.exp ((b : ℝ) * (s / ρ)))⁻¹ by
        rw [← Real.exp_neg]; congr 1; ring]
      rw [← div_eq_mul_inv]
    rw [hpow_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcum := geom_cumulant_quadratic_bound hρ0 hρ1 hs_hi
    have hs2 : s ^ 2 = t ^ 2 := by rw [← sq_abs s, hs_abs]
    rw [hs2] at hcum
    have ht_b35 : t * (b : ℝ) ^ (3 / 5 : ℝ) = (ρ ^ 2 / 4) * (b : ℝ) ^ (1 / 5 : ℝ) := by
      dsimp only [t]
      rw [mul_assoc, ← Real.rpow_add hb_pos]
      norm_num
    have hb_t2 : (b : ℝ) * ((2 / ρ ^ 2) * t ^ 2) = (ρ ^ 2 / 8) * (b : ℝ) ^ (1 / 5 : ℝ) := by
      dsimp only [t]
      have hsq : ((b : ℝ) ^ (-(2 / 5 : ℝ))) ^ 2 = (b : ℝ) ^ (-(4 / 5 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]; norm_num
      have hmul_b : (b : ℝ) * (b : ℝ) ^ (-(4 / 5 : ℝ)) = (b : ℝ) ^ (1 / 5 : ℝ) := by
        calc
          (b : ℝ) * (b : ℝ) ^ (-(4 / 5 : ℝ))
            = (b : ℝ) ^ (1 : ℝ) * (b : ℝ) ^ (-(4 / 5 : ℝ)) := by rw [Real.rpow_one]
          _ = (b : ℝ) ^ ((1 : ℝ) + -(4 / 5 : ℝ)) := (Real.rpow_add hb_pos _ _).symm
          _ = (b : ℝ) ^ (1 / 5 : ℝ) := by norm_num
      calc
        (b : ℝ) * ((2 / ρ ^ 2) * ((ρ ^ 2 / 4) * (b : ℝ) ^ (-(2 / 5 : ℝ))) ^ 2)
          = (2 / ρ ^ 2) * (ρ ^ 2 / 4) ^ 2 * ((b : ℝ) * ((b : ℝ) ^ (-(2 / 5 : ℝ))) ^ 2) := by ring
        _ = (ρ ^ 2 / 8) * (b : ℝ) ^ (1 / 5 : ℝ) := by rw [hsq, hmul_b]; field_simp [hρ0.ne']; ring
    have h1 := mul_le_mul_of_nonneg_left hcum hb_pos.le
    dsimp only [c_ρ]
    linarith
  have h1 := hfac_le t (abs_of_pos ht_pos) ht_exp_hi
  have h2 := hfac_le (-t) (by rw [abs_neg, abs_of_pos ht_pos]) hneg_t_exp_hi
  rw [mul_add] at hle_tot
  linarith

/-! ## 3. Geometric Nested Prefix Schedule & Non-Circular Master Reduction (`Pillar B4-R`) -/

/-- Geometric block length schedule `b_{N+1} = b_N + b_N / S` with step denominator `S ≥ 1`
and base length `b₀ ≥ 1`. -/
def blockLenQ (S b₀ : ℕ) : ℕ → ℕ
  | 0 => b₀
  | N + 1 => blockLenQ S b₀ N + blockLenQ S b₀ N / S

/-- Cumulative prefix depth `d_0 = 1`, `d_{N+1} = d_N + b_N` (starts at `1` for base-coset
anchor word `[0]`). -/
def prefixDepthQ (S b₀ : ℕ) : ℕ → ℕ
  | 0 => 1
  | N + 1 => prefixDepthQ S b₀ N + blockLenQ S b₀ N

/-- Terminal depth `m_N = b_N / (4 * S)`. -/
def terminalDepthQ (S b₀ : ℕ) (N : ℕ) : ℕ :=
  blockLenQ S b₀ N / (4 * S)

/-- Total selected-density depth `D_N = m_N + d_N`. -/
def selectedDepthQ (S b₀ : ℕ) (N : ℕ) : ℕ :=
  terminalDepthQ S b₀ N + prefixDepthQ S b₀ N

/-- Nested balanced-prefix family anchored on the base coset: `s_0 = {[0]}`, `s_{N+1} = s_N · B_N`. -/
def selectedPrefixesQ (ρ : ℝ) (S b₀ : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[0]}
  | N + 1 => concatFamilies (selectedPrefixesQ ρ S b₀ N) (balancedBlockQ ρ (blockLenQ S b₀ N))

lemma blockLenQ_mono (S b₀ : ℕ) : Monotone (blockLenQ S b₀) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

lemma blockLenQ_ge_base (S b₀ N : ℕ) : b₀ ≤ blockLenQ S b₀ N :=
  blockLenQ_mono S b₀ (Nat.zero_le N)

lemma prefixDepthQ_pos (S b₀ : ℕ) : ∀ N, 1 ≤ prefixDepthQ S b₀ N
  | 0 => le_rfl
  | N + 1 => le_trans (prefixDepthQ_pos S b₀ N) (Nat.le_add_right _ _)

lemma terminalDepthQ_mono (S b₀ : ℕ) : Monotone (terminalDepthQ S b₀) :=
  fun _ _ h => Nat.div_le_div_right (blockLenQ_mono S b₀ h)

lemma terminalDepthQ_pos {S b₀ : ℕ} (hS : 1 ≤ S) (hb₀ : 4 * S ≤ b₀) (N : ℕ) :
    1 ≤ terminalDepthQ S b₀ N := by
  unfold terminalDepthQ
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
    have hge := hb₀.trans (blockLenQ_ge_base S b₀ N)
    omega)

lemma selectedDepthQ_mono (S b₀ : ℕ) : Monotone (selectedDepthQ S b₀) :=
  monotone_nat_of_le_succ fun N => by
    change terminalDepthQ S b₀ N + prefixDepthQ S b₀ N ≤
      terminalDepthQ S b₀ (N + 1) + (prefixDepthQ S b₀ N + blockLenQ S b₀ N)
    have hm : terminalDepthQ S b₀ N ≤ terminalDepthQ S b₀ (N + 1) :=
      terminalDepthQ_mono S b₀ (Nat.le_succ N)
    omega

lemma blockLenQ_geom_lower {S b₀ : ℕ} (hS : 1 ≤ S) (hb₀ : 2 * S ≤ b₀) (N : ℕ) :
    (b₀ : ℝ) * (1 + 1 / (2 * (S : ℝ))) ^ N ≤ (blockLenQ S b₀ N : ℝ) := by
  induction N with
  | zero => simp [blockLenQ]
  | succ N ih =>
    have hbN : 2 * S ≤ blockLenQ S b₀ N := hb₀.trans (blockLenQ_ge_base S b₀ N)
    have hdiv_lb : (blockLenQ S b₀ N : ℝ) / (2 * (S : ℝ)) ≤ ((blockLenQ S b₀ N / S : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod (blockLenQ S b₀ N) S
      have hlt := Nat.mod_lt (blockLenQ S b₀ N) (by omega : 0 < S)
      have hq1 : 1 ≤ blockLenQ S b₀ N / S := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hle_mod : blockLenQ S b₀ N % S ≤ S * (blockLenQ S b₀ N / S) :=
        (le_of_lt hlt).trans (Nat.le_mul_of_pos_right S hq1)
      have h2 : blockLenQ S b₀ N ≤ 2 * S * (blockLenQ S b₀ N / S) := by
        calc
          blockLenQ S b₀ N = S * (blockLenQ S b₀ N / S) + blockLenQ S b₀ N % S := hdm.symm
          _ ≤ S * (blockLenQ S b₀ N / S) + S * (blockLenQ S b₀ N / S) := Nat.add_le_add_left hle_mod _
          _ = 2 * S * (blockLenQ S b₀ N / S) := by ring
      have h2R : (blockLenQ S b₀ N : ℝ) ≤ (2 * (S : ℝ)) * ((blockLenQ S b₀ N / S : ℕ) : ℝ) := by
        exact_mod_cast h2
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (S : ℝ))).mpr (by linarith)
    rw [pow_succ, ← mul_assoc]
    calc
      (b₀ : ℝ) * (1 + 1 / (2 * (S : ℝ))) ^ N * (1 + 1 / (2 * (S : ℝ)))
        ≤ (blockLenQ S b₀ N : ℝ) * (1 + 1 / (2 * (S : ℝ))) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (blockLenQ S b₀ N : ℝ) + (blockLenQ S b₀ N : ℝ) / (2 * (S : ℝ)) := by ring
      _ ≤ (blockLenQ S b₀ N : ℝ) + ((blockLenQ S b₀ N / S : ℕ) : ℝ) := by linarith
      _ = (blockLenQ S b₀ (N + 1) : ℝ) := by simp [blockLenQ]

lemma blockLenQ_tendsto {S b₀ : ℕ} (hS : 1 ≤ S) (hb₀ : 2 * S ≤ b₀) :
    Tendsto (fun N => (blockLenQ S b₀ N : ℝ)) atTop atTop := by
  have hr : 1 < 1 + 1 / (2 * (S : ℝ)) := by
    have : 0 < 1 / (2 * (S : ℝ)) := by positivity
    linarith
  have h1 : Tendsto (fun N : ℕ => (b₀ : ℝ) * (1 + 1 / (2 * (S : ℝ))) ^ N) atTop atTop :=
    Tendsto.const_mul_atTop (by exact_mod_cast (by omega : 0 < b₀))
      (tendsto_pow_atTop_atTop_of_one_lt hr)
  exact tendsto_atTop_mono (blockLenQ_geom_lower hS hb₀) h1

lemma selectedDepthQ_tendsto {S b₀ : ℕ} (hS : 1 ≤ S) (hb₀ : 2 * S ≤ b₀) :
    Tendsto (selectedDepthQ S b₀) atTop atTop := by
  have hd : ∀ n : ℕ, n ≤ prefixDepthQ S b₀ n := by
    intro n
    induction n with
    | zero => simp [prefixDepthQ]
    | succ n ih =>
      simp only [prefixDepthQ]
      have hb1 : 1 ≤ b₀ := by omega
      have hge : 1 ≤ blockLenQ S b₀ n := le_trans hb1 (blockLenQ_ge_base S b₀ n)
      omega
  rw [Filter.tendsto_atTop_atTop]
  intro K
  refine ⟨K, fun N hN => ?_⟩
  have hdn := hd N
  unfold selectedDepthQ
  omega

/-- Linear upper bound `d_N ≤ 2 S * b_N + 1`. -/
lemma prefixDepthQ_le_mul_blockLenQ {S b₀ : ℕ} (hS : 1 ≤ S) (hb₀ : 2 * S ≤ b₀) (N : ℕ) :
    (prefixDepthQ S b₀ N : ℝ) ≤ (2 * (S : ℝ)) * (blockLenQ S b₀ N : ℝ) + 1 := by
  induction N with
  | zero => simp [prefixDepthQ]; positivity
  | succ N ih =>
    have hbN : 2 * S ≤ blockLenQ S b₀ N := hb₀.trans (blockLenQ_ge_base S b₀ N)
    have hdiv_lb : (blockLenQ S b₀ N : ℝ) ≤ (2 * (S : ℝ)) * ((blockLenQ S b₀ N / S : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod (blockLenQ S b₀ N) S
      have hlt := Nat.mod_lt (blockLenQ S b₀ N) (by omega : 0 < S)
      have hq1 : 1 ≤ blockLenQ S b₀ N / S := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hle_mod : blockLenQ S b₀ N % S ≤ S * (blockLenQ S b₀ N / S) :=
        (le_of_lt hlt).trans (Nat.le_mul_of_pos_right S hq1)
      have h2 : blockLenQ S b₀ N ≤ 2 * S * (blockLenQ S b₀ N / S) := by
        calc
          blockLenQ S b₀ N = S * (blockLenQ S b₀ N / S) + blockLenQ S b₀ N % S := hdm.symm
          _ ≤ S * (blockLenQ S b₀ N / S) + S * (blockLenQ S b₀ N / S) := Nat.add_le_add_left hle_mod _
          _ = 2 * S * (blockLenQ S b₀ N / S) := by ring
      exact_mod_cast h2
    simp only [prefixDepthQ, blockLenQ, Nat.cast_add]
    nlinarith

/-- **Entropy-Excess Window Guarantee (`nextBlockDepth_le_ratio_prefixDepthQ`):**
Eventually `q_N = b_N + m_{N+1} ≤ (3 / S) * d_N`, keeping every block strictly inside
the entropy-excess window `q_N ≤ c_0 * d_N` for `S > 3 / c_0`! -/
lemma nextBlockDepth_le_ratio_prefixDepthQ {S b₀ : ℕ} (hS : 4 ≤ S) (hb₀ : 4 * S ≤ b₀) :
    ∃ N_win : ℕ, ∀ N : ℕ, N_win ≤ N →
      ((blockLenQ S b₀ N + terminalDepthQ S b₀ (N + 1) : ℕ) : ℝ) ≤
        (3 / (S : ℝ)) * (prefixDepthQ S b₀ N : ℝ) := by
  have hrec : ∀ N : ℕ, (S : ℝ) * (blockLenQ S b₀ N : ℝ) ≤
      (prefixDepthQ S b₀ N : ℝ) + (S : ℝ) * (b₀ : ℝ) := by
    intro N
    induction N with
    | zero => simp [blockLenQ, prefixDepthQ]
    | succ N ih =>
      simp only [blockLenQ, prefixDepthQ, Nat.cast_add]
      have hdiv_ub : (S : ℝ) * ((blockLenQ S b₀ N / S : ℕ) : ℝ) ≤ (blockLenQ S b₀ N : ℝ) := by
        exact_mod_cast Nat.mul_div_le (blockLenQ S b₀ N) S
      linarith
  have hd_top : Tendsto (fun N => (prefixDepthQ S b₀ N : ℝ)) atTop atTop := by
    have h1 : ∀ N, (blockLenQ S b₀ N : ℝ) / (2 * (S : ℝ)) ≤ (prefixDepthQ S b₀ (N + 1) : ℝ) := by
      intro N
      have hle : (blockLenQ S b₀ N : ℝ) ≤ (prefixDepthQ S b₀ (N + 1) : ℝ) := by
        simp only [prefixDepthQ, Nat.cast_add]
        linarith [Nat.cast_nonneg (α := ℝ) (prefixDepthQ S b₀ N)]
      have h2S : (1 : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * S)
      exact (div_le_self (Nat.cast_nonneg _) h2S).trans hle
    have ht := (blockLenQ_tendsto (S := S) (b₀ := b₀) (by omega) (by omega)).atTop_div_const
      (by positivity : (0 : ℝ) < 2 * (S : ℝ))
    have ht1 : Tendsto (fun N => (prefixDepthQ S b₀ (N + 1) : ℝ)) atTop atTop :=
      tendsto_atTop_mono h1 ht
    exact (tendsto_add_atTop_iff_nat 1).mp ht1
  rcases Filter.eventually_atTop.mp (hd_top.eventually (eventually_ge_atTop ((S : ℝ) * (b₀ : ℝ))))
    with ⟨N_win, hN_win⟩
  refine ⟨N_win, fun N hN => ?_⟩
  have hSb : (S : ℝ) * (blockLenQ S b₀ N : ℝ) ≤ 2 * (prefixDepthQ S b₀ N : ℝ) := by
    linarith [hrec N, hN_win N hN]
  have hm_ub : (terminalDepthQ S b₀ (N + 1) : ℝ) ≤ (1 / 2 : ℝ) * (blockLenQ S b₀ N : ℝ) := by
    unfold terminalDepthQ
    simp only [blockLenQ]
    have h1 : (blockLenQ S b₀ N + blockLenQ S b₀ N / S) / (4 * S) ≤
        (2 * blockLenQ S b₀ N) / (4 * S) := by
      refine Nat.div_le_div_right ?_
      have := Nat.div_le_self (blockLenQ S b₀ N) S
      omega
    have h1R : (((blockLenQ S b₀ N + blockLenQ S b₀ N / S) / (4 * S) : ℕ) : ℝ) ≤
        (((2 * blockLenQ S b₀ N) / (4 * S) : ℕ) : ℝ) := Nat.cast_le.mpr h1
    have h2 : (((2 * blockLenQ S b₀ N) / (4 * S) : ℕ) : ℝ) ≤
        (2 * (blockLenQ S b₀ N : ℝ)) / (4 * (S : ℝ)) := by
      have hdm := Nat.div_mul_le_self (2 * blockLenQ S b₀ N) (4 * S)
      have hR : (((2 * blockLenQ S b₀ N) / (4 * S) : ℕ) : ℝ) * (4 * (S : ℝ)) ≤
          2 * (blockLenQ S b₀ N : ℝ) := by
        exact_mod_cast hdm
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (S : ℝ))).mpr hR
    have h3 : (2 * (blockLenQ S b₀ N : ℝ)) / (4 * (S : ℝ)) ≤ (1 / 2 : ℝ) * (blockLenQ S b₀ N : ℝ) := by
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (S : ℝ))]
      nlinarith
    exact h1R.trans (h2.trans h3)
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  rw [Nat.cast_add, div_mul_eq_mul_div, le_div_iff₀ hSpos]
  nlinarith

lemma selectedPrefixesQ_len (ρ : ℝ) (S b₀ : ℕ) :
    ∀ N, ∀ w ∈ selectedPrefixesQ ρ S b₀ N, w.length = prefixDepthQ S b₀ N
  | 0, w, hw => by
    simp only [selectedPrefixesQ, Finset.mem_singleton] at hw
    rw [hw]; rfl
  | N + 1, w, hw =>
    concatFamilies_len (selectedPrefixesQ_len ρ S b₀ N) (fun _ h => balancedBlockQ_len h) w hw

lemma selectedPrefixesQ_zeroHead (ρ : ℝ) (S b₀ : ℕ) :
    ∀ N, ∀ w ∈ selectedPrefixesQ ρ S b₀ N, w.head? = some 0
  | 0, w, hw => by
    simp only [selectedPrefixesQ, Finset.mem_singleton] at hw
    rw [hw]; rfl
  | N + 1, w, hw =>
    concatFamilies_head (selectedPrefixesQ_zeroHead ρ S b₀ N) w hw

lemma prod_one_sub_ge_one_sub_sum {u : ℕ → ℝ} (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1) :
    ∀ N : ℕ, 1 - ∑ j ∈ Finset.range N, u j ≤ ∏ j ∈ Finset.range N, (1 - u j)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have ih := prod_one_sub_ge_one_sub_sum hu0 hu1 N
    have huN0 := hu0 N
    have huN1 := hu1 N
    have h1 : (1 - ∑ j ∈ Finset.range N, u j) * (1 - u N) ≤
        (∏ j ∈ Finset.range N, (1 - u j)) * (1 - u N) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, u j := Finset.sum_nonneg fun j _ => hu0 j
    nlinarith

lemma selectedPrefixesQ_prob_eq (ρ : ℝ) (S b₀ : ℕ) :
    ∀ N : ℕ, ∑ w ∈ selectedPrefixesQ ρ S b₀ N, wordProbQ ρ w =
      ρ * ∏ j ∈ Finset.range N, ∑ v ∈ balancedBlockQ ρ (blockLenQ S b₀ j), wordProbQ ρ v
  | 0 => by simp [selectedPrefixesQ, wordProbQ]
  | N + 1 => by
    rw [selectedPrefixesQ, sum_wordProbQ_concatFamilies ρ (selectedPrefixesQ_len ρ S b₀ N),
      Finset.prod_range_succ, selectedPrefixesQ_prob_eq ρ S b₀ N]
    ring

/-- **Uniform Positive Prefix Mass (`exists_schedule_prefixProb_ge_half`):**
For every `ρ ∈ (0, 1)` and step denominator `S ≥ 4`, there exists an explicit base length `b₀ ≥ 4 * S`
such that `ρ / 2 ≤ ∑ w ∈ selectedPrefixesQ ρ S b₀ N, wordProbQ ρ w` for ALL `N : ℕ`, AND the
Chernoff rejection tail `2 * exp(-c_ρ * b_N^(1/5))` holds for every `N`. -/
theorem exists_schedule_prefixProb_ge_half {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {S : ℕ} (hS : 4 ≤ S) :
    ∃ (b₀ : ℕ) (c_ρ : ℝ), 4 * S ≤ b₀ ∧ 0 < c_ρ ∧
      (∀ N : ℕ, 1 - ∑ v ∈ balancedBlockQ ρ (blockLenQ S b₀ N), wordProbQ ρ v ≤
        2 * Real.exp (-c_ρ * (blockLenQ S b₀ N : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∀ N : ℕ, ρ / 2 ≤ ∑ w ∈ selectedPrefixesQ ρ S b₀ N, wordProbQ ρ w) := by
  rcases geom_block_chernoff_rejection hρ0 hρ1 with ⟨c_ρ, B_min, hc_ρ, _, hch⟩
  set r : ℝ := (1 + 1 / (2 * (S : ℝ))) ^ (1 / 5 : ℝ)
  have hr_gt1 : 1 < r := by
    have hbase : 1 < 1 + 1 / (2 * (S : ℝ)) := by
      have : 0 < 1 / (2 * (S : ℝ)) := by positivity
      linarith
    exact Real.one_lt_rpow hbase (by norm_num)
  have hcr_pos : 0 < r - 1 := by linarith
  set q_exp : ℝ := Real.exp (-c_ρ * (r - 1))
  have hq_lt1 : q_exp < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hq_pos : 0 < q_exp := Real.exp_pos _
  have h1q : 0 < 1 - q_exp := by linarith
  obtain ⟨B_tail, hB_tail⟩ := exists_nat_gt ((Real.log (4 / (1 - q_exp)) / c_ρ + 1) ^ (5 : ℕ))
  set b₀ : ℕ := max (max (4 * S) B_min) (max 1 B_tail)
  have hb₀_4S : 4 * S ≤ b₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb₀_Bmin : B_min ≤ b₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hb₀_1 : 1 ≤ b₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb₀_tail : B_tail ≤ b₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hch_all : ∀ N : ℕ, 1 - ∑ v ∈ balancedBlockQ ρ (blockLenQ S b₀ N), wordProbQ ρ v ≤
      2 * Real.exp (-c_ρ * (blockLenQ S b₀ N : ℝ) ^ (1 / 5 : ℝ)) :=
    fun N => hch (blockLenQ S b₀ N) (hb₀_Bmin.trans (blockLenQ_ge_base S b₀ N))
  refine ⟨b₀, c_ρ, hb₀_4S, hc_ρ, hch_all, ?_⟩
  have hterm_le : ∀ N : ℕ,
      2 * Real.exp (-c_ρ * (blockLenQ S b₀ N : ℝ) ^ (1 / 5 : ℝ)) ≤
        (2 * Real.exp (-c_ρ * (b₀ : ℝ) ^ (1 / 5 : ℝ))) * q_exp ^ N := by
    intro N
    have hlow := blockLenQ_geom_lower (by omega : 1 ≤ S) (by omega : 2 * S ≤ b₀) N
    have hrpow_le : (b₀ : ℝ) ^ (1 / 5 : ℝ) * r ^ N ≤ (blockLenQ S b₀ N : ℝ) ^ (1 / 5 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hlow (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_comm (N : ℝ) (1 / 5 : ℝ),
        Real.rpow_mul (by positivity), Real.rpow_natCast] at h1
      exact h1
    have hbern_all : ∀ n : ℕ, 1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hmul : (1 + (k : ℝ) * (r - 1)) * r ≤ r ^ k * r :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        have hsq : 0 ≤ (k : ℝ) * (r - 1) ^ 2 := mul_nonneg hk (sq_nonneg _)
        linarith [hmul, hsq]
    have hbern : 1 + (N : ℝ) * (r - 1) ≤ r ^ N := hbern_all N
    have hb0_ge1 : (1 : ℝ) ≤ (b₀ : ℝ) ^ (1 / 5 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hb₀_1) (by norm_num)
    have hmul_b : (b₀ : ℝ) ^ (1 / 5 : ℝ) * (1 + (N : ℝ) * (r - 1)) ≤
        (b₀ : ℝ) ^ (1 / 5 : ℝ) * r ^ N :=
      mul_le_mul_of_nonneg_left hbern (by positivity)
    have hN_nn : 0 ≤ (N : ℝ) * (r - 1) := mul_nonneg (Nat.cast_nonneg N) hcr_pos.le
    have hexp_ge : (b₀ : ℝ) ^ (1 / 5 : ℝ) + (N : ℝ) * (r - 1) ≤ (blockLenQ S b₀ N : ℝ) ^ (1 / 5 : ℝ) := by
      nlinarith
    have hqpow : q_exp ^ N = Real.exp (-c_ρ * ((N : ℝ) * (r - 1))) := by
      dsimp only [q_exp]; rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hqpow, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    nlinarith
  have hhead_le : 2 * Real.exp (-c_ρ * (b₀ : ℝ) ^ (1 / 5 : ℝ)) / (1 - q_exp) ≤ 1 / 2 := by
    have hbase_gt : Real.log (4 / (1 - q_exp)) / c_ρ + 1 < (b₀ : ℝ) ^ (1 / 5 : ℝ) := by
      have hlt : ((Real.log (4 / (1 - q_exp)) / c_ρ + 1) ^ (5 : ℕ)) < (b₀ : ℝ) :=
        lt_of_lt_of_le hB_tail (by exact_mod_cast hb₀_tail)
      have hnonneg : 0 ≤ Real.log (4 / (1 - q_exp)) / c_ρ + 1 := by
        have h4 : 1 ≤ 4 / (1 - q_exp) := by rw [one_le_div h1q]; linarith
        have hlog : 0 ≤ Real.log (4 / (1 - q_exp)) := Real.log_nonneg h4
        positivity
      have h1 := Real.rpow_lt_rpow (pow_nonneg hnonneg 5) hlt (by norm_num : (0 : ℝ) < 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg] at h1
      have h5 : ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 := by norm_num
      rw [h5, Real.rpow_one] at h1
      exact h1
    have hmul : Real.log (4 / (1 - q_exp)) ≤ c_ρ * (b₀ : ℝ) ^ (1 / 5 : ℝ) := by
      have := (div_lt_iff₀ hc_ρ).mp (by linarith : Real.log (4 / (1 - q_exp)) / c_ρ < (b₀ : ℝ) ^ (1 / 5 : ℝ))
      linarith
    have hexp : Real.exp (-c_ρ * (b₀ : ℝ) ^ (1 / 5 : ℝ)) ≤ (1 - q_exp) / 4 := by
      have h1 := Real.exp_le_exp.mpr (show -c_ρ * (b₀ : ℝ) ^ (1 / 5 : ℝ) ≤ -Real.log (4 / (1 - q_exp)) by linarith)
      rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) h1q), inv_div] at h1
      exact h1
    rw [div_le_iff₀ h1q]
    linarith
  intro N
  rw [selectedPrefixesQ_prob_eq]
  let u : ℕ → ℝ := fun j => 1 - ∑ v ∈ balancedBlockQ ρ (blockLenQ S b₀ j), wordProbQ ρ v
  have hu0 : ∀ j, 0 ≤ u j := fun j => sub_nonneg.mpr (balancedBlockQ_sum_le_one hρ0 hρ1 _)
  have hu1 : ∀ j, u j ≤ 1 := fun j => by
    dsimp only [u]
    linarith [Finset.sum_nonneg (s := balancedBlockQ ρ (blockLenQ S b₀ j))
      fun v _ => wordProbQ_nonneg hρ0.le hρ1.le v]
  have hprod_ge := prod_one_sub_ge_one_sub_sum hu0 hu1 N
  have h1u : ∀ j, 1 - u j = ∑ v ∈ balancedBlockQ ρ (blockLenQ S b₀ j), wordProbQ ρ v := fun j => by
    dsimp only [u]; ring
  simp_rw [h1u] at hprod_ge
  have hsum_le : ∑ j ∈ Finset.range N, u j ≤ 1 / 2 := by
    calc
      ∑ j ∈ Finset.range N, u j
        ≤ ∑ j ∈ Finset.range N, (2 * Real.exp (-c_ρ * (b₀ : ℝ) ^ (1 / 5 : ℝ))) * q_exp ^ j :=
          Finset.sum_le_sum fun j _ => (hch_all j).trans (hterm_le j)
      _ = (2 * Real.exp (-c_ρ * (b₀ : ℝ) ^ (1 / 5 : ℝ))) * ∑ j ∈ Finset.range N, q_exp ^ j := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * Real.exp (-c_ρ * (b₀ : ℝ) ^ (1 / 5 : ℝ))) * (1 - q_exp)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hgeom : HasSum (fun j : ℕ => q_exp ^ j) (1 - q_exp)⁻¹ :=
            hasSum_geometric_of_lt_one hq_pos.le hq_lt1
          exact (hgeom.summable.sum_le_tsum (Finset.range N) (fun j _ => pow_nonneg hq_pos.le j)).trans_eq
            hgeom.tsum_eq
      _ = 2 * Real.exp (-c_ρ * (b₀ : ℝ) ^ (1 / 5 : ℝ)) / (1 - q_exp) := by
          rw [← div_eq_mul_inv]
      _ ≤ 1 / 2 := hhead_le
  nlinarith

/-- **Interface 1 (`SparseWordKernelQ`):**
Non-circular finite combinatorial/analytic upper bound on the balanced-word `ZMod` Syracuse fiber
kernel inside the entropy-excess window `q_N := b_N + m_{N+1} ≤ (3 / S) * d_N`:
`familyKernelMassZMod` (`q^{q_N + d_N} ∑_{ψ_w(z) = y} P_ρ(w)`) grows at most polynomially as
`C * (d_N + 1)^κ`. -/
structure SparseWordKernelQ (q : Nat) (lam : ℝ) (S b₀ : ℕ) where
  κ : ℝ
  κ_nonneg : 0 ≤ κ
  C : ℝ
  C_nonneg : 0 ≤ C
  N0 : ℕ
  kernel_le : ∀ (N : ℕ), N0 ≤ N →
    ∀ (y : ZMod (q ^ ((terminalDepthQ S b₀ (N + 1) + blockLenQ S b₀ N) + prefixDepthQ S b₀ N)))
      (z : ZMod (q ^ (terminalDepthQ S b₀ (N + 1) + blockLenQ S b₀ N))),
      familyKernelMassZMod q (1 - lam⁻¹)
        (selectedPrefixesQ (1 - lam⁻¹) S b₀ N)
        (prefixDepthQ S b₀ N)
        (terminalDepthQ S b₀ (N + 1) + blockLenQ S b₀ N) y z ≤
      C * ((prefixDepthQ S b₀ N : ℝ) + 1) ^ κ

/-- **Interface 2 (`L1MixingQ`):**
Quantitative polynomial projective fine-scale `L¹` mixing on the base coset `Fin (q^(n-1))`
(the `q ≥ 5` tilted analogue of Tao Proposition 1.14). -/
structure L1MixingQ (q : Nat) (hq : 3 ≤ q) (lam : ℝ) (A : ℝ) where
  C : ℝ
  C_nonneg : 0 ≤ C
  osc_le : ∀ (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n),
    baseMeanQ q n (fun i =>
      |tiltedDensity_q q n n hq (by omega) lam i -
        tiltedDensity_q q m m hq hm lam (projToQ q n m hq i)|) ≤
      C / (m : ℝ) ^ A

/-- **Pillar B4-R Master Theorem 1 (`coreWitnessQ_of_sparseWordKernelQ_and_l1MixingQ`):**
For every non-Wieferich prime `q ≥ 5`, every `λ > 1`, every entropy-excess step denominator
`S ≥ 4`, and its Chernoff base length `b₀`, equipping `selectedPrefixesQ` with
`SparseWordKernelQ` (degree `κ`) and `L1MixingQ` (exponent `A > κ`) constructs an explicit
`CoreWitnessQ`! -/
theorem coreWitnessQ_of_sparseWordKernelQ_and_l1MixingQ {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam)
    {S b₀ : ℕ} (hS : 4 ≤ S) (hb₀ : 4 * S ≤ b₀) {c_ρ : ℝ} (hc_ρ : 0 < c_ρ)
    (hch : ∀ N : ℕ, 1 - ∑ v ∈ balancedBlockQ (1 - lam⁻¹) (blockLenQ S b₀ N), wordProbQ (1 - lam⁻¹) v ≤
      2 * Real.exp (-c_ρ * (blockLenQ S b₀ N : ℝ) ^ (1 / 5 : ℝ)))
    (hprob : ∀ N : ℕ, (1 - lam⁻¹) / 2 ≤
      ∑ w ∈ selectedPrefixesQ (1 - lam⁻¹) S b₀ N, wordProbQ (1 - lam⁻¹) w)
    (hK : SparseWordKernelQ q lam S b₀)
    {A : ℝ} (hA : hK.κ < A) (hM : L1MixingQ q (by omega) lam A) :
    Nonempty (CoreWitnessQ q (by omega) lam) := by
  have hodd : Odd q := prime_odd_of_three_le hq (by omega)
  have : NeZero q := ⟨hq.ne_zero⟩
  set ρ : ℝ := 1 - lam⁻¹
  have hρ0 : 0 < ρ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  have hρ1 : ρ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam))
  have hC1 : 0 < C1_q q lam := C1_q_pos hq (by omega) hlam
  set N0 : ℕ := max hK.N0 1
  let depthN (N : ℕ) : ℕ := selectedDepthQ S b₀ (N + N0)
  let approxN (N : ℕ) (i : Fin (q ^ (depthN N - 1))) : ℝ :=
    (q : ℝ)⁻¹ *
      familyTransportZMod q ρ
        (selectedPrefixesQ ρ S b₀ (N + N0))
        (prefixDepthQ S b₀ (N + N0))
        (terminalDepthQ S b₀ (N + N0))
        (ringDensityQ q ρ (terminalDepthQ S b₀ (N + N0)))
        ((resQ q (depthN N) i : Nat) : ZMod (q ^ (depthN N)))
  let stepBoundN (N : ℕ) : ℝ :=
    (q : ℝ)⁻¹ * (hK.C * ((prefixDepthQ S b₀ (N + N0) : ℝ) + 1) ^ hK.κ) *
      ((C1_q q lam)⁻¹ * (hM.C / (terminalDepthQ S b₀ (N + N0) : ℝ) ^ A) +
        2 * Real.exp (-c_ρ * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ)))
  have hstep_nn : ∀ N, 0 ≤ stepBoundN N := fun N => by
    dsimp only [stepBoundN]
    refine mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg hK.C_nonneg (Real.rpow_nonneg (by positivity) _))) ?_
    exact add_nonneg
      (mul_nonneg (inv_nonneg.mpr hC1.le) (div_nonneg hM.C_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      (by positivity)
  have hstep_summ : Summable stepBoundN := by
    have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
    set r : ℝ := 1 + 1 / (2 * (S : ℝ))
    have hr1 : 1 < r := by
      dsimp only [r]
      have hpos : (0 : ℝ) < 1 / (2 * (S : ℝ)) := by positivity
      linarith
    have hK_poly : ∀ N : ℕ,
        ((prefixDepthQ S b₀ (N + N0) : ℝ) + 1) ^ hK.κ ≤
          ((2 * (S : ℝ) + 2) ^ hK.κ) * (blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ := by
      intro N
      have h1 := prefixDepthQ_le_mul_blockLenQ (S := S) (b₀ := b₀) (by omega) (by omega) (N + N0)
      have hb1_nat : 1 ≤ blockLenQ S b₀ (N + N0) :=
        le_trans (by omega : 1 ≤ b₀) (blockLenQ_ge_base S b₀ (N + N0))
      have hb1 : (1 : ℝ) ≤ (blockLenQ S b₀ (N + N0) : ℝ) := by exact_mod_cast hb1_nat
      have hle : (prefixDepthQ S b₀ (N + N0) : ℝ) + 1 ≤
          (2 * (S : ℝ) + 2) * (blockLenQ S b₀ (N + N0) : ℝ) := by nlinarith
      calc
        ((prefixDepthQ S b₀ (N + N0) : ℝ) + 1) ^ hK.κ
          ≤ ((2 * (S : ℝ) + 2) * (blockLenQ S b₀ (N + N0) : ℝ)) ^ hK.κ :=
            Real.rpow_le_rpow (by positivity) hle hK.κ_nonneg
        _ = (2 * (S : ℝ) + 2) ^ hK.κ * (blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ :=
            Real.mul_rpow (by positivity) (by positivity)
    have hm_lb : ∀ N : ℕ, (blockLenQ S b₀ (N + N0) : ℝ) / (8 * (S : ℝ)) ≤
        (terminalDepthQ S b₀ (N + N0) : ℝ) := by
      intro N
      unfold terminalDepthQ
      have hbN : 4 * S ≤ blockLenQ S b₀ (N + N0) := hb₀.trans (blockLenQ_ge_base S b₀ (N + N0))
      have hq1 : 1 ≤ blockLenQ S b₀ (N + N0) / (4 * S) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hdm := Nat.div_add_mod (blockLenQ S b₀ (N + N0)) (4 * S)
      have hmod := Nat.mod_lt (blockLenQ S b₀ (N + N0)) (by omega : 0 < 4 * S)
      have hle_mod : blockLenQ S b₀ (N + N0) % (4 * S) ≤ 4 * S * (blockLenQ S b₀ (N + N0) / (4 * S)) :=
        (le_of_lt hmod).trans (Nat.le_mul_of_pos_right (4 * S) hq1)
      have h2 : blockLenQ S b₀ (N + N0) ≤ 8 * S * (blockLenQ S b₀ (N + N0) / (4 * S)) := by
        calc
          blockLenQ S b₀ (N + N0)
            = 4 * S * (blockLenQ S b₀ (N + N0) / (4 * S)) + blockLenQ S b₀ (N + N0) % (4 * S) := hdm.symm
          _ ≤ 4 * S * (blockLenQ S b₀ (N + N0) / (4 * S)) + 4 * S * (blockLenQ S b₀ (N + N0) / (4 * S)) :=
              Nat.add_le_add_left hle_mod _
          _ = 8 * S * (blockLenQ S b₀ (N + N0) / (4 * S)) := by ring
      have h2R : (blockLenQ S b₀ (N + N0) : ℝ) ≤
          (8 * (S : ℝ)) * ((blockLenQ S b₀ (N + N0) / (4 * S) : ℕ) : ℝ) := by
        exact_mod_cast h2
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (S : ℝ))).mpr (by linarith)
    have hA_pos : 0 < A := lt_of_le_of_lt hK.κ_nonneg hA
    have hs1 : Summable (fun N : ℕ => (blockLenQ S b₀ (N + N0) : ℝ) ^ (hK.κ - A)) := by
      have hq_lt1 : r ^ (hK.κ - A) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hr1 (by linarith)
      have hgeom : Summable (fun N : ℕ => (b₀ : ℝ) ^ (hK.κ - A) * (r ^ (hK.κ - A)) ^ N) :=
        (summable_geometric_of_lt_one (Real.rpow_pos_of_pos (by linarith) _).le hq_lt1).mul_left _
      refine hgeom.of_nonneg_of_le (fun N => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun N => ?_
      have hlow := blockLenQ_geom_lower (by omega : 1 ≤ S) (by omega : 2 * S ≤ b₀) (N + N0)
      have hle_N : (b₀ : ℝ) * r ^ N ≤ (blockLenQ S b₀ (N + N0) : ℝ) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1.le (Nat.le_add_right N N0)) (by positivity)).trans hlow
      have hpos_l : 0 < (b₀ : ℝ) * r ^ N := mul_pos (by exact_mod_cast (by omega : 0 < b₀)) (pow_pos (by linarith) N)
      have h1 := Real.rpow_le_rpow_of_nonpos hpos_l hle_N (by linarith : hK.κ - A ≤ 0)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by linarith), mul_comm (N : ℝ) (hK.κ - A),
        Real.rpow_mul (by linarith), Real.rpow_natCast] at h1
      exact h1
    have hs2 : Summable (fun N : ℕ =>
        (blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ *
          Real.exp (-c_ρ * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ))) := by
      have hb_top : Tendsto (fun N : ℕ => (blockLenQ S b₀ (N + N0) : ℝ)) atTop atTop :=
        (blockLenQ_tendsto (S := S) (b₀ := b₀) (by omega) (by omega)).comp (tendsto_add_atTop_nat N0)
      have hu_top : Tendsto (fun N : ℕ => (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hb_top
      have hlo := (isLittleO_exp_neg_mul_rpow_atTop hc_ρ (-(5 * (hK.κ + 1)))).bound zero_lt_one
      have hev := hu_top.eventually hlo
      have hneg1 : Summable (fun N : ℕ => (blockLenQ S b₀ (N + N0) : ℝ) ^ (-(1 : ℝ))) := by
        have hq_lt1 : r ^ (-(1 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hr1 (by norm_num)
        have hgeom : Summable (fun N : ℕ => (b₀ : ℝ) ^ (-(1 : ℝ)) * (r ^ (-(1 : ℝ))) ^ N) :=
          (summable_geometric_of_lt_one (Real.rpow_pos_of_pos (by linarith) _).le hq_lt1).mul_left _
        refine hgeom.of_nonneg_of_le (fun N => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun N => ?_
        have hlow := blockLenQ_geom_lower (by omega : 1 ≤ S) (by omega : 2 * S ≤ b₀) (N + N0)
        have hle_N : (b₀ : ℝ) * r ^ N ≤ (blockLenQ S b₀ (N + N0) : ℝ) :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1.le (Nat.le_add_right N N0)) (by positivity)).trans hlow
        have hpos_l : 0 < (b₀ : ℝ) * r ^ N := mul_pos (by exact_mod_cast (by omega : 0 < b₀)) (pow_pos (by linarith) N)
        have h1 := Real.rpow_le_rpow_of_nonpos hpos_l hle_N (by norm_num : -(1 : ℝ) ≤ 0)
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by linarith), mul_comm (N : ℝ) (-1 : ℝ),
          Real.rpow_mul (by linarith), Real.rpow_natCast] at h1
        exact h1
      refine hneg1.of_norm_bounded_eventually_nat ?_
      filter_upwards [hev] with N hN
      have hb_pos : (0 : ℝ) < (blockLenQ S b₀ (N + N0) : ℝ) := by
        exact_mod_cast (by have := blockLenQ_ge_base S b₀ (N + N0); omega : 0 < blockLenQ S b₀ (N + N0))
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hb_pos _) _)] at hN
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hb_pos.le _) (Real.exp_pos _).le)]
      calc
        (blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ * Real.exp (-c_ρ * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ))
          ≤ (blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ *
              ((blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ)) ^ (-(5 * (hK.κ + 1))) :=
            mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hb_pos.le _)
        _ = (blockLenQ S b₀ (N + N0) : ℝ) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_mul hb_pos.le, ← Real.rpow_add hb_pos]
            congr 1; ring
    set C1_maj : ℝ := (q : ℝ)⁻¹ * hK.C * (2 * (S : ℝ) + 2) ^ hK.κ * ((C1_q q lam)⁻¹ * (hM.C * (8 * (S : ℝ)) ^ A))
    set C2_maj : ℝ := (q : ℝ)⁻¹ * hK.C * (2 * (S : ℝ) + 2) ^ hK.κ * 2
    refine ((hs1.mul_left C1_maj).add (hs2.mul_left C2_maj)).of_nonneg_of_le hstep_nn fun N => ?_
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
    have hpow_comb : (blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ *
        ((C1_q q lam)⁻¹ * ((hM.C * (8 * (S : ℝ)) ^ A) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (-A))) =
        ((C1_q q lam)⁻¹ * (hM.C * (8 * (S : ℝ)) ^ A)) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (hK.κ - A) := by
      have hadd := (Real.rpow_add hb_pos hK.κ (-A)).symm
      rw [← sub_eq_add_neg] at hadd
      calc
        (blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ *
            ((C1_q q lam)⁻¹ * ((hM.C * (8 * (S : ℝ)) ^ A) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (-A)))
          = ((C1_q q lam)⁻¹ * (hM.C * (8 * (S : ℝ)) ^ A)) *
              ((blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ * (blockLenQ S b₀ (N + N0) : ℝ) ^ (-A)) := by ring
        _ = ((C1_q q lam)⁻¹ * (hM.C * (8 * (S : ℝ)) ^ A)) *
              (blockLenQ S b₀ (N + N0) : ℝ) ^ (hK.κ - A) := by rw [← hadd]
    have hstep_le1 :
        stepBoundN N ≤
          (q : ℝ)⁻¹ * (hK.C * ((2 * (S : ℝ) + 2) ^ hK.κ * (blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ)) *
            ((C1_q q lam)⁻¹ * ((hM.C * (8 * (S : ℝ)) ^ A) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (-A)) +
              2 * Real.exp (-c_ρ * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ))) := by
      dsimp only [stepBoundN]
      have hfac1 : (q : ℝ)⁻¹ * (hK.C * ((prefixDepthQ S b₀ (N + N0) : ℝ) + 1) ^ hK.κ) ≤
          (q : ℝ)⁻¹ * (hK.C * ((2 * (S : ℝ) + 2) ^ hK.κ * (blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK_poly N) hK.C_nonneg) (by positivity)
      have hfac2 :
          (C1_q q lam)⁻¹ * (hM.C / (terminalDepthQ S b₀ (N + N0) : ℝ) ^ A) +
            2 * Real.exp (-c_ρ * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ)) ≤
          (C1_q q lam)⁻¹ * ((hM.C * (8 * (S : ℝ)) ^ A) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (-A)) +
            2 * Real.exp (-c_ρ * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hdiv_A (inv_nonneg.mpr hC1.le)) le_rfl
      exact mul_le_mul hfac1 hfac2
        (add_nonneg (mul_nonneg (inv_nonneg.mpr hC1.le) (div_nonneg hM.C_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg hK.C_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))))
    refine hstep_le1.trans_eq ?_
    dsimp only [C1_maj, C2_maj]
    calc
      (q : ℝ)⁻¹ * (hK.C * ((2 * (S : ℝ) + 2) ^ hK.κ * (blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ)) *
          ((C1_q q lam)⁻¹ * ((hM.C * (8 * (S : ℝ)) ^ A) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (-A)) +
            2 * Real.exp (-c_ρ * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ)))
        = ((q : ℝ)⁻¹ * hK.C * (2 * (S : ℝ) + 2) ^ hK.κ) *
            ((blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ *
              ((C1_q q lam)⁻¹ * ((hM.C * (8 * (S : ℝ)) ^ A) * (blockLenQ S b₀ (N + N0) : ℝ) ^ (-A)))) +
          ((q : ℝ)⁻¹ * hK.C * (2 * (S : ℝ) + 2) ^ hK.κ * 2) *
            ((blockLenQ S b₀ (N + N0) : ℝ) ^ hK.κ *
              Real.exp (-c_ρ * (blockLenQ S b₀ (N + N0) : ℝ) ^ (1 / 5 : ℝ))) := by ring
      _ = _ := by rw [hpow_comb]; ring
  -- Assemble `CoreWitnessQ`!
  refine ⟨{
    depth := depthN
    depth_pos := fun N => by
      dsimp only [depthN, selectedDepthQ]
      have := terminalDepthQ_pos (by omega) hb₀ (N + N0)
      omega
    depth_mono := fun a b hab => selectedDepthQ_mono S b₀ (Nat.add_le_add_right hab N0)
    depth_tendsto := (selectedDepthQ_tendsto (S := S) (b₀ := b₀) (by omega) (by omega)).comp
      (tendsto_add_atTop_nat N0)
    approx := approxN
    approx_le_density := fun N i => by
      dsimp only [approxN, depthN, selectedDepthQ]
      have hle := familyTransportZMod_le_ringDensityQ hodd (by omega) hρ0 hρ1
        (selectedPrefixesQ ρ S b₀ (N + N0))
        (prefixDepthQ S b₀ (N + N0))
        (terminalDepthQ S b₀ (N + N0))
        (selectedPrefixesQ_len ρ S b₀ (N + N0))
        ((resQ q (terminalDepthQ S b₀ (N + N0) + prefixDepthQ S b₀ (N + N0)) i : Nat) :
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
      have hj_ge : hK.N0 ≤ j := le_trans (le_max_left _ _) (Nat.le_add_left N0 N)
      set d_j : ℕ := prefixDepthQ S b₀ j
      set b_j : ℕ := blockLenQ S b₀ j
      set m_j : ℕ := terminalDepthQ S b₀ j
      set m_j1 : ℕ := terminalDepthQ S b₀ (j + 1)
      have hm_j : 1 ≤ m_j := terminalDepthQ_pos (by omega) hb₀ j
      have hm_j1 : 1 ≤ m_j1 := terminalDepthQ_pos (by omega) hb₀ (j + 1)
      have hmj_le : m_j ≤ m_j1 + b_j := by
        have hle : m_j ≤ m_j1 := terminalDepthQ_mono S b₀ (Nat.le_succ j)
        omega
      have hdepth1_eq : depthN (N + 1) = (m_j1 + b_j) + d_j := by
        dsimp only [depthN, selectedDepthQ]
        rw [hj1]
        simp only [prefixDepthQ]
        dsimp only [m_j1, d_j, b_j]
        omega
      let y_top : ZMod (q ^ ((m_j1 + b_j) + d_j)) :=
        castZModPow hdepth1_eq
          ((resQ q (depthN (N + 1)) z : Nat) : ZMod (q ^ (depthN (N + 1))))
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
              ((resQ q (depthN (N + 1)) z : Nat) : ZMod (q ^ (depthN (N + 1)))))
          rw [castZModPow_comp] at hcat
          have hLHS :
              familyTransportZMod q ρ (selectedPrefixesQ ρ S b₀ (N + 1 + N0))
                (prefixDepthQ S b₀ (N + 1 + N0)) (terminalDepthQ S b₀ (N + 1 + N0))
                (ringDensityQ q ρ (terminalDepthQ S b₀ (N + 1 + N0)))
                ((resQ q (depthN (N + 1)) z : Nat) : ZMod (q ^ (depthN (N + 1)))) =
              familyTransportZMod q ρ (concatFamilies (selectedPrefixesQ ρ S b₀ j) (balancedBlockQ ρ b_j))
                (d_j + b_j) m_j1 D_m1
                (castZModPow (by rw [hdepth1_eq]; omega)
                  ((resQ q (depthN (N + 1)) z : Nat) : ZMod (q ^ (depthN (N + 1))))) :=
            familyTransportZMod_eq_of_eq
              (by rw [hj1]; rfl) (by rw [hj1]; rfl) (by rw [hj1])
              (ringDensityQ q ρ (terminalDepthQ S b₀ (N + 1 + N0))) D_m1
              (ringDensityQ_castZModPow ρ (by rw [hj1]))
              ((resQ q (depthN (N + 1)) z : Nat) : ZMod (q ^ (depthN (N + 1))))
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
              (((resQ q (depthN N) (projToQ q (depthN (N + 1)) (depthN N) (by omega) z) : Nat) :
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
      have hkern := abs_familyTransportZMod_le (by omega) hρ0.le hρ1.le
        (selectedPrefixesQ ρ S b₀ j) d_j (m_j1 + b_j)
        (selectedPrefixesQ_len ρ S b₀ j)
        (hK.C * ((d_j : ℝ) + 1) ^ hK.κ) (hK.kernel_le j hj_ge) h_N y_top
      refine (mul_le_mul_of_nonneg_left hkern (by positivity)).trans ?_
      rw [← mul_assoc]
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
      exact mul_le_mul_of_nonneg_left hh_mean
        (mul_nonneg (by positivity) (mul_nonneg hK.C_nonneg (Real.rpow_nonneg (by positivity) _)))
  }⟩

/-- **Pillar B4-R Master Theorem 2 (`tendsto_lambdaK_q_of_sparseWordKernelQ_and_l1MixingQ`):**
For every non-Wieferich prime `q ≥ 5`, if for every supercritical tilt `λ ∈ (1, λ_crit(q))`
there exists an entropy-excess step denominator `S ≥ 4` such that every admissible base block
length `b₀ ≥ 4 * S` admits `SparseWordKernelQ` (degree `κ`) and `L1MixingQ` (exponent `A > κ`),
then `exists_schedule_prefixProb_ge_half` supplies the Chernoff tail and uniform prefix mass
automatically, yielding `lambdaK_q q k → lamCrit q` unconditionally via `H017` `CoreWitnessQ`
and `H016` Corollary `G3A`. -/
theorem tendsto_lambdaK_q_of_sparseWordKernelQ_and_l1MixingQ {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1))
    (h_inputs : ∀ lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)),
      ∃ S : ℕ, 4 ≤ S ∧ ∀ b₀ : ℕ, 4 * S ≤ b₀ →
        ∃ (hK : SparseWordKernelQ q lam S b₀) (A : ℝ),
          hK.κ < A ∧ Nonempty (L1MixingQ q (by omega) lam A)) :
    Tendsto (fun k : Nat => if hk : 2 ≤ k then lambdaK_q q k (by omega) hk else 1)
      atTop (nhds (lamCrit (q : ℝ))) := by
  refine tendsto_lambdaK_q_of_coreWitnessQ hq hq5 hW ?_
  intro lam hlam
  have hρ0 : 0 < 1 - lam⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam.1)
  have hρ1 : 1 - lam⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (lt_trans zero_lt_one hlam.1))
  rcases h_inputs lam hlam with ⟨S, hS, hKM⟩
  rcases exists_schedule_prefixProb_ge_half hρ0 hρ1 hS with ⟨b₀, c_ρ, hb₀, hc, hch, hprob⟩
  rcases hKM b₀ hb₀ with ⟨hK, A, hA, ⟨hM⟩⟩
  exact coreWitnessQ_of_sparseWordKernelQ_and_l1MixingQ hq hq5 hW hlam.1 hS hb₀ hc hch hprob hK hA hM

end CollatzAnalytic
