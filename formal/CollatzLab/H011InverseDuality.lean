import CollatzLab.H010SpineTransfer

/-!
# CollatzLab.H011InverseDuality

Pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`,
zero `Classical.choice`) machine-checked formalization of the inverse-duality algebraic core
for Hypothesis `H011`:

1. **Definitions & Concatenation Split:**
   - `invWordSum` and `invWordD` with `invWordD_append`, `invWordD_snoc`, `invWordD_odd`
     (for `IsPosWord`), and `forward_order_counterexample` on `[1, 1, 10]` at `k = 2`.
2. **Automatic Positivity & Odd Integrality:**
   - From `IsPosWord u`, `1 ≤ a`, and `(2 ^ invWordSum u * a) % 3 ^ u.length = invWordD u % 3 ^ u.length`:
     strict prefix bounds `invWordD (u.take k) < 2 ^ invWordSum (u.take k) * a`,
     positive odd integrality `3 ^ k * y + invWordD (u.take k) = 2 ^ invWordSum (u.take k) * a`,
     Syracuse step recurrence `3 * y_{k+1} + 1 = 2 ^ u_k * y_k`, and `3 ^ u.length * m < 2 ^ invWordSum u` at `a = 1`.
3. **2/3-Adic Duality, Coordinate Localization, MitM Split & Frozen Top Digit:**
   - `twoAdic_leaf_congruence` and `twoAdic_leaf_uniqueness`
   - `root_prefix_cleared_congr`, `root_prefix_localization`, `root_prefix_localization_iff`
   - `fwdD`, `fwdD_eq_invWordD_reverse`, `leaf_suffix_localization`, and minimal suffix length bound
   - `mitm_split_iff` and `frozen_top_digit`
4. **`a = 1` Primitivity, Mod-`6` Guard & Padding Invariance:**
   - `primitivity_a1_iff`, `primitivity_a1_invState_iff`, `primitivity_a1_head_ge4`
   - `mod6_guard` and `padding_invariance_a1`
5. **Finite Period-Folded Bridge to `H010.K_r_iter` & `decide` Witnesses:**
   - `foldedWordWeight`, `foldedWordWeightK`, `K_r_iter_eq_foldedWordWeightK`,
     `foldedWordWeight_eq_K_r_iter`, and axiom-free `decide` witnesses for `s = 1, 2`.
-/

namespace CollatzLab.H011

open CollatzLab.H009 CollatzLab.H010

/-! ## Section 0 — Pure `Init` Arithmetic, Modular & List Helpers -/

private theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (pow_pos_of_pos ha n) ha

private theorem pow3_pos (r : Nat) : 0 < 3 ^ r :=
  pow_pos_of_pos (by decide) r

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n :=
  pow_pos_of_pos (by decide) n

private theorem pow2_ge_two {n : Nat} (hn : 1 ≤ n) : 2 ≤ 2 ^ n := by
  have h : n = (n - 1) + 1 := by omega
  have hpow : 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (fun t => 2 ^ t) h
  rw [hpow, Nat.pow_succ]
  have hp := pow2_pos (n - 1)
  omega

private theorem pow3_dvd_three {r : Nat} (hr : 1 ≤ r) : 3 ∣ 3 ^ r := by
  have h : r = (r - 1) + 1 := by omega
  have hpow : 3 ^ r = 3 ^ ((r - 1) + 1) := congrArg (fun t => 3 ^ t) h
  refine ⟨3 ^ (r - 1), ?_⟩
  rw [hpow, Nat.pow_succ, Nat.mul_comm]

private theorem pow3_mul_split {a b : Nat} (hab : a ≤ b) : 3 ^ b = 3 ^ (b - a) * 3 ^ a := by
  have h : b = (b - a) + a := by omega
  have hpow : 3 ^ b = 3 ^ ((b - a) + a) := congrArg (fun t => 3 ^ t) h
  rw [hpow, Nat.pow_add]

private theorem pow2_mul_split {a b : Nat} (hab : a ≤ b) : 2 ^ b = 2 ^ (b - a) * 2 ^ a := by
  have h : b = (b - a) + a := by omega
  have hpow : 2 ^ b = 2 ^ ((b - a) + a) := congrArg (fun t => 2 ^ t) h
  rw [hpow, Nat.pow_add]

private theorem pow3_dvd_pow3 {a b : Nat} (hab : a ≤ b) : 3 ^ a ∣ 3 ^ b :=
  ⟨3 ^ (b - a), by rw [pow3_mul_split hab, Nat.mul_comm]⟩

private theorem pow2_dvd_pow2 {a b : Nat} (hab : a ≤ b) : 2 ^ a ∣ 2 ^ b :=
  ⟨2 ^ (b - a), by rw [pow2_mul_split hab, Nat.mul_comm]⟩

private theorem pow2_le_pow2 {a b : Nat} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  rw [pow2_mul_split hab]
  have hp := pow2_pos (b - a)
  exact Nat.le_mul_of_pos_left (2 ^ a) hp

private theorem pow3_dvd_mul_cancel {n u c : Nat} (hc : c % 3 ≠ 0) (hdvd : 3 ^ n ∣ u * c) :
    3 ^ n ∣ u := by
  induction n generalizing u with
  | zero => exact Nat.one_dvd u
  | succ k ih =>
    have h3 : 3 ∣ u * c := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨3 ^ k * q, ?_⟩
      rw [Nat.pow_succ] at hq
      calc
        u * c = 3 ^ k * 3 * q := hq
        _ = 3 * 3 ^ k * q := by rw [Nat.mul_comm (3 ^ k) 3]
        _ = 3 * (3 ^ k * q) := Nat.mul_assoc 3 (3 ^ k) q
    have hu3 : 3 ∣ u := by
      have hmod : (u * c) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
      rw [Nat.mul_mod] at hmod
      have hu0 : u % 3 = 0 := by
        have hu_lt : u % 3 < 3 := Nat.mod_lt u (by decide)
        have hc_lt : c % 3 < 3 := Nat.mod_lt c (by decide)
        rcases Nat.lt_trichotomy (u % 3) 1 with h0 | h1 | h2
        · omega
        · have hc12 : c % 3 = 1 ∨ c % 3 = 2 := by omega
          rcases hc12 with hc_1 | hc_2
          · simp [h1, hc_1] at hmod
          · simp [h1, hc_2] at hmod
        · have hu2 : u % 3 = 2 := by omega
          have hc12 : c % 3 = 1 ∨ c % 3 = 2 := by omega
          rcases hc12 with hc_1 | hc_2
          · simp [hu2, hc_1] at hmod
          · simp [hu2, hc_2] at hmod
      exact Nat.dvd_of_mod_eq_zero hu0
    rcases hu3 with ⟨u', rfl⟩
    have hdvd' : 3 ^ k ∣ u' * c := by
      rcases hdvd with ⟨q, hq⟩
      rw [Nat.pow_succ] at hq
      refine ⟨q, ?_⟩
      have hmul : 3 * (u' * c) = 3 * (3 ^ k * q) := by
        calc
          3 * (u' * c) = (3 * u') * c := (Nat.mul_assoc 3 u' c).symm
          _ = 3 ^ k * 3 * q := hq
          _ = 3 * 3 ^ k * q := by rw [Nat.mul_comm (3 ^ k) 3]
          _ = 3 * (3 ^ k * q) := Nat.mul_assoc 3 (3 ^ k) q
      exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
    rcases ih hdvd' with ⟨q', hq'⟩
    refine ⟨q', ?_⟩
    rw [hq', Nat.pow_succ]
    calc
      3 * (3 ^ k * q') = (3 * 3 ^ k) * q' := (Nat.mul_assoc 3 (3 ^ k) q').symm
      _ = 3 ^ k * 3 * q' := by rw [Nat.mul_comm 3 (3 ^ k)]

private theorem pow2_mod3_ne_zero : ∀ n : Nat, (2 ^ n) % 3 ≠ 0
  | 0 => by decide
  | n + 1 => by
    have ih := pow2_mod3_ne_zero n
    rw [Nat.pow_succ]
    omega

private theorem mod_pow3_mul_cancel {n a b c : Nat} (hc : c % 3 ≠ 0)
    (h : (a * c) % 3 ^ n = (b * c) % 3 ^ n) : a % 3 ^ n = b % 3 ^ n := by
  by_cases hab : a ≤ b
  · have hle : a * c ≤ b * c := Nat.mul_le_mul_right c hab
    have hdvd : 3 ^ n ∣ (b - a) * c := by
      rw [Nat.sub_mul]
      have h1 : b * c = 3 ^ n * (b * c / 3 ^ n) + (b * c) % 3 ^ n :=
        (Nat.div_add_mod (b * c) (3 ^ n)).symm
      have h2 : a * c = 3 ^ n * (a * c / 3 ^ n) + (a * c) % 3 ^ n :=
        (Nat.div_add_mod (a * c) (3 ^ n)).symm
      have hq : a * c / 3 ^ n ≤ b * c / 3 ^ n := Nat.div_le_div_right hle
      refine ⟨b * c / 3 ^ n - a * c / 3 ^ n, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases pow3_dvd_mul_cancel hc hdvd with ⟨q, hq⟩
    have hb : b = a + q * 3 ^ n := by
      rw [Nat.mul_comm (3 ^ n) q] at hq
      omega
    rw [hb, Nat.add_mul_mod_self_right]
  · have hba_le : b ≤ a := by omega
    have hle : b * c ≤ a * c := Nat.mul_le_mul_right c hba_le
    have hdvd : 3 ^ n ∣ (a - b) * c := by
      rw [Nat.sub_mul]
      have h1 : a * c = 3 ^ n * (a * c / 3 ^ n) + (a * c) % 3 ^ n :=
        (Nat.div_add_mod (a * c) (3 ^ n)).symm
      have h2 : b * c = 3 ^ n * (b * c / 3 ^ n) + (b * c) % 3 ^ n :=
        (Nat.div_add_mod (b * c) (3 ^ n)).symm
      have hq : b * c / 3 ^ n ≤ a * c / 3 ^ n := Nat.div_le_div_right hle
      refine ⟨a * c / 3 ^ n - b * c / 3 ^ n, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases pow3_dvd_mul_cancel hc hdvd with ⟨q, hq⟩
    have ha : a = b + q * 3 ^ n := by
      rw [Nat.mul_comm (3 ^ n) q] at hq
      omega
    rw [ha, Nat.add_mul_mod_self_right]

private theorem pow2_dvd_mul_cancel {n u c : Nat} (hc : c % 2 = 1) (hdvd : 2 ^ n ∣ u * c) :
    2 ^ n ∣ u := by
  induction n generalizing u with
  | zero => exact Nat.one_dvd u
  | succ k ih =>
    have h2 : 2 ∣ u * c := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨2 ^ k * q, ?_⟩
      rw [Nat.pow_succ] at hq
      calc
        u * c = 2 ^ k * 2 * q := hq
        _ = 2 * 2 ^ k * q := by rw [Nat.mul_comm (2 ^ k) 2]
        _ = 2 * (2 ^ k * q) := Nat.mul_assoc 2 (2 ^ k) q
    have hu2 : 2 ∣ u := by
      have hmod : (u * c) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
      rw [Nat.mul_mod, hc, Nat.mul_one, Nat.mod_mod] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod
    rcases hu2 with ⟨u', rfl⟩
    have hdvd' : 2 ^ k ∣ u' * c := by
      rcases hdvd with ⟨q, hq⟩
      rw [Nat.pow_succ] at hq
      refine ⟨q, ?_⟩
      have hmul : 2 * (u' * c) = 2 * (2 ^ k * q) := by
        calc
          2 * (u' * c) = (2 * u') * c := (Nat.mul_assoc 2 u' c).symm
          _ = 2 ^ k * 2 * q := hq
          _ = 2 * 2 ^ k * q := by rw [Nat.mul_comm (2 ^ k) 2]
          _ = 2 * (2 ^ k * q) := Nat.mul_assoc 2 (2 ^ k) q
      exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
    rcases ih hdvd' with ⟨q', hq'⟩
    refine ⟨q', ?_⟩
    rw [hq', Nat.pow_succ]
    calc
      2 * (2 ^ k * q') = (2 * 2 ^ k) * q' := (Nat.mul_assoc 2 (2 ^ k) q').symm
      _ = 2 ^ k * 2 * q' := by rw [Nat.mul_comm 2 (2 ^ k)]

private theorem pow3_mod2_eq_one : ∀ n : Nat, (3 ^ n) % 2 = 1
  | 0 => by decide
  | n + 1 => by
    have ih := pow3_mod2_eq_one n
    rw [Nat.pow_succ]
    omega

private theorem mod_pow2_mul_cancel {n a b c : Nat} (hc : c % 2 = 1)
    (h : (a * c) % 2 ^ n = (b * c) % 2 ^ n) : a % 2 ^ n = b % 2 ^ n := by
  by_cases hab : a ≤ b
  · have hle : a * c ≤ b * c := Nat.mul_le_mul_right c hab
    have hdvd : 2 ^ n ∣ (b - a) * c := by
      rw [Nat.sub_mul]
      have h1 : b * c = 2 ^ n * (b * c / 2 ^ n) + (b * c) % 2 ^ n :=
        (Nat.div_add_mod (b * c) (2 ^ n)).symm
      have h2 : a * c = 2 ^ n * (a * c / 2 ^ n) + (a * c) % 2 ^ n :=
        (Nat.div_add_mod (a * c) (2 ^ n)).symm
      have hq : a * c / 2 ^ n ≤ b * c / 2 ^ n := Nat.div_le_div_right hle
      refine ⟨b * c / 2 ^ n - a * c / 2 ^ n, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases pow2_dvd_mul_cancel hc hdvd with ⟨q, hq⟩
    have hb : b = a + q * 2 ^ n := by
      rw [Nat.mul_comm (2 ^ n) q] at hq
      omega
    rw [hb, Nat.add_mul_mod_self_right]
  · have hba_le : b ≤ a := by omega
    have hle : b * c ≤ a * c := Nat.mul_le_mul_right c hba_le
    have hdvd : 2 ^ n ∣ (a - b) * c := by
      rw [Nat.sub_mul]
      have h1 : a * c = 2 ^ n * (a * c / 2 ^ n) + (a * c) % 2 ^ n :=
        (Nat.div_add_mod (a * c) (2 ^ n)).symm
      have h2 : b * c = 2 ^ n * (b * c / 2 ^ n) + (b * c) % 2 ^ n :=
        (Nat.div_add_mod (b * c) (2 ^ n)).symm
      have hq : b * c / 2 ^ n ≤ a * c / 2 ^ n := Nat.div_le_div_right hle
      refine ⟨a * c / 2 ^ n - b * c / 2 ^ n, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases pow2_dvd_mul_cancel hc hdvd with ⟨q, hq⟩
    have ha : a = b + q * 2 ^ n := by
      rw [Nat.mul_comm (2 ^ n) q] at hq
      omega
    rw [ha, Nat.add_mul_mod_self_right]

private theorem mod_add_self_cancel {r d M : Nat} (hr : r < M) (hd : d < M)
    (h : (r + d) % M = r) : d = 0 := by
  by_cases hlt : r + d < M
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have hsub : r + d - M < M := by omega
    have heq : r + d = (r + d - M) + 1 * M := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub] at h
    omega

private theorem mod_add_cancel {a b c M : Nat} (hM : 0 < M)
    (h : (a + c) % M = (b + c) % M) : a % M = b % M := by
  let a' := a % M
  let b' := b % M
  have ha' : a' < M := Nat.mod_lt a hM
  have hb' : b' < M := Nat.mod_lt b hM
  have heq' : (a' + c) % M = (b' + c) % M := by
    rw [Nat.add_mod a' c M, Nat.add_mod b' c M]
    dsimp [a', b']
    rw [Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod a c M, ← Nat.add_mod b c M, h]
  by_cases hab : a' ≤ b'
  · let d := b' - a'
    have hd : d < M := by omega
    have hbd : b' = a' + d := by omega
    rw [hbd] at heq'
    have hr : (a' + d + c) % M = ((a' + c) % M + d) % M := by
      have hswap : a' + d + c = (a' + c) + d := by omega
      rw [hswap, Nat.add_mod (a' + c) d M, Nat.mod_eq_of_lt hd]
    rw [hr] at heq'
    have hr_lt : (a' + c) % M < M := Nat.mod_lt (a' + c) hM
    have hd0 : d = 0 := mod_add_self_cancel hr_lt hd heq'.symm
    change a' = b'
    omega
  · have hba : b' ≤ a' := by omega
    let d := a' - b'
    have hd : d < M := by omega
    have had : a' = b' + d := by omega
    rw [had] at heq'
    have hr : (b' + d + c) % M = ((b' + c) % M + d) % M := by
      have hswap : b' + d + c = (b' + c) + d := by omega
      rw [hswap, Nat.add_mod (b' + c) d M, Nat.mod_eq_of_lt hd]
    rw [hr] at heq'
    have hr_lt : (b' + c) % M < M := Nat.mod_lt (b' + c) hM
    have hd0 : d = 0 := mod_add_self_cancel hr_lt hd heq'
    change a' = b'
    omega

private theorem mod_add_congr {a b c M : Nat} (h : a % M = b % M) :
    (a + c) % M = (b + c) % M := by
  rw [Nat.add_mod a c M, h, ← Nat.add_mod]

private theorem mod_mul_left_congr {a b c M : Nat} (h : a % M = b % M) :
    (c * a) % M = (c * b) % M := by
  rw [Nat.mul_mod c a M, h, ← Nat.mul_mod]

private theorem mod_mul_right_congr {a b c M : Nat} (h : a % M = b % M) :
    (a * c) % M = (b * c) % M := by
  rw [Nat.mul_mod a c M, h, ← Nat.mul_mod]

private theorem sumRange_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ x, x < n → f x = g x) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun x hx => h x (by omega))
    have hk := h k (by omega)
    simp only [sumRange, ih', hk]

private theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun x => c * f x) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.mul_add]

private theorem sumRange_mul_right (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun x => f x * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.add_mul]

private theorem sumRange_zero_fun (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

private theorem sumRange_add_fun (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun x => f x + g x) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_swap (a b : Nat) (f : Nat → Nat → Nat) :
    sumRange a (fun i => sumRange b (fun j => f i j)) =
      sumRange b (fun j => sumRange a (fun i => f i j)) := by
  induction a with
  | zero => simp [sumRange, sumRange_zero_fun]
  | succ k ih =>
    simp only [sumRange, ih, ← sumRange_add_fun]

private theorem sumRange_single {n k v : Nat} (hk : k < n) :
    sumRange n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [sumRange]
    by_cases hkm : m = k
    · subst hkm
      have h0 : sumRange m (fun i => if i = m then v else 0) = 0 := by
        symm
        calc
          0 = sumRange m (fun _ => 0) := (sumRange_zero_fun m).symm
          _ = sumRange m (fun i => if i = m then v else 0) := by
            apply sumRange_congr
            intro i hi
            have hne : i ≠ m := by omega
            simp only [hne, ↓reduceIte]
      simp [h0]
    · have hk' : k < m := by omega
      have hih := ih hk'
      simp [hih, hkm]

private theorem fin_injective_surjective : ∀ n : Nat, ∀ (f : Nat → Nat),
    (∀ i, i < n → f i < n) →
    (∀ i j, i < n → j < n → f i = f j → i = j) →
    ∀ y, y < n → ∃ k, k < n ∧ f k = y
  | 0, _, _, _, y, hy => by omega
  | n + 1, f, hbound, hinj, y, hy => by
    by_cases hyfn : y = f n
    · exact ⟨n, by omega, hyfn.symm⟩
    · let g : Nat → Nat := fun i => if f i = n then f n else f i
      have hg_bound : ∀ i, i < n → g i < n := by
        intro i hi
        dsimp [g]
        split
        · rename_i hfi
          have hne : f n ≠ n := by
            intro hfn
            have hin := hinj i n (by omega) (by omega) (by rw [hfi, hfn])
            omega
          have hfn_lt : f n < n + 1 := hbound n (by omega)
          omega
        · have hfi_lt : f i < n + 1 := hbound i (by omega)
          omega
      have hg_inj : ∀ i j, i < n → j < n → g i = g j → i = j := by
        intro i j hi hj hEq
        dsimp [g] at hEq
        split at hEq <;> split at hEq
        · rename_i h1 h2
          exact hinj i j (by omega) (by omega) (by rw [h1, h2])
        · rename_i h1 h2
          have hnj := hinj n j (by omega) (by omega) hEq
          omega
        · rename_i h1 h2
          have hin := hinj i n (by omega) (by omega) hEq
          omega
        · exact hinj i j (by omega) (by omega) hEq
      by_cases hyn : y = n
      · have hfn_lt : f n < n := by
          have h1 : f n < n + 1 := hbound n (by omega)
          omega
        rcases fin_injective_surjective n g hg_bound hg_inj (f n) hfn_lt with ⟨k, hk, hgk⟩
        have hfk_ne : f k ≠ f n := by
          intro heq
          have := hinj k n (by omega) (by omega) heq
          omega
        dsimp [g] at hgk
        split at hgk
        · rename_i hfk
          exact ⟨k, by omega, by rw [hyn, hfk]⟩
        · contradiction
      · have hy_lt : y < n := by omega
        rcases fin_injective_surjective n g hg_bound hg_inj y hy_lt with ⟨k, hk, hgk⟩
        dsimp [g] at hgk
        split at hgk
        · exact absurd hgk (Ne.symm hyfn)
        · exact ⟨k, by omega, hgk⟩

private theorem take_append_left (uL uR : List Nat) : (uL ++ uR).take uL.length = uL := by
  induction uL with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, List.take_succ_cons, ih]

/-- Element of `u` at 0-based index `k` (returning `0` out of bounds). -/
def wordAt : List Nat → Nat → Nat
  | x :: _, 0 => x
  | _ :: xs, k + 1 => wordAt xs k
  | [], _ => 0

theorem wordAt_mem : ∀ (u : List Nat) (k : Nat), k < u.length → wordAt u k ∈ u
  | [], _, hk => by simp at hk
  | x :: _, 0, _ => List.mem_cons_self
  | x :: xs, k + 1, hk => by
    simp only [List.length_cons] at hk
    exact List.mem_cons_of_mem x (wordAt_mem xs k (by omega))

theorem take_succ_eq_snoc : ∀ (u : List Nat) (k : Nat), k < u.length →
    u.take (k + 1) = u.take k ++ [wordAt u k]
  | [], _, hk => by simp at hk
  | x :: _, 0, _ => rfl
  | x :: xs, k + 1, hk => by
    simp only [List.length_cons] at hk
    have ih := take_succ_eq_snoc xs k (by omega)
    simp only [List.take_succ_cons, wordAt, ih, List.cons_append]

private def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allRange n p && p n

private theorem allRange_spec {n : Nat} {p : Nat → Bool} :
    allRange n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => simp [allRange]
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hp⟩ i hi
      by_cases hik : i = k
      · subst hik; exact hp
      · exact hk i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

/-! ## Section 1 — Definitions & Concatenation Split -/

/-- Sum of exponents `V_u = ∑ u_i` of an inverse Syracuse word. -/
def invWordSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + invWordSum xs

/-- Reverse-free recursive inverse affine constant `D_u` satisfying
`invWordD [] = 0` and `invWordD (u ++ [uk]) = 2 ^ uk * invWordD u + 3 ^ u.length`. -/
def invWordD : List Nat → Nat
  | [] => 0
  | _ :: xs => 2 ^ invWordSum xs + 3 * invWordD xs

/-- Positivity predicate for inverse Syracuse words: every entry satisfies `1 ≤ x`. -/
def IsPosWord (u : List Nat) : Prop := ∀ x, x ∈ u → 1 ≤ x

theorem invWordSum_nil : invWordSum [] = 0 := rfl

theorem invWordSum_cons (x : Nat) (xs : List Nat) :
    invWordSum (x :: xs) = x + invWordSum xs := rfl

theorem invWordSum_append (uL uR : List Nat) :
    invWordSum (uL ++ uR) = invWordSum uL + invWordSum uR := by
  induction uL with
  | nil => simp [invWordSum]
  | cons x xs ih =>
    simp only [List.cons_append, invWordSum, ih]
    omega

theorem invWordSum_snoc (u : List Nat) (uk : Nat) :
    invWordSum (u ++ [uk]) = invWordSum u + uk := by
  rw [invWordSum_append]
  simp [invWordSum]

theorem invWordSum_ge_length {u : List Nat} (hpos : IsPosWord u) :
    u.length ≤ invWordSum u := by
  induction u with
  | nil => simp [invWordSum]
  | cons x xs ih =>
    have hx : 1 ≤ x := hpos x List.mem_cons_self
    have hxs : IsPosWord xs := fun z hz => hpos z (List.mem_cons_of_mem x hz)
    have ih' := ih hxs
    simp only [List.length_cons, invWordSum]
    omega

theorem invWordD_nil : invWordD [] = 0 := rfl

theorem invWordD_cons (x : Nat) (xs : List Nat) :
    invWordD (x :: xs) = 2 ^ invWordSum xs + 3 * invWordD xs := rfl

theorem invWordD_append (uL uR : List Nat) :
    invWordD (uL ++ uR) = 2 ^ invWordSum uR * invWordD uL + 3 ^ uL.length * invWordD uR := by
  induction uL with
  | nil => simp [invWordD]
  | cons x xs ih =>
    simp only [List.cons_append, invWordD, invWordSum_append, List.length_cons]
    rw [ih, Nat.pow_add, Nat.pow_succ]
    have h1 : 2 ^ invWordSum xs * 2 ^ invWordSum uR = 2 ^ invWordSum uR * 2 ^ invWordSum xs :=
      Nat.mul_comm _ _
    rw [h1, Nat.mul_add, Nat.mul_add]
    rw [← Nat.mul_assoc 3 (2 ^ invWordSum uR) (invWordD xs),
        Nat.mul_comm 3 (2 ^ invWordSum uR),
        Nat.mul_assoc (2 ^ invWordSum uR) 3 (invWordD xs)]
    rw [← Nat.mul_assoc 3 (3 ^ xs.length) (invWordD uR),
        Nat.mul_comm 3 (3 ^ xs.length)]
    omega

theorem invWordD_snoc (u : List Nat) (uk : Nat) :
    invWordD (u ++ [uk]) = 2 ^ uk * invWordD u + 3 ^ u.length := by
  rw [invWordD_append]
  simp [invWordSum, invWordD]

theorem invWordD_pos {u : List Nat} (hlen : 1 ≤ u.length) : 1 ≤ invWordD u := by
  cases u with
  | nil => simp at hlen
  | cons x xs =>
    simp only [invWordD]
    have hp := pow2_pos (invWordSum xs)
    omega

/-- Every nonempty positive word has odd `invWordD u`. Note `IsPosWord u` is essential since
`invWordD [1, 0] = 4`. -/
theorem invWordD_odd {u : List Nat} (hpos : IsPosWord u) (hlen : 1 ≤ u.length) :
    invWordD u % 2 = 1 := by
  induction u with
  | nil => simp at hlen
  | cons x xs ih =>
    cases xs with
    | nil => simp [invWordD, invWordSum]
    | cons y ys =>
      have hpos_xs : IsPosWord (y :: ys) := fun z hz => hpos z (List.mem_cons_of_mem x hz)
      have ih_xs := ih hpos_xs (by simp)
      have hy : 1 ≤ y := hpos y (List.mem_cons_of_mem x List.mem_cons_self)
      have hsum : 1 ≤ invWordSum (y :: ys) := by
        simp only [invWordSum]
        omega
      have heven : 2 ^ invWordSum (y :: ys) % 2 = 0 := by
        have hsp : invWordSum (y :: ys) = (invWordSum (y :: ys) - 1) + 1 := by omega
        rw [hsp, Nat.pow_succ]
        omega
      rw [invWordD_cons, Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod, Nat.mul_mod, ih_xs]

/-- Explicit counterexample showing forward-order `[1, 1, 10]` violates `invWordD (take 2) < 2^U`
at `k = 2`, whereas its inverse-order reversal `[10, 1, 1]` is valid at `a = 1` with strict
prefix bounds for all `k ≤ 3`. -/
theorem forward_order_counterexample :
    let w := [1, 1, 10]
    let u := [10, 1, 1]
    invWordD (w.take 2) = 5 ∧
    2 ^ invWordSum (w.take 2) = 4 ∧
    ¬ (invWordD (w.take 2) < 2 ^ invWordSum (w.take 2) * 1) ∧
    ¬ (invWordD w < 2 ^ invWordSum w * 1) ∧
    IsPosWord u ∧
    (2 ^ invWordSum u * 1) % 3 ^ u.length = invWordD u % 3 ^ u.length ∧
    (∀ k, k ≤ 3 → invWordD (u.take k) < 2 ^ invWordSum (u.take k) * 1) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · cases hx
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide

/-! ## Section 2 — Automatic Positivity & Odd Integrality -/

theorem prefix_mod_pow3 {u : List Nat} {a k : Nat}
    (hmod : (2 ^ invWordSum u * a) % 3 ^ u.length = invWordD u % 3 ^ u.length)
    (hk : k ≤ u.length) :
    (2 ^ invWordSum (u.take k) * a) % 3 ^ k = invWordD (u.take k) % 3 ^ k := by
  have hsplit : u.take k ++ u.drop k = u := List.take_append_drop k u
  have hlenL : (u.take k).length = k := by
    rw [List.length_take]
    omega
  have hdvd : 3 ^ k ∣ 3 ^ u.length := pow3_dvd_pow3 hk
  have hmodk : (2 ^ invWordSum u * a) % 3 ^ k = invWordD u % 3 ^ k := by
    rw [← Nat.mod_mod_of_dvd (2 ^ invWordSum u * a) hdvd, hmod,
        Nat.mod_mod_of_dvd (invWordD u) hdvd]
  rw [← hsplit, invWordSum_append, invWordD_append, hlenL] at hmodk
  have hL : 2 ^ (invWordSum (u.take k) + invWordSum (u.drop k)) * a =
      (2 ^ invWordSum (u.take k) * a) * 2 ^ invWordSum (u.drop k) := by
    rw [Nat.pow_add]
    calc
      2 ^ invWordSum (u.take k) * 2 ^ invWordSum (u.drop k) * a
          = 2 ^ invWordSum (u.take k) * (2 ^ invWordSum (u.drop k) * a) := Nat.mul_assoc _ _ _
      _ = 2 ^ invWordSum (u.take k) * (a * 2 ^ invWordSum (u.drop k)) := by
          rw [Nat.mul_comm (2 ^ invWordSum (u.drop k)) a]
      _ = (2 ^ invWordSum (u.take k) * a) * 2 ^ invWordSum (u.drop k) :=
          (Nat.mul_assoc _ _ _).symm
  have hR : (2 ^ invWordSum (u.drop k) * invWordD (u.take k) +
      3 ^ k * invWordD (u.drop k)) % 3 ^ k =
      (invWordD (u.take k) * 2 ^ invWordSum (u.drop k)) % 3 ^ k := by
    rw [Nat.add_comm, Nat.mul_add_mod_self_left, Nat.mul_comm]
  rw [hL, hR] at hmodk
  exact mod_pow3_mul_cancel (pow2_mod3_ne_zero (invWordSum (u.drop k))) hmodk

theorem prefix_witness_pos_odd {u : List Nat} {a : Nat}
    (hpos : IsPosWord u) (ha : 1 ≤ a)
    (hmod : (2 ^ invWordSum u * a) % 3 ^ u.length = invWordD u % 3 ^ u.length) :
    ∀ k, k ≤ u.length →
      ∃ y, 1 ≤ y ∧ (1 ≤ k → y % 2 = 1) ∧
        3 ^ k * y + invWordD (u.take k) = 2 ^ invWordSum (u.take k) * a := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨a, ha, fun h0 => by omega, ?_⟩
    simp [invWordD, invWordSum]
  | succ k ih =>
    rcases ih (by omega) with ⟨y, hy1, _, hy_eq⟩
    have hk_lt : k < u.length := by omega
    let x := wordAt u k
    have hx_mem : x ∈ u := wordAt_mem u k hk_lt
    have hx1 : 1 ≤ x := hpos x hx_mem
    have htake : u.take (k + 1) = u.take k ++ [x] := take_succ_eq_snoc u k hk_lt
    have hlen_k : (u.take k).length = k := by
      rw [List.length_take]
      omega
    have hD_succ : invWordD (u.take (k + 1)) = 2 ^ x * invWordD (u.take k) + 3 ^ k := by
      rw [htake, invWordD_snoc, hlen_k]
    have hV_succ : invWordSum (u.take (k + 1)) = invWordSum (u.take k) + x := by
      rw [htake, invWordSum_snoc]
    have h2x : 2 ≤ 2 ^ x := pow2_ge_two hx1
    have h2xy_ge : 2 ≤ 2 ^ x * y := by
      have h1 : 2 ^ x * 1 ≤ 2 ^ x * y := Nat.mul_le_mul_left (2 ^ x) hy1
      omega
    have hscaled : 3 ^ k * (2 ^ x * y - 1) + invWordD (u.take (k + 1)) =
        2 ^ invWordSum (u.take (k + 1)) * a := by
      have hmul : 2 ^ x * (3 ^ k * y + invWordD (u.take k)) =
          2 ^ x * (2 ^ invWordSum (u.take k) * a) := congrArg (fun t => 2 ^ x * t) hy_eq
      rw [Nat.mul_add] at hmul
      have hsub : 2 ^ x * y = (2 ^ x * y - 1) + 1 := by omega
      have hL1 : 2 ^ x * (3 ^ k * y) = 3 ^ k * (2 ^ x * y - 1) + 3 ^ k := by
        calc
          2 ^ x * (3 ^ k * y) = 3 ^ k * (2 ^ x * y) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ x) (3 ^ k), Nat.mul_assoc]
          _ = 3 ^ k * ((2 ^ x * y - 1) + 1) := by rw [← hsub]
          _ = 3 ^ k * (2 ^ x * y - 1) + 3 ^ k := by rw [Nat.mul_add, Nat.mul_one]
      have hR1 : 2 ^ x * (2 ^ invWordSum (u.take k) * a) =
          2 ^ invWordSum (u.take (k + 1)) * a := by
        rw [hV_succ, Nat.pow_add, Nat.mul_comm (2 ^ invWordSum (u.take k)) (2 ^ x), Nat.mul_assoc]
      rw [hL1, hR1] at hmul
      rw [hD_succ]
      omega
    have hmod_succ := prefix_mod_pow3 hmod hk
    rw [← hscaled] at hmod_succ
    have hmod_zero : (3 ^ k * (2 ^ x * y - 1)) % 3 ^ (k + 1) = 0 := by
      have h0 : (3 ^ k * (2 ^ x * y - 1) + invWordD (u.take (k + 1))) % 3 ^ (k + 1) =
          (0 + invWordD (u.take (k + 1))) % 3 ^ (k + 1) := by
        simpa using hmod_succ
      exact mod_add_cancel (pow3_pos (k + 1)) h0
    have hpow_split : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
    rw [hpow_split, Nat.mul_mod_mul_left] at hmod_zero
    have h3_zero : 3 ^ k * ((2 ^ x * y - 1) % 3) = 3 ^ k * 0 := by
      simpa using hmod_zero
    have hdiv3 : (2 ^ x * y - 1) % 3 = 0 := Nat.eq_of_mul_eq_mul_left (pow3_pos k) h3_zero
    let y' := (2 ^ x * y - 1) / 3
    have hy'_mul : 3 * y' = 2 ^ x * y - 1 := by
      have hdm := (Nat.div_add_mod (2 ^ x * y - 1) 3).symm
      omega
    have hy'_ge1 : 1 ≤ y' := by omega
    have hy'_odd : y' % 2 = 1 := by
      have h2x_even : 2 ^ x % 2 = 0 := by
        have hsp : x = (x - 1) + 1 := by omega
        rw [hsp, Nat.pow_succ]
        omega
      have h2xy_even : (2 ^ x * y) % 2 = 0 := by
        rw [Nat.mul_mod, h2x_even, Nat.zero_mul]
      omega
    refine ⟨y', hy'_ge1, fun _ => hy'_odd, ?_⟩
    rw [← hscaled, ← hy'_mul, Nat.pow_succ, Nat.mul_assoc (3 ^ k) 3 y']

theorem invWordD_prefix_lt {u : List Nat} {a k : Nat}
    (hpos : IsPosWord u) (ha : 1 ≤ a)
    (hmod : (2 ^ invWordSum u * a) % 3 ^ u.length = invWordD u % 3 ^ u.length)
    (hk : k ≤ u.length) :
    invWordD (u.take k) < 2 ^ invWordSum (u.take k) * a := by
  rcases prefix_witness_pos_odd hpos ha hmod k hk with ⟨y, hy1, _, hy_eq⟩
  have h3pos : 1 ≤ 3 ^ k * y := Nat.mul_pos (pow3_pos k) hy1
  omega

theorem prefix_integrality {u : List Nat} {a k : Nat}
    (hpos : IsPosWord u) (ha : 1 ≤ a)
    (hmod : (2 ^ invWordSum u * a) % 3 ^ u.length = invWordD u % 3 ^ u.length)
    (hk : k ≤ u.length) :
    ∃ y, 1 ≤ y ∧ 3 ^ k * y + invWordD (u.take k) = 2 ^ invWordSum (u.take k) * a := by
  rcases prefix_witness_pos_odd hpos ha hmod k hk with ⟨y, hy1, _, hy_eq⟩
  exact ⟨y, hy1, hy_eq⟩

theorem prefix_odd_integrality {u : List Nat} {a k : Nat}
    (hpos : IsPosWord u) (ha : 1 ≤ a)
    (hmod : (2 ^ invWordSum u * a) % 3 ^ u.length = invWordD u % 3 ^ u.length)
    (hk1 : 1 ≤ k) (hk : k ≤ u.length) :
    ∃ y, 1 ≤ y ∧ y % 2 = 1 ∧
      3 ^ k * y + invWordD (u.take k) = 2 ^ invWordSum (u.take k) * a := by
  rcases prefix_witness_pos_odd hpos ha hmod k hk with ⟨y, hy1, hyodd, hy_eq⟩
  exact ⟨y, hy1, hyodd hk1, hy_eq⟩

theorem prefix_witness_unique {u : List Nat} {a k y1 y2 : Nat}
    (h1 : 3 ^ k * y1 + invWordD (u.take k) = 2 ^ invWordSum (u.take k) * a)
    (h2 : 3 ^ k * y2 + invWordD (u.take k) = 2 ^ invWordSum (u.take k) * a) :
    y1 = y2 := by
  have hmul : 3 ^ k * y1 = 3 ^ k * y2 := by omega
  exact Nat.eq_of_mul_eq_mul_left (pow3_pos k) hmul

/-- Canonical inverse trajectory state `y_k` along word `u` from root `a`. -/
def invState (u : List Nat) (a k : Nat) : Nat :=
  (2 ^ invWordSum (u.take k) * a - invWordD (u.take k)) / 3 ^ k

theorem invState_eq_of_witness {u : List Nat} {a k y : Nat}
    (hy : 3 ^ k * y + invWordD (u.take k) = 2 ^ invWordSum (u.take k) * a) :
    invState u a k = y := by
  dsimp [invState]
  have hsub : 2 ^ invWordSum (u.take k) * a - invWordD (u.take k) = 3 ^ k * y := by omega
  rw [hsub, Nat.mul_comm (3 ^ k) y, Nat.mul_div_cancel y (pow3_pos k)]

theorem invState_spec {u : List Nat} {a k : Nat}
    (hpos : IsPosWord u) (ha : 1 ≤ a)
    (hmod : (2 ^ invWordSum u * a) % 3 ^ u.length = invWordD u % 3 ^ u.length)
    (hk : k ≤ u.length) :
    1 ≤ invState u a k ∧
    (1 ≤ k → invState u a k % 2 = 1) ∧
    3 ^ k * invState u a k + invWordD (u.take k) = 2 ^ invWordSum (u.take k) * a := by
  rcases prefix_witness_pos_odd hpos ha hmod k hk with ⟨y, hy1, hyodd, hy_eq⟩
  have heq := invState_eq_of_witness hy_eq
  rw [heq]
  exact ⟨hy1, hyodd, hy_eq⟩

theorem syracuse_step_of_eq {u : List Nat} {a k yk yk1 : Nat}
    (hk : k < u.length)
    (hyk : 3 ^ k * yk + invWordD (u.take k) = 2 ^ invWordSum (u.take k) * a)
    (hyk1 : 3 ^ (k + 1) * yk1 + invWordD (u.take (k + 1)) =
      2 ^ invWordSum (u.take (k + 1)) * a) :
    3 * yk1 + 1 = 2 ^ wordAt u k * yk := by
  have htake : u.take (k + 1) = u.take k ++ [wordAt u k] := take_succ_eq_snoc u k hk
  have hlen : (u.take k).length = k := by
    rw [List.length_take]
    omega
  rw [htake, invWordD_snoc, invWordSum_snoc, hlen] at hyk1
  have hmul : 2 ^ wordAt u k * (3 ^ k * yk + invWordD (u.take k)) =
      2 ^ wordAt u k * (2 ^ invWordSum (u.take k) * a) := congrArg (fun t => 2 ^ wordAt u k * t) hyk
  rw [Nat.mul_add] at hmul
  have hR : 2 ^ wordAt u k * (2 ^ invWordSum (u.take k) * a) =
      2 ^ (invWordSum (u.take k) + wordAt u k) * a := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ invWordSum (u.take k)) (2 ^ wordAt u k), Nat.mul_assoc]
  rw [hR, ← hyk1] at hmul
  have hL1 : 2 ^ wordAt u k * (3 ^ k * yk) = 3 ^ k * (2 ^ wordAt u k * yk) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ wordAt u k) (3 ^ k), Nat.mul_assoc]
  have hL2 : 3 ^ (k + 1) * yk1 + (2 ^ wordAt u k * invWordD (u.take k) + 3 ^ k) =
      3 ^ k * (3 * yk1 + 1) + 2 ^ wordAt u k * invWordD (u.take k) := by
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_assoc (3 ^ k) 3 yk1]
    omega
  rw [hL1, hL2] at hmul
  have hcancel : 3 ^ k * (2 ^ wordAt u k * yk) = 3 ^ k * (3 * yk1 + 1) := by omega
  exact (Nat.eq_of_mul_eq_mul_left (pow3_pos k) hcancel).symm

theorem invState_syracuse_step {u : List Nat} {a k : Nat}
    (hpos : IsPosWord u) (ha : 1 ≤ a)
    (hmod : (2 ^ invWordSum u * a) % 3 ^ u.length = invWordD u % 3 ^ u.length)
    (hk : k < u.length) :
    3 * invState u a (k + 1) + 1 = 2 ^ wordAt u k * invState u a k := by
  have h0 := (invState_spec hpos ha hmod (by omega : k ≤ u.length)).2.2
  have h1 := (invState_spec hpos ha hmod (by omega : k + 1 ≤ u.length)).2.2
  exact syracuse_step_of_eq hk h0 h1

theorem root_one_strict_lt {u : List Nat} {m : Nat}
    (hlen : 1 ≤ u.length)
    (hm : 3 ^ u.length * m + invWordD u = 2 ^ invWordSum u) :
    3 ^ u.length * m < 2 ^ invWordSum u := by
  have hD := invWordD_pos hlen
  omega

/-! ## Section 3 — `2`/`3`-Adic Duality, Coordinate Localization, MitM Split & Frozen Top Digit -/

theorem twoAdic_leaf_congruence {s m : Nat} {u : List Nat} {V a : Nat}
    (ha : a % 2 = 1) (heq : 3 ^ s * m + invWordD u = 2 ^ V * a) :
    (3 ^ s * m + invWordD u) % 2 ^ (V + 1) = 2 ^ V % 2 ^ (V + 1) := by
  rw [heq]
  have ha_div : a = 2 * (a / 2) + 1 := by
    have h := (Nat.div_add_mod a 2).symm
    omega
  have hexp : 2 ^ V * a = (a / 2) * 2 ^ (V + 1) + 2 ^ V := by
    calc
      2 ^ V * a = 2 ^ V * (2 * (a / 2) + 1) := by rw [← ha_div]
      _ = 2 ^ V * 2 * (a / 2) + 2 ^ V := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      _ = 2 ^ (V + 1) * (a / 2) + 2 ^ V := by rw [Nat.pow_succ]
      _ = (a / 2) * 2 ^ (V + 1) + 2 ^ V := by rw [Nat.mul_comm]
  rw [hexp, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.add_comm]

theorem twoAdic_leaf_uniqueness {s m1 m2 : Nat} {u : List Nat} {V a1 a2 : Nat}
    (ha1 : a1 % 2 = 1) (ha2 : a2 % 2 = 1)
    (heq1 : 3 ^ s * m1 + invWordD u = 2 ^ V * a1)
    (heq2 : 3 ^ s * m2 + invWordD u = 2 ^ V * a2) :
    m1 % 2 ^ (V + 1) = m2 % 2 ^ (V + 1) := by
  have h1 := twoAdic_leaf_congruence ha1 heq1
  have h2 := twoAdic_leaf_congruence ha2 heq2
  have hsum : (3 ^ s * m1 + invWordD u) % 2 ^ (V + 1) =
      (3 ^ s * m2 + invWordD u) % 2 ^ (V + 1) := by rw [h1, h2]
  have hmul : (m1 * 3 ^ s) % 2 ^ (V + 1) = (m2 * 3 ^ s) % 2 ^ (V + 1) := by
    rw [Nat.mul_comm m1 (3 ^ s), Nat.mul_comm m2 (3 ^ s)]
    exact mod_add_cancel (pow2_pos (V + 1)) hsum
  exact mod_pow2_mul_cancel (pow3_mod2_eq_one s) hmul

theorem root_prefix_cleared_congr {u v : List Nat} {r : Nat}
    (hru : r ≤ u.length) (_hrv : r ≤ v.length) (hpref : u.take r = v.take r) :
    (2 ^ invWordSum v * invWordD u) % 3 ^ r = (2 ^ invWordSum u * invWordD v) % 3 ^ r := by
  let p := u.take r
  have hp_len : p.length = r := by
    dsimp [p]
    rw [List.length_take]
    omega
  have hu_split : p ++ u.drop r = u := List.take_append_drop r u
  have hv_split : p ++ v.drop r = v := by
    dsimp [p]
    rw [hpref]
    exact List.take_append_drop r v
  have hV_u : invWordSum u = invWordSum p + invWordSum (u.drop r) := by
    calc
      invWordSum u = invWordSum (p ++ u.drop r) := congrArg invWordSum hu_split.symm
      _ = invWordSum p + invWordSum (u.drop r) := invWordSum_append p (u.drop r)
  have hV_v : invWordSum v = invWordSum p + invWordSum (v.drop r) := by
    calc
      invWordSum v = invWordSum (p ++ v.drop r) := congrArg invWordSum hv_split.symm
      _ = invWordSum p + invWordSum (v.drop r) := invWordSum_append p (v.drop r)
  have hD_u : invWordD u % 3 ^ r = (2 ^ invWordSum (u.drop r) * invWordD p) % 3 ^ r := by
    calc
      invWordD u % 3 ^ r = invWordD (p ++ u.drop r) % 3 ^ r :=
        congrArg (fun t => invWordD t % 3 ^ r) hu_split.symm
      _ = (2 ^ invWordSum (u.drop r) * invWordD p + 3 ^ r * invWordD (u.drop r)) % 3 ^ r := by
        rw [invWordD_append, hp_len]
      _ = (2 ^ invWordSum (u.drop r) * invWordD p) % 3 ^ r := Nat.add_mul_mod_self_left _ _ _
  have hD_v : invWordD v % 3 ^ r = (2 ^ invWordSum (v.drop r) * invWordD p) % 3 ^ r := by
    calc
      invWordD v % 3 ^ r = invWordD (p ++ v.drop r) % 3 ^ r :=
        congrArg (fun t => invWordD t % 3 ^ r) hv_split.symm
      _ = (2 ^ invWordSum (v.drop r) * invWordD p + 3 ^ r * invWordD (v.drop r)) % 3 ^ r := by
        rw [invWordD_append, hp_len]
      _ = (2 ^ invWordSum (v.drop r) * invWordD p) % 3 ^ r := Nat.add_mul_mod_self_left _ _ _
  calc
    (2 ^ invWordSum v * invWordD u) % 3 ^ r
        = (2 ^ invWordSum v * (2 ^ invWordSum (u.drop r) * invWordD p)) % 3 ^ r :=
          mod_mul_left_congr hD_u
    _ = (2 ^ (invWordSum p + invWordSum (v.drop r)) * 2 ^ invWordSum (u.drop r) * invWordD p) % 3 ^ r := by
          rw [hV_v, Nat.mul_assoc]
    _ = (2 ^ (invWordSum p + invWordSum (u.drop r) + invWordSum (v.drop r)) * invWordD p) % 3 ^ r := by
          rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
          rw [Nat.mul_assoc (2 ^ invWordSum p) (2 ^ invWordSum (v.drop r)) (2 ^ invWordSum (u.drop r)),
              Nat.mul_comm (2 ^ invWordSum (v.drop r)) (2 ^ invWordSum (u.drop r)),
              ← Nat.mul_assoc (2 ^ invWordSum p) (2 ^ invWordSum (u.drop r)) (2 ^ invWordSum (v.drop r))]
    _ = (2 ^ (invWordSum p + invWordSum (u.drop r)) * 2 ^ invWordSum (v.drop r) * invWordD p) % 3 ^ r := by
          rw [Nat.pow_add]
    _ = (2 ^ invWordSum u * (2 ^ invWordSum (v.drop r) * invWordD p)) % 3 ^ r := by
          rw [← hV_u, Nat.mul_assoc]
    _ = (2 ^ invWordSum u * invWordD v) % 3 ^ r := (mod_mul_left_congr hD_v).symm

theorem root_prefix_localization_iff {u v : List Nat} {r a_u a_v : Nat}
    (hru : r ≤ u.length) (hrv : r ≤ v.length)
    (hu : (2 ^ invWordSum u * a_u) % 3 ^ u.length = invWordD u % 3 ^ u.length)
    (hv : (2 ^ invWordSum v * a_v) % 3 ^ v.length = invWordD v % 3 ^ v.length) :
    a_u % 3 ^ r = a_v % 3 ^ r ↔
      (2 ^ invWordSum v * invWordD u) % 3 ^ r = (2 ^ invWordSum u * invWordD v) % 3 ^ r := by
  have hdvd_u : 3 ^ r ∣ 3 ^ u.length := pow3_dvd_pow3 hru
  have hdvd_v : 3 ^ r ∣ 3 ^ v.length := pow3_dvd_pow3 hrv
  have hu_r : (2 ^ invWordSum u * a_u) % 3 ^ r = invWordD u % 3 ^ r := by
    rw [← Nat.mod_mod_of_dvd _ hdvd_u, hu, Nat.mod_mod_of_dvd _ hdvd_u]
  have hv_r : (2 ^ invWordSum v * a_v) % 3 ^ r = invWordD v % 3 ^ r := by
    rw [← Nat.mod_mod_of_dvd _ hdvd_v, hv, Nat.mod_mod_of_dvd _ hdvd_v]
  have hL : (2 ^ invWordSum v * invWordD u) % 3 ^ r =
      (a_u * 2 ^ (invWordSum u + invWordSum v)) % 3 ^ r := by
    calc
      (2 ^ invWordSum v * invWordD u) % 3 ^ r
          = (2 ^ invWordSum v * (2 ^ invWordSum u * a_u)) % 3 ^ r := mod_mul_left_congr hu_r.symm
      _ = (a_u * 2 ^ (invWordSum u + invWordSum v)) % 3 ^ r := by
          rw [Nat.pow_add, Nat.mul_comm (2 ^ invWordSum u) a_u,
              Nat.mul_comm (2 ^ invWordSum v) (a_u * 2 ^ invWordSum u),
              Nat.mul_assoc a_u (2 ^ invWordSum u) (2 ^ invWordSum v)]
  have hR : (2 ^ invWordSum u * invWordD v) % 3 ^ r =
      (a_v * 2 ^ (invWordSum u + invWordSum v)) % 3 ^ r := by
    calc
      (2 ^ invWordSum u * invWordD v) % 3 ^ r
          = (2 ^ invWordSum u * (2 ^ invWordSum v * a_v)) % 3 ^ r := mod_mul_left_congr hv_r.symm
      _ = (a_v * 2 ^ (invWordSum u + invWordSum v)) % 3 ^ r := by
          rw [Nat.pow_add, Nat.mul_comm (2 ^ invWordSum v) a_v,
              Nat.mul_comm (2 ^ invWordSum u) (a_v * 2 ^ invWordSum v),
              Nat.mul_assoc a_v (2 ^ invWordSum v) (2 ^ invWordSum u),
              Nat.mul_comm (2 ^ invWordSum v) (2 ^ invWordSum u)]
  rw [hL, hR]
  constructor
  · intro ha
    exact mod_mul_right_congr ha
  · intro hmul
    exact mod_pow3_mul_cancel (pow2_mod3_ne_zero (invWordSum u + invWordSum v)) hmul

theorem root_prefix_localization {u v : List Nat} {r a_u a_v : Nat}
    (hru : r ≤ u.length) (hrv : r ≤ v.length) (hpref : u.take r = v.take r)
    (hu : (2 ^ invWordSum u * a_u) % 3 ^ u.length = invWordD u % 3 ^ u.length)
    (hv : (2 ^ invWordSum v * a_v) % 3 ^ v.length = invWordD v % 3 ^ v.length) :
    a_u % 3 ^ r = a_v % 3 ^ r :=
  (root_prefix_localization_iff hru hrv hu hv).mpr (root_prefix_cleared_congr hru hrv hpref)

/-- Forward Syracuse affine constant `fwdD` along a forward exponent word `w`
(`fwdD (e :: es) = 2 ^ e * fwdD es + 3 ^ es.length`). -/
def fwdD : List Nat → Nat
  | [] => 0
  | e :: es => 2 ^ e * fwdD es + 3 ^ es.length

theorem fwdD_append (wL wR : List Nat) :
    fwdD (wL ++ wR) = 2 ^ invWordSum wL * fwdD wR + 3 ^ wR.length * fwdD wL := by
  induction wL with
  | nil => simp [fwdD, invWordSum]
  | cons e es ih =>
    simp only [List.cons_append, fwdD, invWordSum, List.length_append]
    rw [ih, Nat.pow_add, Nat.pow_add]
    rw [Nat.mul_add, ← Nat.mul_assoc (2 ^ e) (2 ^ invWordSum es) (fwdD wR)]
    rw [← Nat.mul_assoc (2 ^ e) (3 ^ wR.length) (fwdD es),
        Nat.mul_comm (2 ^ e) (3 ^ wR.length),
        Nat.mul_assoc (3 ^ wR.length) (2 ^ e) (fwdD es)]
    rw [Nat.mul_comm (3 ^ es.length) (3 ^ wR.length), Nat.mul_add]
    omega

theorem fwdD_eq_invWordD_reverse (w : List Nat) : fwdD w = invWordD w.reverse := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    simp only [fwdD, List.reverse_cons, invWordD_snoc, List.length_reverse, ih]

theorem invWordD_eq_fwdD_reverse (w : List Nat) : invWordD w = fwdD w.reverse := by
  have h := fwdD_eq_invWordD_reverse w.reverse
  rw [List.reverse_reverse] at h
  exact h.symm

private theorem suffix_step_equation {p w : List Nat} {a m : Nat}
    (hpos : IsPosWord (p ++ w)) (ha : 1 ≤ a)
    (hm : 3 ^ (p ++ w).length * m + invWordD (p ++ w) = 2 ^ invWordSum (p ++ w) * a) :
    ∃ y_p, 1 ≤ y_p ∧ (1 ≤ p.length → y_p % 2 = 1) ∧
      3 ^ p.length * y_p + invWordD p = 2 ^ invWordSum p * a ∧
      3 ^ w.length * m + invWordD w = 2 ^ invWordSum w * y_p := by
  have hmod : (2 ^ invWordSum (p ++ w) * a) % 3 ^ (p ++ w).length =
      invWordD (p ++ w) % 3 ^ (p ++ w).length := by
    rw [← hm, Nat.add_comm, Nat.add_mul_mod_self_left]
  have hp_le : p.length ≤ (p ++ w).length := by simp
  rcases prefix_witness_pos_odd hpos ha hmod p.length hp_le with ⟨y_p, hyp1, hyp_odd, hyp_eq⟩
  rw [take_append_left] at hyp_eq
  refine ⟨y_p, hyp1, hyp_odd, hyp_eq, ?_⟩
  have heq := hm
  rw [List.length_append, Nat.pow_add, invWordD_append, invWordSum_append] at heq
  have hL : 3 ^ p.length * 3 ^ w.length * m +
      (2 ^ invWordSum w * invWordD p + 3 ^ p.length * invWordD w) =
      3 ^ p.length * (3 ^ w.length * m + invWordD w) + 2 ^ invWordSum w * invWordD p := by
    rw [Nat.mul_add, Nat.mul_assoc]
    omega
  have hR : 2 ^ (invWordSum p + invWordSum w) * a =
      2 ^ invWordSum w * (2 ^ invWordSum p * a) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ invWordSum p) (2 ^ invWordSum w), Nat.mul_assoc]
  have hmid : 2 ^ invWordSum w * (3 ^ p.length * y_p + invWordD p) =
      3 ^ p.length * (2 ^ invWordSum w * y_p) + 2 ^ invWordSum w * invWordD p := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ invWordSum w) (3 ^ p.length),
        Nat.mul_assoc]
  rw [hL, hR, ← hyp_eq, hmid] at heq
  have hcancel : 3 ^ p.length * (3 ^ w.length * m + invWordD w) =
      3 ^ p.length * (2 ^ invWordSum w * y_p) := by omega
  exact Nat.eq_of_mul_eq_mul_left (pow3_pos p.length) hcancel

theorem leaf_suffix_localization_core {p q w : List Nat} {a_u a_v m_u m_v K : Nat}
    (hu_pos : IsPosWord (p ++ w)) (hv_pos : IsPosWord (q ++ w))
    (hau : 1 ≤ a_u) (hav : 1 ≤ a_v)
    (hK1 : 1 ≤ K) (hW : K - 1 ≤ invWordSum w)
    (hodd_u : K ≤ invWordSum w ∨ 1 ≤ p.length ∨ a_u % 2 = 1)
    (hodd_v : K ≤ invWordSum w ∨ 1 ≤ q.length ∨ a_v % 2 = 1)
    (hmu : 3 ^ (p ++ w).length * m_u + invWordD (p ++ w) = 2 ^ invWordSum (p ++ w) * a_u)
    (hmv : 3 ^ (q ++ w).length * m_v + invWordD (q ++ w) = 2 ^ invWordSum (q ++ w) * a_v) :
    m_u % 2 ^ K = m_v % 2 ^ K := by
  rcases suffix_step_equation hu_pos hau hmu with ⟨yu, _, hyu_odd, hyp_eq, hsu⟩
  rcases suffix_step_equation hv_pos hav hmv with ⟨yv, _, hyv_odd, hyv_eq, hsv⟩
  have hmod_side : (2 ^ invWordSum w * yu) % 2 ^ K = (2 ^ invWordSum w * yv) % 2 ^ K := by
    by_cases hge : K ≤ invWordSum w
    · have hdvd : 2 ^ K ∣ 2 ^ invWordSum w := pow2_dvd_pow2 hge
      have h0u : (2 ^ invWordSum w * yu) % 2 ^ K = 0 := by
        rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_mul, Nat.zero_mod]
      have h0v : (2 ^ invWordSum w * yv) % 2 ^ K = 0 := by
        rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_mul, Nat.zero_mod]
      rw [h0u, h0v]
    · have hW_eq : invWordSum w = K - 1 :=
        Nat.le_antisymm (Nat.le_sub_one_of_lt (Nat.lt_of_not_le hge)) hW
      have hyu1 : yu % 2 = 1 := by
        rcases hodd_u with h | h | h
        · exact absurd h hge
        · exact hyu_odd h
        · cases p with
          | nil =>
            simp only [invWordD, invWordSum, List.length_nil, Nat.pow_zero, Nat.one_mul,
              Nat.add_zero] at hyp_eq
            rw [hyp_eq]
            exact h
          | cons _ _ => exact hyu_odd (by simp)
      have hyv1 : yv % 2 = 1 := by
        rcases hodd_v with h | h | h
        · exact absurd h hge
        · exact hyv_odd h
        · cases q with
          | nil =>
            simp only [invWordD, invWordSum, List.length_nil, Nat.pow_zero, Nat.one_mul,
              Nat.add_zero] at hyv_eq
            rw [hyv_eq]
            exact h
          | cons _ _ => exact hyv_odd (by simp)
      have hpowK : 2 ^ K = 2 ^ (K - 1) * 2 := by
        have hsp : K = (K - 1) + 1 := (Nat.sub_add_cancel hK1).symm
        have hp : 2 ^ K = 2 ^ ((K - 1) + 1) := congrArg (fun t => 2 ^ t) hsp
        rw [hp, Nat.pow_succ]
      have hu_div : yu = 2 * (yu / 2) + 1 := by
        rw [← hyu1]
        exact (Nat.div_add_mod yu 2).symm
      have hv_div : yv = 2 * (yv / 2) + 1 := by
        rw [← hyv1]
        exact (Nat.div_add_mod yv 2).symm
      have hval_u : (2 ^ (K - 1) * yu) % 2 ^ K = 2 ^ (K - 1) % 2 ^ K := by
        have hexp : 2 ^ (K - 1) * yu = (yu / 2) * 2 ^ K + 2 ^ (K - 1) := by
          calc
            2 ^ (K - 1) * yu = 2 ^ (K - 1) * (2 * (yu / 2) + 1) := by rw [← hu_div]
            _ = (2 ^ (K - 1) * 2) * (yu / 2) + 2 ^ (K - 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
            _ = (yu / 2) * 2 ^ K + 2 ^ (K - 1) := by rw [← hpowK, Nat.mul_comm]
        rw [hexp, Nat.add_comm, Nat.add_mul_mod_self_right]
      have hval_v : (2 ^ (K - 1) * yv) % 2 ^ K = 2 ^ (K - 1) % 2 ^ K := by
        have hexp : 2 ^ (K - 1) * yv = (yv / 2) * 2 ^ K + 2 ^ (K - 1) := by
          calc
            2 ^ (K - 1) * yv = 2 ^ (K - 1) * (2 * (yv / 2) + 1) := by rw [← hv_div]
            _ = (2 ^ (K - 1) * 2) * (yv / 2) + 2 ^ (K - 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
            _ = (yv / 2) * 2 ^ K + 2 ^ (K - 1) := by rw [← hpowK, Nat.mul_comm]
        rw [hexp, Nat.add_comm, Nat.add_mul_mod_self_right]
      rw [hW_eq, hval_u, hval_v]
  have hsum_mod : (3 ^ w.length * m_u + invWordD w) % 2 ^ K =
      (3 ^ w.length * m_v + invWordD w) % 2 ^ K := by
    rw [hsu, hsv, hmod_side]
  have hmul_mod : (m_u * 3 ^ w.length) % 2 ^ K = (m_v * 3 ^ w.length) % 2 ^ K := by
    rw [Nat.mul_comm m_u (3 ^ w.length), Nat.mul_comm m_v (3 ^ w.length)]
    exact mod_add_cancel (pow2_pos K) hsum_mod
  exact mod_pow2_mul_cancel (pow3_mod2_eq_one w.length) hmul_mod

/-- Leaf suffix localization for odd roots (`a_u % 2 = 1`, `a_v % 2 = 1`): sharing a suffix `w`
of sum `≥ K - 1` pins `m_u % 2^K = m_v % 2^K`. -/
theorem leaf_suffix_localization {p q w : List Nat} {a_u a_v m_u m_v K : Nat}
    (hu_pos : IsPosWord (p ++ w)) (hv_pos : IsPosWord (q ++ w))
    (hau : 1 ≤ a_u) (hav : 1 ≤ a_v)
    (hau_odd : a_u % 2 = 1) (hav_odd : a_v % 2 = 1)
    (hK1 : 1 ≤ K) (hW : K - 1 ≤ invWordSum w)
    (hmu : 3 ^ (p ++ w).length * m_u + invWordD (p ++ w) = 2 ^ invWordSum (p ++ w) * a_u)
    (hmv : 3 ^ (q ++ w).length * m_v + invWordD (q ++ w) = 2 ^ invWordSum (q ++ w) * a_v) :
    m_u % 2 ^ K = m_v % 2 ^ K :=
  leaf_suffix_localization_core hu_pos hv_pos hau hav hK1 hW
    (Or.inr (Or.inr hau_odd)) (Or.inr (Or.inr hav_odd)) hmu hmv

theorem minimal_suffix_length_le {w : List Nat} {M : Nat}
    (hpos : IsPosWord w) (hM : M ≤ invWordSum w)
    (hmin : (M = 0 ∧ w = []) ∨ (∃ x ws, w = x :: ws ∧ invWordSum ws < M)) :
    w.length ≤ M := by
  rcases hmin with ⟨rfl, rfl⟩ | ⟨x, ws, rfl, hlt⟩
  · simp
  · have hpos_ws : IsPosWord ws := fun z hz => hpos z (List.mem_cons_of_mem x hz)
    have hlen_ws : ws.length ≤ invWordSum ws := invWordSum_ge_length hpos_ws
    simp only [List.length_cons]
    omega

theorem exists_minimal_suffix : ∀ (u : List Nat) (M : Nat),
    IsPosWord u → M ≤ invWordSum u →
    ∃ p w, u = p ++ w ∧ M ≤ invWordSum w ∧ w.length ≤ M ∧
      ((M = 0 ∧ w = []) ∨ (∃ x ws, w = x :: ws ∧ invWordSum ws < M))
  | [], M, _, hM => by
    have hM0 : M = 0 := by
      simp only [invWordSum] at hM
      omega
    subst hM0
    exact ⟨[], [], rfl, by simp [invWordSum], by simp, Or.inl ⟨rfl, rfl⟩⟩
  | x :: xs, M, hpos, hM => by
    by_cases hM0 : M = 0
    · subst hM0
      exact ⟨x :: xs, [], (List.append_nil (x :: xs)).symm, by simp [invWordSum], by simp,
        Or.inl ⟨rfl, rfl⟩⟩
    · by_cases hxs : M ≤ invWordSum xs
      · have hpos_xs : IsPosWord xs := fun z hz => hpos z (List.mem_cons_of_mem x hz)
        rcases exists_minimal_suffix xs M hpos_xs hxs with ⟨p, w, hpw, hW, hlen, hmin⟩
        refine ⟨x :: p, w, ?_, hW, hlen, hmin⟩
        rw [hpw, List.cons_append]
      · have hlt : invWordSum xs < M := by omega
        have hlen : (x :: xs).length ≤ M :=
          minimal_suffix_length_le hpos hM (Or.inr ⟨x, xs, rfl, hlt⟩)
        exact ⟨[], x :: xs, rfl, hM, hlen, Or.inr ⟨x, xs, rfl, hlt⟩⟩

theorem leaf_suffix_disjoint_root_prefix {w : List Nat} {r K s : Nat}
    (hpos : IsPosWord w) (hK1 : 1 ≤ K) (hW : K - 1 ≤ invWordSum w)
    (hmin : (K - 1 = 0 ∧ w = []) ∨ (∃ x ws, w = x :: ws ∧ invWordSum ws < K - 1))
    (hrs : r + (K - 1) ≤ s) :
    r + w.length ≤ s := by
  have _ := hK1
  have hlen := minimal_suffix_length_le hpos hW hmin
  omega

/-- Meet-in-the-middle (MitM) split equivalence for concatenated inverse words `uL ++ uR`. -/
theorem mitm_split_iff {uL uR : List Nat} {a : Nat}
    (huL : 1 ≤ uL.length) (huR : 1 ≤ uR.length) (ha : 1 ≤ a) (hpos : IsPosWord (uL ++ uR)) :
    (2 ^ invWordSum (uL ++ uR) * a) % 3 ^ (uL.length + uR.length) =
      invWordD (uL ++ uR) % 3 ^ (uL.length + uR.length) ↔
      ∃ y, 1 ≤ y ∧
        3 ^ uL.length * y + invWordD uL = 2 ^ invWordSum uL * a ∧
        (2 ^ invWordSum uR * y) % 3 ^ uR.length = invWordD uR % 3 ^ uR.length := by
  have _ := huL
  have _ := huR
  constructor
  · intro hmod
    have hmod' : (2 ^ invWordSum (uL ++ uR) * a) % 3 ^ (uL ++ uR).length =
        invWordD (uL ++ uR) % 3 ^ (uL ++ uR).length := by
      simpa [List.length_append] using hmod
    have hk_le : uL.length ≤ (uL ++ uR).length := by simp
    rcases prefix_integrality hpos ha hmod' hk_le with ⟨y, hy1, hy_eq⟩
    rw [take_append_left] at hy_eq
    refine ⟨y, hy1, hy_eq, ?_⟩
    rw [invWordSum_append, invWordD_append] at hmod
    have hL : 2 ^ (invWordSum uL + invWordSum uR) * a =
        3 ^ uL.length * (2 ^ invWordSum uR * y) + 2 ^ invWordSum uR * invWordD uL := by
      calc
        2 ^ (invWordSum uL + invWordSum uR) * a
            = 2 ^ invWordSum uR * (2 ^ invWordSum uL * a) := by
              rw [Nat.pow_add, Nat.mul_comm (2 ^ invWordSum uL) (2 ^ invWordSum uR), Nat.mul_assoc]
        _ = 2 ^ invWordSum uR * (3 ^ uL.length * y + invWordD uL) := by rw [← hy_eq]
        _ = 3 ^ uL.length * (2 ^ invWordSum uR * y) + 2 ^ invWordSum uR * invWordD uL := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ invWordSum uR) (3 ^ uL.length),
                Nat.mul_assoc]
    rw [hL, Nat.add_comm (2 ^ invWordSum uR * invWordD uL) (3 ^ uL.length * invWordD uR)] at hmod
    have hmul_mod := mod_add_cancel (pow3_pos (uL.length + uR.length)) hmod
    rw [Nat.pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmul_mod
    exact Nat.eq_of_mul_eq_mul_left (pow3_pos uL.length) hmul_mod
  · rintro ⟨y, _, hy_eq, hR_mod⟩
    have hmul_mod : (3 ^ uL.length * (2 ^ invWordSum uR * y)) % 3 ^ (uL.length + uR.length) =
        (3 ^ uL.length * invWordD uR) % 3 ^ (uL.length + uR.length) := by
      rw [Nat.pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hR_mod]
    have hsum_mod := mod_add_congr (c := 2 ^ invWordSum uR * invWordD uL) hmul_mod
    have hL : 3 ^ uL.length * (2 ^ invWordSum uR * y) + 2 ^ invWordSum uR * invWordD uL =
        2 ^ invWordSum (uL ++ uR) * a := by
      calc
        3 ^ uL.length * (2 ^ invWordSum uR * y) + 2 ^ invWordSum uR * invWordD uL
            = 2 ^ invWordSum uR * (3 ^ uL.length * y + invWordD uL) := by
              rw [Nat.mul_add (2 ^ invWordSum uR), ← Nat.mul_assoc (2 ^ invWordSum uR),
                  Nat.mul_comm (2 ^ invWordSum uR) (3 ^ uL.length), Nat.mul_assoc]
        _ = 2 ^ invWordSum uR * (2 ^ invWordSum uL * a) := by rw [hy_eq]
        _ = 2 ^ invWordSum (uL ++ uR) * a := by
            rw [invWordSum_append, Nat.pow_add,
                Nat.mul_comm (2 ^ invWordSum uL) (2 ^ invWordSum uR), Nat.mul_assoc]
    have hR : 3 ^ uL.length * invWordD uR + 2 ^ invWordSum uR * invWordD uL =
        invWordD (uL ++ uR) := by
      rw [invWordD_append]
      omega
    rw [hL, hR] at hsum_mod
    exact hsum_mod

theorem frozen_top_digit (u : List Nat) (uk : Nat) :
    invWordD (u ++ [uk]) = 2 ^ uk * invWordD u + 3 ^ u.length ∧
    invWordSum (u ++ [uk]) = invWordSum u + uk ∧
    invWordD (u ++ [uk]) % 3 ^ u.length = (2 ^ uk * invWordD u) % 3 ^ u.length := by
  refine ⟨invWordD_snoc u uk, invWordSum_snoc u uk, ?_⟩
  rw [invWordD_snoc, Nat.add_mod_right]

/-! ## Section 4 — `a = 1` Primitivity, Mod-`6` Guard & Padding Invariance -/

private theorem head_even_of_a1 {u1 : Nat} {rest : List Nat}
    (hpos : IsPosWord (u1 :: rest))
    (hvalid : (2 ^ invWordSum (u1 :: rest) * 1) % 3 ^ (u1 :: rest).length =
      invWordD (u1 :: rest) % 3 ^ (u1 :: rest).length) :
    2 ≤ u1 ∧ u1 % 2 = 0 := by
  rcases prefix_integrality hpos (by decide) hvalid (by simp : 1 ≤ (u1 :: rest).length) with
    ⟨y1, _, hy1_eq⟩
  have htake1 : (u1 :: rest).take 1 = [u1] := rfl
  rw [htake1] at hy1_eq
  simp only [Nat.pow_one, invWordD, invWordSum, Nat.add_zero, Nat.mul_one, Nat.pow_zero,
    Nat.mul_zero] at hy1_eq
  have hmod3 : (2 ^ u1) % 3 = 1 := by
    rw [← hy1_eq, Nat.mul_add_mod_self_left]
  have hu1_ge1 : 1 ≤ u1 := hpos u1 List.mem_cons_self
  have hu1_even : u1 % 2 = 0 := by
    by_cases hodd : u1 % 2 = 1
    · have hpow_mod : ∀ t, (2 ^ (2 * t + 1)) % 3 = 2 := by
        intro t
        induction t with
        | zero => decide
        | succ m ihm =>
          have : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
          rw [this, Nat.pow_add, Nat.mul_mod, ihm]
      have hdiv : u1 = 2 * (u1 / 2) + 1 := by omega
      rw [hdiv, hpow_mod] at hmod3
      omega
    · omega
  exact ⟨by omega, hu1_even⟩

theorem primitivity_a1_head_ge4 {u1 : Nat} {rest : List Nat}
    (hpos : IsPosWord (u1 :: rest))
    (hvalid : (2 ^ invWordSum (u1 :: rest) * 1) % 3 ^ (u1 :: rest).length =
      invWordD (u1 :: rest) % 3 ^ (u1 :: rest).length)
    (hne2 : u1 ≠ 2) :
    4 ≤ u1 ∧ u1 % 2 = 0 := by
  have ⟨hge2, heven⟩ := head_even_of_a1 hpos hvalid
  exact ⟨by omega, heven⟩

theorem primitivity_a1_invState_iff {u : List Nat}
    (hpos : IsPosWord u)
    (hvalid : (2 ^ invWordSum u * 1) % 3 ^ u.length = invWordD u % 3 ^ u.length) :
    (∀ k, 1 ≤ k → k ≤ u.length → 1 < invState u 1 k) ↔ u.head? ≠ some 2 := by
  cases u with
  | nil =>
    simp only [List.length_nil, List.head?]
    constructor
    · intro _ h; cases h
    · intro _ k hk1 hk0; omega
  | cons u1 rest =>
    simp only [List.head?, ne_eq, Option.some.injEq]
    constructor
    · intro hall hu1_eq
      subst hu1_eq
      have h1 := hall 1 (by decide) (by simp)
      have hspec := (invState_spec hpos (by decide) hvalid (by simp : 1 ≤ (2 :: rest).length)).2.2
      have htake1 : (2 :: rest).take 1 = [2] := rfl
      rw [htake1] at hspec
      simp only [Nat.pow_one, invWordD, invWordSum, Nat.add_zero, Nat.mul_one, Nat.pow_zero,
        Nat.mul_zero] at hspec
      omega
    · intro hne2 k hk1 hk_len
      have ⟨hge4, _⟩ := primitivity_a1_head_ge4 hpos hvalid hne2
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          have hspec := (invState_spec hpos (by decide) hvalid (by simp : 1 ≤ (u1 :: rest).length)).2.2
          have htake1 : (u1 :: rest).take 1 = [u1] := rfl
          rw [htake1] at hspec
          simp only [Nat.pow_one, invWordD, invWordSum, Nat.add_zero, Nat.mul_one, Nat.pow_zero,
            Nat.mul_zero] at hspec
          have h2u1 : 16 ≤ 2 ^ u1 := by
            have h16 : (16 : Nat) = 2 ^ 4 := by decide
            rw [h16]
            exact pow2_le_pow2 hge4
          change 1 < invState (u1 :: rest) 1 1
          omega
        · have hm1 : 1 ≤ m := by omega
          have hm_gt1 : 1 < invState (u1 :: rest) 1 m := ih hm1 (by omega)
          have hm_odd : invState (u1 :: rest) 1 m % 2 = 1 :=
            (invState_spec hpos (by decide) hvalid (by omega : m ≤ (u1 :: rest).length)).2.1 hm1
          have hm_ge3 : 3 ≤ invState (u1 :: rest) 1 m := by omega
          have hstep := invState_syracuse_step hpos (by decide) hvalid (by omega : m < (u1 :: rest).length)
          have hx_ge1 : 1 ≤ wordAt (u1 :: rest) m :=
            hpos (wordAt (u1 :: rest) m) (wordAt_mem (u1 :: rest) m (by omega))
          have h2x : 2 ≤ 2 ^ wordAt (u1 :: rest) m := pow2_ge_two hx_ge1
          have hprod : 2 * 3 ≤ 2 ^ wordAt (u1 :: rest) m * invState (u1 :: rest) 1 m :=
            Nat.mul_le_mul h2x hm_ge3
          omega

theorem primitivity_a1_iff {u : List Nat}
    (hpos : IsPosWord u)
    (hvalid : (2 ^ invWordSum u * 1) % 3 ^ u.length = invWordD u % 3 ^ u.length) :
    (∀ k, 1 ≤ k → k ≤ u.length →
      ∃ y, 1 < y ∧ 3 ^ k * y + invWordD (u.take k) = 2 ^ invWordSum (u.take k) * 1) ↔
      u.head? ≠ some 2 := by
  rw [← primitivity_a1_invState_iff hpos hvalid]
  constructor
  · intro h k hk1 hk_len
    rcases h k hk1 hk_len with ⟨y, hy1, hy_eq⟩
    rw [invState_eq_of_witness hy_eq]
    exact hy1
  · intro h k hk1 hk_len
    exact ⟨invState u 1 k, h k hk1 hk_len,
      (invState_spec hpos (by decide) hvalid hk_len).2.2⟩

theorem mod6_guard {u1 u2 : Nat} {rest : List Nat}
    (hpos : IsPosWord (u1 :: u2 :: rest))
    (hvalid : (2 ^ invWordSum (u1 :: u2 :: rest) * 1) % 3 ^ (u1 :: u2 :: rest).length =
      invWordD (u1 :: u2 :: rest) % 3 ^ (u1 :: u2 :: rest).length)
    (hmod6 : u1 % 6 = 0) : False := by
  have h1 := (invState_spec hpos (by decide) hvalid (by simp : 1 ≤ (u1 :: u2 :: rest).length)).2.2
  have htake1 : (u1 :: u2 :: rest).take 1 = [u1] := rfl
  rw [htake1] at h1
  simp only [Nat.pow_one, invWordD, invWordSum, Nat.add_zero, Nat.mul_one, Nat.pow_zero,
    Nat.mul_zero] at h1
  have hpow6 : ∀ q : Nat, (2 ^ (6 * q)) % 9 = 1 := by
    intro q
    induction q with
    | zero => decide
    | succ k ih =>
      have : 6 * (k + 1) = 6 * k + 6 := by omega
      rw [this, Nat.pow_add, Nat.mul_mod, ih]
  have hu1_eq : u1 = 6 * (u1 / 6) := by omega
  have h2u1_mod9 : (2 ^ u1) % 9 = 1 := by
    rw [hu1_eq, hpow6]
  have hy1_mod3 : invState (u1 :: u2 :: rest) 1 1 % 3 = 0 := by
    have hmod9 : (3 * invState (u1 :: u2 :: rest) 1 1 + 1) % 9 = 1 := by
      rw [h1, h2u1_mod9]
    omega
  have hstep := invState_syracuse_step hpos (by decide) hvalid (k := 1) (by simp)
  have hstep_mod3 := congrArg (fun t => t % 3) hstep
  rw [Nat.mul_add_mod_self_left, Nat.mul_mod, hy1_mod3, Nat.mul_zero, Nat.zero_mod] at hstep_mod3
  omega

theorem padding_invariance_a1 {u : List Nat}
    (hpos : IsPosWord u)
    (hvalid : (2 ^ invWordSum u * 1) % 3 ^ u.length = invWordD u % 3 ^ u.length) :
    IsPosWord (2 :: u) ∧
    (2 ^ invWordSum (2 :: u) * 1) % 3 ^ (2 :: u).length =
      invWordD (2 :: u) % 3 ^ (2 :: u).length ∧
    invWordSum (2 :: u) + 2 * u.length = invWordSum u + 2 * (2 :: u).length := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · decide
    · exact hpos x hmem
  · simp only [invWordSum, invWordD, List.length_cons, Nat.mul_one]
    have hL : 2 ^ (2 + invWordSum u) = 2 ^ invWordSum u + 3 * 2 ^ invWordSum u := by
      rw [Nat.add_comm 2 (invWordSum u), Nat.pow_add]
      have h4 : (2 : Nat) ^ 2 = 4 := by decide
      omega
    have hvalid1 : 2 ^ invWordSum u % 3 ^ u.length = invWordD u % 3 ^ u.length := by
      simpa [Nat.mul_one] using hvalid
    have hmul3 : (3 * 2 ^ invWordSum u) % 3 ^ (u.length + 1) =
        (3 * invWordD u) % 3 ^ (u.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ u.length) 3, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
          hvalid1]
    rw [hL, Nat.add_comm (2 ^ invWordSum u) (3 * 2 ^ invWordSum u),
        Nat.add_comm (2 ^ invWordSum u) (3 * invWordD u)]
    exact mod_add_congr hmul3
  · simp only [invWordSum, List.length_cons]
    omega

/-! ## Section 5 — Finite Period-Folded Bridge to `H010.K_r_iter` & `decide` Witnesses -/

/-- Nested sum over all words `u ∈ {1, ..., bound}^k` of length `k`. -/
def sumWords (bound : Nat) : Nat → (List Nat → Nat) → Nat
  | 0, f => f []
  | k + 1, f => sumWords bound k (fun u => sumRange bound (fun i => f (u ++ [i + 1])))

private def snocWords (u : List Nat) : Nat → List (List Nat)
  | 0 => []
  | b + 1 => snocWords u b ++ [u ++ [b + 1]]

/-- Explicit list of all words in `{1, ..., bound}^k` of length `k`. -/
def wordsIn (bound : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (wordsIn bound k).flatMap (fun u => snocWords u bound)

private def natListSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natListSum xs

private theorem natListSum_append (l1 l2 : List Nat) :
    natListSum (l1 ++ l2) = natListSum l1 + natListSum l2 := by
  induction l1 with
  | nil => simp [natListSum]
  | cons x xs ih =>
    simp only [List.cons_append, natListSum, ih]
    omega

private theorem list_map_append {α β : Type} (f : α → β) (l1 l2 : List α) :
    (l1 ++ l2).map f = l1.map f ++ l2.map f := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp [List.cons_append, ih]

private theorem natListSum_snocWords (u : List Nat) (b : Nat) (f : List Nat → Nat) :
    sumRange b (fun i => f (u ++ [i + 1])) = natListSum ((snocWords u b).map f) := by
  induction b with
  | zero => simp [sumRange, snocWords, natListSum]
  | succ k ih =>
    rw [sumRange, ih, snocWords, list_map_append, natListSum_append]
    simp [natListSum]

private theorem natListSum_flatMap_eq {α : Type} (l : List α) (g : α → List Nat) :
    natListSum (l.flatMap g) = natListSum (l.map (fun a => natListSum (g a))) := by
  induction l with
  | nil => simp [natListSum]
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, natListSum_append, natListSum, ih]

theorem sumWords_eq_list_sum (bound k : Nat) (f : List Nat → Nat) :
    sumWords bound k f = natListSum ((wordsIn bound k).map f) := by
  induction k generalizing f with
  | zero => simp [sumWords, wordsIn, natListSum]
  | succ n ih =>
    simp only [sumWords, wordsIn]
    rw [ih (fun u => sumRange bound (fun i => f (u ++ [i + 1])))]
    have hmap : (wordsIn bound n).map (fun u => sumRange bound (fun i => f (u ++ [i + 1]))) =
        (wordsIn bound n).map (fun u => natListSum ((snocWords u bound).map f)) := by
      congr 1
      funext u
      exact natListSum_snocWords u bound f
    rw [hmap, ← natListSum_flatMap_eq]
    have hmap_flat : ∀ (l : List (List Nat)) (g : List Nat → List (List Nat)),
        (l.flatMap g).map f = l.flatMap (fun u => (g u).map f) := by
      intro l g
      induction l with
      | nil => simp
      | cons a as ihl => simp [List.flatMap_cons, ihl]
    rw [hmap_flat]

private theorem sumWords_congr {bound k : Nat} {f g : List Nat → Nat}
    (h : ∀ u, u.length = k → (∀ x, x ∈ u → 1 ≤ x ∧ x ≤ bound) → f u = g u) :
    sumWords bound k f = sumWords bound k g := by
  induction k generalizing f g with
  | zero =>
    simp only [sumWords]
    exact h [] rfl (fun _ hx => by cases hx)
  | succ n ih =>
    simp only [sumWords]
    apply ih
    intro u hu_len hu_mem
    apply sumRange_congr
    intro i hi
    apply h (u ++ [i + 1])
    · simp [hu_len]
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hxu | hxi
      · exact hu_mem x hxu
      · rcases List.mem_cons.mp hxi with rfl | hx_nil
        · exact ⟨Nat.succ_pos i, hi⟩
        · cases hx_nil

private theorem sumWords_mul_left (bound k c : Nat) (f : List Nat → Nat) :
    c * sumWords bound k f = sumWords bound k (fun u => c * f u) := by
  induction k generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumWords]
    rw [ih]
    apply sumWords_congr
    intro u _ _
    exact (sumRange_mul_left bound c (fun i => f (u ++ [i + 1]))).symm

private theorem sumWords_swap_sumRange (N bound k : Nat) (F : Nat → List Nat → Nat) :
    sumRange N (fun z => sumWords bound k (fun u => F z u)) =
      sumWords bound k (fun u => sumRange N (fun z => F z u)) := by
  induction k generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [sumWords]
    rw [ih (fun z u => sumRange bound (fun i => F z (u ++ [i + 1])))]
    apply sumWords_congr
    intro u _ _
    exact sumRange_swap N bound (fun z i => F z (u ++ [i + 1]))

/-- Period-folded cleared-denominator word weight over `{1, ..., P_r s}^s` at modulus `3^s`. -/
def foldedWordWeight (s a : Nat) : Nat :=
  sumWords (P_r s) s (fun u =>
    if (2 ^ invWordSum u * a) % 3 ^ s = invWordD u % 3 ^ s then
      2 ^ (s * P_r s - invWordSum u)
    else 0)

/-- `k`-step period-folded word weight at modulus `3^r` targeting root `a` and leaf `m`. -/
def foldedWordWeightK (r k m a : Nat) : Nat :=
  sumWords (P_r r) k (fun u =>
    if (2 ^ invWordSum u * a) % 3 ^ r = (3 ^ k * m + invWordD u) % 3 ^ r then
      2 ^ (k * P_r r - invWordSum u)
    else 0)

theorem K_r_iter_eq_foldedWordWeightK (r k m a : Nat) (hr : 1 ≤ r) :
    K_r_iter k r m a = foldedWordWeightK r k m a := by
  induction k generalizing m with
  | zero =>
    simp only [K_r_iter, foldedWordWeightK, sumWords, invWordSum, invWordD, Nat.pow_zero,
      Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    by_cases heq : m % 3 ^ r = a % 3 ^ r
    · simp [heq]
    · have hne : a % 3 ^ r ≠ m % 3 ^ r := fun h => heq h.symm
      simp [heq, hne]
  | succ k ih =>
    simp only [K_r_iter]
    have h1 : sumRange (3 ^ r) (fun z => K_r r m z * K_r_iter k r z a) =
        sumRange (3 ^ r) (fun z => K_r r m z * foldedWordWeightK r k z a) := by
      apply sumRange_congr
      intro z _
      rw [ih z]
    rw [h1]
    have h2 : sumRange (3 ^ r) (fun z => K_r r m z * foldedWordWeightK r k z a) =
        sumRange (3 ^ r) (fun z => sumWords (P_r r) k (fun u =>
          K_r r m z * (if (2 ^ invWordSum u * a) % 3 ^ r = (3 ^ k * z + invWordD u) % 3 ^ r then
            2 ^ (k * P_r r - invWordSum u) else 0))) := by
      apply sumRange_congr
      intro z _
      exact sumWords_mul_left (P_r r) k (K_r r m z) _
    rw [h2, sumWords_swap_sumRange]
    simp only [foldedWordWeightK, sumWords]
    apply sumWords_congr
    intro u hu_len hu_mem
    have hu_sum_le : invWordSum u ≤ k * P_r r := by
      clear ih h1 h2
      have hgen : ∀ (w : List Nat) (n : Nat), w.length = n →
          (∀ x, x ∈ w → 1 ≤ x ∧ x ≤ P_r r) → invWordSum w ≤ n * P_r r := by
        intro w
        induction w with
        | nil =>
          intro n _ _
          simp only [invWordSum]
          omega
        | cons x xs ihw =>
          intro n hn hmem
          cases n with
          | zero => simp at hn
          | succ n' =>
            simp only [List.length_cons] at hn
            have hx : x ≤ P_r r := (hmem x List.mem_cons_self).2
            have hxs : ∀ z, z ∈ xs → 1 ≤ z ∧ z ≤ P_r r :=
              fun z hz => hmem z (List.mem_cons_of_mem x hz)
            have ihxs := ihw n' (by omega) hxs
            simp only [invWordSum, Nat.succ_mul]
            omega
      exact hgen u k hu_len hu_mem
    have hK_expand : sumRange (3 ^ r) (fun z => K_r r m z *
          (if (2 ^ invWordSum u * a) % 3 ^ r = (3 ^ k * z + invWordD u) % 3 ^ r then
            2 ^ (k * P_r r - invWordSum u) else 0)) =
        sumRange (3 ^ r) (fun z => sumRange (P_r r) (fun i =>
          (if z % 3 ≠ 0 ∧ (2 ^ (i + 1) * z) % 3 ^ r = (3 * m + 1) % 3 ^ r then
            2 ^ (P_r r - (i + 1)) else 0) *
          (if (2 ^ invWordSum u * a) % 3 ^ r = (3 ^ k * z + invWordD u) % 3 ^ r then
            2 ^ (k * P_r r - invWordSum u) else 0))) := by
      apply sumRange_congr
      intro z _
      by_cases hz0 : z % 3 = 0
      · have hK0 : K_r r m z = 0 := by dsimp [K_r]; simp [hz0]
        rw [hK0, Nat.zero_mul]
        calc
          0 = sumRange (P_r r) (fun _ => 0) := (sumRange_zero_fun (P_r r)).symm
          _ = sumRange (P_r r) (fun i =>
              (if ¬z % 3 = 0 ∧ (2 ^ (i + 1) * z) % 3 ^ r = (3 * m + 1) % 3 ^ r then
                2 ^ (P_r r - (i + 1)) else 0) *
              (if (2 ^ invWordSum u * a) % 3 ^ r = (3 ^ k * z + invWordD u) % 3 ^ r then
                2 ^ (k * P_r r - invWordSum u) else 0)) := by
            apply sumRange_congr
            intro i _
            simp [hz0]
      · have hK1 : K_r r m z = sumRange (P_r r) (fun i =>
            if (2 ^ (i + 1) * z) % 3 ^ r = (3 * m + 1) % 3 ^ r then
              2 ^ (P_r r - (i + 1)) else 0) := by
          dsimp [K_r]
          simp [hz0]
        rw [hK1, ← sumRange_mul_right]
        apply sumRange_congr
        intro i _
        by_cases hcond : (2 ^ (i + 1) * z) % 3 ^ r = (3 * m + 1) % 3 ^ r <;>
          simp [hz0, hcond]
    rw [hK_expand, sumRange_swap]
    apply sumRange_congr
    intro i hi_P
    let v := i + 1
    have hv_le : v ≤ P_r r := by omega
    have hsurj := fin_injective_surjective (3 ^ r) (fun z => (2 ^ v * z) % 3 ^ r)
      (fun z _ => Nat.mod_lt _ (pow3_pos r))
      (fun z1 z2 hz1 hz2 hEq => by
        rw [Nat.mul_comm (2 ^ v) z1, Nat.mul_comm (2 ^ v) z2] at hEq
        have hmod := mod_pow3_mul_cancel (pow2_mod3_ne_zero v) hEq
        rw [Nat.mod_eq_of_lt hz1, Nat.mod_eq_of_lt hz2] at hmod
        exact hmod)
      ((3 * m + 1) % 3 ^ r) (Nat.mod_lt _ (pow3_pos r))
    rcases hsurj with ⟨z0, hz0_lt, hz0_eq⟩
    have hz0_3 : z0 % 3 ≠ 0 := by
      intro hz00
      have hdvd3 : 3 ∣ 3 ^ r := pow3_dvd_three hr
      have hmod3 : (2 ^ v * z0) % 3 = ((2 ^ v * z0) % 3 ^ r) % 3 :=
        (Nat.mod_mod_of_dvd _ hdvd3).symm
      rw [hz0_eq, Nat.mod_mod_of_dvd _ hdvd3] at hmod3
      rw [Nat.mul_mod, hz00, Nat.mul_zero, Nat.zero_mod] at hmod3
      omega
    have hsum_single : sumRange (3 ^ r) (fun z =>
        (if z % 3 ≠ 0 ∧ (2 ^ v * z) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 ^ (P_r r - v) else 0) *
        (if (2 ^ invWordSum u * a) % 3 ^ r = (3 ^ k * z + invWordD u) % 3 ^ r then
          2 ^ (k * P_r r - invWordSum u) else 0)) =
        2 ^ (P_r r - v) *
        (if (2 ^ invWordSum u * a) % 3 ^ r = (3 ^ k * z0 + invWordD u) % 3 ^ r then
          2 ^ (k * P_r r - invWordSum u) else 0) := by
      have hcongr : sumRange (3 ^ r) (fun z =>
          (if z % 3 ≠ 0 ∧ (2 ^ v * z) % 3 ^ r = (3 * m + 1) % 3 ^ r then
            2 ^ (P_r r - v) else 0) *
          (if (2 ^ invWordSum u * a) % 3 ^ r = (3 ^ k * z + invWordD u) % 3 ^ r then
            2 ^ (k * P_r r - invWordSum u) else 0)) =
          sumRange (3 ^ r) (fun z => if z = z0 then
            2 ^ (P_r r - v) *
            (if (2 ^ invWordSum u * a) % 3 ^ r = (3 ^ k * z0 + invWordD u) % 3 ^ r then
              2 ^ (k * P_r r - invWordSum u) else 0) else 0) := by
        apply sumRange_congr
        intro z hz
        by_cases hzz0 : z = z0
        · subst hzz0
          simp [hz0_3, hz0_eq]
        · have hne : (2 ^ v * z) % 3 ^ r ≠ (3 * m + 1) % 3 ^ r := by
            intro hEq
            rw [← hz0_eq] at hEq
            rw [Nat.mul_comm (2 ^ v) z, Nat.mul_comm (2 ^ v) z0] at hEq
            have hmod := mod_pow3_mul_cancel (pow2_mod3_ne_zero v) hEq
            rw [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hz0_lt] at hmod
            exact hzz0 hmod
          simp [hzz0, hne]
      rw [hcongr, sumRange_single hz0_lt]
    rw [hsum_single]
    have hiff : (2 ^ invWordSum u * a) % 3 ^ r = (3 ^ k * z0 + invWordD u) % 3 ^ r ↔
        (2 ^ invWordSum (u ++ [v]) * a) % 3 ^ r =
          (3 ^ (k + 1) * m + invWordD (u ++ [v])) % 3 ^ r := by
      have hLHS : (2 ^ invWordSum (u ++ [v]) * a) % 3 ^ r =
          ((2 ^ invWordSum u * a) * 2 ^ v) % 3 ^ r := by
        rw [invWordSum_snoc, Nat.pow_add]
        rw [Nat.mul_assoc (2 ^ invWordSum u) (2 ^ v) a,
            Nat.mul_comm (2 ^ v) a, ← Nat.mul_assoc]
      have hRHS : (3 ^ (k + 1) * m + invWordD (u ++ [v])) % 3 ^ r =
          ((3 ^ k * z0 + invWordD u) * 2 ^ v) % 3 ^ r := by
        calc
          (3 ^ (k + 1) * m + invWordD (u ++ [v])) % 3 ^ r
              = (3 ^ k * (3 * m + 1) + 2 ^ v * invWordD u) % 3 ^ r := by
                rw [invWordD_snoc, hu_len, Nat.pow_succ, Nat.mul_add, Nat.mul_one,
                    Nat.mul_assoc (3 ^ k) 3 m]
                congr 1
                omega
          _ = (3 ^ k * (2 ^ v * z0) + 2 ^ v * invWordD u) % 3 ^ r := by
                have hmod_step : (3 ^ k * (3 * m + 1)) % 3 ^ r = (3 ^ k * (2 ^ v * z0)) % 3 ^ r := by
                  rw [Nat.mul_mod (3 ^ k) (3 * m + 1) (3 ^ r), ← hz0_eq,
                      ← Nat.mul_mod (3 ^ k) (2 ^ v * z0) (3 ^ r)]
                exact mod_add_congr hmod_step
          _ = ((3 ^ k * z0 + invWordD u) * 2 ^ v) % 3 ^ r := by
                congr 1
                rw [Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm (3 ^ k * z0) (2 ^ v),
                    ← Nat.mul_assoc (2 ^ v) (3 ^ k) z0, Nat.mul_comm (2 ^ v) (3 ^ k),
                    Nat.mul_assoc (3 ^ k) (2 ^ v) z0, Nat.mul_comm (invWordD u) (2 ^ v)]
      rw [hLHS, hRHS]
      constructor
      · intro h
        exact mod_mul_right_congr h
      · intro h
        exact mod_pow3_mul_cancel (pow2_mod3_ne_zero v) h
    have hpow_w : 2 ^ (P_r r - v) * 2 ^ (k * P_r r - invWordSum u) =
        2 ^ ((k + 1) * P_r r - invWordSum (u ++ [v])) := by
      rw [← Nat.pow_add, invWordSum_snoc, Nat.succ_mul]
      congr 1
      omega
    dsimp only [v] at hiff hpow_w ⊢
    by_cases hcond : (2 ^ invWordSum u * a) % 3 ^ r = (3 ^ k * z0 + invWordD u) % 3 ^ r
    · have hcond' := hiff.mp hcond
      simp only [hcond, hcond', ↓reduceIte]
      exact hpow_w
    · have hcond' : ¬(2 ^ invWordSum (u ++ [i + 1]) * a) % 3 ^ r =
          (3 ^ (k + 1) * m + invWordD (u ++ [i + 1])) % 3 ^ r := fun h => hcond (hiff.mpr h)
      simp only [hcond, hcond', ↓reduceIte, Nat.mul_zero]

theorem foldedWordWeight_eq_K_r_iter_all (s m a : Nat) (hs : 1 ≤ s) :
    foldedWordWeight s a = K_r_iter s s m a := by
  rw [K_r_iter_eq_foldedWordWeightK s s m a hs]
  dsimp [foldedWordWeight, foldedWordWeightK]
  apply sumWords_congr
  intro u _ _
  rw [Nat.add_comm (3 ^ s * m) (invWordD u), Nat.add_mul_mod_self_left]

/-- Finite period-folded bridge: for all `s ≥ 1`, `m`, and `a < 3^s`,
`foldedWordWeight s a = H010.K_r_iter s s m a`. -/
theorem foldedWordWeight_eq_K_r_iter (s m a : Nat) (hs : 1 ≤ s) (_ha : a < 3 ^ s) :
    foldedWordWeight s a = K_r_iter s s m a :=
  foldedWordWeight_eq_K_r_iter_all s m a hs

/-! ### Axiom-Free `decide` Witnesses (`s = 1, 2`) -/

def checkFoldedBridgeBool (s : Nat) : Bool :=
  allRange (3 ^ s) fun a =>
    allRange (3 ^ s) fun m =>
      foldedWordWeight s a == K_r_iter s s m a

theorem witness_h011_s1 :
    checkFoldedBridgeBool 1 = true ∧
    foldedWordWeight 1 0 = 0 ∧
    foldedWordWeight 1 1 = 1 ∧
    foldedWordWeight 1 2 = 2 := by
  decide

theorem witness_h011_s2 :
    checkFoldedBridgeBool 2 = true ∧
    foldedWordWeight 2 0 = 0 ∧
    foldedWordWeight 2 1 = 504 ∧
    foldedWordWeight 2 2 = 1008 ∧
    foldedWordWeight 2 4 = 693 := by
  decide

theorem witness_h011_duality_and_primitivity :
    invWordD [10, 1, 1] = 19 ∧
    fwdD [1, 1, 10] = 19 ∧
    invWordD ([1, 1, 10].take 2) = 5 ∧
    2 ^ invWordSum ([1, 1, 10].take 2) = 4 ∧
    (2 ^ invWordSum [10, 1, 1] * 1) % 3 ^ 3 = invWordD [10, 1, 1] % 3 ^ 3 ∧
    (2 ^ invWordSum [4, 3, 2] * 1) % 3 ^ 3 = invWordD [4, 3, 2] % 3 ^ 3 := by
  decide

end CollatzLab.H011
