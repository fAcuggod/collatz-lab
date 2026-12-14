import CollatzLab.H009MultiBridge

/-!
# CollatzLab.H010SpineTransfer

Pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`,
zero `Classical.choice`) machine-checked formalization of the algebraic core of Hypothesis `H010`:

1. Spine odometer & mod-`3^r` periodicity:
   - `sigma x := 4 * x + 1`, `sigmaIter k x`
   - `sigma_iter_conj`: `3 * sigmaIter k x + 1 = 4 ^ k * (3 * x + 1)`
   - `pow4_three_pow_mod`: `(4 ^ (3 ^ r)) % 3 ^ (r + 2) = 1 + 3 ^ (r + 1)`
   - `sigma_period_mod`, `sigma_exact_period_iff`, `sigma_orbit_injective`, `sigma_orbit_surjective`
2. Inverse branches & spine identities:
   - `c0 y := if y % 3 = 1 then (4 * y - 1) / 3 else if y % 3 = 2 then (2 * y - 1) / 3 else 0`
   - `c0_affine`, `c0_mul2_eq`, `c0_mul4_eq_sigma`, `c0_mod_lift`, `c0_mul4_mod_eq_sigma`
3. Finite cleared-denominator kernel `K_r`, `r`-step nilpotency & stationary law `w`:
   - `P_r r := 2 * 3 ^ (r - 1)`, `D_r r := 2 ^ (P_r r) - 1`, `K_r r m y`, `K_r_iter k r m y`
   - `K_r_mod_prev`, `K_r_row_sum`, `K_r_iter_mod`, `K_r_nilpotent`, `K_r_nilpotent_stationary`
   - `IsStationary`, `marginal`, `w_dead_leaf`, `w_mul2_eq`, `w_spine_step_mod2`, `w_spine_step`
   - `w_l2_coset_sum`, `w_l2_nat_identity`, `w_l2_full_nat_identity`
   - `w_minus_one_eq`, `w_minus_one_lower_bound`, `w_minus_one_strict`
4. Mod-`9` dead-shadow anti-correlation (`mod9_dead_shadow_anticorrelation`, `mod9_dead_shadow_c0_anticorrelation`).
5. Axiom-free `decide` witnesses for `r = 1, 2`.
-/

namespace CollatzLab.H010

open CollatzLab.H009

/-! ## Section 0 — Pure `Init` Helpers for `sumRange`, Powers & Bijections -/

private theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (pow_pos_of_pos ha n) ha

private theorem pow3_pos (r : Nat) : 0 < 3 ^ r :=
  pow_pos_of_pos (by decide) r

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n :=
  pow_pos_of_pos (by decide) n

private theorem pow3_ge_three {r : Nat} (hr : 1 ≤ r) : 3 ≤ 3 ^ r := by
  have h : r = (r - 1) + 1 := by omega
  have hpow : 3 ^ r = 3 ^ ((r - 1) + 1) := congrArg (fun t => 3 ^ t) h
  rw [hpow, Nat.pow_succ]
  have hp : 1 ≤ 3 ^ (r - 1) := pow3_pos (r - 1)
  omega

private theorem pow3_pred_mul {r : Nat} (hr : 1 ≤ r) : 3 ^ r = 3 * 3 ^ (r - 1) := by
  have h : r = (r - 1) + 1 := by omega
  have hpow : 3 ^ r = 3 ^ ((r - 1) + 1) := congrArg (fun t => 3 ^ t) h
  rw [hpow, Nat.pow_succ, Nat.mul_comm]

private theorem pow3_dvd_three {r : Nat} (hr : 1 ≤ r) : 3 ∣ 3 ^ r :=
  ⟨3 ^ (r - 1), pow3_pred_mul hr⟩

private theorem pow3_mul_split {a b : Nat} (hab : a ≤ b) : 3 ^ b = 3 ^ (b - a) * 3 ^ a := by
  have h : b = (b - a) + a := by omega
  have hpow : 3 ^ b = 3 ^ ((b - a) + a) := congrArg (fun t => 3 ^ t) h
  rw [hpow, Nat.pow_add]

private theorem three_mul_add_one_mod_pow3 {r m : Nat} (hr : 1 ≤ r) :
    (3 * m + 1) % 3 ^ r = 3 * (m % 3 ^ (r - 1)) + 1 := by
  have hpow : 3 ^ r = 3 * 3 ^ (r - 1) := pow3_pred_mul hr
  have hdiv : m = 3 ^ (r - 1) * (m / 3 ^ (r - 1)) + m % 3 ^ (r - 1) :=
    (Nat.div_add_mod m (3 ^ (r - 1))).symm
  have hlt : 3 * (m % 3 ^ (r - 1)) + 1 < 3 ^ r := by
    have hm := Nat.mod_lt m (pow3_pos (r - 1))
    rw [hpow]
    omega
  have hdec : 3 * m + 1 = (m / 3 ^ (r - 1)) * 3 ^ r + (3 * (m % 3 ^ (r - 1)) + 1) := by
    calc
      3 * m + 1 = 3 * (3 ^ (r - 1) * (m / 3 ^ (r - 1)) + m % 3 ^ (r - 1)) + 1 := by
        rw [← hdiv]
      _ = 3 * (3 ^ (r - 1) * (m / 3 ^ (r - 1))) + (3 * (m % 3 ^ (r - 1)) + 1) := by
        rw [Nat.mul_add, Nat.add_assoc]
      _ = (m / 3 ^ (r - 1)) * (3 * 3 ^ (r - 1)) + (3 * (m % 3 ^ (r - 1)) + 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (3 * 3 ^ (r - 1)) (m / 3 ^ (r - 1))]
      _ = (m / 3 ^ (r - 1)) * 3 ^ r + (3 * (m % 3 ^ (r - 1)) + 1) := by
        rw [← hpow]
  rw [hdec, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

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
      have hu_lt : u % 3 < 3 := Nat.mod_lt u (by decide)
      have hc_lt : c % 3 < 3 := Nat.mod_lt c (by decide)
      have hu0 : u % 3 = 0 := by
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

private theorem sumRange_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ x, x < n → f x = g x) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun x hx => h x (by omega))
    have hk := h k (by omega)
    simp only [sumRange, ih', hk]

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

private theorem sumRange_swap (a b : Nat) (f : Nat → Nat → Nat) :
    sumRange a (fun i => sumRange b (fun j => f i j)) =
      sumRange b (fun j => sumRange a (fun i => f i j)) := by
  induction a with
  | zero => simp [sumRange, sumRange_zero_fun]
  | succ k ih =>
    simp only [sumRange, ih, ← sumRange_add_fun]

private theorem sumRange_add (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [← Nat.add_assoc, sumRange, sumRange, ih, Nat.add_assoc]

private theorem sumRange_succ_front (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [sumRange, ih, sumRange]
    omega

private theorem sumRange_mul_split (q m : Nat) (f : Nat → Nat) :
    sumRange (q * m) f = sumRange q (fun a => sumRange m (fun b => f (a * m + b))) := by
  induction q with
  | zero => simp [sumRange]
  | succ k ih =>
    have hmul : (k + 1) * m = k * m + m := Nat.succ_mul k m
    rw [hmul, sumRange_add, ih, sumRange]

private theorem sumRange_split_last {n : Nat} (hn : 1 ≤ n) (f : Nat → Nat) :
    sumRange n f = sumRange (n - 1) f + f (n - 1) := by
  cases n with
  | zero => omega
  | succ m => rfl

private theorem sumRange_split_first {n : Nat} (hn : 1 ≤ n) (f : Nat → Nat) :
    sumRange n f = f 0 + sumRange (n - 1) (fun i => f (i + 1)) := by
  cases n with
  | zero => omega
  | succ m => exact sumRange_succ_front m f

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

private theorem sumRange_pow2_eq (n : Nat) :
    sumRange n (fun i => 2 ^ (n - (i + 1))) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumRange_succ_front]
    have h0 : k + 1 - (0 + 1) = k := by omega
    have hcongr : sumRange k (fun i => 2 ^ (k + 1 - (i + 1 + 1))) =
        sumRange k (fun i => 2 ^ (k - (i + 1))) := by
      apply sumRange_congr
      intro i _
      have heq : k + 1 - (i + 1 + 1) = k - (i + 1) := by omega
      rw [heq]
    rw [h0, hcongr, ih, Nat.pow_succ]
    have hp : 1 ≤ 2 ^ k := pow2_pos k
    omega

private theorem sumRange_replace_point {n j : Nat} (hj : j < n) (a b : Nat → Nat)
    (hab : ∀ i, i < n → i ≠ j → a i = b i) :
    sumRange n a + b j = sumRange n b + a j := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [sumRange, sumRange]
    by_cases hjk : j = k
    · subst hjk
      have heq : sumRange j a = sumRange j b :=
        sumRange_congr (fun i hi => hab i (by omega) (by omega))
      rw [heq]
      omega
    · have hj' : j < k := by omega
      have hlast : a k = b k := hab k (by omega) (by omega)
      have hih := ih hj' (fun i hi hne => hab i (by omega) hne)
      rw [hlast]
      omega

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

private theorem sumRange_perm : ∀ n : Nat, ∀ (φ g : Nat → Nat),
    (∀ i, i < n → φ i < n) →
    (∀ i j, i < n → j < n → φ i = φ j → i = j) →
    sumRange n (fun i => g (φ i)) = sumRange n g
  | 0, _, _, _, _ => rfl
  | n + 1, φ, g, hbound, hinj => by
    rcases fin_injective_surjective (n + 1) φ hbound hinj n (by omega) with ⟨j, hj, hφj⟩
    by_cases hjn : j = n
    · have hbound' : ∀ i, i < n → φ i < n := by
        intro i hi
        have hlt : φ i < n + 1 := hbound i (by omega)
        have hφn : φ n = n := by
          calc
            φ n = φ j := congrArg φ hjn.symm
            _ = n := hφj
        have hne : φ i ≠ φ n := fun heq => by
          have := hinj i n (by omega) (by omega) heq
          omega
        rw [hφn] at hne
        omega
      have ih := sumRange_perm n φ g hbound' (fun i k hi hk => hinj i k (by omega) (by omega))
      have heq_last : g (φ n) = g n := by
        calc
          g (φ n) = g (φ j) := congrArg (fun t => g (φ t)) hjn.symm
          _ = g n := congrArg g hφj
      rw [sumRange, sumRange, ih, heq_last]
    · have hj_lt : j < n := by omega
      let ψ : Nat → Nat := fun i => if i = j then φ n else φ i
      have hψ_bound : ∀ i, i < n → ψ i < n := by
        intro i hi
        dsimp [ψ]
        split
        · have hlt : φ n < n + 1 := hbound n (by omega)
          have hne : φ n ≠ φ j := fun heq => by
            have := hinj n j (by omega) (by omega) heq
            omega
          rw [hφj] at hne
          omega
        · rename_i hne_ij
          have hlt : φ i < n + 1 := hbound i (by omega)
          have hne : φ i ≠ φ j := fun heq => by
            have := hinj i j (by omega) (by omega) heq
            exact hne_ij this
          rw [hφj] at hne
          omega
      have hψ_inj : ∀ i k, i < n → k < n → ψ i = ψ k → i = k := by
        intro i k hi hk hEq
        dsimp [ψ] at hEq
        split at hEq <;> split at hEq
        · rename_i h1 h2; rw [h1, h2]
        · rename_i h1 h2
          have := hinj n k (by omega) (by omega) hEq
          omega
        · rename_i h1 h2
          have := hinj i n (by omega) (by omega) hEq
          omega
        · exact hinj i k (by omega) (by omega) hEq
      have ih := sumRange_perm n ψ g hψ_bound hψ_inj
      have hrep := sumRange_replace_point hj_lt (fun i => g (φ i)) (fun i => g (ψ i))
        (fun i _ hne => by simp [ψ, hne])
      have hψj : ψ j = φ n := by simp [ψ]
      rw [hψj, hφj, ih] at hrep
      rw [sumRange, sumRange]
      omega

private theorem sumRange_unique_hit {n : Nat} (φ : Nat → Nat) (target : Nat) (w : Nat)
    (hbound : ∀ i, i < n → φ i < n)
    (hinj : ∀ i j, i < n → j < n → φ i = φ j → i = j)
    (htarg : target < n) :
    sumRange n (fun i => if φ i = target then w else 0) = w := by
  rcases fin_injective_surjective n φ hbound hinj target htarg with ⟨k, hk, hφk⟩
  have hcongr : sumRange n (fun i => if φ i = target then w else 0) =
      sumRange n (fun i => if i = k then w else 0) := by
    apply sumRange_congr
    intro i hi
    by_cases hik : i = k
    · subst hik; simp [hφk]
    · have hne : φ i ≠ target := by
        intro hEq
        rw [← hφk] at hEq
        exact hik (hinj i k hi hk hEq)
      simp [hik, hne]
  rw [hcongr, sumRange_single hk]

private theorem mul_add_mod_mul {A B M rem : Nat} (hrem : rem < M) (hB : 0 < B) :
    (A * M + rem) % (B * M) = (A % B) * M + rem := by
  have hdiv : A = (A / B) * B + A % B := by
    rw [Nat.mul_comm (A / B) B]
    exact (Nat.div_add_mod A B).symm
  have hmod_lt : A % B < B := Nat.mod_lt A hB
  have hrem_bound : (A % B) * M + rem < B * M := by
    have h1 : (A % B) + 1 ≤ B := hmod_lt
    have h2 : (A % B) * M + M = ((A % B) + 1) * M := by
      rw [Nat.add_mul, Nat.one_mul]
    have h3 : ((A % B) + 1) * M ≤ B * M := Nat.mul_le_mul_right M h1
    omega
  have hexp : A * M + rem = (A / B) * (B * M) + ((A % B) * M + rem) := by
    calc
      A * M + rem = ((A / B) * B + A % B) * M + rem := by rw [← hdiv]
      _ = (A / B) * B * M + (A % B) * M + rem := by rw [Nat.add_mul]
      _ = (A / B) * (B * M) + ((A % B) * M + rem) := by
        rw [Nat.mul_assoc (A / B) B M, Nat.add_assoc]
  rw [hexp, Nat.mul_comm (A / B) (B * M), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_bound]

private theorem pow_mod_eq_one_of_base {a m : Nat} (ha : a % m = 1) (hm : 1 < m) :
    ∀ q : Nat, a ^ q % m = 1
  | 0 => Nat.mod_eq_of_lt hm
  | q + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow_mod_eq_one_of_base ha hm q, ha, Nat.one_mul]
    exact Nat.mod_eq_of_lt hm

private theorem cube_one_add (x : Nat) :
    (1 + x) ^ 3 = 1 + 3 * x + 3 * x ^ 2 + x ^ 3 := by
  have hp2 : (1 + x) ^ 2 = (1 + x) * (1 + x) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hp3 : (1 + x) ^ 3 = (1 + x) ^ 2 * (1 + x) := Nat.pow_succ (1 + x) 2
  have hx2 : x ^ 2 = x * x := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hx3 : x ^ 3 = x ^ 2 * x := Nat.pow_succ x 2
  have hexp2 : (1 + x) * (1 + x) = 1 + 2 * x + x ^ 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, ← hx2]
    omega
  rw [hp3, hp2, hexp2, Nat.add_mul, Nat.mul_add (1 + 2 * x), Nat.mul_add (x ^ 2),
    Nat.mul_one, Nat.add_mul 1 (2 * x) x, Nat.one_mul, ← hx3]
  have h2x : 2 * x * x = 2 * x ^ 2 := by rw [hx2, Nat.mul_assoc]
  rw [h2x]
  omega

private theorem sq_four_mul (x : Nat) : 16 * x ^ 2 = (4 * x) ^ 2 := by
  have hsq : ∀ y : Nat, y ^ 2 = y * y := fun y => by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [hsq, hsq, Nat.mul_assoc 4 x (4 * x), Nat.mul_comm x (4 * x),
    Nat.mul_assoc 4 x x, ← Nat.mul_assoc 4 4 (x * x)]

private theorem sq_add_nat (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by
  have hsq : ∀ y : Nat, y ^ 2 = y * y := fun y => by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [hsq, hsq, hsq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
  omega

/-! ## Section 1 — Spine Odometer & Mod-`3^r` Periodicity -/

/-- Spine odometer map `σ(x) = 4x + 1`. -/
def sigma (x : Nat) : Nat := 4 * x + 1

/-- `k`-fold iterate of `σ`. -/
def sigmaIter : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => sigma (sigmaIter k x)

theorem sigmaIter_zero (x : Nat) : sigmaIter 0 x = x := rfl

theorem sigmaIter_succ (k x : Nat) : sigmaIter (k + 1) x = sigma (sigmaIter k x) := rfl

theorem sigmaIter_add (a b x : Nat) : sigmaIter (a + b) x = sigmaIter a (sigmaIter b x) := by
  induction a with
  | zero => simp [sigmaIter]
  | succ k ih =>
    rw [Nat.succ_add, sigmaIter, ih, sigmaIter]

theorem sigmaIter_succ_inside (k x : Nat) :
    sigmaIter (k + 1) x = sigmaIter k (sigma x) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [sigmaIter, ih, ← sigmaIter]

/-- Conjugacy identity `3 σ^k(x) + 1 = 4^k (3x + 1)`. -/
theorem sigma_iter_conj (k x : Nat) : 3 * sigmaIter k x + 1 = 4 ^ k * (3 * x + 1) := by
  induction k with
  | zero => simp [sigmaIter]
  | succ n ih =>
    rw [sigmaIter, sigma]
    have hmul : 3 * (4 * sigmaIter n x + 1) + 1 = 4 * (3 * sigmaIter n x + 1) := by omega
    rw [hmul, ih, Nat.pow_succ, Nat.mul_comm (4 ^ n) 4, Nat.mul_assoc]

/-- Exact 3-adic lifting lemma: `4^(3^r) ≡ 1 + 3^(r+1) (mod 3^(r+2))` for all `r : Nat`. -/
theorem pow4_three_pow_mod (r : Nat) :
    (4 ^ (3 ^ r)) % 3 ^ (r + 2) = 1 + 3 ^ (r + 1) := by
  induction r with
  | zero => decide
  | succ n ih =>
    have h3n2 : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := by
      rw [Nat.pow_succ]
      omega
    have h3n3 : 3 ^ (n + 3) = 9 * 3 ^ (n + 1) := by
      rw [Nat.pow_succ, h3n2]
      omega
    have h3div : 3 ^ (n + 1) = 3 * 3 ^ n := by
      rw [Nat.pow_succ]
      omega
    let A := 3 ^ (n + 1)
    let q := 4 ^ (3 ^ n) / 3 ^ (n + 2)
    have hdiv : 4 ^ (3 ^ n) = 3 ^ (n + 2) * q + (4 ^ (3 ^ n)) % 3 ^ (n + 2) :=
      (Nat.div_add_mod (4 ^ (3 ^ n)) (3 ^ (n + 2))).symm
    rw [ih] at hdiv
    have hx : 4 ^ (3 ^ n) = 1 + A * (1 + 3 * q) := by
      have hdiv' : 4 ^ (3 ^ n) = 3 * A * q + (1 + A) := by
        calc
          4 ^ (3 ^ n) = 3 ^ (n + 2) * q + (1 + A) := hdiv
          _ = 3 * A * q + (1 + A) := by rw [h3n2]
      rw [hdiv', Nat.mul_comm 3 A, Nat.mul_assoc A 3 q, Nat.mul_add A 1 (3 * q), Nat.mul_one]
      omega
    let m := 1 + 3 * q
    have hpow : 4 ^ (3 ^ (n + 1)) = (4 ^ (3 ^ n)) ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_mul]
    rw [hpow, hx]
    have hcube : (1 + A * m) ^ 3 =
        1 + 3 * A + 9 * A * (q + 3 ^ n * m ^ 2 + (3 ^ n) ^ 2 * m ^ 3) := by
      have h1 := cube_one_add (A * m)
      have h2 : 3 * (A * m) = 3 * A + 9 * A * q := by
        dsimp [m]
        rw [Nat.mul_add A 1 (3 * q), Nat.mul_one, Nat.mul_add 3 A (A * (3 * q))]
        have : 3 * (A * (3 * q)) = 9 * A * q := by
          rw [← Nat.mul_assoc 3 A (3 * q), ← Nat.mul_assoc (3 * A) 3 q,
            Nat.mul_comm (3 * A) 3, ← Nat.mul_assoc 3 3 A]
        rw [this]
      have h3 : 3 * (A * m) ^ 2 = 9 * A * (3 ^ n * m ^ 2) := by
        have hsq_am : (A * m) ^ 2 = A * A * m ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          rw [Nat.mul_assoc A m (A * m), ← Nat.mul_assoc m A m, Nat.mul_comm m A,
            Nat.mul_assoc A m m, ← Nat.mul_assoc A A (m * m)]
        have hAA : A * A = A * (3 * 3 ^ n) := congrArg (A * ·) h3div
        rw [hsq_am, hAA]
        calc
          3 * (A * (3 * 3 ^ n) * m ^ 2) = 3 * ((A * 3) * 3 ^ n * m ^ 2) := by
            rw [← Nat.mul_assoc A 3 (3 ^ n)]
          _ = 3 * ((3 * A) * 3 ^ n * m ^ 2) := by rw [Nat.mul_comm A 3]
          _ = (3 * (3 * A)) * (3 ^ n * m ^ 2) := by
            rw [Nat.mul_assoc (3 * A) (3 ^ n) (m ^ 2), ← Nat.mul_assoc 3 (3 * A) (3 ^ n * m ^ 2)]
          _ = 9 * A * (3 ^ n * m ^ 2) := by rw [← Nat.mul_assoc 3 3 A]
      have h4 : (A * m) ^ 3 = 9 * A * ((3 ^ n) ^ 2 * m ^ 3) := by
        have hcb_am : (A * m) ^ 3 = A * A * A * m ^ 3 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          calc
            A * m * (A * m) * (A * m) = (A * m * A) * m * (A * m) := by
              rw [← Nat.mul_assoc (A * m) A m]
            _ = (A * (m * A)) * m * (A * m) := by rw [Nat.mul_assoc A m A]
            _ = (A * (A * m)) * m * (A * m) := by rw [Nat.mul_comm m A]
            _ = A * A * (m * m) * (A * m) := by
              rw [← Nat.mul_assoc A A m, Nat.mul_assoc (A * A) m m]
            _ = A * A * (m * m * A) * m := by
              rw [← Nat.mul_assoc (A * A * (m * m)) A m, Nat.mul_assoc (A * A) (m * m) A]
            _ = A * A * (A * (m * m)) * m := by rw [Nat.mul_comm (m * m) A]
            _ = A * A * A * (m * m * m) := by
              rw [← Nat.mul_assoc (A * A) A (m * m), Nat.mul_assoc (A * A * A) (m * m) m]
        have hsqn : (3 ^ n) ^ 2 = 3 ^ n * 3 ^ n := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have hAAA : A * A * A = A * (3 * 3 ^ n) * (3 * 3 ^ n) :=
          congrArg (fun t => A * t * t) h3div
        rw [hcb_am, hsqn, hAAA]
        calc
          A * (3 * 3 ^ n) * (3 * 3 ^ n) * m ^ 3
              = (A * 3) * 3 ^ n * (3 * 3 ^ n) * m ^ 3 := by rw [← Nat.mul_assoc A 3 (3 ^ n)]
          _ = (3 * A) * 3 ^ n * (3 * 3 ^ n) * m ^ 3 := by rw [Nat.mul_comm A 3]
          _ = ((3 * A) * 3 ^ n * 3) * 3 ^ n * m ^ 3 := by
            rw [← Nat.mul_assoc ((3 * A) * 3 ^ n) 3 (3 ^ n)]
          _ = (3 * ((3 * A) * 3 ^ n)) * 3 ^ n * m ^ 3 := by
            rw [Nat.mul_comm ((3 * A) * 3 ^ n) 3]
          _ = ((3 * (3 * A)) * 3 ^ n) * 3 ^ n * m ^ 3 := by
            rw [← Nat.mul_assoc 3 (3 * A) (3 ^ n)]
          _ = (9 * A) * (3 ^ n * 3 ^ n) * m ^ 3 := by
            rw [← Nat.mul_assoc 3 3 A, Nat.mul_assoc (9 * A) (3 ^ n) (3 ^ n)]
          _ = 9 * A * (3 ^ n * 3 ^ n * m ^ 3) := by
            rw [Nat.mul_assoc (9 * A) (3 ^ n * 3 ^ n) (m ^ 3)]
      rw [h1, h2, h3, h4, Nat.mul_add (9 * A), Nat.mul_add (9 * A)]
      omega
    rw [hcube, h3n3]
    have hrem : 1 + 3 * A < 9 * A := by
      have hApos : 1 ≤ A := pow3_pos (n + 1)
      omega
    change (1 + 3 * A + 9 * A * (q + 3 ^ n * m ^ 2 + (3 ^ n) ^ 2 * m ^ 3)) % (9 * A) = 1 + 3 ^ (n + 2)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem, h3n2]

theorem pow4_three_pow_mod_one (r : Nat) :
    (4 ^ (3 ^ r)) % 3 ^ (r + 1) = 1 := by
  have h := pow4_three_pow_mod r
  have hsplit : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by
    rw [Nat.pow_succ]
    omega
  have hdvd : 3 ^ (r + 1) ∣ 3 ^ (r + 2) := ⟨3, by rw [hsplit, Nat.mul_comm]⟩
  have hmod : (4 ^ (3 ^ r)) % 3 ^ (r + 1) = ((4 ^ (3 ^ r)) % 3 ^ (r + 2)) % 3 ^ (r + 1) :=
    (Nat.mod_mod_of_dvd _ hdvd).symm
  rw [hmod, h]
  have hlt : 1 < 3 ^ (r + 1) := by
    have : 3 ≤ 3 ^ (r + 1) := pow3_ge_three (by omega)
    omega
  rw [Nat.add_comm 1 (3 ^ (r + 1)), Nat.add_mod_left]
  exact Nat.mod_eq_of_lt hlt

/-- Exact order characterization: `4^k ≡ 1 (mod 3^(r+1))` if and only if `3^r ∣ k`. -/
theorem pow4_mod_pow3_eq_one_iff (r k : Nat) :
    (4 ^ k) % 3 ^ (r + 1) = 1 ↔ 3 ^ r ∣ k := by
  induction r generalizing k with
  | zero =>
    constructor
    · intro _; exact Nat.one_dvd k
    · intro _
      induction k with
      | zero => decide
      | succ m ihm =>
        rw [Nat.pow_succ, Nat.mul_mod, ihm (Nat.one_dvd m)]
  | succ n ih =>
    constructor
    · intro h
      have hprev : (4 ^ k) % 3 ^ (n + 1) = 1 := by
        have hdvd : 3 ^ (n + 1) ∣ 3 ^ (n + 2) := ⟨3, by rw [Nat.pow_succ]⟩
        rw [← Nat.mod_mod_of_dvd (4 ^ k) hdvd, h]
        exact Nat.mod_eq_of_lt (by have := pow3_ge_three (r := n + 1) (by omega); omega)
      rcases (ih k).mp hprev with ⟨m, rfl⟩
      let q := m / 3
      let s := m % 3
      have hm : m = 3 * q + s := by omega
      have hs : s < 3 := Nat.mod_lt m (by decide)
      have hk : 3 ^ n * m = 3 ^ (n + 1) * q + 3 ^ n * s := by
        calc
          3 ^ n * m = 3 ^ n * (3 * q + s) := by rw [hm]
          _ = 3 ^ n * (3 * q) + 3 ^ n * s := Nat.mul_add _ _ _
          _ = (3 ^ n * 3) * q + 3 ^ n * s := by rw [← Nat.mul_assoc]
          _ = 3 ^ (n + 1) * q + 3 ^ n * s := by rw [← Nat.pow_succ]
      rw [hk, Nat.pow_add, Nat.pow_mul, Nat.pow_mul] at h
      have hgt2 : 1 < 3 ^ (n + 2) := by
        have := pow3_ge_three (r := n + 2) (by omega)
        omega
      have hq1 : (4 ^ 3 ^ (n + 1)) ^ q % 3 ^ (n + 2) = 1 :=
        pow_mod_eq_one_of_base (pow4_three_pow_mod_one (n + 1)) hgt2 q
      rw [Nat.mul_mod, hq1, Nat.one_mul, Nat.mod_mod] at h
      have hstep := pow4_three_pow_mod n
      have h3n1 : 3 ≤ 3 ^ (n + 1) := pow3_ge_three (by omega)
      have h3n2 : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := by rw [Nat.pow_succ]; omega
      have hs0 : s = 0 := by
        by_cases hs1 : s = 1
        · rw [hs1] at h
          simp only [Nat.pow_one] at h
          rw [hstep] at h
          omega
        · by_cases hs2 : s = 2
          · rw [hs2] at h
            have hsq : (4 ^ 3 ^ n) ^ 2 % 3 ^ (n + 2) =
                ((4 ^ 3 ^ n % 3 ^ (n + 2)) * (4 ^ 3 ^ n % 3 ^ (n + 2))) % 3 ^ (n + 2) := by
              rw [Nat.pow_succ, Nat.pow_one, Nat.mul_mod]
            rw [hstep] at hsq
            have hsq2 : (1 + 3 ^ (n + 1)) * (1 + 3 ^ (n + 1)) =
                1 + 2 * 3 ^ (n + 1) + 3 ^ (n + 2) * 3 ^ n := by
              have hA : 3 ^ (n + 1) * 3 ^ (n + 1) = 3 ^ (n + 2) * 3 ^ n := by
                calc
                  3 ^ (n + 1) * 3 ^ (n + 1) = 3 ^ (n + 1) * (3 ^ n * 3) := by
                    rw [Nat.pow_succ 3 n]
                  _ = 3 ^ (n + 1) * (3 * 3 ^ n) := by rw [Nat.mul_comm (3 ^ n) 3]
                  _ = (3 ^ (n + 1) * 3) * 3 ^ n := (Nat.mul_assoc _ _ _).symm
                  _ = 3 ^ (n + 2) * 3 ^ n := by rw [← Nat.pow_succ 3 (n + 1)]
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, hA]
              omega
            rw [hsq2, Nat.add_mul_mod_self_left] at hsq
            have hlt : 1 + 2 * 3 ^ (n + 1) < 3 ^ (n + 2) := by omega
            rw [Nat.mod_eq_of_lt hlt] at hsq
            rw [hsq] at h
            omega
          · omega
      refine ⟨q, ?_⟩
      calc
        3 ^ n * m = 3 ^ n * (3 * q + 0) := by rw [hm, hs0]
        _ = 3 ^ n * 3 * q := by rw [Nat.add_zero, Nat.mul_assoc]
        _ = 3 ^ (n + 1) * q := by rw [← Nat.pow_succ]
    · rintro ⟨q, rfl⟩
      rw [Nat.pow_mul]
      have hgt2 : 1 < 3 ^ (n + 2) := by
        have := pow3_ge_three (r := n + 2) (by omega)
        omega
      exact pow_mod_eq_one_of_base (pow4_three_pow_mod_one (n + 1)) hgt2 q

/-- `σ^(3^r)(x) ≡ x (mod 3^r)` for all `r, x : Nat`. -/
theorem sigma_period_mod (r x : Nat) :
    (sigmaIter (3 ^ r) x) % 3 ^ r = x % 3 ^ r := by
  have hconj := sigma_iter_conj (3 ^ r) x
  have hp : (4 ^ (3 ^ r)) % 3 ^ (r + 1) = 1 := pow4_three_pow_mod_one r
  have hdiv : 4 ^ (3 ^ r) = 3 ^ (r + 1) * (4 ^ (3 ^ r) / 3 ^ (r + 1)) + 1 := by
    have h := (Nat.div_add_mod (4 ^ (3 ^ r)) (3 ^ (r + 1))).symm
    rw [hp] at h
    exact h
  let q := 4 ^ (3 ^ r) / 3 ^ (r + 1)
  have h3eq : 3 * sigmaIter (3 ^ r) x + 1 =
      3 * (x + q * (3 * x + 1) * 3 ^ r) + 1 := by
    have hpow : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [Nat.pow_succ]; omega
    have hdiv' : 4 ^ (3 ^ r) = 3 * 3 ^ r * q + 1 := by
      calc
        4 ^ (3 ^ r) = 3 ^ (r + 1) * q + 1 := hdiv
        _ = 3 * 3 ^ r * q + 1 := by rw [hpow]
    have hmul : 3 * 3 ^ r * q * (3 * x + 1) = 3 * (q * (3 * x + 1) * 3 ^ r) := by
      calc
        3 * 3 ^ r * q * (3 * x + 1) = 3 * (3 ^ r * q * (3 * x + 1)) := by
          rw [Nat.mul_assoc 3 (3 ^ r) q, Nat.mul_assoc 3 (3 ^ r * q) (3 * x + 1)]
        _ = 3 * (q * (3 * x + 1) * 3 ^ r) := by
          rw [Nat.mul_comm (3 ^ r) q, Nat.mul_assoc q (3 ^ r) (3 * x + 1),
            Nat.mul_comm (3 ^ r) (3 * x + 1), ← Nat.mul_assoc q (3 * x + 1) (3 ^ r)]
    rw [hconj, hdiv', Nat.add_mul, Nat.one_mul, hmul]
    omega
  have heq : sigmaIter (3 ^ r) x = x + q * (3 * x + 1) * 3 ^ r := by omega
  rw [heq, Nat.add_mul_mod_self_right]

/-- Minimal period characterization: `σ^k(x) ≡ x (mod 3^r) ↔ 3^r ∣ k`. -/
theorem sigma_exact_period_iff (r k x : Nat) :
    (sigmaIter k x) % 3 ^ r = x % 3 ^ r ↔ 3 ^ r ∣ k := by
  constructor
  · intro h
    have h3 : (3 * sigmaIter k x + 1) % 3 ^ (r + 1) = (3 * x + 1) % 3 ^ (r + 1) := by
      have hm : (3 * sigmaIter k x) % 3 ^ (r + 1) = (3 * x) % 3 ^ (r + 1) := by
        have hpow : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [Nat.pow_succ]; omega
        rw [hpow, Nat.mul_mod_mul_left, h, ← Nat.mul_mod_mul_left]
      rw [Nat.add_mod, hm, ← Nat.add_mod]
    rw [sigma_iter_conj] at h3
    have hc : (3 * x + 1) % 3 ≠ 0 := by omega
    have h4 : (4 ^ k) % 3 ^ (r + 1) = (1 : Nat) % 3 ^ (r + 1) := by
      have h3' : (4 ^ k * (3 * x + 1)) % 3 ^ (r + 1) = (1 * (3 * x + 1)) % 3 ^ (r + 1) := by
        simpa using h3
      exact mod_pow3_mul_cancel hc h3'
    have hgt : 1 < 3 ^ (r + 1) := by
      have := pow3_ge_three (r := r + 1) (by omega)
      omega
    rw [Nat.mod_eq_of_lt hgt] at h4
    exact (pow4_mod_pow3_eq_one_iff r k).mp h4
  · rintro ⟨q, rfl⟩
    induction q with
    | zero => simp [sigmaIter]
    | succ t ih =>
      rw [Nat.mul_succ, Nat.add_comm, sigmaIter_add]
      have hp := sigma_period_mod r (sigmaIter (3 ^ r * t) x)
      rw [hp, ih]

/-- Injectivity of the `3^r`-orbit of `σ` starting at `x`. -/
theorem sigma_orbit_injective (r x : Nat) :
    ∀ j k, j < 3 ^ r → k < 3 ^ r →
      (sigmaIter j x) % 3 ^ r = (sigmaIter k x) % 3 ^ r → j = k := by
  intro j k hj hk hEq
  by_cases hjk : j ≤ k
  · have hk' : k = (k - j) + j := by omega
    rw [hk', sigmaIter_add] at hEq
    have hdvd : 3 ^ r ∣ k - j := (sigma_exact_period_iff r (k - j) (sigmaIter j x)).mp hEq.symm
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_cases hq_pos : 0 < q
      · have hle : 3 ^ r ≤ k - j := by
          rw [hq]
          exact Nat.le_mul_of_pos_right (3 ^ r) hq_pos
        omega
      · omega
    have hk_zero : k - j = 0 := by rw [hq, hq0, Nat.mul_zero]
    omega
  · have hkj : k ≤ j := by omega
    have hj' : j = (j - k) + k := by omega
    rw [hj', sigmaIter_add] at hEq
    have hdvd : 3 ^ r ∣ j - k := (sigma_exact_period_iff r (j - k) (sigmaIter k x)).mp hEq
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_cases hq_pos : 0 < q
      · have hle : 3 ^ r ≤ j - k := by
          rw [hq]
          exact Nat.le_mul_of_pos_right (3 ^ r) hq_pos
        omega
      · omega
    have hj_zero : j - k = 0 := by rw [hq, hq0, Nat.mul_zero]
    omega

/-- Surjectivity of the `3^r`-orbit of `σ` onto `Fin (3^r)`: `σ` acts as a single `3^r`-cycle. -/
theorem sigma_orbit_surjective (r x : Nat) :
    ∀ y, y < 3 ^ r → ∃ k, k < 3 ^ r ∧ (sigmaIter k x) % 3 ^ r = y := by
  apply fin_injective_surjective (3 ^ r) (fun k => (sigmaIter k x) % 3 ^ r)
  · intro i _
    exact Nat.mod_lt _ (pow3_pos r)
  · exact sigma_orbit_injective r x

/-! ## Section 2 — Inverse Branches & Spine Identities -/

/-- First odd Syracuse inverse branch `c₀(y)`. Returns `0` on dead leaves `3 ∣ y`. -/
def c0 (y : Nat) : Nat :=
  if y % 3 = 1 then (4 * y - 1) / 3
  else if y % 3 = 2 then (2 * y - 1) / 3
  else 0

/-- First spine child `c₁(y) = σ(c₀(y))`. -/
def c1 (y : Nat) : Nat := sigma (c0 y)

/-- Second spine child `c₂(y) = σ(c₁(y))`. -/
def c2 (y : Nat) : Nat := sigma (c1 y)

theorem c0_affine (y : Nat) :
    3 * c0 y + 1 = if y % 3 = 1 then 4 * y else if y % 3 = 2 then 2 * y else 1 := by
  dsimp [c0]
  split
  · rename_i h1
    have h4 : 1 ≤ 4 * y := by omega
    have hdiv : (4 * y - 1) % 3 = 0 := by omega
    have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
    omega
  · split
    · rename_i _ h2
      have h2y : 1 ≤ 2 * y := by omega
      have hdiv : (2 * y - 1) % 3 = 0 := by omega
      have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
      omega
    · simp

theorem c0_mul2_eq (y : Nat) (hy : y % 3 = 1) : c0 (2 * y) = c0 y := by
  have h2 : (2 * y) % 3 = 2 := by omega
  have ha1 := c0_affine y
  have ha2 := c0_affine (2 * y)
  simp [hy] at ha1
  simp [h2] at ha2
  omega

theorem c0_mul4_eq_sigma (y : Nat) (hy : y % 3 ≠ 0) : c0 (4 * y) = sigma (c0 y) := by
  have ha := c0_affine y
  have ha4 := c0_affine (4 * y)
  have hy_lt : y % 3 < 3 := Nat.mod_lt y (by decide)
  by_cases hy1 : y % 3 = 1
  · have h41 : (4 * y) % 3 = 1 := by omega
    simp [hy1] at ha
    simp [h41] at ha4
    dsimp [sigma]
    omega
  · have hy2 : y % 3 = 2 := by omega
    have h42 : (4 * y) % 3 = 2 := by omega
    simp [hy2] at ha
    simp [h42] at ha4
    dsimp [sigma]
    omega

theorem c0_mod_lift (r z y : Nat)
    (hz : z % 3 ^ (r + 1) = y % 3 ^ (r + 1)) (hy : y % 3 ≠ 0) :
    c0 z % 3 ^ r = c0 y % 3 ^ r := by
  have hpow : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [Nat.pow_succ]; omega
  have hdvd3 : 3 ∣ 3 ^ (r + 1) := ⟨3 ^ r, hpow⟩
  have hz3 : z % 3 = y % 3 := by
    rw [← Nat.mod_mod_of_dvd z hdvd3, hz, Nat.mod_mod_of_dvd y hdvd3]
  have ha_z := c0_affine z
  have ha_y := c0_affine y
  have hy_lt : y % 3 < 3 := Nat.mod_lt y (by decide)
  have h3eq : (3 * c0 z + 1) % 3 ^ (r + 1) = (3 * c0 y + 1) % 3 ^ (r + 1) := by
    by_cases hy1 : y % 3 = 1
    · have hz1 : z % 3 = 1 := by omega
      simp [hy1] at ha_y
      simp [hz1] at ha_z
      rw [ha_z, ha_y, Nat.mul_mod, hz, ← Nat.mul_mod]
    · have hy2 : y % 3 = 2 := by omega
      have hz2 : z % 3 = 2 := by omega
      simp [hy2] at ha_y
      simp [hz2] at ha_z
      rw [ha_z, ha_y, Nat.mul_mod, hz, ← Nat.mul_mod]
  have h3mul : (3 * c0 z) % 3 ^ (r + 1) = (3 * c0 y) % 3 ^ (r + 1) := by
    have h3pos : 3 ≤ 3 ^ (r + 1) := pow3_ge_three (by omega)
    have hmod_z : (3 * c0 z + 1) % 3 ^ (r + 1) =
        ((3 * c0 z) % 3 ^ (r + 1) + 1) % 3 ^ (r + 1) := by
      rw [Nat.add_mod]; simp
    have hmod_y : (3 * c0 y + 1) % 3 ^ (r + 1) =
        ((3 * c0 y) % 3 ^ (r + 1) + 1) % 3 ^ (r + 1) := by
      rw [Nat.add_mod]; simp
    have hz_mod3 : (3 * c0 z) % 3 ^ (r + 1) % 3 = 0 := by
      rw [hpow, Nat.mul_mod_mul_left]; omega
    have hy_mod3 : (3 * c0 y) % 3 ^ (r + 1) % 3 = 0 := by
      rw [hpow, Nat.mul_mod_mul_left]; omega
    have hlt_z : (3 * c0 z) % 3 ^ (r + 1) + 1 < 3 ^ (r + 1) := by
      have := Nat.mod_lt (3 * c0 z) (pow3_pos (r + 1))
      omega
    have hlt_y : (3 * c0 y) % 3 ^ (r + 1) + 1 < 3 ^ (r + 1) := by
      have := Nat.mod_lt (3 * c0 y) (pow3_pos (r + 1))
      omega
    rw [hmod_z, Nat.mod_eq_of_lt hlt_z, hmod_y, Nat.mod_eq_of_lt hlt_y] at h3eq
    omega
  rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h3mul
  exact Nat.eq_of_mul_eq_mul_left (by decide) h3mul

theorem c0_mul4_mod_eq_sigma (r y : Nat) (hy : y % 3 ≠ 0) :
    c0 ((4 * y) % 3 ^ (r + 1)) % 3 ^ r = sigma (c0 y) % 3 ^ r := by
  have h4ne : (4 * y) % 3 ≠ 0 := by omega
  rw [c0_mod_lift r ((4 * y) % 3 ^ (r + 1)) (4 * y) (Nat.mod_mod _ _) h4ne]
  rw [c0_mul4_eq_sigma y hy]

theorem c0_mul2_mod_eq (r y : Nat) (hy : y % 3 = 1) :
    c0 ((2 * y) % 3 ^ (r + 1)) % 3 ^ r = c0 y % 3 ^ r := by
  have h2ne : (2 * y) % 3 ≠ 0 := by omega
  rw [c0_mod_lift r ((2 * y) % 3 ^ (r + 1)) (2 * y) (Nat.mod_mod _ _) h2ne]
  rw [c0_mul2_eq y hy]

theorem c0_three_mul_add_one (q : Nat) : c0 (3 * q + 1) = sigma q := by
  have h1 : (3 * q + 1) % 3 = 1 := by omega
  have ha := c0_affine (3 * q + 1)
  simp [h1] at ha
  dsimp [sigma]
  omega

theorem pow4_mod_pow3_eq_sigmaIter (r k : Nat) (hr : 1 ≤ r) :
    (4 ^ k) % 3 ^ r = 3 * (sigmaIter k 0 % 3 ^ (r - 1)) + 1 := by
  have hconj := sigma_iter_conj k 0
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hconj
  have hpow : 3 ^ r = 3 * 3 ^ (r - 1) := pow3_pred_mul hr
  let q := sigmaIter k 0 / 3 ^ (r - 1)
  let rem := sigmaIter k 0 % 3 ^ (r - 1)
  have hdiv : sigmaIter k 0 = 3 ^ (r - 1) * q + rem :=
    (Nat.div_add_mod (sigmaIter k 0) (3 ^ (r - 1))).symm
  have h4 : 4 ^ k = q * 3 ^ r + (3 * rem + 1) := by
    calc
      4 ^ k = 3 * sigmaIter k 0 + 1 := hconj.symm
      _ = 3 * (3 ^ (r - 1) * q + rem) + 1 := by rw [hdiv]
      _ = q * (3 * 3 ^ (r - 1)) + (3 * rem + 1) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (3 * 3 ^ (r - 1)) q, Nat.add_assoc]
      _ = q * 3 ^ r + (3 * rem + 1) := by rw [← hpow]
  have hrem_lt : rem < 3 ^ (r - 1) := Nat.mod_lt _ (pow3_pos (r - 1))
  have hlt : 3 * rem + 1 < 3 ^ r := by
    rw [hpow]
    omega
  rw [h4, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem c0_pow4_mod_eq_sigmaIter (r k : Nat) (hr : 1 ≤ r) :
    c0 ((4 ^ k) % 3 ^ r) % 3 ^ (r - 1) = sigmaIter (k + 1) 0 % 3 ^ (r - 1) := by
  rw [pow4_mod_pow3_eq_sigmaIter r k hr, c0_three_mul_add_one, sigmaIter_succ]
  dsimp [sigma]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  simp [Nat.add_mod, Nat.mul_mod]

theorem c0_minus_one_mod (r : Nat) (hr : 1 ≤ r) :
    c0 (3 ^ r - 1) % 3 ^ (r - 1) = 3 ^ (r - 1) - 1 := by
  have h3r : 3 ≤ 3 ^ r := pow3_ge_three hr
  have hpow : 3 ^ r = 3 * 3 ^ (r - 1) := pow3_pred_mul hr
  have hmod2 : (3 ^ r - 1) % 3 = 2 := by omega
  have ha := c0_affine (3 ^ r - 1)
  simp [hmod2] at ha
  have h3prev : 1 ≤ 3 ^ (r - 1) := pow3_pos (r - 1)
  have hval : c0 (3 ^ r - 1) = 3 ^ (r - 1) + (3 ^ (r - 1) - 1) := by omega
  rw [hval, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## Section 3 — Finite Cleared-Denominator Kernel `K_r`, Nilpotency & Stationary Law -/

/-- Period `P_r = 2 * 3^(r - 1)` (order of `2` modulo `3^r` for `r ≥ 1`). -/
def P_r (r : Nat) : Nat := 2 * 3 ^ (r - 1)

/-- Common cleared denominator `D_r = 2^(P_r) - 1`. -/
def D_r (r : Nat) : Nat := 2 ^ (P_r r) - 1

/-- Finite cleared-denominator Syracuse transfer kernel `K_r(m, y)` on `Z / 3^r Z`. -/
def K_r (r m y : Nat) : Nat :=
  if y % 3 = 0 then 0
  else sumRange (P_r r) (fun i =>
    let v := i + 1
    if (2 ^ v * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then 2 ^ (P_r r - v) else 0)

/-- `k`-fold matrix iterate of `K_r`. -/
def K_r_iter : Nat → Nat → Nat → Nat → Nat
  | 0, r, m, y => if m % 3 ^ r = y % 3 ^ r then 1 else 0
  | k + 1, r, m, y => sumRange (3 ^ r) (fun z => K_r r m z * K_r_iter k r z y)

/-- Cleared-denominator stationarity predicate `D_r * w(y) = ∑_{m < 3^r} w(m) * K_r(m, y)`. -/
def IsStationary (r : Nat) (w : Nat → Nat) : Prop :=
  ∀ y, y < 3 ^ r → D_r r * w y = sumRange (3 ^ r) (fun m => w m * K_r r m y)

/-- Common-denominator level-`(r-1)` marginal `p(m') = ∑_{t=0}^2 w(m' + t * 3^(r-1))`. -/
def marginal (w : Nat → Nat) (r m' : Nat) : Nat :=
  w m' + w (m' + 3 ^ (r - 1)) + w (m' + 2 * 3 ^ (r - 1))

theorem P_r_pos (r : Nat) : 1 ≤ P_r r := by
  dsimp [P_r]
  have := pow3_pos (r - 1)
  omega

theorem P_r_ge_two (r : Nat) : 2 ≤ P_r r := by
  dsimp [P_r]
  have := pow3_pos (r - 1)
  omega

theorem P_r_even (r : Nat) : P_r r % 2 = 0 := by
  dsimp [P_r]
  omega

theorem D_r_pos (r : Nat) : 0 < D_r r := by
  dsimp [D_r]
  have hp : 2 ≤ P_r r := P_r_ge_two r
  have h2 : 4 ≤ 2 ^ (P_r r) := by
    have hsp : P_r r = (P_r r - 2) + 2 := by omega
    have hpow : 2 ^ (P_r r) = 2 ^ ((P_r r - 2) + 2) := congrArg (fun t => 2 ^ t) hsp
    rw [hpow, Nat.pow_add]
    have := pow2_pos (P_r r - 2)
    omega
  omega

theorem pow2_P_r_mod (r : Nat) (hr : 1 ≤ r) :
    (2 ^ (P_r r)) % 3 ^ r = 1 := by
  dsimp [P_r]
  have hpow : 2 ^ (2 * 3 ^ (r - 1)) = 4 ^ (3 ^ (r - 1)) := by
    rw [Nat.pow_mul]
  rw [hpow]
  have h1 := pow4_three_pow_mod_one (r - 1)
  have heq : r - 1 + 1 = r := by omega
  rw [heq] at h1
  exact h1

theorem ord3_pow2 (r v : Nat) (hr : 1 ≤ r) (hv1 : 1 ≤ v) (hv2 : v < P_r r) :
    (2 ^ v) % 3 ^ r ≠ 1 := by
  intro h
  have h3 : (2 ^ v) % 3 = 1 := by
    rw [← Nat.mod_mod_of_dvd (2 ^ v) (pow3_dvd_three hr), h]
  have hveven : v % 2 = 0 := by
    by_cases hv_odd : v % 2 = 1
    · have hpow_mod : ∀ t, (2 ^ (2 * t + 1)) % 3 = 2 := by
        intro t
        induction t with
        | zero => decide
        | succ u ihu =>
          have : 2 * (u + 1) + 1 = (2 * u + 1) + 2 := by omega
          rw [this, Nat.pow_add, Nat.mul_mod, ihu]
      have hv_eq : v = 2 * (v / 2) + 1 := by omega
      rw [hv_eq, hpow_mod] at h3
      omega
    · omega
  let u := v / 2
  have hv_eq : v = 2 * u := by omega
  have hu1 : 1 ≤ u := by omega
  have hu2 : u < 3 ^ (r - 1) := by
    dsimp [P_r] at hv2
    omega
  have h4u : (4 ^ u) % 3 ^ r = 1 := by
    have : 4 ^ u = 2 ^ (2 * u) := by
      rw [Nat.pow_mul]
    rw [this, ← hv_eq]
    exact h
  have heq : r = (r - 1) + 1 := by omega
  have h4u' : (4 ^ u) % 3 ^ ((r - 1) + 1) = 1 := by
    rw [← heq]
    exact h4u
  have hdvd := (pow4_mod_pow3_eq_one_iff (r - 1) u).mp h4u'
  rcases hdvd with ⟨q, hq⟩
  rcases Nat.eq_zero_or_pos q with rfl | hqp
  · rw [Nat.mul_zero] at hq
    omega
  · have hle : 3 ^ (r - 1) ≤ u := by
      rw [hq]
      exact Nat.le_mul_of_pos_right (3 ^ (r - 1)) hqp
    omega

theorem K_r_mod_prev (r m1 m2 y : Nat) (hr : 1 ≤ r)
    (hm : m1 % 3 ^ (r - 1) = m2 % 3 ^ (r - 1)) :
    K_r r m1 y = K_r r m2 y := by
  have hm_eq : (3 * m1 + 1) % 3 ^ r = (3 * m2 + 1) % 3 ^ r := by
    rw [three_mul_add_one_mod_pow3 hr, three_mul_add_one_mod_pow3 hr, hm]
  dsimp [K_r]
  split
  · rfl
  · apply sumRange_congr
    intro i _
    rw [hm_eq]

/-- Strict positivity of `K_r` on all unit residues `3 ∤ y`. -/
theorem K_r_pos (r m y : Nat) (hr : 1 ≤ r) (hy : y % 3 ≠ 0) : 0 < K_r r m y := by
  have hpow : 3 ^ r = 3 * 3 ^ (r - 1) := pow3_pred_mul hr
  have hdvd3 : 3 ∣ 3 ^ r := pow3_dvd_three hr
  have hsurj := fin_injective_surjective (3 ^ r) (fun z => (z * y) % 3 ^ r)
    (fun z _ => Nat.mod_lt _ (pow3_pos r))
    (fun a b ha hb hEq => by
      have hmod := mod_pow3_mul_cancel hy hEq
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
      exact hmod)
    ((3 * m + 1) % 3 ^ r) (Nat.mod_lt _ (pow3_pos r))
  rcases hsurj with ⟨z, hz_lt, hz_eq⟩
  have hz3 : z % 3 ≠ 0 := by
    intro hz0
    have h1 : (z * y) % 3 = ((z * y) % 3 ^ r) % 3 := (Nat.mod_mod_of_dvd _ hdvd3).symm
    rw [hz_eq, Nat.mod_mod_of_dvd _ hdvd3] at h1
    have hzy0 : (z * y) % 3 = 0 := by
      rw [Nat.mul_mod, hz0, Nat.zero_mul, Nat.zero_mod]
    omega
  let toUnitIdx : Nat → Nat := fun u => 2 * (u / 3) + (u % 3 - 1)
  let φ : Nat → Nat := fun i => toUnitIdx ((2 ^ (i + 1)) % 3 ^ r)
  have hφ_bound : ∀ i, i < P_r r → φ i < P_r r := by
    intro i _
    dsimp [φ, toUnitIdx, P_r]
    let w := (2 ^ (i + 1)) % 3 ^ r
    have hw_lt : w < 3 ^ r := Nat.mod_lt _ (pow3_pos r)
    have hw3 : w % 3 ≠ 0 := by
      change ((2 ^ (i + 1)) % 3 ^ r) % 3 ≠ 0
      rw [Nat.mod_mod_of_dvd (2 ^ (i + 1)) hdvd3]
      exact pow2_mod3_ne_zero (i + 1)
    change 2 * (w / 3) + (w % 3 - 1) < 2 * 3 ^ (r - 1)
    rw [hpow] at hw_lt
    omega
  have hφ_inj : ∀ i j, i < P_r r → j < P_r r → φ i = φ j → i = j := by
    intro i j hi hj hEq
    dsimp [φ, toUnitIdx] at hEq
    let wi := (2 ^ (i + 1)) % 3 ^ r
    let wj := (2 ^ (j + 1)) % 3 ^ r
    have hwi3 : wi % 3 ≠ 0 := by
      change ((2 ^ (i + 1)) % 3 ^ r) % 3 ≠ 0
      rw [Nat.mod_mod_of_dvd (2 ^ (i + 1)) hdvd3]
      exact pow2_mod3_ne_zero (i + 1)
    have hwj3 : wj % 3 ≠ 0 := by
      change ((2 ^ (j + 1)) % 3 ^ r) % 3 ≠ 0
      rw [Nat.mod_mod_of_dvd (2 ^ (j + 1)) hdvd3]
      exact pow2_mod3_ne_zero (j + 1)
    have hweq : wi = wj := by
      change 2 * (wi / 3) + (wi % 3 - 1) = 2 * (wj / 3) + (wj % 3 - 1) at hEq
      omega
    dsimp [wi, wj] at hweq
    by_cases hij : i ≤ j
    · by_cases heq : i = j
      · exact heq
      · have hdiff1 : 1 ≤ j - i := by omega
        have hdiff2 : j - i < P_r r := by omega
        have hj_eq : j + 1 = (i + 1) + (j - i) := by omega
        have hweq' : (2 ^ (i + 1)) % 3 ^ r = (2 ^ (i + 1) * 2 ^ (j - i)) % 3 ^ r := by
          calc
            (2 ^ (i + 1)) % 3 ^ r = (2 ^ (j + 1)) % 3 ^ r := hweq
            _ = (2 ^ ((i + 1) + (j - i))) % 3 ^ r := by rw [hj_eq]
            _ = (2 ^ (i + 1) * 2 ^ (j - i)) % 3 ^ r := by rw [Nat.pow_add]
        have h1 : (1 * 2 ^ (i + 1)) % 3 ^ r = (2 ^ (j - i) * 2 ^ (i + 1)) % 3 ^ r := by
          rw [Nat.one_mul, Nat.mul_comm (2 ^ (j - i)), hweq']
        have hmod := mod_pow3_mul_cancel (pow2_mod3_ne_zero (i + 1)) h1
        have hlt1 : 1 < 3 ^ r := by have := pow3_ge_three hr; omega
        rw [Nat.mod_eq_of_lt hlt1] at hmod
        exact absurd hmod.symm (ord3_pow2 r (j - i) hr hdiff1 hdiff2)
    · have hdiff1 : 1 ≤ i - j := by omega
      have hdiff2 : i - j < P_r r := by omega
      have hi_eq : i + 1 = (j + 1) + (i - j) := by omega
      have hpow_add2 : ∀ a b : Nat, 2 ^ (a + b) = 2 ^ a * 2 ^ b := fun a b => Nat.pow_add 2 a b
      have hweq' : (2 ^ (j + 1) * 2 ^ (i - j)) % 3 ^ r = (2 ^ (j + 1)) % 3 ^ r := by
        calc
          (2 ^ (j + 1) * 2 ^ (i - j)) % 3 ^ r = (2 ^ ((j + 1) + (i - j))) % 3 ^ r := by
            rw [← hpow_add2 (j + 1) (i - j)]
          _ = (2 ^ (i + 1)) % 3 ^ r := by rw [← hi_eq]
          _ = (2 ^ (j + 1)) % 3 ^ r := hweq
      have h1 : (2 ^ (i - j) * 2 ^ (j + 1)) % 3 ^ r = (1 * 2 ^ (j + 1)) % 3 ^ r := by
        rw [Nat.one_mul, Nat.mul_comm (2 ^ (i - j)), hweq']
      have hmod := mod_pow3_mul_cancel (pow2_mod3_ne_zero (j + 1)) h1
      have hlt1 : 1 < 3 ^ r := by have := pow3_ge_three hr; omega
      rw [Nat.mod_eq_of_lt hlt1] at hmod
      exact absurd hmod (ord3_pow2 r (i - j) hr hdiff1 hdiff2)
  have hz_idx_lt : toUnitIdx z < P_r r := by
    dsimp [toUnitIdx, P_r]
    rw [hpow] at hz_lt
    omega
  rcases fin_injective_surjective (P_r r) φ hφ_bound hφ_inj (toUnitIdx z) hz_idx_lt with ⟨i, hi, hφi⟩
  have h2z : (2 ^ (i + 1)) % 3 ^ r = z := by
    dsimp [φ, toUnitIdx] at hφi
    let w := (2 ^ (i + 1)) % 3 ^ r
    have hw3 : w % 3 ≠ 0 := by
      change ((2 ^ (i + 1)) % 3 ^ r) % 3 ≠ 0
      rw [Nat.mod_mod_of_dvd (2 ^ (i + 1)) hdvd3]
      exact pow2_mod3_ne_zero (i + 1)
    change 2 * (w / 3) + (w % 3 - 1) = 2 * (z / 3) + (z % 3 - 1) at hφi
    change w = z
    omega
  have hmatch : (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r := by
    calc
      (2 ^ (i + 1) * y) % 3 ^ r = ((2 ^ (i + 1) % 3 ^ r) * (y % 3 ^ r)) % 3 ^ r :=
        Nat.mul_mod _ _ _
      _ = (z * (y % 3 ^ r)) % 3 ^ r := by rw [h2z]
      _ = ((z % 3 ^ r) * (y % 3 ^ r)) % 3 ^ r := by rw [Nat.mod_eq_of_lt hz_lt]
      _ = (z * y) % 3 ^ r := (Nat.mul_mod z y (3 ^ r)).symm
      _ = (3 * m + 1) % 3 ^ r := hz_eq
  have hterm : 0 < (if (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then 2 ^ (P_r r - (i + 1)) else 0) := by
    simp only [hmatch, ↓reduceIte]
    exact pow2_pos _
  have hle_sum : ∀ n k (f : Nat → Nat), k < n → f k ≤ sumRange n f := by
    intro n k f hk
    induction n with
    | zero => omega
    | succ m ihm =>
      rw [sumRange]
      by_cases hkm : k = m
      · subst hkm; omega
      · have := ihm (by omega)
        omega
  dsimp [K_r]
  simp only [hy, ↓reduceIte]
  have hle := hle_sum (P_r r) i
    (fun j => if (2 ^ (j + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then 2 ^ (P_r r - (j + 1)) else 0) hi
  omega

/-- Row sum of `K_r` equals the common denominator `D_r`. -/
theorem K_r_row_sum (r m : Nat) (hr : 1 ≤ r) :
    sumRange (3 ^ r) (fun y => K_r r m y) = D_r r := by
  have hdvd3 : 3 ∣ 3 ^ r := pow3_dvd_three hr
  have h1 : sumRange (3 ^ r) (fun y => K_r r m y) =
      sumRange (3 ^ r) (fun y => sumRange (P_r r) (fun i =>
        if y % 3 ≠ 0 ∧ (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 ^ (P_r r - (i + 1))
        else 0)) := by
    apply sumRange_congr
    intro y _
    dsimp [K_r]
    by_cases hy0 : y % 3 = 0
    · simp only [hy0, ↓reduceIte]
      symm
      exact sumRange_zero_fun (P_r r)
    · simp only [hy0, ↓reduceIte]
      apply sumRange_congr
      intro i _
      by_cases hcond : (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r
      · simp [hcond]
      · simp [hcond]
  rw [h1, sumRange_swap]
  have h2 : sumRange (P_r r) (fun i => sumRange (3 ^ r) (fun y =>
      if y % 3 ≠ 0 ∧ (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
        2 ^ (P_r r - (i + 1))
      else 0)) = sumRange (P_r r) (fun i => 2 ^ (P_r r - (i + 1))) := by
    apply sumRange_congr
    intro i _
    have hinner : sumRange (3 ^ r) (fun y =>
        if y % 3 ≠ 0 ∧ (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 ^ (P_r r - (i + 1))
        else 0) =
        sumRange (3 ^ r) (fun y =>
          if (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
            2 ^ (P_r r - (i + 1))
          else 0) := by
      apply sumRange_congr
      intro y _
      by_cases hmatch : (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r
      · have hy3 : y % 3 ≠ 0 := by
          intro hy0
          have hmod3 : (2 ^ (i + 1) * y) % 3 = ((2 ^ (i + 1) * y) % 3 ^ r) % 3 :=
            (Nat.mod_mod_of_dvd _ hdvd3).symm
          rw [hmatch, Nat.mod_mod_of_dvd _ hdvd3] at hmod3
          rw [Nat.mul_mod, hy0] at hmod3
          omega
        simp [hy3, hmatch]
      · simp [hmatch]
    rw [hinner]
    apply sumRange_unique_hit (fun y => (2 ^ (i + 1) * y) % 3 ^ r)
      ((3 * m + 1) % 3 ^ r) (2 ^ (P_r r - (i + 1)))
    · intro y _; exact Nat.mod_lt _ (pow3_pos r)
    · intro a b ha hb hEq
      rw [Nat.mul_comm (2 ^ (i + 1)) a, Nat.mul_comm (2 ^ (i + 1)) b] at hEq
      have hmod := mod_pow3_mul_cancel (pow2_mod3_ne_zero (i + 1)) hEq
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
      exact hmod
    · exact Nat.mod_lt _ (pow3_pos r)
  rw [h2, sumRange_pow2_eq]
  rfl

/-- `k`-step matrix kernel `K_r_iter k r m y` depends on `m` only through `m % 3^(r - k)` for `1 ≤ k ≤ r`. -/
theorem K_r_iter_mod (r k m1 m2 y : Nat) (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (hm : m1 % 3 ^ (r - k) = m2 % 3 ^ (r - k)) :
    K_r_iter k r m1 y = K_r_iter k r m2 y := by
  induction k generalizing m1 m2 y with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp only [K_r_iter]
      apply sumRange_congr
      intro z _
      rw [K_r_mod_prev r m1 m2 z (by omega) hm]
    · have hn1 : 1 ≤ n := by omega
      have hnr : n ≤ r := by omega
      simp only [K_r_iter]
      let M := 3 ^ (r - n)
      have hsplit_r : 3 ^ r = 3 ^ n * M := by
        have h := pow3_mul_split (a := r - n) (b := r) (by omega)
        have hsub : r - (r - n) = n := by omega
        rw [hsub] at h
        exact h
      have hrn_ge1 : 1 ≤ r - n := by omega
      have hrn_sub : r - n - 1 = r - (n + 1) := by omega
      have hm_prev : (3 * m1 + 1) % M = (3 * m2 + 1) % M := by
        dsimp [M]
        rw [three_mul_add_one_mod_pow3 hrn_ge1, three_mul_add_one_mod_pow3 hrn_ge1, hrn_sub, hm]
      have hrew1 : sumRange (3 ^ r) (fun z => K_r r m1 z * K_r_iter n r z y) =
          sumRange (3 ^ n) (fun q => sumRange M (fun z0 =>
            K_r r m1 (q * M + z0) * K_r_iter n r z0 y)) := by
        rw [hsplit_r, sumRange_mul_split]
        apply sumRange_congr
        intro q _
        apply sumRange_congr
        intro z0 _
        have hmodz : (q * M + z0) % M = z0 % M := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [ih (q * M + z0) z0 y hn1 hnr hmodz]
      have hrew2 : sumRange (3 ^ r) (fun z => K_r r m2 z * K_r_iter n r z y) =
          sumRange (3 ^ n) (fun q => sumRange M (fun z0 =>
            K_r r m2 (q * M + z0) * K_r_iter n r z0 y)) := by
        rw [hsplit_r, sumRange_mul_split]
        apply sumRange_congr
        intro q _
        apply sumRange_congr
        intro z0 _
        have hmodz : (q * M + z0) % M = z0 % M := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [ih (q * M + z0) z0 y hn1 hnr hmodz]
      rw [hrew1, hrew2, sumRange_swap (3 ^ n) M, sumRange_swap (3 ^ n) M]
      apply sumRange_congr
      intro z0 _
      rw [sumRange_mul_right, sumRange_mul_right]
      congr 1
      have hdvd3M : 3 ∣ M := pow3_dvd_three hrn_ge1
      by_cases hz03 : z0 % 3 = 0
      · have h01 : sumRange (3 ^ n) (fun q => K_r r m1 (q * M + z0)) = 0 := by
          rw [← sumRange_zero_fun (3 ^ n)]
          apply sumRange_congr
          intro q _
          have hq3 : (q * M + z0) % 3 = 0 := by
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd3M, Nat.mul_zero, Nat.zero_mod,
              Nat.zero_add, Nat.mod_mod, hz03]
          simp [K_r, hq3]
        have h02 : sumRange (3 ^ n) (fun q => K_r r m2 (q * M + z0)) = 0 := by
          rw [← sumRange_zero_fun (3 ^ n)]
          apply sumRange_congr
          intro q _
          have hq3 : (q * M + z0) % 3 = 0 := by
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd3M, Nat.mul_zero, Nat.zero_mod,
              Nat.zero_add, Nat.mod_mod, hz03]
          simp [K_r, hq3]
        rw [h01, h02]
      · have hK_eq : ∀ m, sumRange (3 ^ n) (fun q => K_r r m (q * M + z0)) =
            sumRange (P_r r) (fun i =>
              if (2 ^ (i + 1) * z0) % M = (3 * m + 1) % M then 2 ^ (P_r r - (i + 1)) else 0) := by
          intro m
          have h1 : sumRange (3 ^ n) (fun q => K_r r m (q * M + z0)) =
              sumRange (3 ^ n) (fun q => sumRange (P_r r) (fun i =>
                if (2 ^ (i + 1) * (q * M + z0)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
                  2 ^ (P_r r - (i + 1))
                else 0)) := by
            apply sumRange_congr
            intro q _
            have hq3 : (q * M + z0) % 3 ≠ 0 := by
              rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd3M, Nat.mul_zero, Nat.zero_mod,
                Nat.zero_add, Nat.mod_mod]
              exact hz03
            dsimp [K_r]
            simp only [hq3, ↓reduceIte]
          rw [h1, sumRange_swap]
          apply sumRange_congr
          intro i _
          have hdvdM : M ∣ 3 ^ r := ⟨3 ^ n, by rw [hsplit_r, Nat.mul_comm]⟩
          by_cases hMmatch : (2 ^ (i + 1) * z0) % M = (3 * m + 1) % M
          · simp only [hMmatch, ↓reduceIte]
            let rem := (2 ^ (i + 1) * z0) % M
            have hrem_lt : rem < M := Nat.mod_lt _ (pow3_pos (r - n))
            let Q1 := (2 ^ (i + 1) * z0) / M
            let Q2 := (3 * m + 1) / M
            have hdec1 : 2 ^ (i + 1) * z0 = Q1 * M + rem := by
              change 2 ^ (i + 1) * z0 = (2 ^ (i + 1) * z0 / M) * M + (2 ^ (i + 1) * z0) % M
              rw [Nat.mul_comm (2 ^ (i + 1) * z0 / M) M]
              exact (Nat.div_add_mod (2 ^ (i + 1) * z0) M).symm
            have hdec2 : 3 * m + 1 = Q2 * M + rem := by
              have h := (Nat.div_add_mod (3 * m + 1) M).symm
              change 3 * m + 1 = M * Q2 + (3 * m + 1) % M at h
              rw [← hMmatch] at h
              rw [Nat.mul_comm Q2 M]
              exact h
            have h3n_pos : 0 < 3 ^ n := pow3_pos n
            have hcongr_sum : sumRange (3 ^ n) (fun q =>
                if (2 ^ (i + 1) * (q * M + z0)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
                  2 ^ (P_r r - (i + 1))
                else 0) =
                sumRange (3 ^ n) (fun q =>
                  if (2 ^ (i + 1) * q + Q1) % 3 ^ n = Q2 % 3 ^ n then
                    2 ^ (P_r r - (i + 1))
                  else 0) := by
              apply sumRange_congr
              intro q _
              have hexp : 2 ^ (i + 1) * (q * M + z0) =
                  (2 ^ (i + 1) * q + Q1) * M + rem := by
                calc
                  2 ^ (i + 1) * (q * M + z0) = 2 ^ (i + 1) * (q * M) + 2 ^ (i + 1) * z0 :=
                    Nat.mul_add _ _ _
                  _ = (2 ^ (i + 1) * q) * M + (Q1 * M + rem) := by
                    rw [← Nat.mul_assoc, hdec1]
                  _ = (2 ^ (i + 1) * q + Q1) * M + rem := by
                    rw [← Nat.add_assoc, Nat.add_mul]
              rw [hexp, hdec2, hsplit_r, mul_add_mod_mul hrem_lt h3n_pos,
                mul_add_mod_mul hrem_lt h3n_pos]
              by_cases hq_eq : (2 ^ (i + 1) * q + Q1) % 3 ^ n = Q2 % 3 ^ n
              · simp [hq_eq]
              · have hne_full : ((2 ^ (i + 1) * q + Q1) % 3 ^ n) * M + rem ≠
                    (Q2 % 3 ^ n) * M + rem := by
                  intro heq
                  have hM0 : 0 < M := pow3_pos (r - n)
                  have heq1 : ((2 ^ (i + 1) * q + Q1) % 3 ^ n) * M = (Q2 % 3 ^ n) * M := by omega
                  exact hq_eq (Nat.eq_of_mul_eq_mul_right hM0 heq1)
                have hne_mul : ((2 ^ (i + 1) * q + Q1) % 3 ^ n) * M ≠ (Q2 % 3 ^ n) * M := by
                  intro hmul_eq
                  apply hne_full
                  rw [hmul_eq]
                simp [hq_eq, hne_mul]
            rw [hcongr_sum]
            apply sumRange_unique_hit (fun q => (2 ^ (i + 1) * q + Q1) % 3 ^ n)
              (Q2 % 3 ^ n) (2 ^ (P_r r - (i + 1)))
            · intro q _; exact Nat.mod_lt _ h3n_pos
            · intro a b ha hb hEq
              have hlt_a : (2 ^ (i + 1) * a) % 3 ^ n < 3 ^ n := Nat.mod_lt _ h3n_pos
              have hlt_b : (2 ^ (i + 1) * b) % 3 ^ n < 3 ^ n := Nat.mod_lt _ h3n_pos
              have hmod_cancel : (2 ^ (i + 1) * a) % 3 ^ n = (2 ^ (i + 1) * b) % 3 ^ n := by
                have hpow_n := pow3_pos n
                have ha1 : (2 ^ (i + 1) * a + Q1) % 3 ^ n =
                    ((2 ^ (i + 1) * a) % 3 ^ n + Q1 % 3 ^ n) % 3 ^ n := Nat.add_mod _ _ _
                have hb1 : (2 ^ (i + 1) * b + Q1) % 3 ^ n =
                    ((2 ^ (i + 1) * b) % 3 ^ n + Q1 % 3 ^ n) % 3 ^ n := Nat.add_mod _ _ _
                rw [ha1, hb1] at hEq
                have hc : ∀ x y z m : Nat, 0 < m → x < m → y < m →
                    (x + z) % m = (y + z) % m → x = y := by
                  intro x y z m hm hx hy hxz
                  have hz_lt : z % m < m := Nat.mod_lt z hm
                  have hx' : (x + z) % m = (x + z % m) % m := by
                    rw [Nat.add_mod, Nat.mod_eq_of_lt hx]
                  have hy' : (y + z) % m = (y + z % m) % m := by
                    rw [Nat.add_mod, Nat.mod_eq_of_lt hy]
                  rw [hx', hy'] at hxz
                  have hmod_ge : ∀ w, w < 2 * m → m ≤ w → w % m = w - m := by
                    intro w hw hmw
                    have hwm : w - m < m := by omega
                    have hsub : w = (w - m) + 1 * m := by omega
                    have h1 : ((w - m) + 1 * m) % m = (w - m) % m :=
                      Nat.add_mul_mod_self_right (w - m) 1 m
                    have h2 : w % m = (w - m) % m := by
                      calc
                        w % m = ((w - m) + 1 * m) % m := by rw [← hsub]
                        _ = (w - m) % m := h1
                    rw [h2, Nat.mod_eq_of_lt hwm]
                  have hx_2m : x + z % m < 2 * m := by omega
                  have hy_2m : y + z % m < 2 * m := by omega
                  by_cases h1 : x + z % m < m
                  · by_cases h2 : y + z % m < m
                    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hxz; omega
                    · rw [Nat.mod_eq_of_lt h1, hmod_ge _ hy_2m (by omega)] at hxz; omega
                  · by_cases h2 : y + z % m < m
                    · rw [hmod_ge _ hx_2m (by omega), Nat.mod_eq_of_lt h2] at hxz; omega
                    · rw [hmod_ge _ hx_2m (by omega), hmod_ge _ hy_2m (by omega)] at hxz
                      omega
                exact hc _ _ (Q1 % 3 ^ n) (3 ^ n) hpow_n hlt_a hlt_b hEq
              rw [Nat.mul_comm (2 ^ (i + 1)) a, Nat.mul_comm (2 ^ (i + 1)) b] at hmod_cancel
              have hfin := mod_pow3_mul_cancel (pow2_mod3_ne_zero (i + 1)) hmod_cancel
              rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hfin
              exact hfin
            · exact Nat.mod_lt _ h3n_pos
          · simp only [hMmatch, ↓reduceIte]
            symm
            calc
              0 = sumRange (3 ^ n) (fun _ => 0) := (sumRange_zero_fun (3 ^ n)).symm
              _ = sumRange (3 ^ n) (fun q =>
                    if (2 ^ (i + 1) * (q * M + z0)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
                      2 ^ (P_r r - (i + 1))
                    else 0) := by
                  apply sumRange_congr
                  intro q _
                  have hne : (2 ^ (i + 1) * (q * M + z0)) % 3 ^ r ≠ (3 * m + 1) % 3 ^ r := by
                    intro heq
                    have h1 := congrArg (fun x => x % M) heq
                    rw [Nat.mod_mod_of_dvd _ hdvdM, Nat.mod_mod_of_dvd _ hdvdM] at h1
                    have hq0 : (2 ^ (i + 1) * (q * M + z0)) % M = (2 ^ (i + 1) * z0) % M := by
                      have hadd : 2 ^ (i + 1) * (q * M + z0) = (2 ^ (i + 1) * q) * M + 2 ^ (i + 1) * z0 := by
                        rw [Nat.mul_add, ← Nat.mul_assoc]
                      rw [hadd, Nat.add_comm, Nat.add_mul_mod_self_right]
                    rw [hq0] at h1
                    exact hMmatch h1
                  simp only [hne, ↓reduceIte]
        rw [hK_eq m1, hK_eq m2]
        apply sumRange_congr
        intro i _
        rw [hm_prev]

/-- `r`-step nilpotency in cleared-denominator form: `K_r^r(m1, y) = K_r^r(m2, y)` for all `m1, m2, y`. -/
theorem K_r_nilpotent (r m1 m2 y : Nat) (hr : 1 ≤ r) :
    K_r_iter r r m1 y = K_r_iter r r m2 y := by
  apply K_r_iter_mod r r m1 m2 y hr (Nat.le_refl r)
  rw [Nat.sub_self, Nat.pow_zero, Nat.mod_one, Nat.mod_one]

private theorem K_r_iter_succ_right (k r m y : Nat) (hm : m < 3 ^ r) (hy : y < 3 ^ r) :
    K_r_iter (k + 1) r m y = sumRange (3 ^ r) (fun z => K_r_iter k r m z * K_r r z y) := by
  induction k generalizing m y with
  | zero =>
    simp only [K_r_iter]
    have hl : sumRange (3 ^ r) (fun z => K_r r m z * (if z % 3 ^ r = y % 3 ^ r then 1 else 0)) =
        K_r r m y := by
      have hcongr : sumRange (3 ^ r) (fun z => K_r r m z * (if z % 3 ^ r = y % 3 ^ r then 1 else 0)) =
          sumRange (3 ^ r) (fun z => if z = y then K_r r m y else 0) := by
        apply sumRange_congr
        intro z hz
        rw [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hy]
        by_cases hzy : z = y
        · subst hzy; simp
        · simp [hzy]
      rw [hcongr, sumRange_single hy]
    have hr_sum : sumRange (3 ^ r) (fun z => (if m % 3 ^ r = z % 3 ^ r then 1 else 0) * K_r r z y) =
        K_r r m y := by
      have hcongr : sumRange (3 ^ r) (fun z => (if m % 3 ^ r = z % 3 ^ r then 1 else 0) * K_r r z y) =
          sumRange (3 ^ r) (fun z => if z = m then K_r r m y else 0) := by
        apply sumRange_congr
        intro z hz
        rw [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hm]
        by_cases hzm : z = m
        · subst hzm; simp
        · have hne : m ≠ z := fun h => hzm h.symm
          simp [hzm, hne]
      rw [hcongr, sumRange_single hm]
    rw [hl, hr_sum]
  | succ n ih =>
    simp only [K_r_iter]
    have h1 : sumRange (3 ^ r) (fun z => K_r r m z *
        sumRange (3 ^ r) (fun z_1 => K_r r z z_1 * K_r_iter n r z_1 y)) =
        sumRange (3 ^ r) (fun z => K_r r m z *
          sumRange (3 ^ r) (fun u => K_r_iter n r z u * K_r r u y)) := by
      apply sumRange_congr
      intro z hz
      congr 1
      exact ih z y hz hy
    have h2 : sumRange (3 ^ r) (fun z => K_r r m z *
          sumRange (3 ^ r) (fun u => K_r_iter n r z u * K_r r u y)) =
        sumRange (3 ^ r) (fun z => sumRange (3 ^ r) (fun u =>
          (K_r r m z * K_r_iter n r z u) * K_r r u y)) := by
      apply sumRange_congr
      intro z _
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro u _
      rw [Nat.mul_assoc]
    rw [h1, h2, sumRange_swap]
    apply sumRange_congr
    intro u _
    rw [sumRange_mul_right]

theorem K_r_iter_row_sum (r k m : Nat) (hr : 1 ≤ r) :
    sumRange (3 ^ r) (fun y => K_r_iter k r m y) = (D_r r) ^ k := by
  induction k generalizing m with
  | zero =>
    simp only [K_r_iter, Nat.pow_zero]
    have hcongr : sumRange (3 ^ r) (fun y => if m % 3 ^ r = y % 3 ^ r then 1 else 0) =
        sumRange (3 ^ r) (fun y => if y = m % 3 ^ r then 1 else 0) := by
      apply sumRange_congr
      intro y hy
      rw [Nat.mod_eq_of_lt hy]
      by_cases hy_eq : y = m % 3 ^ r
      · subst hy_eq; simp
      · have hne : m % 3 ^ r ≠ y := fun h => hy_eq h.symm
        simp [hy_eq, hne]
    rw [hcongr]
    exact sumRange_unique_hit (fun y => y) (m % 3 ^ r) 1
      (fun i hi => hi) (fun _ _ _ _ h => h) (Nat.mod_lt _ (pow3_pos r))
  | succ n ih =>
    simp only [K_r_iter, Nat.pow_succ]
    rw [sumRange_swap]
    have h1 : sumRange (3 ^ r) (fun z => sumRange (3 ^ r) (fun y => K_r r m z * K_r_iter n r z y)) =
        sumRange (3 ^ r) (fun z => K_r r m z * (D_r r) ^ n) := by
      apply sumRange_congr
      intro z _
      rw [sumRange_mul_left, ih z]
    rw [h1, sumRange_mul_right, K_r_row_sum r m hr, Nat.mul_comm]

/-- The `r`-step column `y ↦ K_r^r(0, y)` is an exact stationary vector for `K_r`. -/
theorem K_r_nilpotent_stationary (r : Nat) (hr : 1 ≤ r) :
    IsStationary r (fun y => K_r_iter r r 0 y) := by
  intro y hy
  have h0lt : 0 < 3 ^ r := pow3_pos r
  have h1 : sumRange (3 ^ r) (fun m => K_r_iter r r 0 m * K_r r m y) = K_r_iter (r + 1) r 0 y :=
    (K_r_iter_succ_right r r 0 y h0lt hy).symm
  rw [h1]
  simp only [K_r_iter]
  have hcongr : sumRange (3 ^ r) (fun z => K_r r 0 z * K_r_iter r r z y) =
      sumRange (3 ^ r) (fun z => K_r r 0 z * K_r_iter r r 0 y) := by
    apply sumRange_congr
    intro z _
    rw [K_r_nilpotent r z 0 y hr]
  rw [hcongr, sumRange_mul_right, K_r_row_sum r 0 hr]

/-- Any stationary `w` satisfies `(D_r)^r * w(y) = (∑ w) * K_r^r(0, y)` (uniqueness up to scale). -/
theorem K_r_stationary_unique (r : Nat) (w : Nat → Nat) (hr : 1 ≤ r) (hw : IsStationary r w) :
    ∀ y, y < 3 ^ r → (D_r r) ^ r * w y = sumRange (3 ^ r) w * K_r_iter r r 0 y := by
  have hstep : ∀ k, ∀ y, y < 3 ^ r →
      (D_r r) ^ k * w y = sumRange (3 ^ r) (fun m => w m * K_r_iter k r m y) := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simp only [Nat.pow_zero, Nat.one_mul, K_r_iter]
      have hcongr : sumRange (3 ^ r) (fun m => w m * (if m % 3 ^ r = y % 3 ^ r then 1 else 0)) =
          sumRange (3 ^ r) (fun m => if m = y then w y else 0) := by
        apply sumRange_congr
        intro m hm
        rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hy]
        by_cases hmy : m = y
        · subst hmy; simp
        · simp [hmy]
      rw [hcongr, sumRange_single hy]
    | succ n ih =>
      intro y hy
      rw [Nat.pow_succ, Nat.mul_assoc, hw y hy, ← sumRange_mul_left]
      have h1 : sumRange (3 ^ r) (fun z => (D_r r) ^ n * (w z * K_r r z y)) =
          sumRange (3 ^ r) (fun z => ((D_r r) ^ n * w z) * K_r r z y) := by
        apply sumRange_congr
        intro z _
        rw [Nat.mul_assoc]
      rw [h1]
      have h2 : sumRange (3 ^ r) (fun z => ((D_r r) ^ n * w z) * K_r r z y) =
          sumRange (3 ^ r) (fun z => sumRange (3 ^ r) (fun m => w m * K_r_iter n r m z) * K_r r z y) := by
        apply sumRange_congr
        intro z hz
        rw [ih z hz]
      rw [h2]
      have h3 : sumRange (3 ^ r) (fun z => sumRange (3 ^ r) (fun m => w m * K_r_iter n r m z) * K_r r z y) =
          sumRange (3 ^ r) (fun z => sumRange (3 ^ r) (fun m => w m * (K_r_iter n r m z * K_r r z y))) := by
        apply sumRange_congr
        intro z _
        rw [← sumRange_mul_right]
        apply sumRange_congr
        intro m _
        rw [Nat.mul_assoc]
      rw [h3, sumRange_swap]
      apply sumRange_congr
      intro m hm
      rw [sumRange_mul_left, ← K_r_iter_succ_right n r m y hm hy]
  intro y hy
  rw [hstep r y hy]
  have hcongr : sumRange (3 ^ r) (fun m => w m * K_r_iter r r m y) =
      sumRange (3 ^ r) (fun m => w m * K_r_iter r r 0 y) := by
    apply sumRange_congr
    intro m _
    rw [K_r_nilpotent r m 0 y hr]
  rw [hcongr, sumRange_mul_right]

/-! ### Stationary Law Consequences (`w_dead_leaf`, `w_mul2_eq`, `w_spine_step`, `L^2`, `-1`) -/

theorem w_dead_leaf (r : Nat) (w : Nat → Nat) (_hr : 1 ≤ r) (hw : IsStationary r w)
    {y : Nat} (hy : y < 3 ^ r) (hy3 : y % 3 = 0) : w y = 0 := by
  have h := hw y hy
  have h0 : sumRange (3 ^ r) (fun m => w m * K_r r m y) = 0 := by
    rw [← sumRange_zero_fun (3 ^ r)]
    apply sumRange_congr
    intro m _
    simp [K_r, hy3]
  rw [h0] at h
  have hDr : 0 < D_r r := D_r_pos r
  rcases Nat.mul_eq_zero.mp h with hD0 | hw0
  · omega
  · exact hw0

theorem K_r_mul2_eq (r m y : Nat) (hr : 1 ≤ r) (hy : y % 3 = 1) :
    K_r r m ((2 * y) % 3 ^ r) = 2 * K_r r m y := by
  have hdvd3 : 3 ∣ 3 ^ r := pow3_dvd_three hr
  have h2y3 : ((2 * y) % 3 ^ r) % 3 = 2 := by
    rw [Nat.mod_mod_of_dvd _ hdvd3]
    omega
  have h2yne0 : ((2 * y) % 3 ^ r) % 3 ≠ 0 := by omega
  have hyne0 : y % 3 ≠ 0 := by omega
  dsimp [K_r]
  simp only [h2yne0, hyne0, ↓reduceIte]
  have hp2 : 2 ≤ P_r r := P_r_ge_two r
  have hp_split : P_r r = (P_r r - 1) + 1 := by omega
  have h_even_pow : ∀ t, (2 ^ (2 * t)) % 3 = 1 := by
    intro t
    induction t with
    | zero => decide
    | succ u ihu =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ihu]
  have hPr_mod3 : (2 ^ (P_r r)) % 3 = 1 := by
    dsimp [P_r]
    exact h_even_pow (3 ^ (r - 1))
  have h_lhs : sumRange (P_r r) (fun i =>
      if (2 ^ (i + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
        2 ^ (P_r r - (i + 1))
      else 0) =
      sumRange (P_r r - 1) (fun i =>
        if (2 ^ (i + 2) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 * 2 ^ (P_r r - (i + 2))
        else 0) := by
    have hsplit_sum : sumRange (P_r r) (fun i =>
        if (2 ^ (i + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 ^ (P_r r - (i + 1))
        else 0) =
        sumRange (P_r r - 1) (fun i =>
          if (2 ^ (i + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
            2 ^ (P_r r - (i + 1))
          else 0) +
          (if (2 ^ (P_r r - 1 + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
            2 ^ (P_r r - (P_r r - 1 + 1))
          else 0) :=
      sumRange_split_last (P_r_pos r) _
    rw [hsplit_sum]
    have hlast : (if (2 ^ (P_r r - 1 + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
        2 ^ (P_r r - (P_r r - 1 + 1)) else 0) = 0 := by
      have hne : (2 ^ (P_r r - 1 + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r ≠ (3 * m + 1) % 3 ^ r := by
        intro heq
        have hmod3 := congrArg (fun x => x % 3) heq
        rw [Nat.mod_mod_of_dvd _ hdvd3, Nat.mod_mod_of_dvd _ hdvd3] at hmod3
        have hPr_eq : P_r r - 1 + 1 = P_r r := by omega
        rw [hPr_eq, Nat.mul_mod (2 ^ P_r r) ((2 * y) % 3 ^ r) 3, hPr_mod3, h2y3] at hmod3
        omega
      simp only [hne, ↓reduceIte]
    rw [hlast, Nat.add_zero]
    apply sumRange_congr
    intro i hi
    have hcond : (2 ^ (i + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r = (2 ^ (i + 2) * y) % 3 ^ r := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hassoc : 2 ^ (i + 1) * (2 * y) = 2 ^ (i + 2) * y := by
        rw [Nat.pow_succ 2 (i + 1), Nat.mul_assoc (2 ^ (i + 1)) 2 y]
      rw [hassoc]
    have hexp : 2 ^ (P_r r - (i + 1)) = 2 * 2 ^ (P_r r - (i + 2)) := by
      have h1 : P_r r - (i + 1) = (P_r r - (i + 2)) + 1 := by omega
      have hp1 : 2 ^ (P_r r - (i + 1)) = 2 ^ ((P_r r - (i + 2)) + 1) :=
        congrArg (fun t => 2 ^ t) h1
      rw [hp1, Nat.pow_succ]
      omega
    rw [hcond, hexp]
  have h_rhs : 2 * sumRange (P_r r) (fun i =>
      if (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
        2 ^ (P_r r - (i + 1))
      else 0) =
      sumRange (P_r r - 1) (fun i =>
        if (2 ^ (i + 2) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 * 2 ^ (P_r r - (i + 2))
        else 0) := by
    have hsplit_front : sumRange (P_r r) (fun i =>
        if (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 ^ (P_r r - (i + 1))
        else 0) =
        (if (2 ^ (0 + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 ^ (P_r r - (0 + 1))
        else 0) +
        sumRange (P_r r - 1) (fun i =>
          if (2 ^ (i + 2) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
            2 ^ (P_r r - (i + 2))
          else 0) :=
      sumRange_split_first (P_r_pos r) _
    rw [hsplit_front]
    have hfirst : (if (2 ^ (0 + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
        2 ^ (P_r r - (0 + 1)) else 0) = 0 := by
      have hne : (2 ^ (0 + 1) * y) % 3 ^ r ≠ (3 * m + 1) % 3 ^ r := by
        intro heq
        have hmod3 := congrArg (fun x => x % 3) heq
        rw [Nat.mod_mod_of_dvd _ hdvd3, Nat.mod_mod_of_dvd _ hdvd3] at hmod3
        rw [Nat.mul_mod, hy] at hmod3
        omega
      simp only [hne, ↓reduceIte]
    rw [hfirst, Nat.zero_add, ← sumRange_mul_left]
    apply sumRange_congr
    intro i _
    by_cases hc : (2 ^ (i + 2) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r
    · simp [hc]
    · simp [hc]
  rw [h_lhs, h_rhs]

theorem w_mul2_eq (r : Nat) (w : Nat → Nat) (hr : 1 ≤ r) (hw : IsStationary r w)
    {y : Nat} (hy : y < 3 ^ r) (hy1 : y % 3 = 1) :
    w ((2 * y) % 3 ^ r) = 2 * w y := by
  have h2lt : (2 * y) % 3 ^ r < 3 ^ r := Nat.mod_lt _ (pow3_pos r)
  have h1 := hw ((2 * y) % 3 ^ r) h2lt
  have h2 := hw y hy
  have hsum : sumRange (3 ^ r) (fun m => w m * K_r r m ((2 * y) % 3 ^ r)) =
      2 * sumRange (3 ^ r) (fun m => w m * K_r r m y) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro m _
    rw [K_r_mul2_eq r m y hr hy1, ← Nat.mul_assoc, Nat.mul_comm (w m) 2, Nat.mul_assoc]
  rw [hsum, ← h2] at h1
  have hmul : D_r r * w ((2 * y) % 3 ^ r) = D_r r * (2 * w y) := by
    rw [h1, Nat.mul_comm 2 (D_r r * w y), Nat.mul_assoc, Nat.mul_comm (w y) 2]
  exact Nat.eq_of_mul_eq_mul_left (D_r_pos r) hmul

theorem K_r_spine_step_mod2 (r m y : Nat) (hr : 1 ≤ r) (hy2 : y % 3 = 2) :
    2 * K_r r m y =
      (if m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1) then D_r r else 0) +
        K_r r m ((2 * y) % 3 ^ r) := by
  have hdvd3 : 3 ∣ 3 ^ r := pow3_dvd_three hr
  have h2y3 : ((2 * y) % 3 ^ r) % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd _ hdvd3]
    omega
  have h2yne0 : ((2 * y) % 3 ^ r) % 3 ≠ 0 := by omega
  have hyne0 : y % 3 ≠ 0 := by omega
  have hmatch_iff : (2 * y) % 3 ^ r = (3 * m + 1) % 3 ^ r ↔
      m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1) := by
    have ha := c0_affine y
    simp [hy2] at ha
    rw [← ha, three_mul_add_one_mod_pow3 hr, three_mul_add_one_mod_pow3 hr]
    constructor
    · intro h; omega
    · intro h; rw [h]
  dsimp [K_r]
  simp only [hyne0, h2yne0, ↓reduceIte]
  have hp2 : 2 ≤ P_r r := P_r_ge_two r
  have hp_split : P_r r = (P_r r - 1) + 1 := by omega
  have h_lhs : 2 * sumRange (P_r r) (fun i =>
      if (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
        2 ^ (P_r r - (i + 1))
      else 0) =
      (if m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1) then D_r r + 1 else 0) +
        sumRange (P_r r - 1) (fun i =>
          if (2 ^ (i + 2) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
            2 * 2 ^ (P_r r - (i + 2))
          else 0) := by
    have hfront_split : sumRange (P_r r) (fun i =>
        if (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 ^ (P_r r - (i + 1))
        else 0) =
        (if (2 ^ (0 + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 ^ (P_r r - (0 + 1))
        else 0) +
        sumRange (P_r r - 1) (fun i =>
          if (2 ^ (i + 2) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
            2 ^ (P_r r - (i + 2))
          else 0) := by
      have hf := sumRange_succ_front (P_r r - 1) (fun i =>
        if (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 ^ (P_r r - (i + 1))
        else 0)
      rw [← hp_split] at hf
      exact hf
    rw [hfront_split, Nat.mul_add, ← sumRange_mul_left]
    have hfront : 2 * (if (2 ^ (0 + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
        2 ^ (P_r r - (0 + 1)) else 0) =
        if m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1) then D_r r + 1 else 0 := by
      have hexp : 2 * 2 ^ (P_r r - 1) = D_r r + 1 := by
        dsimp [D_r]
        have h1 : P_r r = (P_r r - 1) + 1 := by omega
        have h2p : 1 ≤ 2 ^ (P_r r) := pow2_pos _
        calc
          2 * 2 ^ (P_r r - 1) = 2 ^ (P_r r - 1) * 2 := Nat.mul_comm _ _
          _ = 2 ^ ((P_r r - 1) + 1) := (Nat.pow_succ _ _).symm
          _ = 2 ^ (P_r r) := by rw [← h1]
          _ = 2 ^ (P_r r) - 1 + 1 := by omega
      simp only [Nat.zero_add, Nat.pow_one]
      by_cases hm_c : m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1)
      · have hm_y := hmatch_iff.mpr hm_c
        simp [hm_y, hm_c, hexp]
      · have hne : (2 * y) % 3 ^ r ≠ (3 * m + 1) % 3 ^ r := fun h => hm_c (hmatch_iff.mp h)
        simp [hne, hm_c]
    rw [hfront]
    congr 1
    apply sumRange_congr
    intro i _
    by_cases hc : (2 ^ (i + 2) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r
    · simp [hc]
    · simp [hc]
  have h_rhs : sumRange (P_r r) (fun i =>
      if (2 ^ (i + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
        2 ^ (P_r r - (i + 1))
      else 0) =
      sumRange (P_r r - 1) (fun i =>
        if (2 ^ (i + 2) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 * 2 ^ (P_r r - (i + 2))
        else 0) +
        (if m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1) then 1 else 0) := by
    have hback_split : sumRange (P_r r) (fun i =>
        if (2 ^ (i + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 ^ (P_r r - (i + 1))
        else 0) =
        sumRange (P_r r - 1) (fun i =>
          if (2 ^ (i + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
            2 ^ (P_r r - (i + 1))
          else 0) +
        (if (2 ^ (P_r r - 1 + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 ^ (P_r r - (P_r r - 1 + 1))
        else 0) :=
      sumRange_split_last (P_r_pos r) _
    rw [hback_split]
    have hfront : sumRange (P_r r - 1) (fun i =>
        if (2 ^ (i + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
          2 ^ (P_r r - (i + 1))
        else 0) =
        sumRange (P_r r - 1) (fun i =>
          if (2 ^ (i + 2) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
            2 * 2 ^ (P_r r - (i + 2))
          else 0) := by
      apply sumRange_congr
      intro i hi
      have hcond : (2 ^ (i + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r = (2 ^ (i + 2) * y) % 3 ^ r := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hassoc : 2 ^ (i + 1) * (2 * y) = 2 ^ (i + 2) * y := by
          rw [Nat.pow_succ 2 (i + 1), Nat.mul_assoc (2 ^ (i + 1)) 2 y]
        rw [hassoc]
      have hexp : 2 ^ (P_r r - (i + 1)) = 2 * 2 ^ (P_r r - (i + 2)) := by
        have h1 : P_r r - (i + 1) = (P_r r - (i + 2)) + 1 := by omega
        have hp1 : 2 ^ (P_r r - (i + 1)) = 2 ^ ((P_r r - (i + 2)) + 1) :=
          congrArg (fun t => 2 ^ t) h1
        rw [hp1, Nat.pow_succ]
        omega
      rw [hcond, hexp]
    have hback : (if (2 ^ (P_r r - 1 + 1) * ((2 * y) % 3 ^ r)) % 3 ^ r = (3 * m + 1) % 3 ^ r then
        2 ^ (P_r r - (P_r r - 1 + 1)) else 0) =
        if m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1) then 1 else 0 := by
      have hPr_eq : P_r r - 1 + 1 = P_r r := by omega
      have hcond : (2 ^ P_r r * ((2 * y) % 3 ^ r)) % 3 ^ r = (2 * y) % 3 ^ r := by
        rw [Nat.mul_mod, pow2_P_r_mod r hr, Nat.one_mul, Nat.mod_mod, Nat.mod_mod]
      rw [hPr_eq, Nat.sub_self, Nat.pow_zero, hcond]
      by_cases hm_c : m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1)
      · simp [hmatch_iff.mpr hm_c, hm_c]
      · have hne : (2 * y) % 3 ^ r ≠ (3 * m + 1) % 3 ^ r := fun h => hm_c (hmatch_iff.mp h)
        simp [hne, hm_c]
    rw [hfront, hback]
  rw [h_lhs, h_rhs]
  by_cases hm_c : m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1)
  · simp [hm_c]; omega
  · simp [hm_c]

private theorem sumRange_pow3_split_marginal (r : Nat) (hr : 1 ≤ r) (w : Nat → Nat)
    (m0 : Nat) (hm0 : m0 < 3 ^ (r - 1)) :
    sumRange (3 ^ r) (fun m => if m % 3 ^ (r - 1) = m0 then w m else 0) = marginal w r m0 := by
  have hpow : 3 ^ r = 3 * 3 ^ (r - 1) := pow3_pred_mul hr
  rw [hpow, sumRange_mul_split 3 (3 ^ (r - 1))]
  have h3 : sumRange 3 (fun a => sumRange (3 ^ (r - 1)) (fun b =>
      if (a * 3 ^ (r - 1) + b) % 3 ^ (r - 1) = m0 then w (a * 3 ^ (r - 1) + b) else 0)) =
      sumRange 3 (fun a => w (m0 + a * 3 ^ (r - 1))) := by
    apply sumRange_congr
    intro a _
    have hcongr : sumRange (3 ^ (r - 1)) (fun b =>
        if (a * 3 ^ (r - 1) + b) % 3 ^ (r - 1) = m0 then w (a * 3 ^ (r - 1) + b) else 0) =
        sumRange (3 ^ (r - 1)) (fun b => if b = m0 then w (m0 + a * 3 ^ (r - 1)) else 0) := by
      apply sumRange_congr
      intro b hb
      rw [Nat.add_comm (a * 3 ^ (r - 1)) b, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
      by_cases hbm : b = m0
      · subst hbm; simp
      · simp [hbm]
    rw [hcongr, sumRange_single hm0]
  rw [h3]
  simp only [sumRange, Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
  rfl

theorem w_spine_step_mod2 (r : Nat) (w : Nat → Nat) (hr : 1 ≤ r) (hw : IsStationary r w)
    {y : Nat} (hy : y < 3 ^ r) (hy2 : y % 3 = 2) :
    2 * w y = marginal w r (c0 y % 3 ^ (r - 1)) + w ((2 * y) % 3 ^ r) := by
  have h2lt : (2 * y) % 3 ^ r < 3 ^ r := Nat.mod_lt _ (pow3_pos r)
  have h1 := hw y hy
  have h2 := hw ((2 * y) % 3 ^ r) h2lt
  have hDr : 0 < D_r r := D_r_pos r
  have hm0 : c0 y % 3 ^ (r - 1) < 3 ^ (r - 1) := Nat.mod_lt _ (pow3_pos (r - 1))
  have hsum : sumRange (3 ^ r) (fun m => w m * (2 * K_r r m y)) =
      D_r r * marginal w r (c0 y % 3 ^ (r - 1)) +
        sumRange (3 ^ r) (fun m => w m * K_r r m ((2 * y) % 3 ^ r)) := by
    have hcongr : sumRange (3 ^ r) (fun m => w m * (2 * K_r r m y)) =
        sumRange (3 ^ r) (fun m =>
          (if m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1) then D_r r * w m else 0) +
            w m * K_r r m ((2 * y) % 3 ^ r)) := by
      apply sumRange_congr
      intro m _
      rw [K_r_spine_step_mod2 r m y hr hy2, Nat.mul_add]
      by_cases hm : m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1)
      · simp [hm, Nat.mul_comm]
      · simp [hm]
    rw [hcongr, sumRange_add_fun]
    congr 1
    have hsplit_m : sumRange (3 ^ r) (fun m =>
        if m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1) then D_r r * w m else 0) =
        D_r r * sumRange (3 ^ r) (fun m =>
          if m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1) then w m else 0) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro m _
      by_cases hm : m % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1) <;> simp [hm]
    rw [hsplit_m, sumRange_pow3_split_marginal r hr w (c0 y % 3 ^ (r - 1)) hm0]
  have hl : D_r r * (2 * w y) = sumRange (3 ^ r) (fun m => w m * (2 * K_r r m y)) := by
    have hmul : D_r r * (2 * w y) = 2 * (D_r r * w y) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (D_r r) 2, Nat.mul_assoc]
    rw [hmul, h1, ← sumRange_mul_left]
    apply sumRange_congr
    intro m _
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (w m), Nat.mul_assoc]
  rw [← hl, ← h2, ← Nat.mul_add] at hsum
  exact Nat.eq_of_mul_eq_mul_left hDr hsum

theorem w_spine_step (r : Nat) (w : Nat → Nat) (hr : 1 ≤ r) (hw : IsStationary r w)
    {y : Nat} (hy : y < 3 ^ r) (hy1 : y % 3 = 1) :
    4 * w y = marginal w r (c0 y % 3 ^ (r - 1)) + w ((4 * y) % 3 ^ r) := by
  have hdvd3 : 3 ∣ 3 ^ r := pow3_dvd_three hr
  let z := (2 * y) % 3 ^ r
  have hz_lt : z < 3 ^ r := Nat.mod_lt _ (pow3_pos r)
  have hz2 : z % 3 = 2 := by
    dsimp [z]
    rw [Nat.mod_mod_of_dvd _ hdvd3]
    omega
  have hwz := w_mul2_eq r w hr hw hy hy1
  have hstep := w_spine_step_mod2 r w hr hw hz_lt hz2
  have h4z : (2 * z) % 3 ^ r = (4 * y) % 3 ^ r := by
    dsimp [z]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
  have hc0z : c0 z % 3 ^ (r - 1) = c0 y % 3 ^ (r - 1) := by
    dsimp [z]
    have hlift := c0_mul2_mod_eq (r - 1) y hy1
    have hr_eq : r - 1 + 1 = r := by omega
    rw [hr_eq] at hlift
    exact hlift
  rw [hwz, h4z, hc0z] at hstep
  omega

/-- Coset identity: `∑_{y < 3^r} w(y)^2 = 5 * ∑_{k < 3^(r-1)} w(4^k mod 3^r)^2`. -/
theorem w_l2_coset_sum (r : Nat) (w : Nat → Nat) (hr : 1 ≤ r) (hw : IsStationary r w) :
    sumRange (3 ^ r) (fun y => (w y) ^ 2) =
      5 * sumRange (3 ^ (r - 1)) (fun k => (w ((4 ^ k) % 3 ^ r)) ^ 2) := by
  let N := 3 ^ (r - 1)
  have hpow : 3 ^ r = N * 3 := by
    rw [pow3_pred_mul hr, Nat.mul_comm]
  have hsplit : sumRange (3 ^ r) (fun y => (w y) ^ 2) =
      sumRange N (fun q => (w (3 * q + 1)) ^ 2) + sumRange N (fun q => (w (3 * q + 2)) ^ 2) := by
    rw [hpow, sumRange_mul_split N 3 (fun y => (w y) ^ 2)]
    have hinner : sumRange N (fun a => sumRange 3 (fun b => (w (a * 3 + b)) ^ 2)) =
        sumRange N (fun a => (w (3 * a + 1)) ^ 2 + (w (3 * a + 2)) ^ 2) := by
      apply sumRange_congr
      intro a ha
      simp only [sumRange, Nat.add_zero, Nat.zero_add]
      have ha3 : 3 * a < 3 ^ r := by rw [hpow]; omega
      have h0 : w (a * 3) = 0 := by
        rw [Nat.mul_comm a 3]
        exact w_dead_leaf r w hr hw ha3 (by omega)
      rw [h0]
      have hmul : a * 3 = 3 * a := Nat.mul_comm a 3
      rw [hmul]
      simp
    rw [hinner, sumRange_add_fun]
  let φ : Nat → Nat := fun q => ((2 * (3 * q + 1)) % 3 ^ r) / 3
  have hdvd3 : 3 ∣ 3 ^ r := pow3_dvd_three hr
  have hφ_spec : ∀ q, q < N → 3 * φ q + 2 = (2 * (3 * q + 1)) % 3 ^ r := by
    intro q _
    dsimp [φ]
    have hm3 : ((2 * (3 * q + 1)) % 3 ^ r) % 3 = 2 := by
      rw [Nat.mod_mod_of_dvd _ hdvd3]
      omega
    omega
  have hφ_bound : ∀ q, q < N → φ q < N := by
    intro q hq
    have hlt : (2 * (3 * q + 1)) % 3 ^ r < 3 ^ r := Nat.mod_lt _ (pow3_pos r)
    have hsp := hφ_spec q hq
    rw [hpow] at hlt
    omega
  have hφ_inj : ∀ q1 q2, q1 < N → q2 < N → φ q1 = φ q2 → q1 = q2 := by
    intro q1 q2 hq1 hq2 hEq
    have h1 : (2 * (3 * q1 + 1)) % 3 ^ r = (2 * (3 * q2 + 1)) % 3 ^ r := by
      rw [← hφ_spec q1 hq1, ← hφ_spec q2 hq2, hEq]
    rw [Nat.mul_comm 2 (3 * q1 + 1), Nat.mul_comm 2 (3 * q2 + 1)] at h1
    have hmod := mod_pow3_mul_cancel (by decide) h1
    have hlt1 : 3 * q1 + 1 < 3 ^ r := by rw [hpow]; omega
    have hlt2 : 3 * q2 + 1 < 3 ^ r := by rw [hpow]; omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    omega
  have h2_sum : sumRange N (fun q => (w (3 * q + 2)) ^ 2) =
      4 * sumRange N (fun q => (w (3 * q + 1)) ^ 2) := by
    rw [← sumRange_perm N φ (fun q => (w (3 * q + 2)) ^ 2) hφ_bound hφ_inj]
    have hcongr : sumRange N (fun q => (w (3 * φ q + 2)) ^ 2) =
        sumRange N (fun q => 4 * (w (3 * q + 1)) ^ 2) := by
      apply sumRange_congr
      intro q hq
      rw [hφ_spec q hq]
      have hlt : 3 * q + 1 < 3 ^ r := by rw [hpow]; omega
      rw [w_mul2_eq r w hr hw hlt (by omega)]
      have hsq : (2 * w (3 * q + 1)) ^ 2 = 4 * (w (3 * q + 1)) ^ 2 := by
        let x := w (3 * q + 1)
        change (2 * x) ^ 2 = 4 * x ^ 2
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [Nat.mul_assoc 2 x (2 * x), Nat.mul_comm x (2 * x), Nat.mul_assoc 2 x x,
          ← Nat.mul_assoc 2 2 (x * x)]
      exact hsq
    rw [hcongr, sumRange_mul_left]
  let ψ : Nat → Nat := fun k => sigmaIter k 0 % N
  have hψ_bound : ∀ k, k < N → ψ k < N := fun k _ => Nat.mod_lt _ (pow3_pos (r - 1))
  have hψ_inj : ∀ k1 k2, k1 < N → k2 < N → ψ k1 = ψ k2 → k1 = k2 :=
    sigma_orbit_injective (r - 1) 0
  have hcoset : sumRange N (fun k => (w ((4 ^ k) % 3 ^ r)) ^ 2) =
      sumRange N (fun q => (w (3 * q + 1)) ^ 2) := by
    rw [← sumRange_perm N ψ (fun q => (w (3 * q + 1)) ^ 2) hψ_bound hψ_inj]
    apply sumRange_congr
    intro k _
    dsimp [ψ]
    rw [pow4_mod_pow3_eq_sigmaIter r k hr]
  rw [hsplit, h2_sum, hcoset]
  omega

/-- Exact cleared-denominator `Nat` `L^2` energy growth identity for `r ≥ 1`. -/
theorem w_l2_nat_identity (r : Nat) (w : Nat → Nat) (hr : 1 ≤ r) (hw : IsStationary r w) :
    15 * sumRange (3 ^ (r - 1)) (fun k => (w ((4 ^ k) % 3 ^ r)) ^ 2) =
      sumRange (3 ^ (r - 1)) (fun m' => (marginal w r m') ^ 2) +
        2 * sumRange (3 ^ (r - 1)) (fun k =>
          marginal w r (c0 ((4 ^ k) % 3 ^ r) % 3 ^ (r - 1)) *
            w ((4 ^ ((k + 1) % 3 ^ (r - 1))) % 3 ^ r)) := by
  let N := 3 ^ (r - 1)
  have hN_pos : 0 < N := pow3_pos (r - 1)
  have hdvd3 : 3 ∣ 3 ^ r := pow3_dvd_three hr
  let g : Nat → Nat := fun k => w ((4 ^ k) % 3 ^ r)
  let p : Nat → Nat := fun m' => marginal w r m'
  let c : Nat → Nat := fun k => c0 ((4 ^ k) % 3 ^ r) % N
  have hg_per : g N = g 0 := by
    dsimp [g, N]
    have h4N : (4 ^ (3 ^ (r - 1))) % 3 ^ r = 1 := by
      have h1 := pow4_three_pow_mod_one (r - 1)
      have heq : r - 1 + 1 = r := by omega
      rw [heq] at h1
      exact h1
    have h1lt : 1 < 3 ^ r := by have := pow3_ge_three hr; omega
    change w ((4 ^ (3 ^ (r - 1))) % 3 ^ r) = w ((4 ^ 0) % 3 ^ r)
    rw [h4N, Nat.pow_zero, Nat.mod_eq_of_lt h1lt]
  have hg_next : ∀ k, k < N → w ((4 ^ ((k + 1) % N)) % 3 ^ r) = g (k + 1) := by
    intro k hk
    dsimp [g]
    by_cases hkn : k + 1 < N
    · rw [Nat.mod_eq_of_lt hkn]
    · have hk_eq : k + 1 = N := by omega
      rw [hk_eq, Nat.mod_self]
      exact hg_per.symm
  have hrec : ∀ k, 4 * g k = p (c k) + g (k + 1) := by
    intro k
    dsimp [g, p, c]
    have hlt : (4 ^ k) % 3 ^ r < 3 ^ r := Nat.mod_lt _ (pow3_pos r)
    have h4_mod3 : ∀ t, (4 ^ t) % 3 = 1 := by
      intro t
      induction t with
      | zero => decide
      | succ u ihu => rw [Nat.pow_succ, Nat.mul_mod, ihu]
    have hmod1 : ((4 ^ k) % 3 ^ r) % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd _ hdvd3]
      exact h4_mod3 k
    have hstep := w_spine_step r w hr hw hlt hmod1
    have h4k : (4 * ((4 ^ k) % 3 ^ r)) % 3 ^ r = (4 ^ (k + 1)) % 3 ^ r := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ, Nat.mul_comm (4 ^ k) 4]
    rw [h4k] at hstep
    exact hstep
  have hsq_sum : 16 * sumRange N (fun k => (g k) ^ 2) =
      sumRange N (fun k => (p (c k)) ^ 2) +
        2 * sumRange N (fun k => p (c k) * g (k + 1)) +
        sumRange N (fun k => (g (k + 1)) ^ 2) := by
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add_fun, ← sumRange_add_fun]
    apply sumRange_congr
    intro k _
    rw [sq_four_mul (g k), hrec k, sq_add_nat (p (c k)) (g (k + 1))]
  have hshift : sumRange N (fun k => (g (k + 1)) ^ 2) = sumRange N (fun k => (g k) ^ 2) := by
    have hshift_helper : ∀ m, sumRange (m + 1) (fun k => (g (k + 1)) ^ 2) + (g 0) ^ 2 =
        (g (m + 1)) ^ 2 + sumRange (m + 1) (fun k => (g k) ^ 2) := by
      intro m
      have hl : sumRange (m + 1) (fun k => (g (k + 1)) ^ 2) =
          sumRange m (fun k => (g (k + 1)) ^ 2) + (g (m + 1)) ^ 2 := rfl
      have hr_s : sumRange (m + 1) (fun k => (g k) ^ 2) =
          (g 0) ^ 2 + sumRange m (fun k => (g (k + 1)) ^ 2) :=
        sumRange_succ_front m (fun k => (g k) ^ 2)
      rw [hl, hr_s]
      omega
    have hN : (N - 1) + 1 = N := by omega
    have hs := hshift_helper (N - 1)
    rw [hN, hg_per] at hs
    omega
  have hcross : sumRange N (fun k => p (c k) * g (k + 1)) =
      sumRange N (fun k => marginal w r (c0 ((4 ^ k) % 3 ^ r) % N) * w ((4 ^ ((k + 1) % N)) % 3 ^ r)) := by
    apply sumRange_congr
    intro k hk
    rw [hg_next k hk]
  have hc_perm : sumRange N (fun k => (p (c k)) ^ 2) = sumRange N (fun m' => (p m') ^ 2) := by
    have hc_eq : ∀ k, c k = sigmaIter (k + 1) 0 % N :=
      fun k => c0_pow4_mod_eq_sigmaIter r k hr
    have hcongr : sumRange N (fun k => (p (c k)) ^ 2) =
        sumRange N (fun k => (p (sigmaIter (k + 1) 0 % N)) ^ 2) := by
      apply sumRange_congr
      intro k _
      rw [hc_eq k]
    rw [hcongr]
    apply sumRange_perm N (fun k => sigmaIter (k + 1) 0 % N) (fun m' => (p m') ^ 2)
    · intro k _; exact Nat.mod_lt _ hN_pos
    · intro k1 k2 hk1 hk2 hEq
      have h1 : sigmaIter k1 (sigma 0) % N = sigmaIter k2 (sigma 0) % N := by
        rw [← sigmaIter_succ_inside k1 0, ← sigmaIter_succ_inside k2 0]
        exact hEq
      exact sigma_orbit_injective (r - 1) (sigma 0) k1 k2 hk1 hk2 h1
  rw [hshift, hcross, hc_perm] at hsq_sum
  dsimp [N, g, p, c] at hsq_sum
  omega

/-- Full-space cleared-denominator `Nat` `L^2` growth identity (`3 * ∑_{y<3^r} w(y)^2`). -/
theorem w_l2_full_nat_identity (r : Nat) (w : Nat → Nat) (hr : 1 ≤ r) (hw : IsStationary r w) :
    3 * sumRange (3 ^ r) (fun y => (w y) ^ 2) =
      sumRange (3 ^ (r - 1)) (fun m' => (marginal w r m') ^ 2) +
        2 * sumRange (3 ^ (r - 1)) (fun k =>
          marginal w r (c0 ((4 ^ k) % 3 ^ r) % 3 ^ (r - 1)) *
            w ((4 ^ ((k + 1) % 3 ^ (r - 1))) % 3 ^ r)) := by
  rw [w_l2_coset_sum r w hr hw]
  have h15 : 3 * (5 * sumRange (3 ^ (r - 1)) (fun k => (w ((4 ^ k) % 3 ^ r)) ^ 2)) =
      15 * sumRange (3 ^ (r - 1)) (fun k => (w ((4 ^ k) % 3 ^ r)) ^ 2) := by omega
  rw [h15, w_l2_nat_identity r w hr hw]

theorem w_minus_one_eq (r : Nat) (w : Nat → Nat) (hr : 1 ≤ r) (hw : IsStationary r w) :
    2 * w (3 ^ r - 1) = marginal w r (3 ^ (r - 1) - 1) + w (3 ^ r - 2) := by
  have h3r : 3 ≤ 3 ^ r := pow3_ge_three hr
  have hlt : 3 ^ r - 1 < 3 ^ r := by omega
  have hmod2 : (3 ^ r - 1) % 3 = 2 := by
    have := pow3_pred_mul hr
    omega
  have hstep := w_spine_step_mod2 r w hr hw hlt hmod2
  rw [c0_minus_one_mod r hr] at hstep
  have h2m : (2 * (3 ^ r - 1)) % 3 ^ r = 3 ^ r - 2 := by
    have heq : 2 * (3 ^ r - 1) = 1 * 3 ^ r + (3 ^ r - 2) := by omega
    rw [heq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [h2m] at hstep
  exact hstep

/-- `-1` spike lower bound: `marginal w r (3^(r-1) - 1) ≤ 2 * w (3^r - 1)` for all `r ≥ 1`. -/
theorem w_minus_one_lower_bound (r : Nat) (w : Nat → Nat) (hr : 1 ≤ r) (hw : IsStationary r w) :
    marginal w r (3 ^ (r - 1) - 1) ≤ 2 * w (3 ^ r - 1) := by
  have h := w_minus_one_eq r w hr hw
  omega

/-- Any nonzero stationary `w` is strictly positive on every unit residue `3 ∤ y`. -/
theorem w_pos_of_nonzero_mass (r : Nat) (w : Nat → Nat) (hr : 1 ≤ r) (hw : IsStationary r w)
    (hmass : 0 < sumRange (3 ^ r) w) {y : Nat} (hy : y < 3 ^ r) (hy3 : y % 3 ≠ 0) :
    0 < w y := by
  have hpos_sum : 0 < sumRange (3 ^ r) (fun m => w m * K_r r m y) := by
    have hle : sumRange (3 ^ r) w ≤ sumRange (3 ^ r) (fun m => w m * K_r r m y) := by
      have hpoint : ∀ m, w m ≤ w m * K_r r m y := by
        intro m
        have hk := K_r_pos r m y hr hy3
        exact Nat.le_mul_of_pos_right (w m) hk
      clear hy hmass hw
      induction (3 ^ r) with
      | zero => simp [sumRange]
      | succ k ih =>
        simp only [sumRange]
        have := hpoint k
        omega
    omega
  rw [← hw y hy] at hpos_sum
  exact Nat.pos_of_mul_pos_left hpos_sum

/-- Strict `-1` spike inequality for any nonzero stationary `w`: `marginal w r (3^(r-1) - 1) < 2 * w (3^r - 1)`. -/
theorem w_minus_one_strict (r : Nat) (w : Nat → Nat) (hr : 1 ≤ r) (hw : IsStationary r w)
    (hmass : 0 < sumRange (3 ^ r) w) :
    marginal w r (3 ^ (r - 1) - 1) < 2 * w (3 ^ r - 1) := by
  have h3r : 3 ≤ 3 ^ r := pow3_ge_three hr
  have hy_lt : 3 ^ r - 2 < 3 ^ r := by omega
  have hy3 : (3 ^ r - 2) % 3 ≠ 0 := by
    have := pow3_pred_mul hr
    omega
  have hpos := w_pos_of_nonzero_mass r w hr hw hmass hy_lt hy3
  have heq := w_minus_one_eq r w hr hw
  omega

/-! ## Section 4 — Mod-`9` Dead-Shadow Anti-Correlation -/

/-- Exact mod-9 classification of depth-1 dead leaves `c₀(y) ≡ 0 (mod 3)`. -/
theorem mod9_dead_leaf_iff (y : Nat) (hy3 : y % 3 ≠ 0) :
    c0 y % 3 = 0 ↔ y % 9 = 5 ∨ y % 9 = 7 := by
  have hrem_lt : y % 9 < 9 := Nat.mod_lt y (by decide)
  let q := y / 9
  have hy_dec : y = 9 * q + y % 9 := (Nat.div_add_mod y 9).symm
  have ha := c0_affine y
  have hcase : y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 4 ∨ y % 9 = 5 ∨ y % 9 = 7 ∨ y % 9 = 8 := by
    omega
  rcases hcase with hr | hr | hr | hr | hr | hr
  · have hy1 : y % 3 = 1 := by omega
    simp [hy1] at ha
    have hc : c0 y = 12 * q + 1 := by omega
    constructor
    · intro h0; exfalso; omega
    · intro h57; rcases h57 with h5 | h7 <;> omega
  · have hy2 : y % 3 = 2 := by omega
    simp [hy2] at ha
    have hc : c0 y = 6 * q + 1 := by omega
    constructor
    · intro h0; exfalso; omega
    · intro h57; rcases h57 with h5 | h7 <;> omega
  · have hy1 : y % 3 = 1 := by omega
    simp [hy1] at ha
    have hc : c0 y = 12 * q + 5 := by omega
    constructor
    · intro h0; exfalso; omega
    · intro h57; rcases h57 with h5 | h7 <;> omega
  · have hy2 : y % 3 = 2 := by omega
    simp [hy2] at ha
    have hc : c0 y = 6 * q + 3 := by omega
    constructor
    · intro _; left; exact hr
    · intro _; omega
  · have hy1 : y % 3 = 1 := by omega
    simp [hy1] at ha
    have hc : c0 y = 12 * q + 9 := by omega
    constructor
    · intro _; right; exact hr
    · intro _; omega
  · have hy2 : y % 3 = 2 := by omega
    simp [hy2] at ha
    have hc : c0 y = 6 * q + 5 := by omega
    constructor
    · intro h0; exfalso; omega
    · intro h57; rcases h57 with h5 | h7 <;> omega

/-- Consecutive spine children `(c₁(y) mod 9, c₂(y) mod 9)` of `y ≡ 5, 7 (mod 9)` lie in `{(1,5), (4,8), (7,2)}`. -/
theorem mod9_spine_children_cases (y : Nat) (hy : y % 9 = 5 ∨ y % 9 = 7) :
    (c1 y % 9 = 1 ∧ c2 y % 9 = 5) ∨
    (c1 y % 9 = 4 ∧ c2 y % 9 = 8) ∨
    (c1 y % 9 = 7 ∧ c2 y % 9 = 2) := by
  have hy3 : y % 3 ≠ 0 := by
    rcases hy with h5 | h7 <;> omega
  have hc0_mod3 : c0 y % 3 = 0 := (mod9_dead_leaf_iff y hy3).mpr hy
  let q := c0 y / 3
  have hq : c0 y = 3 * q := by omega
  have hc1 : c1 y = 12 * q + 1 := by
    dsimp [c1, sigma]
    rw [hq]
    omega
  have hc2 : c2 y = 48 * q + 5 := by
    dsimp [c2, sigma]
    rw [hc1]
    omega
  have hq_mod3 : q % 3 < 3 := Nat.mod_lt q (by decide)
  rcases Nat.lt_trichotomy (q % 3) 1 with h0 | h1 | h2
  · left
    have hq0 : q % 3 = 0 := by omega
    exact ⟨by omega, by omega⟩
  · right; left
    exact ⟨by omega, by omega⟩
  · right; right
    have hq2 : q % 3 = 2 := by omega
    exact ⟨by omega, by omega⟩

/-- Mod-9 dead-shadow anti-correlation: `c₁(y)` and `c₂(y)` never simultaneously lie in `{5, 7} (mod 9)`. -/
theorem mod9_dead_shadow_anticorrelation (y : Nat) (hy : y % 9 = 5 ∨ y % 9 = 7) :
    ¬ ((c1 y % 9 = 5 ∨ c1 y % 9 = 7) ∧ (c2 y % 9 = 5 ∨ c2 y % 9 = 7)) := by
  rcases mod9_spine_children_cases y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Equivalent depth-2 `c₀`-dead-shadow exclusion: `¬(3 ∣ c₀(c₁(y)) ∧ 3 ∣ c₀(c₂(y)))`. -/
theorem mod9_dead_shadow_c0_anticorrelation (y : Nat) (hy : y % 9 = 5 ∨ y % 9 = 7) :
    ¬ (c0 (c1 y) % 3 = 0 ∧ c0 (c2 y) % 3 = 0) := by
  have hcases := mod9_spine_children_cases y hy
  have hc1_3 : c1 y % 3 ≠ 0 := by
    rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hc2_3 : c2 y % 3 ≠ 0 := by
    rcases hcases with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  intro ⟨h1, h2⟩
  have h1' := (mod9_dead_leaf_iff (c1 y) hc1_3).mp h1
  have h2' := (mod9_dead_leaf_iff (c2 y) hc2_3).mp h2
  exact mod9_dead_shadow_anticorrelation y hy ⟨h1', h2'⟩

/-! ## Section 5 — Axiom-Free `decide` Witnesses (`r = 1, 2`) -/

/-- Exact cleared-denominator stationary vector at `r = 1`: `w₁ = [0, 1, 2]` (`D₁ = 3`). -/
def w1 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 0

/-- Exact cleared-denominator stationary vector at `r = 2`: `w₂ = [0, 8, 16, 0, 11, 4, 0, 2, 22]` (`D₂ = 63`). -/
def w2 : Nat → Nat
  | 0 => 0
  | 1 => 8
  | 2 => 16
  | 3 => 0
  | 4 => 11
  | 5 => 4
  | 6 => 0
  | 7 => 2
  | 8 => 22
  | _ => 0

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

def checkStationaryBool (r : Nat) (w : Nat → Nat) : Bool :=
  allRange (3 ^ r) fun y =>
    D_r r * w y == sumRange (3 ^ r) (fun m => w m * K_r r m y)

theorem checkStationaryBool_sound {r : Nat} {w : Nat → Nat}
    (h : checkStationaryBool r w = true) : IsStationary r w := by
  intro y hy
  have h1 := (allRange_spec.mp h) y hy
  exact Nat.eq_of_beq_eq_true h1

def checkNilpotentR2Bool : Bool :=
  allRange 9 fun m =>
    allRange 9 fun y =>
      K_r_iter 2 2 m y == D_r 2 * w2 y

def checkMod9RangeBool (bound : Nat) : Bool :=
  allRange bound fun y =>
    if y % 9 == 5 || y % 9 == 7 then
      (c0 y % 3 == 0) &&
      (((c1 y % 9 == 1) && (c2 y % 9 == 5)) ||
       ((c1 y % 9 == 4) && (c2 y % 9 == 8)) ||
       ((c1 y % 9 == 7) && (c2 y % 9 == 2)))
    else true

/-- Axiom-free `decide` witness for `r = 1`: `D_1 = 3`, mass `3`, stationary `w_1 = [0,1,2]`, `L^2` balance. -/
theorem witness_h010_r1 :
    D_r 1 = 3 ∧
    sumRange 3 w1 = 3 ∧
    checkStationaryBool 1 w1 = true ∧
    marginal w1 1 0 = 3 ∧
    15 * sumRange 1 (fun k => (w1 ((4 ^ k) % 3)) ^ 2) =
      sumRange 1 (fun m' => (marginal w1 1 m') ^ 2) +
        2 * sumRange 1 (fun k => marginal w1 1 (c0 ((4 ^ k) % 3) % 1) * w1 ((4 ^ ((k + 1) % 1)) % 3)) := by
  decide

/-- Axiom-free `decide` witness for `r = 2`: `D_2 = 63`, mass `63`, stationary `w_2`, marginals `[0, 21, 42]`. -/
theorem witness_h010_r2 :
    D_r 2 = 63 ∧
    sumRange 9 w2 = 63 ∧
    checkStationaryBool 2 w2 = true ∧
    marginal w2 2 0 = 0 ∧
    marginal w2 2 1 = 21 ∧
    marginal w2 2 2 = 42 := by
  decide

/-- Axiom-free `decide` witness for `r = 2` nilpotency: every row of `K_2^2` equals `63 * w_2`. -/
theorem witness_h010_nilpotency_r2 : checkNilpotentR2Bool = true := by
  decide

/-- Axiom-free `decide` witness for `L_1 = 5/3`, `L_2 = 15/7`, `L_2 - L_1 = 10/21` in cleared `Nat` form. -/
theorem witness_h010_l2_growth :
    let s2 := sumRange 9 (fun y => (w2 y) ^ 2)
    let p2 := sumRange 3 (fun m' => (marginal w2 2 m') ^ 2)
    let cross := sumRange 3 (fun k =>
      marginal w2 2 (c0 ((4 ^ k) % 9) % 3) * w2 ((4 ^ ((k + 1) % 3)) % 9))
    s2 = 945 ∧
    p2 = 2205 ∧
    cross = 315 ∧
    3 * s2 = p2 + 2 * cross ∧
    3 * sumRange 3 (fun y => (w1 y) ^ 2) * 3 = 5 * (D_r 1) ^ 2 ∧
    9 * s2 * 7 = 15 * (D_r 2) ^ 2 ∧
    (9 * s2 - 3 * p2) * 21 = 10 * (D_r 2) ^ 2 := by
  decide

/-- Axiom-free `decide` witness checking mod-9 dead-shadow anti-correlation across `y < 81`. -/
theorem witness_h010_mod9 : checkMod9RangeBool 81 = true := by
  decide

theorem w1_isStationary : IsStationary 1 w1 :=
  checkStationaryBool_sound witness_h010_r1.2.2.1

theorem w2_isStationary : IsStationary 2 w2 :=
  checkStationaryBool_sound witness_h010_r2.2.2.1

end CollatzLab.H010
