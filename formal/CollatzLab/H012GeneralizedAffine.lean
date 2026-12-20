import CollatzLab.H011InverseDuality

/-!
# CollatzLab.H012GeneralizedAffine

Pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`,
zero `Classical.choice`) machine-checked formalization of the algebraic core of Hypothesis `H012`:

1. **Generalized Spine Odometer & Lifting (`sigmaQ`, `sigmaQIter`):**
   - `sigmaQ q c d x := 2 ^ d * x + c * (2 ^ d - 1) / q` (under `q ∣ 2 ^ d - 1`)
   - `sigmaQIter_zero`, `sigmaQIter_succ`, `sigmaQIter_add`, `sigmaQIter_succ_inside`
   - `sigmaQ_iter_conj`: `q * sigmaQIter q c d k x + c = 2 ^ (k * d) * (q * x + c)`
   - `pow_lift_order`: explicit LTE lifting lemma for odd `q ≥ 3` with `e_q = 1`, proving
     `(2 ^ d) ^ (q ^ r) = 1 + t * q ^ (r + 1)` with `t % q = t0 % q` (hence `¬ q ∣ t`),
     plus exact order `pow_d_pow_q_mod_eq_one_iff` and `ord_q_pow2` (when `Nat.gcd t0 q = 1`
     and `d = ord_q(2)`), and `sigmaQ_exact_period_iff`, `sigmaQ_orbit_injective`,
     `sigmaQ_orbit_surjective`.
2. **Constructive Bézout `c`-Conjugacy (`phi_c`):**
   - Constructive witness `c * u % q ^ r = 1`: bijection on `Fin (q ^ r)`, exact kernel conjugacy
     `K_r_gen_conj`, non-truncating negative offset form `c_mod = q ^ r - 1` (`K_r_gen_conj_neg_one`)
     plus `Int` equivalence covering `3n - 1`, `isStationaryGen_conj`, and `sumRange` `L^2`
     invariance (`conj_preserves_sum_pow`).
   - Exact bridge `K_r_gen_eq_H010` at `(q, c, P) = (3, 1, P_r r)`.
3. **Doubling Symmetry, `r`-Step Nilpotency, Cleared `Nat` `L^2` Identity & `q ≥ 5` Criticality:**
   - `K_r_gen_row_sum`, `K_r_gen_mod_prev`, `K_r_gen_iter_mod`, `K_r_gen_nilpotent`,
     `K_r_gen_iter_row_sum`, `K_r_gen_nilpotent_stationary`, `K_r_gen_stationary_unique`
   - `w_dead_leaf`, `K_r_gen_mul2_eq`, `w_doubling`, `w_spine_step_d`
   - Universal cleared-denominator `Nat` `L^2` identity (`w_l2_coset_nat_identity`,
     `w_l2_full_nat_identity`, `w_l2_nat_identity_3` matching `H010.w_l2_nat_identity`),
     `four_pow_lt_q_pow` (`4 ^ r < q ^ r` for `q ≥ 5, r ≥ 1`), and
     `q_gt_3_supercritical_l2_step` (`3 * (q ^ r * sumSq) ≥ q * (q ^ (r - 1) * sumPrevSq)` and
     `9 * q ^ (r - 1) < 3 * q ^ r` for `q > 3`)
   - Universal `v = 1` fixed point `m_star` (`(2 * m_star) % q ^ r = (q * m_star + c) % q ^ r`):
     `w_m_star_eq`, `w_m_star_lower_bound`, `w_m_star_strict`, and `d`-step spine lower bound
     `w_m_star_spine_bound`.
4. **Generalized Inverse Words, Sharp `c ≤ q - 2` Positivity Boundary & Cycle Sign-Dichotomy:**
   - `invWordDGen`, `invWordDGen_append`, `invWordDGen_snoc`, `invWordDGen_odd`
   - `root_prefix_localization_gen`, `leaf_suffix_localization_gen`, `frozen_top_digit_gen`
   - `positivity_step_of_c_le_q_sub_2`, `positivity_of_c_le_q_sub_2`, `positivity_of_c_neg_one`,
     `neg_counterexample_of_c_ge_q_add_2` (plus constructive `exists_odd_decomp_c_sub_q`)
   - `cycle_sign_pos_pos`, `cycle_sign_opp`, `cycle_sign_neg_neg`.
5. **Pure Kernel `decide` Witnesses (`[]` axioms, NO `native_decide`):**
   - Unified mod-`9` (`q = 3`), mod-`25` (`q = 5`), and mod-`49` (`q = 7`) dead-shadow sets and
     consecutive spine-child witnesses.
-/

namespace CollatzLab.H012

open CollatzLab.H009 CollatzLab.H010 CollatzLab.H011

/-! ## Section 0 — Pure `Init` Helpers for Powers, Cancellation, `sumRange` & Bijections -/

private theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (pow_pos_of_pos ha n) ha

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n :=
  pow_pos_of_pos (by decide) n

private theorem pow2_ge_two {n : Nat} (hn : 1 ≤ n) : 2 ≤ 2 ^ n := by
  have h : n = (n - 1) + 1 := by omega
  have hpow : 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (fun t => 2 ^ t) h
  rw [hpow, Nat.pow_succ]
  have hp := pow2_pos (n - 1)
  omega

private theorem pow_ge_base {q r : Nat} (hq : 1 ≤ q) (hr : 1 ≤ r) : q ≤ q ^ r := by
  have h : r = (r - 1) + 1 := by omega
  have hpow : q ^ r = q ^ ((r - 1) + 1) := congrArg (fun t => q ^ t) h
  rw [hpow, Nat.pow_succ]
  have hp : 1 ≤ q ^ (r - 1) := pow_pos_of_pos hq (r - 1)
  exact Nat.le_mul_of_pos_left q hp

private theorem pow_pred_mul (q : Nat) {r : Nat} (hr : 1 ≤ r) : q ^ r = q * q ^ (r - 1) := by
  have h : r = (r - 1) + 1 := by omega
  have hpow : q ^ r = q ^ ((r - 1) + 1) := congrArg (fun t => q ^ t) h
  rw [hpow, Nat.pow_succ, Nat.mul_comm]

private theorem pow_dvd_base (q : Nat) {r : Nat} (hr : 1 ≤ r) : q ∣ q ^ r :=
  ⟨q ^ (r - 1), pow_pred_mul q hr⟩

private theorem pow_mul_split (q : Nat) {a b : Nat} (hab : a ≤ b) :
    q ^ b = q ^ (b - a) * q ^ a := by
  have h : b = (b - a) + a := by omega
  have hpow : q ^ b = q ^ ((b - a) + a) := congrArg (fun t => q ^ t) h
  rw [hpow, Nat.pow_add]

private theorem pow_dvd_pow (q : Nat) {a b : Nat} (hab : a ≤ b) : q ^ a ∣ q ^ b :=
  ⟨q ^ (b - a), by rw [pow_mul_split q hab, Nat.mul_comm]⟩

private theorem pow2_dvd_pow2 {a b : Nat} (hab : a ≤ b) : 2 ^ a ∣ 2 ^ b :=
  pow_dvd_pow 2 hab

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
  · let d := a' - b'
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

private theorem mod_mul_left_congr {a b c M : Nat} (h : a % M = b % M) :
    (c * a) % M = (c * b) % M := by
  rw [Nat.mul_mod c a M, h, ← Nat.mul_mod]

private theorem mod_mul_right_congr {a b c M : Nat} (h : a % M = b % M) :
    (a * c) % M = (b * c) % M := by
  rw [Nat.mul_mod a c M, h, ← Nat.mul_mod]

private theorem mod_add_congr {a b c M : Nat} (h : a % M = b % M) :
    (a + c) % M = (b + c) % M := by
  rw [Nat.add_mod a c M, h, ← Nat.add_mod]

private theorem pow_mod_eq_one_of_base {a m : Nat} (ha : a % m = 1) (hm : 1 < m) :
    ∀ k : Nat, a ^ k % m = 1
  | 0 => Nat.mod_eq_of_lt hm
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow_mod_eq_one_of_base ha hm k, ha, Nat.one_mul]
    exact Nat.mod_eq_of_lt hm

private theorem odd_pow_mod2 {q : Nat} (hq : q % 2 = 1) : ∀ n : Nat, (q ^ n) % 2 = 1
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, odd_pow_mod2 hq n, hq]

private theorem dvd_of_coprime_dvd_mul_left {q a b : Nat} (hcop : Nat.gcd q a = 1)
    (hdvd : q ∣ a * b) : q ∣ b := by
  exact (Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd)

private theorem pow_dvd_mul_cancel_coprime {q n u c : Nat} (hcop : Nat.gcd q c = 1)
    (hdvd : q ^ n ∣ u * c) : q ^ n ∣ u := by
  induction n generalizing u with
  | zero => exact Nat.one_dvd u
  | succ k ih =>
    cases q with
    | zero =>
      simp only [Nat.zero_pow (by omega : 0 < k + 1), Nat.zero_dvd] at hdvd ⊢
      simp at hcop
      subst hcop
      simpa using hdvd
    | succ m =>
      have hqpos : 0 < m + 1 := by omega
      have hq_dvd : (m + 1) ∣ c * u := by
        rw [Nat.mul_comm]
        rcases hdvd with ⟨t, ht⟩
        rw [Nat.pow_succ] at ht
        exact ⟨(m + 1) ^ k * t, by
          calc
            u * c = (m + 1) ^ k * (m + 1) * t := ht
            _ = (m + 1) * ((m + 1) ^ k * t) := by
              rw [Nat.mul_comm ((m + 1) ^ k) (m + 1), Nat.mul_assoc]⟩
      rcases dvd_of_coprime_dvd_mul_left hcop hq_dvd with ⟨u', rfl⟩
      have hdvd' : (m + 1) ^ k ∣ u' * c := by
        rcases hdvd with ⟨t, ht⟩
        rw [Nat.pow_succ] at ht
        refine ⟨t, ?_⟩
        have hmul : (m + 1) * (u' * c) = (m + 1) * ((m + 1) ^ k * t) := by
          calc
            (m + 1) * (u' * c) = (m + 1) * u' * c := (Nat.mul_assoc (m + 1) u' c).symm
            _ = (m + 1) ^ k * (m + 1) * t := ht
            _ = (m + 1) * ((m + 1) ^ k * t) := by
              rw [Nat.mul_comm ((m + 1) ^ k) (m + 1), Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left hqpos hmul
      rcases ih hdvd' with ⟨t', ht'⟩
      refine ⟨t', ?_⟩
      rw [ht', Nat.pow_succ]
      calc
        (m + 1) * ((m + 1) ^ k * t') = (m + 1) * (m + 1) ^ k * t' :=
          (Nat.mul_assoc (m + 1) ((m + 1) ^ k) t').symm
        _ = (m + 1) ^ k * (m + 1) * t' := by rw [Nat.mul_comm (m + 1) ((m + 1) ^ k)]

private theorem mod_pow_mul_cancel_coprime {q n a b c : Nat} (hcop : Nat.gcd q c = 1)
    (h : (a * c) % q ^ n = (b * c) % q ^ n) : a % q ^ n = b % q ^ n := by
  by_cases hab : a ≤ b
  · have hle : a * c ≤ b * c := Nat.mul_le_mul_right c hab
    have hdvd : q ^ n ∣ (b - a) * c := by
      rw [Nat.sub_mul]
      have h1 : b * c = q ^ n * (b * c / q ^ n) + (b * c) % q ^ n :=
        (Nat.div_add_mod (b * c) (q ^ n)).symm
      have h2 : a * c = q ^ n * (a * c / q ^ n) + (a * c) % q ^ n :=
        (Nat.div_add_mod (a * c) (q ^ n)).symm
      have hq : a * c / q ^ n ≤ b * c / q ^ n := Nat.div_le_div_right hle
      refine ⟨b * c / q ^ n - a * c / q ^ n, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases pow_dvd_mul_cancel_coprime hcop hdvd with ⟨t, ht⟩
    have hb : b = a + t * q ^ n := by
      rw [Nat.mul_comm (q ^ n) t] at ht
      omega
    rw [hb, Nat.add_mul_mod_self_right]
  · have hba : b ≤ a := by omega
    have hle : b * c ≤ a * c := Nat.mul_le_mul_right c hba
    have hdvd : q ^ n ∣ (a - b) * c := by
      rw [Nat.sub_mul]
      have h1 : a * c = q ^ n * (a * c / q ^ n) + (a * c) % q ^ n :=
        (Nat.div_add_mod (a * c) (q ^ n)).symm
      have h2 : b * c = q ^ n * (b * c / q ^ n) + (b * c) % q ^ n :=
        (Nat.div_add_mod (b * c) (q ^ n)).symm
      have hq : b * c / q ^ n ≤ a * c / q ^ n := Nat.div_le_div_right hle
      refine ⟨a * c / q ^ n - b * c / q ^ n, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases pow_dvd_mul_cancel_coprime hcop hdvd with ⟨t, ht⟩
    have ha : a = b + t * q ^ n := by
      rw [Nat.mul_comm (q ^ n) t] at ht
      omega
    rw [ha, Nat.add_mul_mod_self_right]

private theorem gcd_two_pow_of_odd {q : Nat} (hq : q % 2 = 1) : ∀ n : Nat, Nat.gcd q (2 ^ n) = 1
  | 0 => by simp
  | n + 1 => by
    have h2 : Nat.Coprime q 2 := by
      have : Nat.gcd 2 q = 1 := by
        rw [Nat.gcd_rec, hq]
        simp
      rw [Nat.gcd_comm] at this
      exact this
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_right (gcd_two_pow_of_odd hq n) h2

private theorem gcd_pow_of_coprime {a b : Nat} (h : Nat.gcd a b = 1) :
    ∀ n : Nat, Nat.gcd (a ^ n) b = 1
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_left (gcd_pow_of_coprime h n) h

private theorem gcd_of_mod_eq {a b q : Nat} (h : a % q = b % q) :
    Nat.gcd a q = Nat.gcd b q := by
  have ha : Nat.gcd q a = Nat.gcd (a % q) q := Nat.gcd_rec q a
  have hb : Nat.gcd q b = Nat.gcd (b % q) q := Nat.gcd_rec q b
  rw [Nat.gcd_comm a q, Nat.gcd_comm b q, ha, hb, h]

private theorem mod_mul_cancel_of_inv {M c u a b : Nat} (hinv : (c * u) % M = 1)
    (h : (c * a) % M = (c * b) % M) : a % M = b % M := by
  have h1 := mod_mul_left_congr (c := u) h
  have hL : (u * (c * a)) % M = a % M := by
    calc
      (u * (c * a)) % M = ((c * u) * a) % M := by rw [← Nat.mul_assoc, Nat.mul_comm u c]
      _ = (((c * u) % M) * (a % M)) % M := Nat.mul_mod _ _ _
      _ = (1 * (a % M)) % M := by rw [hinv]
      _ = a % M := by rw [Nat.one_mul, Nat.mod_mod]
  have hR : (u * (c * b)) % M = b % M := by
    calc
      (u * (c * b)) % M = ((c * u) * b) % M := by rw [← Nat.mul_assoc, Nat.mul_comm u c]
      _ = (((c * u) % M) * (b % M)) % M := Nat.mul_mod _ _ _
      _ = (1 * (b % M)) % M := by rw [hinv]
      _ = b % M := by rw [Nat.one_mul, Nat.mod_mod]
  rw [hL, hR] at h1
  exact h1

private theorem mul_mod_eq_mod_mul_add (q m c r : Nat) (hr : 1 ≤ r) :
    (q * m + c) % q ^ r = (q * (m % q ^ (r - 1)) + c) % q ^ r := by
  have hpow : q ^ r = q * q ^ (r - 1) := pow_pred_mul q hr
  have hdiv : m = q ^ (r - 1) * (m / q ^ (r - 1)) + m % q ^ (r - 1) :=
    (Nat.div_add_mod m (q ^ (r - 1))).symm
  have hdec : q * m + c = (q * (m % q ^ (r - 1)) + c) + (m / q ^ (r - 1)) * q ^ r := by
    calc
      q * m + c = q * (q ^ (r - 1) * (m / q ^ (r - 1)) + m % q ^ (r - 1)) + c := by
        rw [← hdiv]
      _ = q * q ^ (r - 1) * (m / q ^ (r - 1)) + q * (m % q ^ (r - 1)) + c := by
        rw [Nat.mul_add, ← Nat.mul_assoc]
      _ = (q * (m % q ^ (r - 1)) + c) + (m / q ^ (r - 1)) * q ^ r := by
        rw [← hpow, Nat.mul_comm (q ^ r) (m / q ^ (r - 1))]
        omega
  rw [hdec, Nat.add_mul_mod_self_right]

private theorem q_mul_add_c_mod_eq_iff {q r m1 m2 c : Nat} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    (q * m1 + c) % q ^ r = (q * m2 + c) % q ^ r ↔ m1 % q ^ (r - 1) = m2 % q ^ (r - 1) := by
  have hpow : q ^ r = q * q ^ (r - 1) := pow_pred_mul q hr
  constructor
  · intro h
    have hmul : (q * m1) % q ^ r = (q * m2) % q ^ r :=
      mod_add_cancel (pow_pos_of_pos hq r) h
    rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmul
    exact Nat.eq_of_mul_eq_mul_left hq hmul
  · intro h
    rw [mul_mod_eq_mod_mul_add q m1 c r hr, mul_mod_eq_mod_mul_add q m2 c r hr, h]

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

private theorem sq_eq_mul (x : Nat) : x ^ 2 = x * x := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem sq_mul_nat (a b : Nat) : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by
  rw [sq_eq_mul, sq_eq_mul, sq_eq_mul, Nat.mul_assoc a b (a * b), Nat.mul_comm b (a * b),
      Nat.mul_assoc a b b, ← Nat.mul_assoc a a (b * b)]

private theorem sq_add_nat (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by
  rw [sq_eq_mul, sq_eq_mul, sq_eq_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
  omega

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

private theorem sumRange_mul_split (a b : Nat) (f : Nat → Nat) :
    sumRange (a * b) f = sumRange a (fun i => sumRange b (fun j => f (i * b + j))) := by
  induction a with
  | zero => simp [sumRange]
  | succ k ih =>
    have hmul : (k + 1) * b = k * b + b := Nat.succ_mul k b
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

private theorem sumRange_pow4_eq (d : Nat) :
    3 * sumRange d (fun j => 4 ^ j) = 4 ^ d - 1 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    rw [sumRange, Nat.mul_add, ih, Nat.pow_succ]
    have hp : 1 ≤ 4 ^ k := pow_pos_of_pos (by decide) k
    omega

private theorem sumRange_le_of_pointwise {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ g i) : sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

private theorem sumRange_le_term {n k : Nat} (f : Nat → Nat) (hk : k < n) :
    f k ≤ sumRange n f := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [sumRange]
    by_cases hkm : k = m
    · subst hkm; omega
    · have := ih (by omega)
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

private def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allRange n p && p n

private def anyRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyRange n p || p n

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

private theorem anyRange_spec {n : Nat} {p : Nat → Bool} :
    anyRange n p = true ↔ ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [anyRange]
  | succ k ih =>
    simp only [anyRange, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, by omega, hp⟩
      · exact ⟨k, by omega, hp⟩
    · rintro ⟨i, hi, hp⟩
      by_cases hik : i = k
      · subst hik; exact Or.inr hp
      · exact Or.inl ⟨i, by omega, hp⟩

/-! ## Section 1 — Generalized Spine Odometer & Explicit LTE Lifting -/

/-- Generalized spine odometer `σ_{q,c,d}(x) = 2^d * x + c * (2^d - 1) / q`. -/
def sigmaQ (q c d x : Nat) : Nat :=
  2 ^ d * x + c * (2 ^ d - 1) / q

/-- `k`-fold iterate of `sigmaQ q c d`. -/
def sigmaQIter (q c d : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => sigmaQ q c d (sigmaQIter q c d k x)

theorem sigmaQIter_zero (q c d x : Nat) : sigmaQIter q c d 0 x = x := rfl

theorem sigmaQIter_succ (q c d k x : Nat) :
    sigmaQIter q c d (k + 1) x = sigmaQ q c d (sigmaQIter q c d k x) := rfl

theorem sigmaQIter_add (q c d a b x : Nat) :
    sigmaQIter q c d (a + b) x = sigmaQIter q c d a (sigmaQIter q c d b x) := by
  induction a with
  | zero => simp [sigmaQIter]
  | succ k ih =>
    rw [Nat.succ_add, sigmaQIter, ih, sigmaQIter]

theorem sigmaQIter_succ_inside (q c d k x : Nat) :
    sigmaQIter q c d (k + 1) x = sigmaQIter q c d k (sigmaQ q c d x) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [sigmaQIter, ih, ← sigmaQIter]

theorem sigmaQ_step_conj {q c d : Nat} (hdvd : q ∣ 2 ^ d - 1) (x : Nat) :
    q * sigmaQ q c d x + c = 2 ^ d * (q * x + c) := by
  dsimp [sigmaQ]
  have hdvd_c : q ∣ c * (2 ^ d - 1) := by
    rcases hdvd with ⟨t, ht⟩
    exact ⟨c * t, by rw [ht, ← Nat.mul_assoc, Nat.mul_comm c q, Nat.mul_assoc]⟩
  have hcancel : q * (c * (2 ^ d - 1) / q) = c * (2 ^ d - 1) := Nat.mul_div_cancel' hdvd_c
  have h2d : 1 ≤ 2 ^ d := pow2_pos d
  calc
    q * (2 ^ d * x + c * (2 ^ d - 1) / q) + c
        = q * (2 ^ d * x) + q * (c * (2 ^ d - 1) / q) + c := by rw [Nat.mul_add]
    _ = 2 ^ d * (q * x) + (c * (2 ^ d - 1) + c) := by
        rw [hcancel, ← Nat.mul_assoc, Nat.mul_comm q (2 ^ d), Nat.mul_assoc, Nat.add_assoc]
    _ = 2 ^ d * (q * x) + c * 2 ^ d := by
        have hc_eq : c * (2 ^ d - 1) + c = c * 2 ^ d := by
          have : c * (2 ^ d - 1) + c * 1 = c * ((2 ^ d - 1) + 1) := (Nat.mul_add _ _ _).symm
          have hsub : (2 ^ d - 1) + 1 = 2 ^ d := by omega
          rw [Nat.mul_one, hsub] at this
          exact this
        rw [hc_eq]
    _ = 2 ^ d * (q * x + c) := by rw [Nat.mul_add, Nat.mul_comm c (2 ^ d)]

/-- Generalized conjugacy identity: `q * σ^k(x) + c = 2^(k * d) * (q * x + c)`. -/
theorem sigmaQ_iter_conj {q c d : Nat} (hdvd : q ∣ 2 ^ d - 1) (k x : Nat) :
    q * sigmaQIter q c d k x + c = 2 ^ (k * d) * (q * x + c) := by
  induction k with
  | zero => simp [sigmaQIter]
  | succ n ih =>
    rw [sigmaQIter, sigmaQ_step_conj hdvd, ih, Nat.succ_mul, Nat.add_comm (n * d) d,
        Nat.pow_add, Nat.mul_assoc]

/-- Elementary binomial truncation: `(1 + A)^k = 1 + k * A + (k * (k - 1) / 2) * A^2 + s * A^3`. -/
private theorem one_add_pow_expand (A : Nat) : ∀ k : Nat,
    ∃ s : Nat, (1 + A) ^ k = 1 + k * A + (k * (k - 1) / 2) * A ^ 2 + s * A ^ 3
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨0, by simp⟩
  | k + 2 => by
    rcases one_add_pow_expand A (k + 1) with ⟨s, hs⟩
    have htri_even : 2 ∣ (k + 1) * k := by
      have : ∀ m : Nat, 2 ∣ (m + 1) * m := by
        intro m
        induction m with
        | zero => exact ⟨0, by simp⟩
        | succ t iht =>
          rcases iht with ⟨u, hu⟩
          exact ⟨u + t + 1, by
            have h1 : (t + 2) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by
              rw [Nat.mul_comm (t + 2) (t + 1), Nat.mul_add, Nat.mul_comm (t + 1) 2]
            rw [h1, hu]; omega⟩
      exact this k
    have htri_step : (k + 2) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by
      rcases htri_even with ⟨u, hu⟩
      have h1 : (k + 2) * (k + 1) = 2 * (u + (k + 1)) := by
        have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
          rw [Nat.mul_comm (k + 2) (k + 1), Nat.mul_add, Nat.mul_comm (k + 1) 2]
        rw [hmul, hu, ← Nat.mul_add]
      rw [h1, hu, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
    refine ⟨s + (k + 1) * k / 2 + s * A, ?_⟩
    have hA2 : A ^ 2 = A * A := sq_eq_mul A
    have hA3 : A ^ 3 = A ^ 2 * A := Nat.pow_succ A 2
    have hA4 : A ^ 3 * A = A * A ^ 3 := Nat.mul_comm _ _
    have hpow : (1 + A) ^ (k + 2) = (1 + A) ^ (k + 1) * (1 + A) := Nat.pow_succ _ _
    have hsub1 : k + 1 - 1 = k := by omega
    have hsub2 : k + 2 - 1 = k + 1 := by omega
    rw [hpow, hs, hsub1, hsub2, htri_step]
    rw [Nat.mul_add ((1 + (k + 1) * A + (k + 1) * k / 2 * A ^ 2 + s * A ^ 3)) 1 A, Nat.mul_one]
    have hmulA : (1 + (k + 1) * A + (k + 1) * k / 2 * A ^ 2 + s * A ^ 3) * A =
        A + (k + 1) * A ^ 2 + (k + 1) * k / 2 * A ^ 3 + s * A * A ^ 3 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul,
          Nat.mul_assoc (k + 1) A A, ← hA2,
          Nat.mul_assoc ((k + 1) * k / 2) (A ^ 2) A, ← hA3,
          Nat.mul_assoc s (A ^ 3) A, hA4, ← Nat.mul_assoc s A (A ^ 3)]
    rw [hmulA, Nat.add_mul (s + (k + 1) * k / 2) (s * A) (A ^ 3),
        Nat.add_mul s ((k + 1) * k / 2) (A ^ 3),
        Nat.add_mul ((k + 1) * k / 2) (k + 1) (A ^ 2),
        Nat.add_mul (k + 1) 1 A, Nat.one_mul]
    omega

/-- Explicit odd-`q` lifting step: if `a = 1 + t * q^(r+1)` with `q ≥ 3` odd, then
`a^q = 1 + t' * q^(r+2)` with `t' % q = t % q`. -/
theorem pow_lift_step {q r a t : Nat} (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q)
    (ha : a = 1 + t * q ^ (r + 1)) :
    ∃ t' : Nat, a ^ q = 1 + t' * q ^ (r + 2) ∧ t' % q = t % q := by
  let A := t * q ^ (r + 1)
  rcases one_add_pow_expand A q with ⟨s, hs⟩
  have hq_tri : q ∣ q * (q - 1) / 2 := by
    have hq_half : 2 ∣ q - 1 := ⟨(q - 1) / 2, by omega⟩
    rcases hq_half with ⟨h, hh⟩
    refine ⟨h, ?_⟩
    have hmul : q * (q - 1) = 2 * (q * h) := by
      rw [hh, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    rw [hmul, Nat.mul_div_right _ (by decide)]
  rcases hq_tri with ⟨u, hu⟩
  have hA3_dvd : q ^ (r + 3) ∣ s * A ^ 3 := by
    have hle : r + 3 ≤ 3 * r + 3 := by omega
    have hdiv_pow : q ^ (r + 3) ∣ q ^ (3 * r + 3) := pow_dvd_pow q hle
    have hA3 : A ^ 3 = t ^ 3 * q ^ (3 * r + 3) := by
      dsimp [A]
      have hmul_pow : ∀ x y : Nat, (x * y) ^ 3 = x ^ 3 * y ^ 3 := by
        intro x y
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        ac_rfl
      rw [hmul_pow, ← Nat.pow_mul]
      congr 2; omega
    rw [hA3]
    rcases hdiv_pow with ⟨w, hw⟩
    refine ⟨s * t ^ 3 * w, ?_⟩
    rw [hw]
    ac_rfl
  have hterm2_dvd : q ^ (r + 3) ∣ (q * (q - 1) / 2) * A ^ 2 := by
    rw [hu]
    refine ⟨u * t ^ 2 * q ^ r, ?_⟩
    have hAsq : A ^ 2 = t ^ 2 * q ^ (r + 1) * q ^ (r + 1) := by
      dsimp [A]
      rw [sq_mul_nat, sq_eq_mul (q ^ (r + 1)), ← Nat.mul_assoc]
    have hq_exp : q ^ (r + 3) = q * (q * q ^ (r + 1)) := by
      have h1 : q ^ (r + 2) = q * q ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : q ^ (r + 3) = q * q ^ (r + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2, h1]
    have hq_exp2 : q ^ (r + 1) = q * q ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hAsq, hq_exp, hq_exp2]
    ac_rfl
  rcases hterm2_dvd with ⟨v1, hv1⟩
  rcases hA3_dvd with ⟨v2, hv2⟩
  refine ⟨t + q * (v1 + v2), ?_, ?_⟩
  · have hq_r2 : q * A = t * q ^ (r + 2) := by
      dsimp [A]
      calc
        q * (t * q ^ (r + 1)) = t * (q * q ^ (r + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm q t, Nat.mul_assoc]
        _ = t * q ^ (r + 2) := by rw [Nat.pow_succ q (r + 1), Nat.mul_comm q (q ^ (r + 1))]
    have hq_r3 : q ^ (r + 3) = q * q ^ (r + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [ha]
    change (1 + A) ^ q = _
    rw [hs, hq_r2, hv1, hv2, hq_r3]
    calc
      1 + t * q ^ (r + 2) + q * q ^ (r + 2) * v1 + q * q ^ (r + 2) * v2
          = 1 + (t * q ^ (r + 2) + q * v1 * q ^ (r + 2) + q * v2 * q ^ (r + 2)) := by
            rw [Nat.mul_comm q (q ^ (r + 2)), Nat.mul_assoc (q ^ (r + 2)) q v1,
                Nat.mul_comm (q ^ (r + 2)) (q * v1),
                Nat.mul_assoc (q ^ (r + 2)) q v2,
                Nat.mul_comm (q ^ (r + 2)) (q * v2)]
            omega
      _ = 1 + (t + q * (v1 + v2)) * q ^ (r + 2) := by
            rw [Nat.mul_add q v1 v2, Nat.add_mul t (q * v1 + q * v2), Nat.add_mul (q * v1) (q * v2)]
            omega
  · rw [Nat.add_comm t (q * (v1 + v2)), Nat.mul_add_mod_self_left]

/-- Explicit LTE lifting lemma for odd `q ≥ 3` with `e_q = 1`:
assuming `q ∣ (2^d - 1)` and `¬ q ∣ ((2^d - 1) / q)` (equivalently `2^d % q = 1` and
`2^d % q^2 ≠ 1`), for every `r : Nat` there exists `t` with `(2^d)^(q^r) = 1 + t * q^(r+1)`
and `¬ q ∣ t` (preserving `t % q = ((2^d - 1) / q) % q`). -/
theorem pow_lift_order {q d : Nat} (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q)
    (h1 : (2 ^ d) % q = 1) (h2 : (2 ^ d) % (q ^ 2) ≠ 1)
    (hndvd : ¬ q ∣ ((2 ^ d - 1) / q)) (r : Nat) :
    ∃ t : Nat, (2 ^ d) ^ (q ^ r) = 1 + t * q ^ (r + 1) ∧
      t % q = ((2 ^ d - 1) / q) % q ∧ ¬ q ∣ t := by
  have _ := h2
  have hdvd : q ∣ 2 ^ d - 1 := by
    have h2pos : 1 ≤ 2 ^ d := pow2_pos d
    have hdiv := (Nat.div_add_mod (2 ^ d) q).symm
    rw [h1] at hdiv
    exact ⟨2 ^ d / q, by omega⟩
  have hbase : 2 ^ d = 1 + ((2 ^ d - 1) / q) * q := by
    have h2pos : 1 ≤ 2 ^ d := pow2_pos d
    have hmul := Nat.mul_div_cancel' hdvd
    rw [Nat.mul_comm] at hmul
    omega
  induction r with
  | zero =>
    refine ⟨(2 ^ d - 1) / q, ?_, rfl, hndvd⟩
    simpa [Nat.pow_one] using hbase
  | succ n ih =>
    rcases ih with ⟨t, ht_eq, ht_mod, _⟩
    rcases pow_lift_step hq_odd hq3 ht_eq with ⟨t', ht'_eq, ht'_mod⟩
    have hpow : (2 ^ d) ^ (q ^ (n + 1)) = ((2 ^ d) ^ (q ^ n)) ^ q := by
      rw [Nat.pow_succ, Nat.pow_mul]
    have hmod_eq : t' % q = ((2 ^ d - 1) / q) % q := by rw [ht'_mod, ht_mod]
    have hndvd' : ¬ q ∣ t' := by
      intro hd
      have h0 : t' % q = 0 := Nat.mod_eq_zero_of_dvd hd
      rw [hmod_eq] at h0
      exact hndvd (Nat.dvd_of_mod_eq_zero h0)
    exact ⟨t', by rw [hpow]; exact ht'_eq, hmod_eq, hndvd'⟩

theorem pow_d_pow_q_mod_one {q d r : Nat} (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q)
    (h1 : (2 ^ d) % q = 1) (h2 : (2 ^ d) % (q ^ 2) ≠ 1) (hndvd : ¬ q ∣ ((2 ^ d - 1) / q)) :
    (2 ^ d) ^ (q ^ r) % q ^ (r + 1) = 1 := by
  rcases pow_lift_order hq_odd hq3 h1 h2 hndvd r with ⟨t, ht_eq, _, _⟩
  rw [ht_eq, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by have := pow_ge_base (q := q) (r := r + 1) (by omega) (by omega); omega)

/-- Exact order of `2^d mod q^(r+1)` under `e_q = 1` and `gcd((2^d - 1)/q, q) = 1`:
`(2^d)^k ≡ 1 (mod q^(r+1)) ↔ q^r ∣ k`. -/
theorem pow_d_pow_q_mod_eq_one_iff {q d : Nat} (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q)
    (h1 : (2 ^ d) % q = 1) (h2 : (2 ^ d) % (q ^ 2) ≠ 1)
    (hndvd : ¬ q ∣ ((2 ^ d - 1) / q))
    (hcop : Nat.gcd ((2 ^ d - 1) / q) q = 1) (r k : Nat) :
    (2 ^ d) ^ k % q ^ (r + 1) = 1 ↔ q ^ r ∣ k := by
  induction r generalizing k with
  | zero =>
    constructor
    · intro _; exact Nat.one_dvd k
    · intro _
      simp only [Nat.zero_add, Nat.pow_one]
      exact pow_mod_eq_one_of_base h1 (by omega) k
  | succ n ih =>
    constructor
    · intro hk
      have hprev : (2 ^ d) ^ k % q ^ (n + 1) = 1 := by
        have hdvd : q ^ (n + 1) ∣ q ^ (n + 2) := pow_dvd_pow q (by omega)
        rw [← Nat.mod_mod_of_dvd ((2 ^ d) ^ k) hdvd, hk]
        exact Nat.mod_eq_of_lt (by
          have := pow_ge_base (q := q) (r := n + 1) (by omega) (by omega); omega)
      rcases (ih k).mp hprev with ⟨m, rfl⟩
      let u := m / q
      let s := m % q
      have hm : m = q * u + s := (Nat.div_add_mod m q).symm
      have hs : s < q := Nat.mod_lt m (by omega)
      have hk_split : q ^ n * m = q ^ (n + 1) * u + q ^ n * s := by
        calc
          q ^ n * m = q ^ n * (q * u + s) := by rw [hm]
          _ = q ^ n * q * u + q ^ n * s := by rw [Nat.mul_add, ← Nat.mul_assoc]
          _ = q ^ (n + 1) * u + q ^ n * s := by rw [← Nat.pow_succ]
      rw [hk_split, Nat.pow_add, Nat.pow_mul, Nat.pow_mul] at hk
      have hgt2 : 1 < q ^ (n + 2) := by
        have := pow_ge_base (q := q) (r := n + 2) (by omega) (by omega); omega
      have hu1 : ((2 ^ d) ^ q ^ (n + 1)) ^ u % q ^ (n + 2) = 1 :=
        pow_mod_eq_one_of_base (pow_d_pow_q_mod_one hq_odd hq3 h1 h2 hndvd) hgt2 u
      rw [Nat.mul_mod, hu1, Nat.one_mul, Nat.mod_mod] at hk
      rcases pow_lift_order hq_odd hq3 h1 h2 hndvd n with ⟨t, ht_eq, ht_mod, _⟩
      have hsq_mod : ((2 ^ d) ^ q ^ n) ^ s % q ^ (n + 2) = (1 + s * t * q ^ (n + 1)) % q ^ (n + 2) := by
        rw [ht_eq]
        rcases one_add_pow_expand (t * q ^ (n + 1)) s with ⟨w, hw⟩
        rw [hw]
        have hsq_dvd : q ^ (n + 2) ∣ (s * (s - 1) / 2) * (t * q ^ (n + 1)) ^ 2 := by
          refine ⟨(s * (s - 1) / 2) * t ^ 2 * q ^ n, ?_⟩
          have hq1 : q ^ (n + 1) = q * q ^ n := pow_pred_mul q (by omega)
          have hq2 : q ^ (n + 2) = q * q ^ (n + 1) := pow_pred_mul q (by omega)
          rw [sq_mul_nat, sq_eq_mul (q ^ (n + 1)), hq2]
          conv => lhs; rhs; rhs; lhs; rw [hq1]
          ac_rfl
        have hcb_dvd : q ^ (n + 2) ∣ w * (t * q ^ (n + 1)) ^ 3 := by
          have hle : n + 2 ≤ 3 * (n + 1) := by omega
          rcases pow_dvd_pow q hle with ⟨z, hz⟩
          have hpow3 : (t * q ^ (n + 1)) ^ 3 = t ^ 3 * q ^ (3 * (n + 1)) := by
            have hmul_pow : ∀ x y : Nat, (x * y) ^ 3 = x ^ 3 * y ^ 3 := by
              intro x y
              simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
              ac_rfl
            rw [hmul_pow, ← Nat.pow_mul]
            congr 2; omega
          rw [hpow3, hz]
          refine ⟨w * t ^ 3 * z, ?_⟩
          ac_rfl
        rcases hsq_dvd with ⟨v1, hv1⟩
        rcases hcb_dvd with ⟨v2, hv2⟩
        rw [hv1, hv2, ← Nat.mul_assoc s t (q ^ (n + 1))]
        have hsum : 1 + s * t * q ^ (n + 1) + q ^ (n + 2) * v1 + q ^ (n + 2) * v2 =
            (1 + s * t * q ^ (n + 1)) + (v1 + v2) * q ^ (n + 2) := by
          rw [Nat.add_mul, Nat.mul_comm v1 (q ^ (n + 2)), Nat.mul_comm v2 (q ^ (n + 2))]
          omega
        rw [hsum, Nat.add_mul_mod_self_right]
      rw [hsq_mod] at hk
      have hst_zero : (s * t * q ^ (n + 1)) % q ^ (n + 2) = 0 := by
        have h0 : (s * t * q ^ (n + 1) + 1) % q ^ (n + 2) = (0 + 1) % q ^ (n + 2) := by
          rw [Nat.add_comm (s * t * q ^ (n + 1)) 1, Nat.zero_add, hk, Nat.mod_eq_of_lt hgt2]
        exact mod_add_cancel (pow_pos_of_pos (by omega) (n + 2)) h0
      have hq_split : q ^ (n + 2) = q ^ (n + 1) * q := Nat.pow_succ q (n + 1)
      rw [Nat.mul_comm (s * t) (q ^ (n + 1)), hq_split, Nat.mul_mod_mul_left] at hst_zero
      have hst_mod : q ^ (n + 1) * ((s * t) % q) = q ^ (n + 1) * 0 := by
        simpa using hst_zero
      have hq_dvd_st : q ∣ s * t :=
        Nat.dvd_of_mod_eq_zero (Nat.eq_of_mul_eq_mul_left (pow_pos_of_pos (by omega) (n + 1)) hst_mod)
      have hcop_t : Nat.gcd q t = 1 := by
        rw [Nat.gcd_comm, gcd_of_mod_eq ht_mod, hcop]
      have hq_dvd_s : q ∣ s := dvd_of_coprime_dvd_mul_left hcop_t (by rw [Nat.mul_comm]; exact hq_dvd_st)
      have hs0 : s = 0 := Nat.eq_zero_of_dvd_of_lt hq_dvd_s hs
      refine ⟨u, ?_⟩
      rw [hm, hs0, Nat.add_zero, ← Nat.mul_assoc, ← Nat.pow_succ]
    · rintro ⟨u, rfl⟩
      rw [Nat.pow_mul]
      have hgt2 : 1 < q ^ (n + 2) := by
        have := pow_ge_base (q := q) (r := n + 2) (by omega) (by omega); omega
      exact pow_mod_eq_one_of_base (pow_d_pow_q_mod_one hq_odd hq3 h1 h2 hndvd) hgt2 u

/-- Exact multiplicative order of `2 mod q^r` is `d * q^(r - 1)` when `d = ord_q(2)` and `e_q = 1`. -/
theorem ord_q_pow2 {q d r v : Nat} (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q)
    (hd1 : 1 ≤ d) (hord : ∀ j, 1 ≤ j → j < d → (2 ^ j) % q ≠ 1)
    (h1 : (2 ^ d) % q = 1) (h2 : (2 ^ d) % (q ^ 2) ≠ 1)
    (hndvd : ¬ q ∣ ((2 ^ d - 1) / q))
    (hcop : Nat.gcd ((2 ^ d - 1) / q) q = 1)
    (hr : 1 ≤ r) (hv1 : 1 ≤ v) (hv2 : v < d * q ^ (r - 1)) :
    (2 ^ v) % q ^ r ≠ 1 := by
  intro hv
  have hv_q : (2 ^ v) % q = 1 := by
    rw [← Nat.mod_mod_of_dvd (2 ^ v) (pow_dvd_base q hr), hv]
    exact Nat.mod_eq_of_lt (by omega)
  let k := v / d
  let rem := v % d
  have hv_eq : v = d * k + rem := (Nat.div_add_mod v d).symm
  have hrem_lt : rem < d := Nat.mod_lt v (by omega)
  have hrem_mod : (2 ^ rem) % q = 1 := by
    rw [hv_eq, Nat.pow_add, Nat.pow_mul, Nat.mul_mod,
        pow_mod_eq_one_of_base h1 (by omega) k, Nat.one_mul, Nat.mod_mod] at hv_q
    exact hv_q
  have hrem0 : rem = 0 := by
    by_cases h0 : rem = 0
    · exact h0
    · exact absurd hrem_mod (hord rem (by omega) hrem_lt)
  have hv_dk : v = d * k := by omega
  have hk1 : 1 ≤ k := by
    by_cases hk0 : k = 0
    · rw [hk0, Nat.mul_zero] at hv_dk; omega
    · exact Nat.pos_of_ne_zero hk0
  have hk_lt : k < q ^ (r - 1) := by
    by_cases hge : q ^ (r - 1) ≤ k
    · have : d * q ^ (r - 1) ≤ d * k := Nat.mul_le_mul_left d hge
      omega
    · omega
  have hdk_mod : (2 ^ d) ^ k % q ^ ((r - 1) + 1) = 1 := by
    have heq : (r - 1) + 1 = r := by omega
    rw [heq, ← Nat.pow_mul, ← hv_dk]
    exact hv
  rcases (pow_d_pow_q_mod_eq_one_iff hq_odd hq3 h1 h2 hndvd hcop (r - 1) k).mp hdk_mod with ⟨t, ht⟩
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · rw [Nat.mul_zero] at ht; omega
  · have hle : q ^ (r - 1) ≤ k := by rw [ht]; exact Nat.le_mul_of_pos_right _ htp
    omega

theorem sigmaQ_period_mod {q c d : Nat} (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q)
    (h1 : (2 ^ d) % q = 1) (h2 : (2 ^ d) % (q ^ 2) ≠ 1) (hndvd : ¬ q ∣ ((2 ^ d - 1) / q))
    (r x : Nat) :
    sigmaQIter q c d (q ^ r) x % q ^ r = x % q ^ r := by
  have hdvd : q ∣ 2 ^ d - 1 := by
    have h2pos : 1 ≤ 2 ^ d := pow2_pos d
    have hdiv := (Nat.div_add_mod (2 ^ d) q).symm
    rw [h1] at hdiv
    exact ⟨2 ^ d / q, by omega⟩
  have hconj := sigmaQ_iter_conj (c := c) hdvd (q ^ r) x
  rcases pow_lift_order hq_odd hq3 h1 h2 hndvd r with ⟨t, ht_eq, _, _⟩
  rw [Nat.mul_comm (q ^ r) d, Nat.pow_mul, ht_eq] at hconj
  have hq_split : q ^ (r + 1) = q * q ^ r := pow_pred_mul q (by omega)
  have h3eq : q * sigmaQIter q c d (q ^ r) x + c =
      q * (x + t * (q * x + c) * q ^ r) + c := by
    rw [hconj, hq_split, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_add q x (t * (q * x + c) * q ^ r)]
    have hmul : t * (q * q ^ r) * (q * x + c) = q * (t * (q * x + c) * q ^ r) := by ac_rfl
    rw [hmul]; ac_rfl
  have heq : sigmaQIter q c d (q ^ r) x = x + t * (q * x + c) * q ^ r :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by omega)
  rw [heq, Nat.add_mul_mod_self_right]

theorem sigmaQ_exact_period_iff {q c d : Nat} (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q)
    (hc : Nat.gcd q c = 1)
    (h1 : (2 ^ d) % q = 1) (h2 : (2 ^ d) % (q ^ 2) ≠ 1)
    (hndvd : ¬ q ∣ ((2 ^ d - 1) / q))
    (hcop : Nat.gcd ((2 ^ d - 1) / q) q = 1)
    (r k x : Nat) :
    sigmaQIter q c d k x % q ^ r = x % q ^ r ↔ q ^ r ∣ k := by
  have hdvd : q ∣ 2 ^ d - 1 := by
    have h2pos : 1 ≤ 2 ^ d := pow2_pos d
    have hdiv := (Nat.div_add_mod (2 ^ d) q).symm
    rw [h1] at hdiv
    exact ⟨2 ^ d / q, by omega⟩
  constructor
  · intro hk
    have hq_eq : (q * sigmaQIter q c d k x + c) % q ^ (r + 1) = (q * x + c) % q ^ (r + 1) :=
      (q_mul_add_c_mod_eq_iff (by omega) (by omega)).mpr hk
    rw [sigmaQ_iter_conj hdvd, Nat.mul_comm k d, Nat.pow_mul] at hq_eq
    have hcop_qxc : Nat.gcd q (q * x + c) = 1 := by
      have hmod : (q * x + c) % q = c % q := by rw [Nat.mul_add_mod_self_left]
      rw [Nat.gcd_comm, gcd_of_mod_eq hmod, Nat.gcd_comm, hc]
    have hpow_eq : (2 ^ d) ^ k % q ^ (r + 1) = (1 : Nat) % q ^ (r + 1) := by
      have hq_eq' : ((2 ^ d) ^ k * (q * x + c)) % q ^ (r + 1) =
          (1 * (q * x + c)) % q ^ (r + 1) := by simpa using hq_eq
      exact mod_pow_mul_cancel_coprime hcop_qxc hq_eq'
    have hgt : 1 < q ^ (r + 1) := by
      have := pow_ge_base (q := q) (r := r + 1) (by omega) (by omega); omega
    rw [Nat.mod_eq_of_lt hgt] at hpow_eq
    exact (pow_d_pow_q_mod_eq_one_iff hq_odd hq3 h1 h2 hndvd hcop r k).mp hpow_eq
  · rintro ⟨u, rfl⟩
    induction u with
    | zero => simp [sigmaQIter]
    | succ t ih =>
      rw [Nat.mul_succ, Nat.add_comm, sigmaQIter_add,
          sigmaQ_period_mod hq_odd hq3 h1 h2 hndvd r, ih]

theorem sigmaQ_orbit_injective {q c d : Nat} (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q)
    (hc : Nat.gcd q c = 1)
    (h1 : (2 ^ d) % q = 1) (h2 : (2 ^ d) % (q ^ 2) ≠ 1)
    (hndvd : ¬ q ∣ ((2 ^ d - 1) / q))
    (hcop : Nat.gcd ((2 ^ d - 1) / q) q = 1) (r x : Nat) :
    ∀ j k, j < q ^ r → k < q ^ r →
      sigmaQIter q c d j x % q ^ r = sigmaQIter q c d k x % q ^ r → j = k := by
  intro j k hj hk hEq
  by_cases hjk : j ≤ k
  · have hk' : k = (k - j) + j := by omega
    rw [hk', sigmaQIter_add] at hEq
    rcases (sigmaQ_exact_period_iff hq_odd hq3 hc h1 h2 hndvd hcop r (k - j) _).mp hEq.symm with ⟨t, ht⟩
    have ht0 : t = 0 := by
      by_cases hpos : 0 < t
      · have hle : q ^ r ≤ k - j := by rw [ht]; exact Nat.le_mul_of_pos_right _ hpos
        omega
      · omega
    rw [ht0, Nat.mul_zero] at ht
    omega
  · have hj' : j = (j - k) + k := by omega
    rw [hj', sigmaQIter_add] at hEq
    rcases (sigmaQ_exact_period_iff hq_odd hq3 hc h1 h2 hndvd hcop r (j - k) _).mp hEq with ⟨t, ht⟩
    have ht0 : t = 0 := by
      by_cases hpos : 0 < t
      · have hle : q ^ r ≤ j - k := by rw [ht]; exact Nat.le_mul_of_pos_right _ hpos
        omega
      · omega
    rw [ht0, Nat.mul_zero] at ht
    omega

theorem sigmaQ_orbit_surjective {q c d : Nat} (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q)
    (hc : Nat.gcd q c = 1)
    (h1 : (2 ^ d) % q = 1) (h2 : (2 ^ d) % (q ^ 2) ≠ 1)
    (hndvd : ¬ q ∣ ((2 ^ d - 1) / q))
    (hcop : Nat.gcd ((2 ^ d - 1) / q) q = 1) (r x : Nat) :
    ∀ y, y < q ^ r → ∃ k, k < q ^ r ∧ sigmaQIter q c d k x % q ^ r = y := by
  apply fin_injective_surjective (q ^ r) (fun k => sigmaQIter q c d k x % q ^ r)
  · intro i _; exact Nat.mod_lt _ (pow_pos_of_pos (by omega) r)
  · exact sigmaQ_orbit_injective hq_odd hq3 hc h1 h2 hndvd hcop r x

/-! ## Section 2 — Constructive Bézout `c`-Conjugacy & Generalized Kernel `K_r_gen` -/

/-- Constructive multiplication-by-`c` map modulo `M`. -/
def phi_c (M c y : Nat) : Nat := (c * y) % M

/-- Finite cleared-denominator generalized transfer kernel `K_r^(q,c)(m, y)` on `Z / q^r Z`. -/
def K_r_gen (r q c P m y : Nat) : Nat :=
  sumRange P (fun i =>
    let v := i + 1
    if (2 ^ v * y) % q ^ r = (q * m + c) % q ^ r then 2 ^ (P - v) else 0)

/-- `k`-fold matrix iterate of `K_r_gen`. -/
def K_r_gen_iter : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, r, q, _, _, m, y => if m % q ^ r = y % q ^ r then 1 else 0
  | k + 1, r, q, c, P, m, y =>
    sumRange (q ^ r) (fun z => K_r_gen r q c P m z * K_r_gen_iter k r q c P z y)

/-- Cleared-denominator stationarity predicate for `K_r_gen`. -/
def IsStationaryGen (r q c P : Nat) (w : Nat → Nat) : Prop :=
  ∀ y, y < q ^ r → (2 ^ P - 1) * w y = sumRange (q ^ r) (fun m => w m * K_r_gen r q c P m y)

/-- Active `2`-power coset membership test `y ∈ c ⟨2⟩ mod q`. -/
def isActiveCosetQ (q c d y : Nat) : Bool :=
  anyRange d (fun j => (2 ^ (j + 1) * y) % q == c % q)

/-- Common-denominator level-`(r-1)` marginal `p(m') = ∑_{t=0}^{q-1} w(m' + t * q^(r-1))`. -/
def marginalGen (w : Nat → Nat) (q r m' : Nat) : Nat :=
  sumRange q (fun t => w (m' + t * q ^ (r - 1)))

/-- Left inverse property for constructive Bézout witness `c * u % M = 1`. -/
theorem phi_c_left_inv {M c u y : Nat} (hinv : (c * u) % M = 1) :
    phi_c M u (phi_c M c y) = y % M := by
  dsimp [phi_c]
  rw [Nat.mul_mod u ((c * y) % M) M, Nat.mod_mod, ← Nat.mul_mod,
      ← Nat.mul_assoc, Nat.mul_comm u c, Nat.mul_mod (c * u) y M, hinv, Nat.one_mul, Nat.mod_mod]

/-- Right inverse property for constructive Bézout witness `c * u % M = 1`. -/
theorem phi_c_right_inv {M c u y : Nat} (hinv : (c * u) % M = 1) :
    phi_c M c (phi_c M u y) = y % M := by
  have hinv' : (u * c) % M = 1 := by rw [Nat.mul_comm]; exact hinv
  exact phi_c_left_inv hinv'

theorem phi_c_bijective {M c u : Nat} (hM : 0 < M) (hinv : (c * u) % M = 1) :
    (∀ i, i < M → phi_c M c i < M) ∧
    (∀ i j, i < M → j < M → phi_c M c i = phi_c M c j → i = j) ∧
    (∀ y, y < M → ∃ i, i < M ∧ phi_c M c i = y) := by
  refine ⟨fun i _ => Nat.mod_lt _ hM, ?_, ?_⟩
  · intro i j hi hj hEq
    have h := congrArg (phi_c M u) hEq
    rw [phi_c_left_inv hinv, phi_c_left_inv hinv, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    exact h
  · intro y hy
    refine ⟨phi_c M u y, Nat.mod_lt _ hM, ?_⟩
    rw [phi_c_right_inv hinv, Nat.mod_eq_of_lt hy]

/-- Constructive `Fin (q^r)` bijection form of `phi_c`. -/
theorem phi_c_fin_bijective {q r c u : Nat} (hq : 0 < q) (hinv : (c * u) % q ^ r = 1) :
    let f : Fin (q ^ r) → Fin (q ^ r) := fun i => ⟨phi_c (q ^ r) c i.val, Nat.mod_lt _ (pow_pos_of_pos hq r)⟩
    let g : Fin (q ^ r) → Fin (q ^ r) := fun i => ⟨phi_c (q ^ r) u i.val, Nat.mod_lt _ (pow_pos_of_pos hq r)⟩
    (∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i) := by
  refine ⟨fun i => Fin.ext ?_, fun i => Fin.ext ?_⟩
  · simp [phi_c_left_inv hinv, Nat.mod_eq_of_lt i.isLt]
  · simp [phi_c_right_inv hinv, Nat.mod_eq_of_lt i.isLt]

/-- Exact `c`-conjugacy of the generalized transfer kernel under constructive `c * u % q^r = 1`. -/
theorem K_r_gen_conj {r q c u P m y : Nat} (hinv : (c * u) % q ^ r = 1) :
    K_r_gen r q c P ((c * m) % q ^ r) ((c * y) % q ^ r) = K_r_gen r q 1 P m y := by
  dsimp [K_r_gen]
  apply sumRange_congr
  intro i _
  have hiff : (2 ^ (i + 1) * ((c * y) % q ^ r)) % q ^ r = (q * ((c * m) % q ^ r) + c) % q ^ r ↔
      (2 ^ (i + 1) * y) % q ^ r = (q * m + 1) % q ^ r := by
    have hL : (2 ^ (i + 1) * ((c * y) % q ^ r)) % q ^ r = (c * (2 ^ (i + 1) * y)) % q ^ r := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_comm (2 ^ (i + 1)) c, Nat.mul_assoc]
    have hR : (q * ((c * m) % q ^ r) + c) % q ^ r = (c * (q * m + 1)) % q ^ r := by
      rw [Nat.add_mod, Nat.mul_mod q ((c * m) % q ^ r), Nat.mod_mod, ← Nat.mul_mod,
          ← Nat.add_mod, Nat.mul_add c (q * m) 1, Nat.mul_one, ← Nat.mul_assoc q c m,
          Nat.mul_comm q c, Nat.mul_assoc c q m]
    rw [hL, hR]
    constructor
    · exact mod_mul_cancel_of_inv hinv
    · exact mod_mul_left_congr
  by_cases hcond : (2 ^ (i + 1) * y) % q ^ r = (q * m + 1) % q ^ r
  · simp [hcond, hiff.mpr hcond]
  · have hne : (2 ^ (i + 1) * ((c * y) % q ^ r)) % q ^ r ≠ (q * ((c * m) % q ^ r) + c) % q ^ r :=
      fun h => hcond (hiff.mp h)
    simp only [hcond, hne, ↓reduceIte]

/-- Constructive self-inverse witness for `c_mod = q^r - 1` (covering `3n - 1` without truncation). -/
theorem neg_one_mod_self_inv {q r : Nat} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    ((q ^ r - 1) * (q ^ r - 1)) % q ^ r = 1 := by
  have hM : 2 ≤ q ^ r := by
    have := pow_ge_base (q := q) (r := r) (by omega) hr; omega
  have hsq : (q ^ r - 1) * (q ^ r - 1) = (q ^ r - 2) * q ^ r + 1 := by
    have h1 : (q ^ r - 1) * (q ^ r - 1) = (q ^ r - 1) * q ^ r - (q ^ r - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have h2 : (q ^ r - 1) * q ^ r = (q ^ r - 2) * q ^ r + q ^ r := by
      have : q ^ r - 1 = (q ^ r - 2) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    rw [h1, h2]
    omega
  rw [hsq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Exact conjugacy for `c_mod = q^r - 1` (covering `3n - 1` in `Nat` with zero truncation). -/
theorem K_r_gen_conj_neg_one {q r P m y : Nat} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    K_r_gen r q (q ^ r - 1) P (((q ^ r - 1) * m) % q ^ r) (((q ^ r - 1) * y) % q ^ r) =
      K_r_gen r q 1 P m y :=
  K_r_gen_conj (neg_one_mod_self_inv hq hr)

/-- Exact `Int` equivalence justifying `c_mod = q^r - 1` for `q * m - 1` (e.g. `3n - 1`). -/
theorem neg_one_int_congr_iff {q r v m y : Nat} (hq : 1 ≤ q) :
    ((2 ^ v * y : Int) - (q * m - 1 : Int)) % (q ^ r : Int) = 0 ↔
      (2 ^ v * y) % q ^ r = (q * m + (q ^ r - 1)) % q ^ r := by
  have hM : (1 : Nat) ≤ q ^ r := pow_pos_of_pos hq r
  have hsub_cast : ((q ^ r - 1 : Nat) : Int) = ((q ^ r : Nat) : Int) - 1 := by
    rw [Int.ofNat_sub hM]; rfl
  have hqr_cast : ((q ^ r : Nat) : Int) = (q : Int) ^ r := Int.natCast_pow q r
  have hshift : (2 ^ v * y : Int) - (q * m - 1 : Int) =
      ((2 ^ v * y : Int) - ((q * m + (q ^ r - 1) : Nat) : Int)) + (q : Int) ^ r := by
    rw [Int.natCast_add, hsub_cast, hqr_cast]
    omega
  have hmod : (((2 ^ v * y : Int) - (q * m - 1 : Int)) % (q ^ r : Int)) =
      (((2 ^ v * y : Int) - ((q * m + (q ^ r - 1) : Nat) : Int)) % (q ^ r : Int)) := by
    rw [hshift]
    exact Int.add_emod_right _ _
  rw [hmod]
  have hcast : ∀ a b M : Nat, ((a : Int) - (b : Int)) % (M : Int) = 0 ↔ a % M = b % M := by
    intro a b M
    constructor
    · intro h
      rcases Int.dvd_of_emod_eq_zero h with ⟨k, hk⟩
      have hba : (a : Int) = (b : Int) + (M : Int) * k := by omega
      have hmod_int : (a : Int) % (M : Int) = (b : Int) % (M : Int) := by
        rw [hba, Int.add_mul_emod_self_left]
      rw [← Int.natCast_emod, ← Int.natCast_emod] at hmod_int
      exact Int.ofNat.inj hmod_int
    · intro h
      have hmod_int : (a : Int) % (M : Int) = (b : Int) % (M : Int) := by
        rw [← Int.natCast_emod, ← Int.natCast_emod, h]
      have hsub := Int.sub_emod (a : Int) (b : Int) (M : Int)
      rw [hmod_int, Int.sub_self, Int.zero_emod] at hsub
      exact hsub
  have hA : ((2 ^ v * y : Int)) = ((2 ^ v * y : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_pow]; rfl
  rw [hA, ← hqr_cast]
  exact hcast (2 ^ v * y) (q * m + (q ^ r - 1)) (q ^ r)

/-- Stationarity invariance under constructive Bézout `c`-conjugacy. -/
theorem isStationaryGen_conj {r q c u P : Nat} {w : Nat → Nat} (hq : 0 < q)
    (hinv : (c * u) % q ^ r = 1) (hw : IsStationaryGen r q 1 P w) :
    IsStationaryGen r q c P (fun y => w ((u * y) % q ^ r)) := by
  have hM : 0 < q ^ r := pow_pos_of_pos hq r
  intro y hy
  let y0 := (u * y) % q ^ r
  have hy0 : y0 < q ^ r := Nat.mod_lt _ hM
  have hy_eq : (c * y0) % q ^ r = y := by
    dsimp [y0]
    exact (phi_c_right_inv hinv).trans (Nat.mod_eq_of_lt hy)
  have hstat := hw y0 hy0
  rw [hstat]
  have hbij := phi_c_bijective hM hinv
  have hperm := sumRange_perm (q ^ r) (phi_c (q ^ r) c)
    (fun m => w ((u * m) % q ^ r) * K_r_gen r q c P m y) hbij.1 hbij.2.1
  rw [← hperm]
  apply sumRange_congr
  intro m hm
  have hm_eq : (u * phi_c (q ^ r) c m) % q ^ r = m := by
    exact (phi_c_left_inv hinv).trans (Nat.mod_eq_of_lt hm)
  rw [hm_eq, ← hy_eq]
  change w m * K_r_gen r q 1 P m y0 = w m * K_r_gen r q c P ((c * m) % q ^ r) ((c * y0) % q ^ r)
  rw [K_r_gen_conj hinv]

/-- Exact preservation of any `sumRange (q^r)` power sum (including mass `k = 1` and `L^2` `k = 2`). -/
theorem conj_preserves_sum_pow {r q c u k : Nat} (hq : 0 < q)
    (hinv : (c * u) % q ^ r = 1) (w : Nat → Nat) :
    sumRange (q ^ r) (fun y => (w ((u * y) % q ^ r)) ^ k) = sumRange (q ^ r) (fun y => (w y) ^ k) := by
  have hM : 0 < q ^ r := pow_pos_of_pos hq r
  have hinv' : (u * c) % q ^ r = 1 := by rw [Nat.mul_comm]; exact hinv
  have hbij := phi_c_bijective hM hinv'
  exact sumRange_perm (q ^ r) (phi_c (q ^ r) u) (fun y => (w y) ^ k) hbij.1 hbij.2.1

/-- Exact agreement between `K_r_gen` at `(q, c, P) = (3, 1, P_r r)` and `H010.K_r`. -/
theorem K_r_gen_eq_H010 (r m y : Nat) (hr : 1 ≤ r) :
    K_r_gen r 3 1 (P_r r) m y = K_r r m y := by
  have hdvd3 : 3 ∣ 3 ^ r := pow_dvd_base 3 hr
  dsimp [K_r_gen, K_r]
  by_cases hy0 : y % 3 = 0
  · simp only [hy0, ↓reduceIte]
    symm
    calc
      0 = sumRange (P_r r) (fun _ => 0) := (sumRange_zero_fun (P_r r)).symm
      _ = sumRange (P_r r) (fun i =>
            if (2 ^ (i + 1) * y) % 3 ^ r = (3 * m + 1) % 3 ^ r then
              2 ^ (P_r r - (i + 1))
            else 0) := by
          apply sumRange_congr
          intro i _
          have hne : (2 ^ (i + 1) * y) % 3 ^ r ≠ (3 * m + 1) % 3 ^ r := by
            intro heq
            have hmod3 := congrArg (fun t => t % 3) heq
            rw [Nat.mod_mod_of_dvd _ hdvd3, Nat.mod_mod_of_dvd _ hdvd3,
                Nat.mul_mod (2 ^ (i + 1)) y 3, hy0] at hmod3
            omega
          simp [hne]
  · simp only [hy0, ↓reduceIte]

/-! ## Section 3 — Row Sum, Nilpotency, Doubling, Universal `L^2`, `q ≥ 5` & `m_*` -/

theorem K_r_gen_mod_prev {r q c P m1 m2 y : Nat} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hm : m1 % q ^ (r - 1) = m2 % q ^ (r - 1)) :
    K_r_gen r q c P m1 y = K_r_gen r q c P m2 y := by
  have hm_eq := (q_mul_add_c_mod_eq_iff (c := c) hq hr).mpr hm
  dsimp [K_r_gen]
  apply sumRange_congr
  intro i _
  rw [hm_eq]

/-- Row sum of `K_r_gen` equals `2 ^ P - 1` for any odd `q ≥ 1`. -/
theorem K_r_gen_row_sum {r q c P m : Nat} (hq_odd : q % 2 = 1) (hq1 : 1 ≤ q) :
    sumRange (q ^ r) (fun y => K_r_gen r q c P m y) = 2 ^ P - 1 := by
  dsimp [K_r_gen]
  rw [sumRange_swap]
  have hinner : sumRange P (fun i => sumRange (q ^ r) (fun y =>
      if (2 ^ (i + 1) * y) % q ^ r = (q * m + c) % q ^ r then 2 ^ (P - (i + 1)) else 0)) =
      sumRange P (fun i => 2 ^ (P - (i + 1))) := by
    apply sumRange_congr
    intro i _
    apply sumRange_unique_hit (fun y => (2 ^ (i + 1) * y) % q ^ r)
      ((q * m + c) % q ^ r) (2 ^ (P - (i + 1)))
    · intro y _; exact Nat.mod_lt _ (pow_pos_of_pos hq1 r)
    · intro a b ha hb hEq
      rw [Nat.mul_comm (2 ^ (i + 1)) a, Nat.mul_comm (2 ^ (i + 1)) b] at hEq
      have hmod := mod_pow_mul_cancel_coprime (gcd_two_pow_of_odd hq_odd (i + 1)) hEq
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
      exact hmod
    · exact Nat.mod_lt _ (pow_pos_of_pos hq1 r)
  rw [hinner, sumRange_pow2_eq]

/-- `k`-step iterate `K_r_gen_iter k r q c P m y` depends on `m` only through `m % q^(r - k)`. -/
theorem K_r_gen_iter_mod {r k q c P m1 m2 y : Nat} (hq_odd : q % 2 = 1) (hq1 : 1 ≤ q)
    (hk1 : 1 ≤ k) (hkr : k ≤ r) (hm : m1 % q ^ (r - k) = m2 % q ^ (r - k)) :
    K_r_gen_iter k r q c P m1 y = K_r_gen_iter k r q c P m2 y := by
  induction k generalizing m1 m2 y with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp only [K_r_gen_iter]
      apply sumRange_congr
      intro z _
      rw [K_r_gen_mod_prev hq1 (by omega) hm]
    · have hn1 : 1 ≤ n := by omega
      have hnr : n ≤ r := by omega
      simp only [K_r_gen_iter]
      let M := q ^ (r - n)
      have hsplit_r : q ^ r = q ^ n * M := by
        have h := pow_mul_split q (a := r - n) (b := r) (by omega)
        have hsub : r - (r - n) = n := by omega
        rw [hsub] at h
        exact h
      have hrn_ge1 : 1 ≤ r - n := by omega
      have hrn_sub : r - n - 1 = r - (n + 1) := by omega
      have hm_prev : (q * m1 + c) % M = (q * m2 + c) % M := by
        apply (q_mul_add_c_mod_eq_iff hq1 hrn_ge1).mpr
        rw [hrn_sub]
        exact hm
      have hrew : ∀ m, sumRange (q ^ r) (fun z => K_r_gen r q c P m z * K_r_gen_iter n r q c P z y) =
          sumRange M (fun z0 =>
            sumRange (q ^ n) (fun t => K_r_gen r q c P m (t * M + z0)) *
              K_r_gen_iter n r q c P z0 y) := by
        intro m
        rw [hsplit_r, sumRange_mul_split]
        have hcongr : sumRange (q ^ n) (fun t => sumRange M (fun z0 =>
            K_r_gen r q c P m (t * M + z0) * K_r_gen_iter n r q c P (t * M + z0) y)) =
            sumRange (q ^ n) (fun t => sumRange M (fun z0 =>
              K_r_gen r q c P m (t * M + z0) * K_r_gen_iter n r q c P z0 y)) := by
          apply sumRange_congr
          intro t _
          apply sumRange_congr
          intro z0 _
          have hmodz : (t * M + z0) % M = z0 % M := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right]
          rw [ih hn1 hnr hmodz]
        rw [hcongr, sumRange_swap]
        apply sumRange_congr
        intro z0 _
        rw [sumRange_mul_right]
      rw [hrew m1, hrew m2]
      apply sumRange_congr
      intro z0 _
      congr 1
      have hK_eq : ∀ m, sumRange (q ^ n) (fun t => K_r_gen r q c P m (t * M + z0)) =
          sumRange P (fun i =>
            if (2 ^ (i + 1) * z0) % M = (q * m + c) % M then 2 ^ (P - (i + 1)) else 0) := by
        intro m
        dsimp [K_r_gen]
        rw [sumRange_swap]
        apply sumRange_congr
        intro i _
        have hdvdM : M ∣ q ^ r := ⟨q ^ n, by rw [hsplit_r, Nat.mul_comm]⟩
        by_cases hMmatch : (2 ^ (i + 1) * z0) % M = (q * m + c) % M
        · simp only [hMmatch, ↓reduceIte]
          let rem := (2 ^ (i + 1) * z0) % M
          have hrem_lt : rem < M := Nat.mod_lt _ (pow_pos_of_pos hq1 (r - n))
          let Q1 := (2 ^ (i + 1) * z0) / M
          let Q2 := (q * m + c) / M
          have hdec1 : 2 ^ (i + 1) * z0 = Q1 * M + rem := by
            change 2 ^ (i + 1) * z0 = (2 ^ (i + 1) * z0 / M) * M + (2 ^ (i + 1) * z0) % M
            rw [Nat.mul_comm (2 ^ (i + 1) * z0 / M) M]
            exact (Nat.div_add_mod (2 ^ (i + 1) * z0) M).symm
          have hdec2 : q * m + c = Q2 * M + rem := by
            have h := (Nat.div_add_mod (q * m + c) M).symm
            change q * m + c = M * Q2 + (q * m + c) % M at h
            rw [← hMmatch, Nat.mul_comm M Q2] at h
            exact h
          have hqn_pos : 0 < q ^ n := pow_pos_of_pos hq1 n
          have hcongr_sum : sumRange (q ^ n) (fun t =>
              if (2 ^ (i + 1) * (t * M + z0)) % q ^ r = (q * m + c) % q ^ r then
                2 ^ (P - (i + 1))
              else 0) =
              sumRange (q ^ n) (fun t =>
                if (2 ^ (i + 1) * t + Q1) % q ^ n = Q2 % q ^ n then
                  2 ^ (P - (i + 1))
                else 0) := by
            apply sumRange_congr
            intro t _
            have hexp : 2 ^ (i + 1) * (t * M + z0) = (2 ^ (i + 1) * t + Q1) * M + rem := by
              calc
                2 ^ (i + 1) * (t * M + z0) = 2 ^ (i + 1) * (t * M) + 2 ^ (i + 1) * z0 :=
                  Nat.mul_add _ _ _
                _ = (2 ^ (i + 1) * t) * M + (Q1 * M + rem) := by
                  rw [← Nat.mul_assoc, hdec1]
                _ = (2 ^ (i + 1) * t + Q1) * M + rem := by
                  rw [← Nat.add_assoc, Nat.add_mul]
            rw [hexp, hdec2, hsplit_r, mul_add_mod_mul hrem_lt hqn_pos,
                mul_add_mod_mul hrem_lt hqn_pos]
            by_cases ht_eq : (2 ^ (i + 1) * t + Q1) % q ^ n = Q2 % q ^ n
            · simp [ht_eq]
            · have hne : ((2 ^ (i + 1) * t + Q1) % q ^ n) * M ≠ (Q2 % q ^ n) * M := by
                intro hmul_eq
                exact ht_eq (Nat.eq_of_mul_eq_mul_right (pow_pos_of_pos hq1 (r - n)) hmul_eq)
              simp [ht_eq, hne]
          rw [hcongr_sum]
          apply sumRange_unique_hit (fun t => (2 ^ (i + 1) * t + Q1) % q ^ n)
            (Q2 % q ^ n) (2 ^ (P - (i + 1)))
          · intro t _; exact Nat.mod_lt _ hqn_pos
          · intro a b ha hb hEq
            have hmod_cancel : (2 ^ (i + 1) * a) % q ^ n = (2 ^ (i + 1) * b) % q ^ n :=
              mod_add_cancel hqn_pos hEq
            rw [Nat.mul_comm (2 ^ (i + 1)) a, Nat.mul_comm (2 ^ (i + 1)) b] at hmod_cancel
            have hfin := mod_pow_mul_cancel_coprime (gcd_two_pow_of_odd hq_odd (i + 1)) hmod_cancel
            rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hfin
            exact hfin
          · exact Nat.mod_lt _ hqn_pos
        · simp only [hMmatch, ↓reduceIte]
          symm
          calc
            0 = sumRange (q ^ n) (fun _ => 0) := (sumRange_zero_fun (q ^ n)).symm
            _ = sumRange (q ^ n) (fun t =>
                  if (2 ^ (i + 1) * (t * M + z0)) % q ^ r = (q * m + c) % q ^ r then
                    2 ^ (P - (i + 1))
                  else 0) := by
                apply sumRange_congr
                intro t _
                have hne : (2 ^ (i + 1) * (t * M + z0)) % q ^ r ≠ (q * m + c) % q ^ r := by
                  intro heq
                  have h1 := congrArg (fun x => x % M) heq
                  rw [Nat.mod_mod_of_dvd _ hdvdM, Nat.mod_mod_of_dvd _ hdvdM] at h1
                  have ht0 : (2 ^ (i + 1) * (t * M + z0)) % M = (2 ^ (i + 1) * z0) % M := by
                    have hadd : 2 ^ (i + 1) * (t * M + z0) =
                        (2 ^ (i + 1) * t) * M + 2 ^ (i + 1) * z0 := by
                      rw [Nat.mul_add, ← Nat.mul_assoc]
                    rw [hadd, Nat.add_comm, Nat.add_mul_mod_self_right]
                  rw [ht0] at h1
                  exact hMmatch h1
                simp [hne]
      rw [hK_eq m1, hK_eq m2]
      apply sumRange_congr
      intro i _
      rw [hm_prev]

/-- `r`-step nilpotency of `K_r_gen`: every row of `K_r_gen^r` is identical. -/
theorem K_r_gen_nilpotent {r q c P m1 m2 y : Nat} (hq_odd : q % 2 = 1) (hq1 : 1 ≤ q) (hr : 1 ≤ r) :
    K_r_gen_iter r r q c P m1 y = K_r_gen_iter r r q c P m2 y := by
  apply K_r_gen_iter_mod hq_odd hq1 hr (Nat.le_refl r)
  rw [Nat.sub_self, Nat.pow_zero, Nat.mod_one, Nat.mod_one]

private theorem K_r_gen_iter_succ_right {k r q c P m y : Nat}
    (hm : m < q ^ r) (hy : y < q ^ r) :
    K_r_gen_iter (k + 1) r q c P m y =
      sumRange (q ^ r) (fun z => K_r_gen_iter k r q c P m z * K_r_gen r q c P z y) := by
  induction k generalizing m y with
  | zero =>
    simp only [K_r_gen_iter]
    have hL : sumRange (q ^ r) (fun z => K_r_gen r q c P m z *
        (if z % q ^ r = y % q ^ r then 1 else 0)) = K_r_gen r q c P m y := by
      have hcongr : sumRange (q ^ r) (fun z => K_r_gen r q c P m z *
          (if z % q ^ r = y % q ^ r then 1 else 0)) =
          sumRange (q ^ r) (fun z => if z = y then K_r_gen r q c P m y else 0) := by
        apply sumRange_congr
        intro z hz
        rw [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hy]
        by_cases hzy : z = y
        · subst hzy; simp
        · simp [hzy]
      rw [hcongr, sumRange_single hy]
    have hR : sumRange (q ^ r) (fun z =>
        (if m % q ^ r = z % q ^ r then 1 else 0) * K_r_gen r q c P z y) = K_r_gen r q c P m y := by
      have hcongr : sumRange (q ^ r) (fun z =>
          (if m % q ^ r = z % q ^ r then 1 else 0) * K_r_gen r q c P z y) =
          sumRange (q ^ r) (fun z => if z = m then K_r_gen r q c P m y else 0) := by
        apply sumRange_congr
        intro z hz
        rw [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hm]
        by_cases hzm : z = m
        · subst hzm; simp
        · have hne : m ≠ z := fun h => hzm h.symm
          simp [hzm, hne]
      rw [hcongr, sumRange_single hm]
    rw [hL, hR]
  | succ n ih =>
    simp only [K_r_gen_iter]
    have h1 : sumRange (q ^ r) (fun z => K_r_gen r q c P m z *
        sumRange (q ^ r) (fun u => K_r_gen r q c P z u * K_r_gen_iter n r q c P u y)) =
        sumRange (q ^ r) (fun z => K_r_gen r q c P m z *
          sumRange (q ^ r) (fun u => K_r_gen_iter n r q c P z u * K_r_gen r q c P u y)) := by
      apply sumRange_congr
      intro z hz
      congr 1
      exact ih hz hy
    have h2 : sumRange (q ^ r) (fun z => K_r_gen r q c P m z *
          sumRange (q ^ r) (fun u => K_r_gen_iter n r q c P z u * K_r_gen r q c P u y)) =
        sumRange (q ^ r) (fun z => sumRange (q ^ r) (fun u =>
          (K_r_gen r q c P m z * K_r_gen_iter n r q c P z u) * K_r_gen r q c P u y)) := by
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

theorem K_r_gen_iter_row_sum {r k q c P m : Nat} (hq_odd : q % 2 = 1) (hq1 : 1 ≤ q) :
    sumRange (q ^ r) (fun y => K_r_gen_iter k r q c P m y) = (2 ^ P - 1) ^ k := by
  induction k generalizing m with
  | zero =>
    simp only [K_r_gen_iter, Nat.pow_zero]
    have hcongr : sumRange (q ^ r) (fun y => if m % q ^ r = y % q ^ r then 1 else 0) =
        sumRange (q ^ r) (fun y => if y = m % q ^ r then 1 else 0) := by
      apply sumRange_congr
      intro y hy
      rw [Nat.mod_eq_of_lt hy]
      by_cases h : y = m % q ^ r
      · subst h; simp
      · have hne : m % q ^ r ≠ y := fun heq => h heq.symm
        simp [h, hne]
    rw [hcongr]
    exact sumRange_unique_hit (fun y => y) (m % q ^ r) 1
      (fun i hi => hi) (fun _ _ _ _ h => h) (Nat.mod_lt _ (pow_pos_of_pos hq1 r))
  | succ n ih =>
    simp only [K_r_gen_iter, Nat.pow_succ]
    rw [sumRange_swap]
    have h1 : sumRange (q ^ r) (fun z => sumRange (q ^ r) (fun y =>
        K_r_gen r q c P m z * K_r_gen_iter n r q c P z y)) =
        sumRange (q ^ r) (fun z => K_r_gen r q c P m z * (2 ^ P - 1) ^ n) := by
      apply sumRange_congr
      intro z _
      rw [sumRange_mul_left, ih]
    rw [h1, sumRange_mul_right, K_r_gen_row_sum hq_odd hq1, Nat.mul_comm]

theorem K_r_gen_nilpotent_stationary {r q c P : Nat} (hq_odd : q % 2 = 1) (hq1 : 1 ≤ q) (hr : 1 ≤ r) :
    IsStationaryGen r q c P (fun y => K_r_gen_iter r r q c P 0 y) := by
  intro y hy
  have h0lt : 0 < q ^ r := pow_pos_of_pos hq1 r
  rw [← K_r_gen_iter_succ_right h0lt hy]
  simp only [K_r_gen_iter]
  have hcongr : sumRange (q ^ r) (fun z => K_r_gen r q c P 0 z * K_r_gen_iter r r q c P z y) =
      sumRange (q ^ r) (fun z => K_r_gen r q c P 0 z * K_r_gen_iter r r q c P 0 y) := by
    apply sumRange_congr
    intro z _
    rw [K_r_gen_nilpotent hq_odd hq1 hr]
  rw [hcongr, sumRange_mul_right, K_r_gen_row_sum hq_odd hq1]

theorem K_r_gen_stationary_unique {r q c P : Nat} {w : Nat → Nat}
    (hq_odd : q % 2 = 1) (hq1 : 1 ≤ q) (hr : 1 ≤ r) (hw : IsStationaryGen r q c P w) :
    ∀ y, y < q ^ r → (2 ^ P - 1) ^ r * w y = sumRange (q ^ r) w * K_r_gen_iter r r q c P 0 y := by
  have hstep : ∀ k, ∀ y, y < q ^ r →
      (2 ^ P - 1) ^ k * w y = sumRange (q ^ r) (fun m => w m * K_r_gen_iter k r q c P m y) := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simp only [Nat.pow_zero, Nat.one_mul, K_r_gen_iter]
      have hcongr : sumRange (q ^ r) (fun m => w m * (if m % q ^ r = y % q ^ r then 1 else 0)) =
          sumRange (q ^ r) (fun m => if m = y then w y else 0) := by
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
      have h1 : sumRange (q ^ r) (fun z => (2 ^ P - 1) ^ n * (w z * K_r_gen r q c P z y)) =
          sumRange (q ^ r) (fun z => sumRange (q ^ r) (fun m =>
            w m * (K_r_gen_iter n r q c P m z * K_r_gen r q c P z y))) := by
        apply sumRange_congr
        intro z hz
        rw [← Nat.mul_assoc, ih z hz, ← sumRange_mul_right]
        apply sumRange_congr
        intro m _
        rw [Nat.mul_assoc]
      rw [h1, sumRange_swap]
      apply sumRange_congr
      intro m hm
      rw [sumRange_mul_left, ← K_r_gen_iter_succ_right hm hy]
  intro y hy
  rw [hstep r y hy]
  have hcongr : sumRange (q ^ r) (fun m => w m * K_r_gen_iter r r q c P m y) =
      sumRange (q ^ r) (fun m => w m * K_r_gen_iter r r q c P 0 y) := by
    apply sumRange_congr
    intro m _
    rw [K_r_gen_nilpotent hq_odd hq1 hr]
  rw [hcongr, sumRange_mul_right]

/-- Dead-leaf vanishing: if `y % q` is not in the `2`-power coset of `c`, then `w y = 0`. -/
theorem w_dead_leaf {r q c d P : Nat} {w : Nat → Nat} (hq : 1 ≤ q) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (hd1 : 1 ≤ d) (h2d : (2 ^ d) % q = 1) (hw : IsStationaryGen r q c P w)
    {y : Nat} (hy : y < q ^ r) (hdead : isActiveCosetQ q c d y = false) :
    w y = 0 := by
  have hq_gt1 : 1 < q := by
    by_cases hq1 : q = 1
    · subst hq1
      have htrue : isActiveCosetQ 1 c d y = true := by
        apply anyRange_spec.mpr
        refine ⟨0, hd1, ?_⟩
        rw [Nat.mod_one, Nat.mod_one]
        rfl
      rw [hdead] at htrue
      cases htrue
    · omega
  have hno : ∀ v, (2 ^ (v + 1) * y) % q ≠ c % q := by
    intro v hmatch
    let rem := v % d
    have hrem_lt : rem < d := Nat.mod_lt v (by omega)
    have hpow_red : (2 ^ (v + 1)) % q = (2 ^ (rem + 1)) % q := by
      have hv_eq : v + 1 = d * (v / d) + (rem + 1) := by
        have := (Nat.div_add_mod v d).symm
        omega
      rw [hv_eq, Nat.pow_add, Nat.pow_mul, Nat.mul_mod,
          pow_mod_eq_one_of_base h2d hq_gt1, Nat.one_mul, Nat.mod_mod]
    have hrem_match : (2 ^ (rem + 1) * y) % q = c % q := by
      rw [Nat.mul_mod, ← hpow_red, ← Nat.mul_mod, hmatch]
    have htrue : isActiveCosetQ q c d y = true := by
      apply anyRange_spec.mpr
      refine ⟨rem, hrem_lt, ?_⟩
      rw [hrem_match]
      have hrefl : ∀ n : Nat, (n == n) = true := by
        intro n
        induction n with
        | zero => rfl
        | succ k ih => exact ih
      exact hrefl (c % q)
    rw [hdead] at htrue
    cases htrue
  have hK0 : ∀ m, K_r_gen r q c P m y = 0 := by
    intro m
    dsimp [K_r_gen]
    symm
    calc
      0 = sumRange P (fun _ => 0) := (sumRange_zero_fun P).symm
      _ = sumRange P (fun i =>
            if (2 ^ (i + 1) * y) % q ^ r = (q * m + c) % q ^ r then 2 ^ (P - (i + 1)) else 0) := by
          apply sumRange_congr
          intro i _
          have hne : (2 ^ (i + 1) * y) % q ^ r ≠ (q * m + c) % q ^ r := by
            intro heq
            have hm := congrArg (fun t => t % q) heq
            rw [Nat.mod_mod_of_dvd _ (pow_dvd_base q hr),
                Nat.mod_mod_of_dvd _ (pow_dvd_base q hr), Nat.mul_add_mod_self_left] at hm
            exact hno i hm
          simp [hne]
  have hstat := hw y hy
  have h0 : sumRange (q ^ r) (fun m => w m * K_r_gen r q c P m y) = 0 := by
    rw [← sumRange_zero_fun (q ^ r)]
    apply sumRange_congr
    intro m _
    simp [hK0 m]
  rw [h0] at hstat
  have hD : 0 < 2 ^ P - 1 := by
    have := pow2_ge_two hP; omega
  rcases Nat.mul_eq_zero.mp hstat with hD0 | hw0
  · omega
  · exact hw0

/-- Doubling symmetry on `K_r_gen`: when `(2 * y) % q ≠ c % q` (`v_0(y) ≥ 2`). -/
theorem K_r_gen_mul2_eq {r q c P m y : Nat} (_hq : 1 ≤ q) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (h2P : (2 ^ P) % q = 1) (hy : (2 * y) % q ≠ c % q) :
    K_r_gen r q c P m ((2 * y) % q ^ r) = 2 * K_r_gen r q c P m y := by
  have hdvd : q ∣ q ^ r := pow_dvd_base q hr
  dsimp [K_r_gen]
  have hL : sumRange P (fun i =>
      if (2 ^ (i + 1) * ((2 * y) % q ^ r)) % q ^ r = (q * m + c) % q ^ r then
        2 ^ (P - (i + 1))
      else 0) =
      sumRange (P - 1) (fun i =>
        if (2 ^ (i + 2) * y) % q ^ r = (q * m + c) % q ^ r then
          2 * 2 ^ (P - (i + 2))
        else 0) := by
    rw [sumRange_split_last hP]
    have hlast : (if (2 ^ (P - 1 + 1) * ((2 * y) % q ^ r)) % q ^ r = (q * m + c) % q ^ r then
        2 ^ (P - (P - 1 + 1)) else 0) = 0 := by
      have hne : (2 ^ (P - 1 + 1) * ((2 * y) % q ^ r)) % q ^ r ≠ (q * m + c) % q ^ r := by
        intro heq
        have hm := congrArg (fun t => t % q) heq
        have hPeq : P - 1 + 1 = P := by omega
        rw [hPeq, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd,
            Nat.mul_mod (2 ^ P), h2P, Nat.one_mul, Nat.mod_mod,
            Nat.mod_mod_of_dvd _ hdvd, Nat.mul_add_mod_self_left] at hm
        exact hy hm
      simp only [hne, ↓reduceIte]
    rw [hlast, Nat.add_zero]
    apply sumRange_congr
    intro i hi
    have hcond : (2 ^ (i + 1) * ((2 * y) % q ^ r)) % q ^ r = (2 ^ (i + 2) * y) % q ^ r := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ 2 (i + 1),
          Nat.mul_assoc (2 ^ (i + 1)) 2 y]
    have hexp : 2 ^ (P - (i + 1)) = 2 * 2 ^ (P - (i + 2)) := by
      have h1 : P - (i + 1) = (P - (i + 2)) + 1 := by omega
      have hp1 : 2 ^ (P - (i + 1)) = 2 ^ ((P - (i + 2)) + 1) := congrArg (fun t => 2 ^ t) h1
      rw [hp1, Nat.pow_succ, Nat.mul_comm]
    rw [hcond, hexp]
  have hR : 2 * sumRange P (fun i =>
      if (2 ^ (i + 1) * y) % q ^ r = (q * m + c) % q ^ r then
        2 ^ (P - (i + 1))
      else 0) =
      sumRange (P - 1) (fun i =>
        if (2 ^ (i + 2) * y) % q ^ r = (q * m + c) % q ^ r then
          2 * 2 ^ (P - (i + 2))
        else 0) := by
    rw [sumRange_split_first hP]
    have hfirst : (if (2 ^ (0 + 1) * y) % q ^ r = (q * m + c) % q ^ r then
        2 ^ (P - (0 + 1)) else 0) = 0 := by
      have hne : (2 ^ (0 + 1) * y) % q ^ r ≠ (q * m + c) % q ^ r := by
        intro heq
        have hm := congrArg (fun t => t % q) heq
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd,
            Nat.mul_add_mod_self_left] at hm
        exact hy hm
      simp [hne]
    rw [hfirst, Nat.zero_add, ← sumRange_mul_left]
    apply sumRange_congr
    intro i _
    by_cases hc : (2 ^ (i + 2) * y) % q ^ r = (q * m + c) % q ^ r <;> simp [hc]
  rw [hL, hR]

/-- Doubling symmetry of stationary laws: `w ((2 * y) % q^r) = 2 * w y` when `(2 * y) % q ≠ c % q`. -/
theorem w_doubling {r q c P : Nat} {w : Nat → Nat} (hq : 1 ≤ q) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (h2P : (2 ^ P) % q = 1) (hw : IsStationaryGen r q c P w)
    {y : Nat} (hy : y < q ^ r) (hv2 : (2 * y) % q ≠ c % q) :
    w ((2 * y) % q ^ r) = 2 * w y := by
  have h2lt : (2 * y) % q ^ r < q ^ r := Nat.mod_lt _ (pow_pos_of_pos hq r)
  have h1 := hw ((2 * y) % q ^ r) h2lt
  have h2 := hw y hy
  have hsum : sumRange (q ^ r) (fun m => w m * K_r_gen r q c P m ((2 * y) % q ^ r)) =
      2 * sumRange (q ^ r) (fun m => w m * K_r_gen r q c P m y) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro m _
    rw [K_r_gen_mul2_eq hq hr hP h2P hv2, ← Nat.mul_assoc, Nat.mul_comm (w m) 2, Nat.mul_assoc]
  rw [hsum, ← h2] at h1
  have hmul : (2 ^ P - 1) * w ((2 * y) % q ^ r) = (2 ^ P - 1) * (2 * w y) := by
    rw [h1, Nat.mul_comm 2 ((2 ^ P - 1) * w y), Nat.mul_assoc, Nat.mul_comm (w y) 2]
  have hD : 0 < 2 ^ P - 1 := by have := pow2_ge_two hP; omega
  exact Nat.eq_of_mul_eq_mul_left hD hmul

private theorem sumRange_pow_q_split_marginal (q r : Nat) (_hq : 1 ≤ q) (hr : 1 ≤ r)
    (w : Nat → Nat) (m0 : Nat) (hm0 : m0 < q ^ (r - 1)) :
    sumRange (q ^ r) (fun m => if m % q ^ (r - 1) = m0 then w m else 0) = marginalGen w q r m0 := by
  rw [pow_pred_mul q hr, sumRange_mul_split q (q ^ (r - 1))]
  dsimp [marginalGen]
  apply sumRange_congr
  intro t _
  have hcongr : sumRange (q ^ (r - 1)) (fun b =>
      if (t * q ^ (r - 1) + b) % q ^ (r - 1) = m0 then w (t * q ^ (r - 1) + b) else 0) =
      sumRange (q ^ (r - 1)) (fun b => if b = m0 then w (m0 + t * q ^ (r - 1)) else 0) := by
    apply sumRange_congr
    intro b hb
    rw [Nat.add_comm (t * q ^ (r - 1)) b, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    by_cases hbm : b = m0
    · subst hbm; simp
    · simp [hbm]
  rw [hcongr, sumRange_single hm0]

/-- General `1`-step spine identity at any residue `y` with `(2^v * y) % q^r = (q * yc0 + c) % q^r`
and minimal valuation `v`: `2^v * w y = marginalGen w q r (yc0 % q^(r-1)) + w ((2^v * y) % q^r)`. -/
theorem K_r_gen_spine_step {r q c P v m y yc0 : Nat}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hv1 : 1 ≤ v) (hvP : v ≤ P)
    (h2P : (2 ^ P) % q ^ r = 1)
    (hmin : ∀ j, 1 ≤ j → j < v → (2 ^ j * y) % q ≠ c % q)
    (hyc0 : (2 ^ v * y) % q ^ r = (q * yc0 + c) % q ^ r) :
    2 ^ v * K_r_gen r q c P m y =
      (if m % q ^ (r - 1) = yc0 % q ^ (r - 1) then 2 ^ P - 1 else 0) +
        K_r_gen r q c P m ((2 ^ v * y) % q ^ r) := by
  have hdvd : q ∣ q ^ r := pow_dvd_base q hr
  have hmatch_iff : (2 ^ v * y) % q ^ r = (q * m + c) % q ^ r ↔
      m % q ^ (r - 1) = yc0 % q ^ (r - 1) := by
    rw [hyc0]
    constructor
    · intro h; exact (q_mul_add_c_mod_eq_iff hq hr).mp h.symm
    · intro h; exact ((q_mul_add_c_mod_eq_iff hq hr).mpr h).symm
  dsimp [K_r_gen]
  have hL : 2 ^ v * sumRange P (fun i =>
      if (2 ^ (i + 1) * y) % q ^ r = (q * m + c) % q ^ r then 2 ^ (P - (i + 1)) else 0) =
      (if m % q ^ (r - 1) = yc0 % q ^ (r - 1) then 2 ^ P else 0) +
        sumRange (P - v) (fun i =>
          if (2 ^ (i + v + 1) * y) % q ^ r = (q * m + c) % q ^ r then
            2 ^ v * 2 ^ (P - (i + v + 1))
          else 0) := by
    have hsplit : P = v + (P - v) := by omega
    conv => lhs; rhs; rw [hsplit]
    rw [sumRange_add, Nat.mul_add]
    congr 1
    · have hv_eq : v = (v - 1) + 1 := by omega
      have hsplit_v : sumRange v (fun i =>
          if (2 ^ (i + 1) * y) % q ^ r = (q * m + c) % q ^ r then 2 ^ (P - (i + 1)) else 0) =
          sumRange (v - 1) (fun i =>
            if (2 ^ (i + 1) * y) % q ^ r = (q * m + c) % q ^ r then 2 ^ (P - (i + 1)) else 0) +
          (if (2 ^ v * y) % q ^ r = (q * m + c) % q ^ r then 2 ^ (P - v) else 0) := by
        conv => lhs; rw [hv_eq]
        rw [sumRange, show v - 1 + 1 = v by omega]
      have hzero : sumRange (v - 1) (fun i =>
          if (2 ^ (i + 1) * y) % q ^ r = (q * m + c) % q ^ r then 2 ^ (P - (i + 1)) else 0) = 0 := by
        symm
        calc
          0 = sumRange (v - 1) (fun _ => 0) := (sumRange_zero_fun (v - 1)).symm
          _ = _ := by
            apply sumRange_congr
            intro i hi
            have hne : (2 ^ (i + 1) * y) % q ^ r ≠ (q * m + c) % q ^ r := by
              intro heq
              have hm := congrArg (fun t => t % q) heq
              rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd,
                  Nat.mul_add_mod_self_left] at hm
              exact hmin (i + 1) (by omega) (by omega) hm
            simp only [hne, ↓reduceIte]
      have hcongr_v : sumRange v (fun i =>
          if (2 ^ (i + 1) * y) % q ^ r = (q * m + c) % q ^ r then
            2 ^ (v + (P - v) - (i + 1)) else 0) =
          sumRange v (fun i =>
            if (2 ^ (i + 1) * y) % q ^ r = (q * m + c) % q ^ r then
              2 ^ (P - (i + 1)) else 0) := by
        rw [Nat.add_sub_cancel' hvP]
      rw [hcongr_v, hsplit_v, hzero, Nat.zero_add]
      by_cases hm_c : m % q ^ (r - 1) = yc0 % q ^ (r - 1)
      · have hm_y := hmatch_iff.mpr hm_c
        simp only [hm_y, hm_c, ↓reduceIte]
        rw [← Nat.pow_add, Nat.add_sub_cancel' hvP]
      · have hne : (2 ^ v * y) % q ^ r ≠ (q * m + c) % q ^ r := fun h => hm_c (hmatch_iff.mp h)
        simp only [hne, hm_c, ↓reduceIte, Nat.mul_zero]
    · rw [← sumRange_mul_left]
      apply sumRange_congr
      intro i _
      have hi_eq : v + i + 1 = i + v + 1 := by omega
      rw [hi_eq]
      by_cases hc : (2 ^ (i + v + 1) * y) % q ^ r = (q * m + c) % q ^ r
      · simp only [hc, ↓reduceIte, Nat.add_sub_cancel' hvP]
      · simp only [hc, ↓reduceIte, Nat.mul_zero]
  have hR : sumRange P (fun i =>
      if (2 ^ (i + 1) * ((2 ^ v * y) % q ^ r)) % q ^ r = (q * m + c) % q ^ r then
        2 ^ (P - (i + 1))
      else 0) =
      sumRange (P - v) (fun i =>
        if (2 ^ (i + v + 1) * y) % q ^ r = (q * m + c) % q ^ r then
          2 ^ v * 2 ^ (P - (i + v + 1))
        else 0) +
        (if m % q ^ (r - 1) = yc0 % q ^ (r - 1) then 1 else 0) := by
    have hsplit : P = (P - v) + v := by omega
    conv => lhs; rw [hsplit]
    rw [sumRange_add]
    congr 1
    · apply sumRange_congr
      intro i hi
      have hcond : (2 ^ (i + 1) * ((2 ^ v * y) % q ^ r)) % q ^ r =
          (2 ^ (i + v + 1) * y) % q ^ r := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_add]
        have : i + 1 + v = i + v + 1 := by omega
        rw [this]
      have hexp : 2 ^ (P - v + v - (i + 1)) = 2 ^ v * 2 ^ (P - (i + v + 1)) := by
        rw [← Nat.pow_add]
        congr 1; omega
      rw [hcond, hexp]
    · have hv_eq : v = (v - 1) + 1 := by omega
      have hsplit_v : sumRange v (fun i =>
          if (2 ^ (P - v + i + 1) * ((2 ^ v * y) % q ^ r)) % q ^ r = (q * m + c) % q ^ r then
            2 ^ (P - (P - v + i + 1)) else 0) =
          sumRange (v - 1) (fun i =>
            if (2 ^ (P - v + i + 1) * ((2 ^ v * y) % q ^ r)) % q ^ r = (q * m + c) % q ^ r then
              2 ^ (P - (P - v + i + 1)) else 0) +
          (if (2 ^ P * ((2 ^ v * y) % q ^ r)) % q ^ r = (q * m + c) % q ^ r then 1 else 0) := by
        let g : Nat → Nat := fun i =>
          if (2 ^ (P - v + i + 1) * ((2 ^ v * y) % q ^ r)) % q ^ r = (q * m + c) % q ^ r then
            2 ^ (P - (P - v + i + 1)) else 0
        have hstep : sumRange ((v - 1) + 1) g = sumRange (v - 1) g + g (v - 1) := rfl
        rw [← hv_eq] at hstep
        have hg_last : g (v - 1) =
            if (2 ^ P * ((2 ^ v * y) % q ^ r)) % q ^ r = (q * m + c) % q ^ r then 1 else 0 := by
          dsimp [g]
          rw [show P - v + (v - 1) + 1 = P by omega, Nat.sub_self, Nat.pow_zero]
        rw [hg_last] at hstep
        exact hstep
      have hcongr_v : sumRange v (fun i =>
          if (2 ^ (P - v + i + 1) * ((2 ^ v * y) % q ^ r)) % q ^ r = (q * m + c) % q ^ r then
            2 ^ (P - v + v - (P - v + i + 1)) else 0) =
          sumRange v (fun i =>
            if (2 ^ (P - v + i + 1) * ((2 ^ v * y) % q ^ r)) % q ^ r = (q * m + c) % q ^ r then
              2 ^ (P - (P - v + i + 1)) else 0) := by
        rw [Nat.sub_add_cancel hvP]
      have hzero : sumRange (v - 1) (fun i =>
          if (2 ^ (P - v + i + 1) * ((2 ^ v * y) % q ^ r)) % q ^ r = (q * m + c) % q ^ r then
            2 ^ (P - (P - v + i + 1))
          else 0) = 0 := by
        symm
        calc
          0 = sumRange (v - 1) (fun _ => 0) := (sumRange_zero_fun (v - 1)).symm
          _ = _ := by
            apply sumRange_congr
            intro i hi
            have hne : (2 ^ (P - v + i + 1) * ((2 ^ v * y) % q ^ r)) % q ^ r ≠
                (q * m + c) % q ^ r := by
              intro heq
              have hmod : (2 ^ (P - v + i + 1) * ((2 ^ v * y) % q ^ r)) % q ^ r =
                  (2 ^ (i + 1) * y) % q ^ r := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_add]
                have hexp : P - v + i + 1 + v = P + (i + 1) := by omega
                rw [hexp, Nat.pow_add, Nat.mul_assoc, Nat.mul_mod, h2P, Nat.one_mul, Nat.mod_mod]
              rw [hmod] at heq
              have hm := congrArg (fun t => t % q) heq
              rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd,
                  Nat.mul_add_mod_self_left] at hm
              exact hmin (i + 1) (by omega) (by omega) hm
            simp only [hne, ↓reduceIte]
      rw [hcongr_v, hsplit_v, hzero, Nat.zero_add]
      have hcond_last : (2 ^ P * ((2 ^ v * y) % q ^ r)) % q ^ r = (2 ^ v * y) % q ^ r := by
        rw [Nat.mul_mod, h2P, Nat.one_mul, Nat.mod_mod, Nat.mod_mod]
      rw [hcond_last]
      by_cases hm_c : m % q ^ (r - 1) = yc0 % q ^ (r - 1)
      · simp [hmatch_iff.mpr hm_c, hm_c]
      · have hne : (2 ^ v * y) % q ^ r ≠ (q * m + c) % q ^ r := fun h => hm_c (hmatch_iff.mp h)
        simp [hne, hm_c]
  rw [hL, hR]
  have h2P_pos : 1 ≤ 2 ^ P := pow2_pos P
  by_cases hm_c : m % q ^ (r - 1) = yc0 % q ^ (r - 1)
  · simp [hm_c]; omega
  · simp [hm_c]

theorem w_spine_step_gen {r q c P v y yc0 : Nat} {w : Nat → Nat}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hv1 : 1 ≤ v) (hvP : v ≤ P)
    (h2P : (2 ^ P) % q ^ r = 1) (hw : IsStationaryGen r q c P w)
    (hy : y < q ^ r)
    (hmin : ∀ j, 1 ≤ j → j < v → (2 ^ j * y) % q ≠ c % q)
    (hyc0 : (2 ^ v * y) % q ^ r = (q * yc0 + c) % q ^ r) :
    2 ^ v * w y = marginalGen w q r (yc0 % q ^ (r - 1)) + w ((2 ^ v * y) % q ^ r) := by
  have h2lt : (2 ^ v * y) % q ^ r < q ^ r := Nat.mod_lt _ (pow_pos_of_pos hq r)
  have h1 := hw y hy
  have h2 := hw ((2 ^ v * y) % q ^ r) h2lt
  have hD : 0 < 2 ^ P - 1 := by have := pow2_ge_two (by omega : 1 ≤ P); omega
  have hm0 : yc0 % q ^ (r - 1) < q ^ (r - 1) := Nat.mod_lt _ (pow_pos_of_pos hq (r - 1))
  have hsum : sumRange (q ^ r) (fun m => w m * (2 ^ v * K_r_gen r q c P m y)) =
      (2 ^ P - 1) * marginalGen w q r (yc0 % q ^ (r - 1)) +
        sumRange (q ^ r) (fun m => w m * K_r_gen r q c P m ((2 ^ v * y) % q ^ r)) := by
    have hcongr : sumRange (q ^ r) (fun m => w m * (2 ^ v * K_r_gen r q c P m y)) =
        sumRange (q ^ r) (fun m =>
          (if m % q ^ (r - 1) = yc0 % q ^ (r - 1) then (2 ^ P - 1) * w m else 0) +
            w m * K_r_gen r q c P m ((2 ^ v * y) % q ^ r)) := by
      apply sumRange_congr
      intro m _
      rw [K_r_gen_spine_step hq hr hv1 hvP h2P hmin hyc0, Nat.mul_add]
      by_cases hm : m % q ^ (r - 1) = yc0 % q ^ (r - 1)
      · simp [hm, Nat.mul_comm]
      · simp [hm]
    rw [hcongr, sumRange_add_fun]
    congr 1
    have hsplit_m : sumRange (q ^ r) (fun m =>
        if m % q ^ (r - 1) = yc0 % q ^ (r - 1) then (2 ^ P - 1) * w m else 0) =
        (2 ^ P - 1) * sumRange (q ^ r) (fun m =>
          if m % q ^ (r - 1) = yc0 % q ^ (r - 1) then w m else 0) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro m _
      by_cases hm : m % q ^ (r - 1) = yc0 % q ^ (r - 1) <;> simp [hm]
    rw [hsplit_m, sumRange_pow_q_split_marginal q r hq hr w (yc0 % q ^ (r - 1)) hm0]
  have hL : (2 ^ P - 1) * (2 ^ v * w y) =
      sumRange (q ^ r) (fun m => w m * (2 ^ v * K_r_gen r q c P m y)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ P - 1) (2 ^ v), Nat.mul_assoc, h1, ← sumRange_mul_left]
    apply sumRange_congr
    intro m _
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ v) (w m), Nat.mul_assoc]
  rw [← hL, ← h2, ← Nat.mul_add] at hsum
  exact Nat.eq_of_mul_eq_mul_left hD hsum

/-- Universal `d`-step spine recurrence along `y_k = (c * (2^d)^k) % q^r`. -/
theorem w_spine_step_d {r q c d k : Nat} {w : Nat → Nat}
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hd1 : 1 ≤ d)
    (h2d : (2 ^ d) % q = 1)
    (hord : ∀ j, 1 ≤ j → j < d → (2 ^ j) % q ≠ 1)
    (hc : Nat.gcd q c = 1)
    (h2P : (2 ^ (d * q ^ (r - 1))) % q ^ r = 1)
    (hw : IsStationaryGen r q c (d * q ^ (r - 1)) w) :
    2 ^ d * w ((c * (2 ^ d) ^ k) % q ^ r) =
      marginalGen w q r (sigmaQIter q c d (k + 1) 0 % q ^ (r - 1)) +
        w ((c * (2 ^ d) ^ (k + 1)) % q ^ r) := by
  let y := (c * (2 ^ d) ^ k) % q ^ r
  have hdvd_2d : q ∣ 2 ^ d - 1 := by
    have h2pos : 1 ≤ 2 ^ d := pow2_pos d
    have hdiv := (Nat.div_add_mod (2 ^ d) q).symm
    rw [h2d] at hdiv
    exact ⟨2 ^ d / q, by omega⟩
  have hconj := sigmaQ_iter_conj (c := c) hdvd_2d (k + 1) 0
  simp only [Nat.mul_zero, Nat.zero_add] at hconj
  have hyc0 : (2 ^ d * y) % q ^ r = (q * sigmaQIter q c d (k + 1) 0 + c) % q ^ r := by
    dsimp [y]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hconj, Nat.mul_comm (k + 1) d,
        Nat.pow_mul, Nat.pow_succ (2 ^ d) k]
    congr 1
    ac_rfl
  have hmin : ∀ j, 1 ≤ j → j < d → (2 ^ j * y) % q ≠ c % q := by
    intro j hj1 hjd hmatch
    have hq_gt1 : 1 < q := by omega
    have h2dk : ((2 ^ d) ^ k) % q = 1 :=
      pow_mod_eq_one_of_base h2d hq_gt1 k
    have hred : (2 ^ j * y) % q = (2 ^ j * c) % q := by
      dsimp [y]
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (pow_dvd_base q hr), ← Nat.mul_mod,
          ← Nat.mul_assoc (2 ^ j) c, Nat.mul_mod (2 ^ j * c), h2dk, Nat.mul_one, Nat.mod_mod]
    rw [hred] at hmatch
    have h1 : (2 ^ j * c) % q ^ 1 = (1 * c) % q ^ 1 := by simpa [Nat.pow_one] using hmatch
    have hcancel := mod_pow_mul_cancel_coprime hc h1
    simp only [Nat.pow_one] at hcancel
    rw [Nat.mod_eq_of_lt hq_gt1] at hcancel
    exact absurd hcancel (hord j hj1 hjd)
  have hP_ge_d : d ≤ d * q ^ (r - 1) :=
    Nat.le_mul_of_pos_right d (pow_pos_of_pos (by omega) (r - 1))
  have hstep := w_spine_step_gen (by omega) hr hd1 hP_ge_d h2P hw (Nat.mod_lt _ (pow_pos_of_pos (by omega) r)) hmin hyc0
  have hnext : (2 ^ d * y) % q ^ r = (c * (2 ^ d) ^ (k + 1)) % q ^ r := by
    dsimp [y]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ (2 ^ d) k,
        Nat.mul_comm ((2 ^ d) ^ k) (2 ^ d), ← Nat.mul_assoc,
        Nat.mul_comm (2 ^ d) c, Nat.mul_assoc]
  rw [hnext] at hstep
  exact hstep

/-- Single-coset squared sum `∑_{j=0}^{d-1} ∑_{k=0}^{q^(r-1)-1} w(c * 2^j * (2^d)^k mod q^r)^2`. -/
def sumCosetSq (q c d r : Nat) (w : Nat → Nat) : Nat :=
  sumRange d (fun j => sumRange (q ^ (r - 1)) (fun k => (w ((c * 2 ^ j * (2 ^ d) ^ k) % q ^ r)) ^ 2))

/-- Level-`(r-1)` marginal squared sum `∑_{m'=0}^{q^(r-1)-1} p(m')^2`. -/
def sumPrevSq (q r : Nat) (w : Nat → Nat) : Nat :=
  sumRange (q ^ (r - 1)) (fun m' => (marginalGen w q r m') ^ 2)

/-- Cross-term sum `∑_{k=0}^{q^(r-1)-1} p(σ^(k+1)(0) mod q^(r-1)) * w(c * (2^d)^((k+1) mod N) mod q^r)`. -/
def sumCross (q c d r : Nat) (w : Nat → Nat) : Nat :=
  sumRange (q ^ (r - 1)) (fun k =>
    marginalGen w q r (sigmaQIter q c d (k + 1) 0 % q ^ (r - 1)) *
      w ((c * (2 ^ d) ^ ((k + 1) % q ^ (r - 1))) % q ^ r))

/-- Coset doubling formula: `3 * sumCosetSq = (4^d - 1) * ∑_{k < q^(r-1)} w(c * (2^d)^k mod q^r)^2`. -/
theorem sumCosetSq_eq_mul {r q c d : Nat} {w : Nat → Nat}
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hd1 : 1 ≤ d)
    (h2d : (2 ^ d) % q = 1)
    (hord : ∀ j, 1 ≤ j → j < d → (2 ^ j) % q ≠ 1)
    (hc : Nat.gcd q c = 1)
    (h2P : (2 ^ (d * q ^ (r - 1))) % q = 1)
    (hw : IsStationaryGen r q c (d * q ^ (r - 1)) w) :
    3 * sumCosetSq q c d r w =
      (4 ^ d - 1) * sumRange (q ^ (r - 1)) (fun k => (w ((c * (2 ^ d) ^ k) % q ^ r)) ^ 2) := by
  have hq_gt1 : 1 < q := by omega
  have hP_pos : 1 ≤ d * q ^ (r - 1) := Nat.mul_pos hd1 (pow_pos_of_pos (by omega) (r - 1))
  have hdouble_j : ∀ j, j < d → ∀ k,
      w ((c * 2 ^ j * (2 ^ d) ^ k) % q ^ r) = 2 ^ j * w ((c * (2 ^ d) ^ k) % q ^ r) := by
    intro j hj
    induction j with
    | zero => intro k; simp
    | succ t ih =>
      intro k
      have hprev := ih (by omega) k
      have hv2 : (2 * ((c * 2 ^ t * (2 ^ d) ^ k) % q ^ r)) % q ≠ c % q := by
        intro hmatch
        have h2dk : ((2 ^ d) ^ k) % q = 1 := pow_mod_eq_one_of_base h2d hq_gt1 k
        have hred : (2 * ((c * 2 ^ t * (2 ^ d) ^ k) % q ^ r)) % q = (2 ^ (t + 1) * c) % q := by
          rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (pow_dvd_base q hr), ← Nat.mul_mod,
              ← Nat.mul_assoc 2 (c * 2 ^ t), Nat.mul_mod (2 * (c * 2 ^ t)), h2dk,
              Nat.mul_one, Nat.mod_mod]
          congr 1
          rw [Nat.pow_succ]
          ac_rfl
        rw [hred] at hmatch
        have h1 : (2 ^ (t + 1) * c) % q ^ 1 = (1 * c) % q ^ 1 := by simpa [Nat.pow_one] using hmatch
        have hcancel := mod_pow_mul_cancel_coprime hc h1
        simp only [Nat.pow_one] at hcancel
        rw [Nat.mod_eq_of_lt hq_gt1] at hcancel
        exact absurd hcancel (hord (t + 1) (by omega) hj)
      have hstep := w_doubling (by omega) hr hP_pos h2P hw (Nat.mod_lt _ (pow_pos_of_pos (by omega) r)) hv2
      have harg : (2 * ((c * 2 ^ t * (2 ^ d) ^ k) % q ^ r)) % q ^ r =
          (c * 2 ^ (t + 1) * (2 ^ d) ^ k) % q ^ r := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        congr 1
        rw [Nat.pow_succ]
        ac_rfl
      rw [harg, hprev, ← Nat.mul_assoc, show 2 * 2 ^ t = 2 ^ (t + 1) by rw [Nat.pow_succ]; ac_rfl] at hstep
      exact hstep
  dsimp [sumCosetSq]
  have hrew : sumRange d (fun j => sumRange (q ^ (r - 1)) (fun k =>
      (w ((c * 2 ^ j * (2 ^ d) ^ k) % q ^ r)) ^ 2)) =
      sumRange d (fun j => 4 ^ j) *
        sumRange (q ^ (r - 1)) (fun k => (w ((c * (2 ^ d) ^ k) % q ^ r)) ^ 2) := by
    rw [← sumRange_mul_right]
    apply sumRange_congr
    intro j hj
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro k _
    rw [hdouble_j j hj k, sq_mul_nat]
    have h4j : (2 ^ j) ^ 2 = 4 ^ j := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    rw [h4j]
  rw [hrew, ← Nat.mul_assoc, sumRange_pow4_eq]

/-- Universal cleared-denominator `Nat` `L^2` identity on the active coset:
`3 * sumCosetSq q c d r w = sumPrevSq q r w + 2 * sumCross q c d r w`
(matching `H010.w_l2_nat_identity` when `q = 3, c = 1, d = 2`). -/
theorem w_l2_coset_nat_identity {r q c d : Nat} {w : Nat → Nat}
    (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q) (hr : 1 ≤ r) (hd1 : 1 ≤ d)
    (hord : ∀ j, 1 ≤ j → j < d → (2 ^ j) % q ≠ 1)
    (h1 : (2 ^ d) % q = 1) (h2 : (2 ^ d) % (q ^ 2) ≠ 1)
    (hndvd : ¬ q ∣ ((2 ^ d - 1) / q))
    (hcop : Nat.gcd ((2 ^ d - 1) / q) q = 1)
    (hc : Nat.gcd q c = 1)
    (hw : IsStationaryGen r q c (d * q ^ (r - 1)) w) :
    3 * sumCosetSq q c d r w = sumPrevSq q r w + 2 * sumCross q c d r w := by
  let N := q ^ (r - 1)
  have hN_pos : 0 < N := pow_pos_of_pos (by omega) (r - 1)
  have h2P : (2 ^ (d * N)) % q ^ r = 1 := by
    have heq : (r - 1) + 1 = r := by omega
    have h := pow_d_pow_q_mod_one hq_odd hq3 h1 h2 hndvd (r := r - 1)
    rw [heq] at h
    rw [Nat.pow_mul]
    exact h
  have h2P_q : (2 ^ (d * N)) % q = 1 := by
    rw [← Nat.mod_mod_of_dvd (2 ^ (d * N)) (pow_dvd_base q hr), h2P]
    exact Nat.mod_eq_of_lt (by omega)
  rw [sumCosetSq_eq_mul (by omega) hr hd1 h1 hord hc h2P_q hw]
  let g : Nat → Nat := fun k => w ((c * (2 ^ d) ^ k) % q ^ r)
  let p : Nat → Nat := fun m' => marginalGen w q r m'
  let s : Nat → Nat := fun k => sigmaQIter q c d (k + 1) 0 % N
  have hg_per : g N = g 0 := by
    dsimp [g, N]
    have hpow1 : (2 ^ d) ^ (q ^ (r - 1)) % q ^ r = 1 := by
      have heq : (r - 1) + 1 = r := by omega
      have h := pow_d_pow_q_mod_one hq_odd hq3 h1 h2 hndvd (r := r - 1)
      rw [heq] at h; exact h
    rw [Nat.mul_mod c ((2 ^ d) ^ (q ^ (r - 1))), hpow1, Nat.mul_one, Nat.mod_mod]
    simp
  have hg_next : ∀ k, k < N → w ((c * (2 ^ d) ^ ((k + 1) % N)) % q ^ r) = g (k + 1) := by
    intro k hk
    dsimp [g]
    by_cases hkn : k + 1 < N
    · rw [Nat.mod_eq_of_lt hkn]
    · have hEq : k + 1 = N := by omega
      rw [hEq, Nat.mod_self]
      exact hg_per.symm
  have hrec : ∀ k, 2 ^ d * g k = p (s k) + g (k + 1) :=
    fun k => w_spine_step_d (by omega) hr hd1 h1 hord hc h2P hw
  have hsq_sum : 4 ^ d * sumRange N (fun k => (g k) ^ 2) =
      sumRange N (fun k => (p (s k)) ^ 2) +
        2 * sumRange N (fun k => p (s k) * g (k + 1)) +
        sumRange N (fun k => (g (k + 1)) ^ 2) := by
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add_fun, ← sumRange_add_fun]
    apply sumRange_congr
    intro k _
    have h4d : 4 ^ d * (g k) ^ 2 = (2 ^ d * g k) ^ 2 := by
      rw [sq_mul_nat, ← Nat.pow_mul, Nat.mul_comm d 2, Nat.pow_mul]
    rw [h4d, hrec k, sq_add_nat]
  have hshift : sumRange N (fun k => (g (k + 1)) ^ 2) = sumRange N (fun k => (g k) ^ 2) := by
    have hsh : ∀ m, sumRange (m + 1) (fun k => (g (k + 1)) ^ 2) + (g 0) ^ 2 =
        (g (m + 1)) ^ 2 + sumRange (m + 1) (fun k => (g k) ^ 2) := by
      intro m
      have h1 : sumRange (m + 1) (fun k => (g (k + 1)) ^ 2) =
          sumRange m (fun k => (g (k + 1)) ^ 2) + (g (m + 1)) ^ 2 := rfl
      have h2 := sumRange_succ_front m (fun k => (g k) ^ 2)
      rw [h1, h2]; omega
    have hs := hsh (N - 1)
    have hN : N - 1 + 1 = N := by omega
    rw [hN, hg_per] at hs
    omega
  have hperm : sumRange N (fun k => (p (s k)) ^ 2) = sumRange N (fun m' => (p m') ^ 2) := by
    apply sumRange_perm N s (fun m' => (p m') ^ 2)
    · intro k _; exact Nat.mod_lt _ hN_pos
    · intro k1 k2 hk1 hk2 hEq
      have h1' : sigmaQIter q c d k1 (sigmaQ q c d 0) % N =
          sigmaQIter q c d k2 (sigmaQ q c d 0) % N := by
        rw [← sigmaQIter_succ_inside, ← sigmaQIter_succ_inside]
        exact hEq
      exact sigmaQ_orbit_injective hq_odd hq3 hc h1 h2 hndvd hcop (r - 1) (sigmaQ q c d 0) k1 k2 hk1 hk2 h1'
  have hcross : sumRange N (fun k => p (s k) * g (k + 1)) = sumCross q c d r w := by
    dsimp [sumCross]
    apply sumRange_congr
    intro k hk
    rw [hg_next k hk]
  rw [hshift, hperm, hcross] at hsq_sum
  have h4pos : 1 ≤ 4 ^ d := pow_pos_of_pos (by decide) d
  have hsub : (4 ^ d - 1) * sumRange N (fun k => (g k) ^ 2) + sumRange N (fun k => (g k) ^ 2) =
      4 ^ d * sumRange N (fun k => (g k) ^ 2) := by
    calc
      (4 ^ d - 1) * sumRange N (fun k => (g k) ^ 2) + sumRange N (fun k => (g k) ^ 2)
          = (4 ^ d - 1) * sumRange N (fun k => (g k) ^ 2) + 1 * sumRange N (fun k => (g k) ^ 2) := by
            rw [Nat.one_mul]
      _ = ((4 ^ d - 1) + 1) * sumRange N (fun k => (g k) ^ 2) := (Nat.add_mul _ _ _).symm
      _ = 4 ^ d * sumRange N (fun k => (g k) ^ 2) := by rw [Nat.sub_add_cancel h4pos]
  rw [← hsub] at hsq_sum
  have hswap : (4 ^ d - 1) * sumRange N (fun k => (g k) ^ 2) + sumRange N (fun k => (g k) ^ 2) =
      (sumRange N (fun m' => (p m') ^ 2) + 2 * sumCross q c d r w) + sumRange N (fun k => (g k) ^ 2) :=
    hsq_sum
  exact Nat.add_right_cancel hswap

/-- Direct specialization at `(q, c, d) = (3, 1, 2)` reproducing `H010.w_l2_nat_identity`. -/
theorem w_l2_nat_identity_3 {r : Nat} {w : Nat → Nat} (hr : 1 ≤ r)
    (hw : IsStationaryGen r 3 1 (2 * 3 ^ (r - 1)) w) :
    15 * sumRange (3 ^ (r - 1)) (fun k => (w ((4 ^ k) % 3 ^ r)) ^ 2) =
      sumPrevSq 3 r w + 2 * sumCross 3 1 2 r w := by
  have hord3 : ∀ j, 1 ≤ j → j < 2 → (2 ^ j) % 3 ≠ 1 := by
    intro j hj1 hj2
    have : j = 1 := by omega
    subst this; decide
  have h := w_l2_coset_nat_identity (q := 3) (c := 1) (d := 2) (by decide) (by decide) hr (by decide)
    hord3 (by decide) (by decide) (by decide) (by decide) (by decide) hw
  have h2P : (2 ^ (2 * 3 ^ (r - 1))) % 3 = 1 := by
    have h4 := pow_d_pow_q_mod_one (q := 3) (d := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (r := r - 1)
    have hr_eq : (r - 1) + 1 = r := by omega
    rw [hr_eq] at h4
    rw [Nat.pow_mul, ← Nat.mod_mod_of_dvd (4 ^ 3 ^ (r - 1)) (pow_dvd_base 3 hr), h4]
  rw [sumCosetSq_eq_mul (by decide) hr (by decide) (by decide) hord3 (by decide) h2P hw] at h
  simpa using h

/-- For every `q ≥ 5` and `r ≥ 1`, `4^r < q^r` (binomial-density decay at `V = 2s`). -/
theorem four_pow_lt_q_pow {q r : Nat} (hq : 5 ≤ q) (hr : 1 ≤ r) : 4 ^ r < q ^ r := by
  induction r with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    by_cases hn0 : n = 0
    · subst hn0; simp; omega
    · have hlt : 4 ^ n < q ^ n := ih (by omega)
      have h1 : 4 ^ n * 4 < q ^ n * 4 := Nat.mul_lt_mul_of_pos_right hlt (by decide)
      have h2 : q ^ n * 4 ≤ q ^ n * q := Nat.mul_le_mul_left (q ^ n) (by omega)
      omega

/-- Supercritical `q > 3` growth step in cleared `Nat` form:
`9 * q^(r-1) < 3 * q^r` and `q * (q^(r-1) * sumPrevSq) ≤ 3 * (q^r * sumCosetSq)`. -/
theorem q_gt_3_supercritical_l2_step {r q c d : Nat} {w : Nat → Nat}
    (hq_odd : q % 2 = 1) (hq5 : 5 ≤ q) (hr : 1 ≤ r) (hd1 : 1 ≤ d)
    (hord : ∀ j, 1 ≤ j → j < d → (2 ^ j) % q ≠ 1)
    (h1 : (2 ^ d) % q = 1) (h2 : (2 ^ d) % (q ^ 2) ≠ 1)
    (hndvd : ¬ q ∣ ((2 ^ d - 1) / q))
    (hcop : Nat.gcd ((2 ^ d - 1) / q) q = 1)
    (hc : Nat.gcd q c = 1)
    (hw : IsStationaryGen r q c (d * q ^ (r - 1)) w) :
    9 * q ^ (r - 1) < 3 * q ^ r ∧
    q * (q ^ (r - 1) * sumPrevSq q r w) ≤ 3 * (q ^ r * sumCosetSq q c d r w) := by
  have hpow : q ^ r = q * q ^ (r - 1) := pow_pred_mul q hr
  have hp_pos : 0 < q ^ (r - 1) := pow_pos_of_pos (by omega) (r - 1)
  have hgrowth : 9 * q ^ (r - 1) < 3 * q ^ r := by
    rw [hpow, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega : 9 < 3 * q) hp_pos
  have hid := w_l2_coset_nat_identity hq_odd (by omega) hr hd1 hord h1 h2 hndvd hcop hc hw
  have hle_sum : sumPrevSq q r w ≤ 3 * sumCosetSq q c d r w := by omega
  have hmul : q ^ r * sumPrevSq q r w ≤ q ^ r * (3 * sumCosetSq q c d r w) :=
    Nat.mul_le_mul_left (q ^ r) hle_sum
  have hL : q * (q ^ (r - 1) * sumPrevSq q r w) = q ^ r * sumPrevSq q r w := by
    rw [← Nat.mul_assoc, ← hpow]
  have hR : 3 * (q ^ r * sumCosetSq q c d r w) = q ^ r * (3 * sumCosetSq q c d r w) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 3 (q ^ r), Nat.mul_assoc]
  exact ⟨hgrowth, by rw [hL, hR]; exact hmul⟩

/-- Universal `v = 1` fixed point `m_star` equation (`(2 * m_star) % q^r = (q * m_star + c) % q^r`):
`2 * w m_star = marginalGen w q r (m_star % q^(r-1)) + w ((2 * m_star) % q^r)`. -/
theorem w_m_star_eq {r q c P m_star : Nat} {w : Nat → Nat}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (h2P : (2 ^ P) % q ^ r = 1) (hw : IsStationaryGen r q c P w)
    (hm_lt : m_star < q ^ r)
    (hm_fix : (2 * m_star) % q ^ r = (q * m_star + c) % q ^ r) :
    2 * w m_star = marginalGen w q r (m_star % q ^ (r - 1)) + w ((2 * m_star) % q ^ r) := by
  have hstep := w_spine_step_gen (v := 1) (yc0 := m_star) hq hr (by decide) hP h2P hw hm_lt
    (fun j hj1 hj2 => by omega) (by simpa using hm_fix)
  simpa using hstep

/-- Universal `v = 1` singularity lower bound: `marginalGen w q r (m_star % q^(r-1)) ≤ 2 * w m_star`. -/
theorem w_m_star_lower_bound {r q c P m_star : Nat} {w : Nat → Nat}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (h2P : (2 ^ P) % q ^ r = 1) (hw : IsStationaryGen r q c P w)
    (hm_lt : m_star < q ^ r)
    (hm_fix : (2 * m_star) % q ^ r = (q * m_star + c) % q ^ r) :
    marginalGen w q r (m_star % q ^ (r - 1)) ≤ 2 * w m_star := by
  have h := w_m_star_eq hq hr hP h2P hw hm_lt hm_fix
  omega

/-- Cleared `d`-step spine lower bound for any residue `y` on the `2`-power coset of `c`:
`marginalGen w q r (sigmaQIter q c d (k + 1) 0 % q^(r-1)) ≤ 2^d * w ((c * (2^d)^k) % q^r)`. -/
theorem w_m_star_spine_bound {r q c d k : Nat} {w : Nat → Nat}
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hd1 : 1 ≤ d)
    (h2d : (2 ^ d) % q = 1)
    (hord : ∀ j, 1 ≤ j → j < d → (2 ^ j) % q ≠ 1)
    (hc : Nat.gcd q c = 1)
    (h2P : (2 ^ (d * q ^ (r - 1))) % q ^ r = 1)
    (hw : IsStationaryGen r q c (d * q ^ (r - 1)) w) :
    marginalGen w q r (sigmaQIter q c d (k + 1) 0 % q ^ (r - 1)) ≤
      2 ^ d * w ((c * (2 ^ d) ^ k) % q ^ r) := by
  have h := w_spine_step_d (k := k) hq hr hd1 h2d hord hc h2P hw
  omega

/-! ## Section 4 — Generalized Inverse Words, Sharp `c ≤ q - 2` Positivity & Cycle Sign-Dichotomy -/

/-- Generalized inverse Syracuse affine constant `D_u^(q)`. -/
def invWordDGen (q : Nat) : List Nat → Nat
  | [] => 0
  | _ :: xs => 2 ^ invWordSum xs + q * invWordDGen q xs

theorem invWordDGen_nil (q : Nat) : invWordDGen q [] = 0 := rfl

theorem invWordDGen_cons (q x : Nat) (xs : List Nat) :
    invWordDGen q (x :: xs) = 2 ^ invWordSum xs + q * invWordDGen q xs := rfl

theorem invWordDGen_append (q : Nat) (uL uR : List Nat) :
    invWordDGen q (uL ++ uR) =
      2 ^ invWordSum uR * invWordDGen q uL + q ^ uL.length * invWordDGen q uR := by
  induction uL with
  | nil => simp [invWordDGen]
  | cons x xs ih =>
    simp only [List.cons_append, invWordDGen, invWordSum_append, List.length_cons]
    rw [ih, Nat.pow_add, Nat.pow_succ]
    have h1 : 2 ^ invWordSum xs * 2 ^ invWordSum uR = 2 ^ invWordSum uR * 2 ^ invWordSum xs :=
      Nat.mul_comm _ _
    rw [h1, Nat.mul_add, Nat.mul_add]
    rw [← Nat.mul_assoc q (2 ^ invWordSum uR) (invWordDGen q xs),
        Nat.mul_comm q (2 ^ invWordSum uR),
        Nat.mul_assoc (2 ^ invWordSum uR) q (invWordDGen q xs)]
    rw [← Nat.mul_assoc q (q ^ xs.length) (invWordDGen q uR),
        Nat.mul_comm q (q ^ xs.length)]
    omega

theorem invWordDGen_snoc (q : Nat) (u : List Nat) (uk : Nat) :
    invWordDGen q (u ++ [uk]) = 2 ^ uk * invWordDGen q u + q ^ u.length := by
  rw [invWordDGen_append]
  simp [invWordSum, invWordDGen]

/-- Every nonempty positive word has odd `invWordDGen q u` for any odd `q`. -/
theorem invWordDGen_odd {q : Nat} {u : List Nat} (hpos : IsPosWord u) (hlen : 1 ≤ u.length)
    (hq : q % 2 = 1) : invWordDGen q u % 2 = 1 := by
  induction u with
  | nil => simp at hlen
  | cons x xs ih =>
    cases xs with
    | nil => simp [invWordDGen, invWordSum]
    | cons y ys =>
      have hpos_xs : IsPosWord (y :: ys) := fun z hz => hpos z (List.mem_cons_of_mem x hz)
      have ih_xs := ih hpos_xs (by simp)
      have hy : 1 ≤ y := hpos y (List.mem_cons_of_mem x List.mem_cons_self)
      have hsum : 1 ≤ invWordSum (y :: ys) := by simp only [invWordSum]; omega
      have heven : 2 ^ invWordSum (y :: ys) % 2 = 0 := by
        have hsp : invWordSum (y :: ys) = (invWordSum (y :: ys) - 1) + 1 := by omega
        rw [hsp, Nat.pow_succ]; omega
      rw [invWordDGen_cons, Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod, Nat.mul_mod, hq, ih_xs]

/-- Generalized `q`-adic root prefix localization: sharing `u.take r = v.take r` pins `a_u % q^r = a_v % q^r`. -/
theorem root_prefix_localization_gen {q c r a_u a_v : Nat} {u v : List Nat}
    (hq_odd : q % 2 = 1) (hc : Nat.gcd q c = 1)
    (hru : r ≤ u.length) (hrv : r ≤ v.length) (hpref : u.take r = v.take r)
    (hu : (2 ^ invWordSum u * a_u) % q ^ u.length = (c * invWordDGen q u) % q ^ u.length)
    (hv : (2 ^ invWordSum v * a_v) % q ^ v.length = (c * invWordDGen q v) % q ^ v.length) :
    a_u % q ^ r = a_v % q ^ r := by
  let p := u.take r
  have hp_len : p.length = r := by dsimp [p]; rw [List.length_take]; omega
  have hu_split : p ++ u.drop r = u := List.take_append_drop r u
  have hv_split : p ++ v.drop r = v := by dsimp [p]; rw [hpref]; exact List.take_append_drop r v
  have hV_u : invWordSum u = invWordSum p + invWordSum (u.drop r) := by
    calc invWordSum u = invWordSum (p ++ u.drop r) := congrArg invWordSum hu_split.symm
      _ = _ := invWordSum_append p (u.drop r)
  have hV_v : invWordSum v = invWordSum p + invWordSum (v.drop r) := by
    calc invWordSum v = invWordSum (p ++ v.drop r) := congrArg invWordSum hv_split.symm
      _ = _ := invWordSum_append p (v.drop r)
  have hD_u : invWordDGen q u % q ^ r = (2 ^ invWordSum (u.drop r) * invWordDGen q p) % q ^ r := by
    calc invWordDGen q u % q ^ r = invWordDGen q (p ++ u.drop r) % q ^ r :=
            congrArg (fun t => invWordDGen q t % q ^ r) hu_split.symm
      _ = (2 ^ invWordSum (u.drop r) * invWordDGen q p + q ^ r * invWordDGen q (u.drop r)) % q ^ r := by
            rw [invWordDGen_append, hp_len]
      _ = _ := Nat.add_mul_mod_self_left _ _ _
  have hD_v : invWordDGen q v % q ^ r = (2 ^ invWordSum (v.drop r) * invWordDGen q p) % q ^ r := by
    calc invWordDGen q v % q ^ r = invWordDGen q (p ++ v.drop r) % q ^ r :=
            congrArg (fun t => invWordDGen q t % q ^ r) hv_split.symm
      _ = (2 ^ invWordSum (v.drop r) * invWordDGen q p + q ^ r * invWordDGen q (v.drop r)) % q ^ r := by
            rw [invWordDGen_append, hp_len]
      _ = _ := Nat.add_mul_mod_self_left _ _ _
  have hcleared : (2 ^ invWordSum v * (c * invWordDGen q u)) % q ^ r =
      (2 ^ invWordSum u * (c * invWordDGen q v)) % q ^ r := by
    have hL : (2 ^ invWordSum v * (c * invWordDGen q u)) % q ^ r =
        (c * (2 ^ (invWordSum p + invWordSum (u.drop r) + invWordSum (v.drop r)) * invWordDGen q p)) % q ^ r := by
      rw [Nat.mul_comm c (invWordDGen q u), ← Nat.mul_assoc,
          Nat.mul_comm (2 ^ invWordSum v * invWordDGen q u) c]
      apply mod_mul_left_congr
      calc
        (2 ^ invWordSum v * invWordDGen q u) % q ^ r
            = (2 ^ invWordSum v * (2 ^ invWordSum (u.drop r) * invWordDGen q p)) % q ^ r :=
              mod_mul_left_congr hD_u
        _ = (2 ^ (invWordSum p + invWordSum (u.drop r) + invWordSum (v.drop r)) * invWordDGen q p) % q ^ r := by
              rw [hV_v, Nat.pow_add, Nat.pow_add, Nat.pow_add,
                  ← Nat.mul_assoc (2 ^ invWordSum p * 2 ^ invWordSum (v.drop r)),
                  Nat.mul_assoc (2 ^ invWordSum p) (2 ^ invWordSum (v.drop r)),
                  Nat.mul_comm (2 ^ invWordSum (v.drop r)) (2 ^ invWordSum (u.drop r)),
                  ← Nat.mul_assoc (2 ^ invWordSum p)]
    have hR : (2 ^ invWordSum u * (c * invWordDGen q v)) % q ^ r =
        (c * (2 ^ (invWordSum p + invWordSum (u.drop r) + invWordSum (v.drop r)) * invWordDGen q p)) % q ^ r := by
      rw [Nat.mul_comm c (invWordDGen q v), ← Nat.mul_assoc,
          Nat.mul_comm (2 ^ invWordSum u * invWordDGen q v) c]
      apply mod_mul_left_congr
      calc
        (2 ^ invWordSum u * invWordDGen q v) % q ^ r
            = (2 ^ invWordSum u * (2 ^ invWordSum (v.drop r) * invWordDGen q p)) % q ^ r :=
              mod_mul_left_congr hD_v
        _ = (2 ^ (invWordSum p + invWordSum (u.drop r) + invWordSum (v.drop r)) * invWordDGen q p) % q ^ r := by
              rw [hV_u, Nat.pow_add, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
    rw [hL, hR]
  have hdvd_u := pow_dvd_pow q hru
  have hdvd_v := pow_dvd_pow q hrv
  have hu_r : (2 ^ invWordSum u * a_u) % q ^ r = (c * invWordDGen q u) % q ^ r := by
    rw [← Nat.mod_mod_of_dvd _ hdvd_u, hu, Nat.mod_mod_of_dvd _ hdvd_u]
  have hv_r : (2 ^ invWordSum v * a_v) % q ^ r = (c * invWordDGen q v) % q ^ r := by
    rw [← Nat.mod_mod_of_dvd _ hdvd_v, hv, Nat.mod_mod_of_dvd _ hdvd_v]
  have _ := hc
  have hcleared' : (2 ^ invWordSum v * (2 ^ invWordSum u * a_u)) % q ^ r =
      (2 ^ invWordSum u * (2 ^ invWordSum v * a_v)) % q ^ r := by
    calc
      (2 ^ invWordSum v * (2 ^ invWordSum u * a_u)) % q ^ r
          = (2 ^ invWordSum v * (c * invWordDGen q u)) % q ^ r := mod_mul_left_congr hu_r
      _ = (2 ^ invWordSum u * (c * invWordDGen q v)) % q ^ r := hcleared
      _ = (2 ^ invWordSum u * (2 ^ invWordSum v * a_v)) % q ^ r := mod_mul_left_congr hv_r.symm
  have hL : (2 ^ invWordSum v * (2 ^ invWordSum u * a_u)) % q ^ r =
      (a_u * 2 ^ (invWordSum u + invWordSum v)) % q ^ r := by
    rw [Nat.pow_add]; congr 1; ac_rfl
  have hR : (2 ^ invWordSum u * (2 ^ invWordSum v * a_v)) % q ^ r =
      (a_v * 2 ^ (invWordSum u + invWordSum v)) % q ^ r := by
    rw [Nat.pow_add]; congr 1; ac_rfl
  rw [hL, hR] at hcleared'
  exact mod_pow_mul_cancel_coprime (gcd_two_pow_of_odd hq_odd (invWordSum u + invWordSum v)) hcleared'

/-- Generalized `2`-adic leaf suffix localization (in `Int` to cover all `c` including `c < 0`
and `c ≥ q + 2` without truncation). -/
theorem leaf_suffix_localization_gen {q : Nat} {c : Int} {p1 p2 w : List Nat}
    {y1 y2 m1 m2 K : Nat}
    (hq_odd : q % 2 = 1) (hK1 : 1 ≤ K) (hW : K - 1 ≤ invWordSum w)
    (hy1_odd : K ≤ invWordSum w ∨ y1 % 2 = 1)
    (hy2_odd : K ≤ invWordSum w ∨ y2 % 2 = 1)
    (hm1 : (q ^ w.length * m1 : Int) + c * (invWordDGen q w : Int) = (2 ^ invWordSum w * y1 : Int))
    (hm2 : (q ^ w.length * m2 : Int) + c * (invWordDGen q w : Int) = (2 ^ invWordSum w * y2 : Int)) :
    m1 % 2 ^ K = m2 % 2 ^ K := by
  have _ := p1; have _ := p2
  have hmod_side : (2 ^ invWordSum w * y1) % 2 ^ K = (2 ^ invWordSum w * y2) % 2 ^ K := by
    by_cases hge : K ≤ invWordSum w
    · have hdvd : 2 ^ K ∣ 2 ^ invWordSum w := pow2_dvd_pow2 hge
      rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_mul, Nat.zero_mod,
          Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_mul, Nat.zero_mod]
    · have hW_eq : invWordSum w = K - 1 := by omega
      have h1_odd : y1 % 2 = 1 := hy1_odd.resolve_left hge
      have h2_odd : y2 % 2 = 1 := hy2_odd.resolve_left hge
      have hpowK : 2 ^ K = 2 ^ (K - 1) * 2 := by
        have hsp : K = (K - 1) + 1 := (Nat.sub_add_cancel hK1).symm
        have hp : 2 ^ K = 2 ^ ((K - 1) + 1) := congrArg (fun t => 2 ^ t) hsp
        rw [hp, Nat.pow_succ]
      have hval : ∀ y, y % 2 = 1 → (2 ^ (K - 1) * y) % 2 ^ K = 2 ^ (K - 1) % 2 ^ K := by
        intro y hy
        have hdiv : y = 2 * (y / 2) + 1 := by omega
        have hexp : 2 ^ (K - 1) * y = (y / 2) * 2 ^ K + 2 ^ (K - 1) := by
          calc
            2 ^ (K - 1) * y = 2 ^ (K - 1) * (2 * (y / 2) + 1) := by rw [← hdiv]
            _ = (2 ^ (K - 1) * 2) * (y / 2) + 2 ^ (K - 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
            _ = (y / 2) * 2 ^ K + 2 ^ (K - 1) := by rw [← hpowK, Nat.mul_comm]
        rw [hexp, Nat.add_comm, Nat.add_mul_mod_self_right]
      rw [hW_eq, hval y1 h1_odd, hval y2 h2_odd]
  have hdiff_int : (q ^ w.length * m1 : Int) - (q ^ w.length * m2 : Int) =
      (2 ^ invWordSum w * y1 : Int) - (2 ^ invWordSum w * y2 : Int) := by omega
  have hdvd_rhs : ((2 ^ K : Nat) : Int) ∣
      ((2 ^ invWordSum w * y1 : Nat) : Int) - ((2 ^ invWordSum w * y2 : Nat) : Int) := by
    have hmod_int : ((2 ^ invWordSum w * y1 : Nat) : Int) % ((2 ^ K : Nat) : Int) =
        ((2 ^ invWordSum w * y2 : Nat) : Int) % ((2 ^ K : Nat) : Int) := by
      rw [← Int.natCast_emod, ← Int.natCast_emod, hmod_side]
    apply Int.dvd_of_emod_eq_zero
    have hs := Int.sub_emod ((2 ^ invWordSum w * y1 : Nat) : Int)
      ((2 ^ invWordSum w * y2 : Nat) : Int) ((2 ^ K : Nat) : Int)
    rw [hmod_int, Int.sub_self, Int.zero_emod] at hs
    exact hs
  have hdvd_lhs : ((2 ^ K : Nat) : Int) ∣
      ((q ^ w.length * m1 : Nat) : Int) - ((q ^ w.length * m2 : Nat) : Int) := by
    have heq : ((q ^ w.length * m1 : Nat) : Int) - ((q ^ w.length * m2 : Nat) : Int) =
        ((2 ^ invWordSum w * y1 : Nat) : Int) - ((2 ^ invWordSum w * y2 : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_pow]
      exact hdiff_int
    rw [heq]; exact hdvd_rhs
  have hmul_mod : (m1 * q ^ w.length) % 2 ^ K = (m2 * q ^ w.length) % 2 ^ K := by
    have h1 : (q ^ w.length * m1) % 2 ^ K = (q ^ w.length * m2) % 2 ^ K := by
      rcases hdvd_lhs with ⟨t, ht⟩
      have hba : ((q ^ w.length * m1 : Nat) : Int) =
          ((q ^ w.length * m2 : Nat) : Int) + ((2 ^ K : Nat) : Int) * t := by omega
      have hmi : ((q ^ w.length * m1 : Nat) : Int) % ((2 ^ K : Nat) : Int) =
          ((q ^ w.length * m2 : Nat) : Int) % ((2 ^ K : Nat) : Int) := by
        rw [hba, Int.add_mul_emod_self_left]
      rw [← Int.natCast_emod, ← Int.natCast_emod] at hmi
      exact Int.ofNat.inj hmi
    rw [Nat.mul_comm m1, Nat.mul_comm m2]
    exact h1
  have hcop_2q : Nat.gcd 2 (q ^ w.length) = 1 := by
    have h2q : Nat.gcd 2 q = 1 := by rw [Nat.gcd_rec, hq_odd]; simp
    rw [Nat.gcd_comm]
    exact gcd_pow_of_coprime (by rw [Nat.gcd_comm]; exact h2q) w.length
  exact mod_pow_mul_cancel_coprime hcop_2q hmul_mod

/-- Frozen top base-`q` digit law for `invWordDGen`. -/
theorem frozen_top_digit_gen (q : Nat) (u : List Nat) (uk : Nat) :
    invWordDGen q (u ++ [uk]) = 2 ^ uk * invWordDGen q u + q ^ u.length ∧
    invWordSum (u ++ [uk]) = invWordSum u + uk ∧
    invWordDGen q (u ++ [uk]) % q ^ u.length = (2 ^ uk * invWordDGen q u) % q ^ u.length := by
  refine ⟨invWordDGen_snoc q u uk, invWordSum_snoc u uk, ?_⟩
  rw [invWordDGen_snoc, Nat.add_mod_right]

/-- Single-step automatic positivity for `1 ≤ c ≤ q - 2` (odd `c`): `q * y + c = 2^u * a → 1 ≤ y`. -/
theorem positivity_step_of_c_le_q_sub_2 {q c u a : Nat} {y : Int}
    (_hc1 : 1 ≤ c) (hc_ub : c + 2 ≤ q) (hc_odd : c % 2 = 1)
    (ha : 1 ≤ a) (hu : 1 ≤ u)
    (heq : (q : Int) * y + (c : Int) = (2 ^ u * a : Nat)) :
    1 ≤ y := by
  have h2u : 2 ≤ 2 ^ u := pow2_ge_two hu
  have h2ua_ge2 : 2 ≤ 2 ^ u * a := by
    have := Nat.mul_le_mul_left (2 ^ u) ha; omega
  have hqy_gt : -(q : Int) < (q : Int) * y := by omega
  have hy_nonneg : 0 ≤ y := by
    by_cases hneg : y < 0
    · have : (q : Int) * y ≤ (q : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · omega
  have hy_ne0 : y ≠ 0 := by
    intro h0
    rw [h0] at heq
    have hc_eq : c = 2 ^ u * a := by omega
    have h2u_even : 2 ^ u % 2 = 0 := by
      have hsp : u = (u - 1) + 1 := by omega
      rw [hsp, Nat.pow_succ]; omega
    have heven : (2 ^ u * a) % 2 = 0 := by rw [Nat.mul_mod, h2u_even, Nat.zero_mul]
    omega
  omega

/-- Full inductive automatic positivity over every prefix of a positive word `u` whenever
`1 ≤ c ≤ q - 2` (odd `q, c`, `gcd(q, c) = 1`). -/
theorem positivity_of_c_le_q_sub_2 {q c a : Nat} {u : List Nat}
    (hq_odd : q % 2 = 1) (hc1 : 1 ≤ c) (hc_ub : c + 2 ≤ q) (hc_odd : c % 2 = 1)
    (hpos : IsPosWord u) (ha : 1 ≤ a)
    (hmod : (2 ^ invWordSum u * a) % q ^ u.length = (c * invWordDGen q u) % q ^ u.length) :
    ∀ k, k ≤ u.length →
      ∃ y : Nat, 1 ≤ y ∧ (1 ≤ k → y % 2 = 1) ∧
        q ^ k * y + c * invWordDGen q (u.take k) = 2 ^ invWordSum (u.take k) * a := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨a, ha, fun h0 => by omega, ?_⟩
    simp [invWordDGen, invWordSum]
  | succ k ih =>
    rcases ih (by omega) with ⟨y, hy1, _, hy_eq⟩
    have hk_lt : k < u.length := by omega
    let x := wordAt u k
    have hx1 : 1 ≤ x := hpos x (wordAt_mem u k hk_lt)
    have htake : u.take (k + 1) = u.take k ++ [x] := take_succ_eq_snoc u k hk_lt
    have hlen_k : (u.take k).length = k := by rw [List.length_take]; omega
    have hD_succ : invWordDGen q (u.take (k + 1)) = 2 ^ x * invWordDGen q (u.take k) + q ^ k := by
      rw [htake, invWordDGen_snoc, hlen_k]
    have hV_succ : invWordSum (u.take (k + 1)) = invWordSum (u.take k) + x := by
      rw [htake, invWordSum_snoc]
    have hdvd_k : q ^ (k + 1) ∣ q ^ u.length := pow_dvd_pow q hk
    have hmod_k : (2 ^ invWordSum (u.take (k + 1)) * a) % q ^ (k + 1) =
        (c * invWordDGen q (u.take (k + 1))) % q ^ (k + 1) := by
      have hsplit : u.take (k + 1) ++ u.drop (k + 1) = u := List.take_append_drop (k + 1) u
      have hlen_succ : (u.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
      have hmk : (2 ^ invWordSum u * a) % q ^ (k + 1) = (c * invWordDGen q u) % q ^ (k + 1) := by
        rw [← Nat.mod_mod_of_dvd _ hdvd_k, hmod, Nat.mod_mod_of_dvd _ hdvd_k]
      rw [← hsplit, invWordSum_append, invWordDGen_append, hlen_succ] at hmk
      have hL : 2 ^ (invWordSum (u.take (k + 1)) + invWordSum (u.drop (k + 1))) * a =
          (2 ^ invWordSum (u.take (k + 1)) * a) * 2 ^ invWordSum (u.drop (k + 1)) := by
        rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ invWordSum (u.drop (k + 1))) a,
            ← Nat.mul_assoc]
      have hR : (c * (2 ^ invWordSum (u.drop (k + 1)) * invWordDGen q (u.take (k + 1)) +
          q ^ (k + 1) * invWordDGen q (u.drop (k + 1)))) % q ^ (k + 1) =
          (c * invWordDGen q (u.take (k + 1)) * 2 ^ invWordSum (u.drop (k + 1))) % q ^ (k + 1) := by
        have hrew1 : c * (2 ^ invWordSum (u.drop (k + 1)) * invWordDGen q (u.take (k + 1)) +
            q ^ (k + 1) * invWordDGen q (u.drop (k + 1))) =
            c * invWordDGen q (u.take (k + 1)) * 2 ^ invWordSum (u.drop (k + 1)) +
              (c * invWordDGen q (u.drop (k + 1))) * q ^ (k + 1) := by
          rw [Nat.mul_add]; congr 1 <;> ac_rfl
        rw [hrew1, Nat.add_mul_mod_self_right]
      rw [hL, hR] at hmk
      exact mod_pow_mul_cancel_coprime (gcd_two_pow_of_odd hq_odd (invWordSum (u.drop (k + 1)))) hmk
    have hscaled_int : (q ^ k : Int) * ((2 ^ x * y : Int) - (c : Int)) +
        (c : Int) * (invWordDGen q (u.take (k + 1)) : Int) =
        ((2 ^ invWordSum (u.take (k + 1)) * a : Nat) : Int) := by
      have hmul : ((2 ^ x : Nat) : Int) * (((q ^ k * y : Nat) : Int) + ((c * invWordDGen q (u.take k) : Nat) : Int)) =
          ((2 ^ x : Nat) : Int) * ((2 ^ invWordSum (u.take k) * a : Nat) : Int) := by
        have h := congrArg (fun n : Nat => (n : Int)) (congrArg (2 ^ x * ·) hy_eq)
        simpa [Int.natCast_mul, Int.natCast_add] using h
      rw [hD_succ, hV_succ]
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow] at hmul ⊢
      have h2c : ((2 : Nat) : Int) = 2 := rfl
      simp only [h2c] at hmul ⊢
      have hR : (2 : Int) ^ x * ((2 : Int) ^ invWordSum (u.take k) * (a : Int)) =
          (2 : Int) ^ (invWordSum (u.take k) + x) * (a : Int) := by
        rw [Int.pow_add]; ac_rfl
      have hL1 : (2 : Int) ^ x * ((q : Int) ^ k * (y : Int)) =
          (q : Int) ^ k * ((2 : Int) ^ x * (y : Int) - (c : Int)) + (q : Int) ^ k * (c : Int) := by
        rw [Int.mul_sub, Int.sub_add_cancel]; ac_rfl
      rw [Int.mul_add, hL1, hR] at hmul
      have hL2 : (c : Int) * ((2 : Int) ^ x * (invWordDGen q (u.take k) : Int) + (q : Int) ^ k) =
          (q : Int) ^ k * (c : Int) + (2 : Int) ^ x * ((c : Int) * (invWordDGen q (u.take k) : Int)) := by
        rw [Int.mul_add, Int.add_comm]; congr 1 <;> ac_rfl
      rw [hL2]; omega
    have hq_dvd_diff : (q : Int) ∣ ((2 ^ x * y : Int) - (c : Int)) := by
      have hmod_int : ((2 ^ invWordSum (u.take (k + 1)) * a : Nat) : Int) % ((q ^ (k + 1) : Nat) : Int) =
          ((c * invWordDGen q (u.take (k + 1)) : Nat) : Int) % ((q ^ (k + 1) : Nat) : Int) := by
        rw [← Int.natCast_emod, ← Int.natCast_emod, hmod_k]
      have hsub_zero : ((q ^ k : Int) * ((2 ^ x * y : Int) - (c : Int))) % ((q ^ (k + 1) : Nat) : Int) = 0 := by
        have h1 := Int.sub_emod ((2 ^ invWordSum (u.take (k + 1)) * a : Nat) : Int)
          ((c * invWordDGen q (u.take (k + 1)) : Nat) : Int) ((q ^ (k + 1) : Nat) : Int)
        rw [hmod_int, Int.sub_self, Int.zero_emod] at h1
        have heq_sub : ((2 ^ invWordSum (u.take (k + 1)) * a : Nat) : Int) -
            ((c * invWordDGen q (u.take (k + 1)) : Nat) : Int) =
            (q ^ k : Int) * ((2 ^ x * y : Int) - (c : Int)) := by
          rw [Int.natCast_mul]; omega
        rw [← heq_sub]; exact h1
      rcases Int.dvd_of_emod_eq_zero hsub_zero with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hqpow : ((q ^ (k + 1) : Nat) : Int) = (q : Int) ^ k * (q : Int) := by
        rw [Nat.pow_succ, Int.natCast_mul, Int.natCast_pow]
      rw [hqpow, Int.mul_assoc] at ht
      have hqk_pos : (q : Int) ^ k ≠ 0 := by
        rw [← Int.natCast_pow]
        have := pow_pos_of_pos (by omega : 0 < q) k; omega
      exact Int.eq_of_mul_eq_mul_left hqk_pos ht
    rcases hq_dvd_diff with ⟨y'_int, hy'_eq⟩
    have hy'_ge1 : 1 ≤ y'_int := by
      apply positivity_step_of_c_le_q_sub_2 hc1 hc_ub hc_odd hy1 hx1
      rw [Int.natCast_mul, Int.natCast_pow]
      change (q : Int) * y'_int + (c : Int) = (2 : Int) ^ x * (y : Int)
      omega
    let y' := y'_int.toNat
    have hy'_cast : (y' : Int) = y'_int := Int.toNat_of_nonneg (by omega)
    have hy'_nat_eq : q * y' + c = 2 ^ x * y := by
      have : ((q * y' + c : Nat) : Int) = ((2 ^ x * y : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
        change (q : Int) * (y' : Int) + (c : Int) = (2 : Int) ^ x * (y : Int)
        rw [hy'_cast]; omega
      exact Int.ofNat.inj this
    have hy'_odd : y' % 2 = 1 := by
      have h2x_even : 2 ^ x % 2 = 0 := by
        have hsp : x = (x - 1) + 1 := by omega
        rw [hsp, Nat.pow_succ]; omega
      have h2xy_even : (2 ^ x * y) % 2 = 0 := by rw [Nat.mul_mod, h2x_even, Nat.zero_mul]
      have hmod2 := congrArg (fun t => t % 2) hy'_nat_eq
      rw [Nat.add_mod, Nat.mul_mod, hq_odd, Nat.one_mul, Nat.mod_mod, hc_odd, h2xy_even] at hmod2
      omega
    refine ⟨y', by omega, fun _ => hy'_odd, ?_⟩
    have hfin_int : ((q ^ (k + 1) * y' + c * invWordDGen q (u.take (k + 1)) : Nat) : Int) =
        ((2 ^ invWordSum (u.take (k + 1)) * a : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hscaled_int ⊢
      change (q : Int) ^ (k + 1) * (y' : Int) + (c : Int) * (invWordDGen q (u.take (k + 1)) : Int) =
        (2 : Int) ^ invWordSum (u.take (k + 1)) * (a : Int)
      have h2c : ((2 : Nat) : Int) = 2 := rfl
      simp only [h2c] at hscaled_int
      rw [Int.pow_succ, Int.mul_assoc ((q : Int) ^ k) (q : Int) (y' : Int), hy'_cast, ← hy'_eq]
      exact hscaled_int
    exact Int.ofNat.inj hfin_int

/-- Automatic positivity for `c = -1` (e.g. `3n - 1`): `q * y = 2^u * a + 1 → 1 ≤ y ∧ y % 2 = 1`. -/
theorem positivity_of_c_neg_one {q u a : Nat} {y : Int}
    (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q) (ha : 1 ≤ a) (hu : 1 ≤ u)
    (heq : (q : Int) * y = (2 ^ u * a : Nat) + 1) :
    1 ≤ y ∧ y % 2 = 1 := by
  have h2u : 2 ≤ 2 ^ u := pow2_ge_two hu
  have h2ua : 2 ≤ 2 ^ u * a := by have := Nat.mul_le_mul_left (2 ^ u) ha; omega
  have hy1 : 1 ≤ y := by
    by_cases h0 : y ≤ 0
    · have : (q : Int) * y ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h0
      omega
    · omega
  have hodd : y % 2 = 1 := by
    have h2u_even : 2 ^ u % 2 = 0 := by
      have hsp : u = (u - 1) + 1 := by omega
      rw [hsp, Nat.pow_succ]; omega
    have h2ua_even : (2 ^ u * a) % 2 = 0 := by rw [Nat.mul_mod, h2u_even, Nat.zero_mul]
    have h2ua_int : ((2 ^ u * a : Nat) : Int) % 2 = 0 := by
      change ((2 ^ u * a : Nat) : Int) % ((2 : Nat) : Int) = ((0 : Nat) : Int)
      rw [← Int.natCast_emod, h2ua_even]
    have hmod2 : ((q : Int) * y) % 2 = 1 := by
      rw [heq, Int.add_emod, h2ua_int]
      decide
    have hq_int : (q : Int) % 2 = 1 := by
      change (q : Int) % ((2 : Nat) : Int) = ((1 : Nat) : Int)
      rw [← Int.natCast_emod, hq_odd]
    rw [Int.mul_emod, hq_int, Int.one_mul, Int.emod_emod] at hmod2
    exact hmod2
  exact ⟨hy1, hodd⟩

private theorem exists_odd_decomp_fuel : ∀ fuel n : Nat, n ≤ fuel → 2 ≤ n → n % 2 = 0 →
    ∃ u a : Nat, 1 ≤ u ∧ 1 ≤ a ∧ a % 2 = 1 ∧ 2 ^ u * a = n
  | 0, n, hn, h2, _ => absurd (Nat.le_trans h2 hn) (Nat.not_succ_le_zero 1)
  | fuel + 1, n, hn, h2, heven => by
    let h := n / 2
    have hh_eq : 2 * h = n := by
      have hd := Nat.div_add_mod n 2
      rw [heven, Nat.add_zero] at hd
      exact hd
    have hh_ge1 : 1 ≤ h := by
      match h, hh_eq with
      | 0, heq0 =>
        rw [Nat.mul_zero] at heq0
        exact absurd (heq0 ▸ h2) (Nat.not_succ_le_zero 1)
      | m + 1, _ => exact Nat.succ_le_succ (Nat.zero_le m)
    match Nat.mod_two_eq_zero_or_one h with
    | Or.inr hodd =>
      exact ⟨1, h, Nat.le_refl 1, hh_ge1, hodd, by simpa using hh_eq⟩
    | Or.inl hzero =>
      have hh_ge2 : 2 ≤ h := by
        match h, hh_ge1, hzero with
        | 0, h1, _ => exact absurd h1 (Nat.not_succ_le_zero 0)
        | 1, _, hz => exact absurd hz (by decide)
        | k + 2, _, _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
      have hh_lt_n : h < n := by
        have : h + 1 ≤ h + h := Nat.add_le_add_left hh_ge1 h
        have h2h : h + h = 2 * h := by rw [Nat.two_mul]
        rw [h2h, hh_eq] at this
        exact this
      have hh_le : h ≤ fuel := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hh_lt_n hn)
      rcases exists_odd_decomp_fuel fuel h hh_le hh_ge2 hzero with ⟨u, a, hu1, ha1, haodd, hdec⟩
      refine ⟨u + 1, a, Nat.le_trans hu1 (Nat.le_succ u), ha1, haodd, ?_⟩
      rw [Nat.pow_succ]
      calc
        2 ^ u * 2 * a = 2 * (2 ^ u * a) := by
          rw [Nat.mul_comm (2 ^ u) 2, Nat.mul_assoc]
        _ = 2 * h := by rw [hdec]
        _ = n := hh_eq

/-- Constructive 2-adic decomposition `n = 2^u * a` with odd `a ≥ 1` for any even positive `n`. -/
theorem exists_odd_decomp_even (n : Nat) (h2 : 2 ≤ n) (heven : n % 2 = 0) :
    ∃ u a : Nat, 1 ≤ u ∧ 1 ≤ a ∧ a % 2 = 1 ∧ 2 ^ u * a = n :=
  exists_odd_decomp_fuel n n (Nat.le_refl n) h2 heven

/-- Sharp failure of automatic positivity for every odd `q ≥ 3` and odd `c ≥ q + 2`:
writing `c - q = 2^u * a` with odd `a ≥ 1`, we obtain `(2^u * a - c) = -q` and
`(2^u * a - c) / q = -1 < 0`. -/
theorem neg_counterexample_of_c_ge_q_add_2 {q c : Nat}
    (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q) (hc_odd : c % 2 = 1) (hc_lb : q + 2 ≤ c) :
    ∃ u a : Nat, 1 ≤ u ∧ 1 ≤ a ∧ a % 2 = 1 ∧
      (2 ^ u * a : Int) - (c : Int) = -(q : Int) ∧
      ((2 ^ u * a : Int) - (c : Int)) / (q : Int) = -1 ∧
      ((2 ^ u * a : Int) - (c : Int)) / (q : Int) < 0 := by
  have heven : (c - q) % 2 = 0 := by omega
  rcases exists_odd_decomp_even (c - q) (by omega) heven with ⟨u, a, hu1, ha1, haodd, hdec⟩
  have hsub : (2 ^ u * a : Int) - (c : Int) = -(q : Int) := by
    have hcast : (2 ^ u * a : Int) = ((c - q : Nat) : Int) := by
      have : ((2 ^ u * a : Nat) : Int) = ((c - q : Nat) : Int) := congrArg (fun n : Nat => (n : Int)) hdec
      simpa [Int.natCast_mul, Int.natCast_pow] using this
    rw [hcast]
    omega
  have hdiv : ((2 ^ u * a : Int) - (c : Int)) / (q : Int) = -1 := by
    rw [hsub]
    have hq_ne : (q : Int) ≠ 0 := by omega
    have hneg : (-(q : Int)) = (q : Int) * (-1) := by omega
    rw [hneg, Int.mul_ediv_cancel_left (-1) hq_ne]
  exact ⟨u, a, hu1, ha1, haodd, hsub, hdiv, by omega⟩

/-- Cycle sign-dichotomy (positive cycle with `c > 0`): `q^L < 2^W`. -/
theorem cycle_sign_pos_pos {q L W : Nat} {n_min c C_val : Int}
    (hC : 0 < C_val) (heq : ((2 ^ W : Int) - (q ^ L : Int)) * n_min = c * C_val)
    (hc : 0 < c) (hn : 0 < n_min) :
    q ^ L < 2 ^ W := by
  have hpos : 0 < c * C_val := Int.mul_pos hc hC
  rw [← heq] at hpos
  have hdiff : 0 < (2 ^ W : Int) - (q ^ L : Int) := by
    by_cases hle : (2 ^ W : Int) - (q ^ L : Int) ≤ 0
    · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : 0 ≤ n_min)
      omega
    · omega
  have hlt_int : ((q ^ L : Nat) : Int) < ((2 ^ W : Nat) : Int) := by
    rw [Int.natCast_pow, Int.natCast_pow]
    change (q : Int) ^ L < (2 : Int) ^ W
    omega
  exact Int.ofNat_lt.mp hlt_int

/-- Cycle sign-dichotomy (opposite signs: `3n - 1` positive cycle or negative cycle with `c > 0`): `2^W < q^L`. -/
theorem cycle_sign_opp {q L W : Nat} {n_min c C_val : Int}
    (hC : 0 < C_val) (heq : ((2 ^ W : Int) - (q ^ L : Int)) * n_min = c * C_val)
    (hopp : (c < 0 ∧ 0 < n_min) ∨ (0 < c ∧ n_min < 0)) :
    2 ^ W < q ^ L := by
  have hdiff : (2 ^ W : Int) - (q ^ L : Int) < 0 := by
    rcases hopp with ⟨hc, hn⟩ | ⟨hc, hn⟩
    · have hneg : c * C_val < 0 := Int.mul_neg_of_neg_of_pos hc hC
      rw [← heq] at hneg
      by_cases hge : 0 ≤ (2 ^ W : Int) - (q ^ L : Int)
      · have := Int.mul_nonneg hge (by omega : 0 ≤ n_min); omega
      · omega
    · have hpos : 0 < c * C_val := Int.mul_pos hc hC
      rw [← heq] at hpos
      by_cases hge : 0 ≤ (2 ^ W : Int) - (q ^ L : Int)
      · have := Int.mul_nonpos_of_nonneg_of_nonpos hge (by omega : n_min ≤ 0); omega
      · omega
  have hlt_int : ((2 ^ W : Nat) : Int) < ((q ^ L : Nat) : Int) := by
    rw [Int.natCast_pow, Int.natCast_pow]
    change (2 : Int) ^ W < (q : Int) ^ L
    omega
  exact Int.ofNat_lt.mp hlt_int

/-- Cycle sign-dichotomy (both negative: `c < 0, n_min < 0`): `q^L < 2^W`. -/
theorem cycle_sign_neg_neg {q L W : Nat} {n_min c C_val : Int}
    (hC : 0 < C_val) (heq : ((2 ^ W : Int) - (q ^ L : Int)) * n_min = c * C_val)
    (hc : c < 0) (hn : n_min < 0) :
    q ^ L < 2 ^ W := by
  have hneg : c * C_val < 0 := Int.mul_neg_of_neg_of_pos hc hC
  rw [← heq] at hneg
  have hdiff : 0 < (2 ^ W : Int) - (q ^ L : Int) := by
    by_cases hle : (2 ^ W : Int) - (q ^ L : Int) ≤ 0
    · have := Int.mul_nonneg_of_nonpos_of_nonpos hle (by omega : n_min ≤ 0)
      omega
    · omega
  have hlt_int : ((q ^ L : Nat) : Int) < ((2 ^ W : Nat) : Int) := by
    rw [Int.natCast_pow, Int.natCast_pow]
    change (q : Int) ^ L < (2 : Int) ^ W
    omega
  exact Int.ofNat_lt.mp hlt_int

/-! ## Section 5 — Pure Kernel `decide` Witnesses (mod `9`, mod `25`, mod `49`) -/

private def firstValAux (q c d y : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, v =>
    if (2 ^ v * y) % q == c % q then v else firstValAux q c d y fuel (v + 1)

/-- Smallest valuation `v ∈ {1, ..., d}` with `2^v * y ≡ c (mod q)`, or `0` on dead leaves. -/
def firstValQ (q c d y : Nat) : Nat :=
  firstValAux q c d y d 1

/-- Generalized first inverse branch `c₀^(q,c)(y) = (2^{v₀(y)} * y - c) / q` (for `y ≥ c` or `c = 1`). -/
def c0Q (q c d y : Nat) : Nat :=
  let v := firstValQ q c d y
  if v = 0 then 0 else (2 ^ v * y - c) / q

private def filterRange (n : Nat) (p : Nat → Bool) : List Nat :=
  (List.range n).filter p

def D0List (q c d : Nat) : List Nat :=
  filterRange q (fun y => !(isActiveCosetQ q c d y))

def D1List (q c d : Nat) : List Nat :=
  filterRange (q * q) (fun y =>
    isActiveCosetQ q c d y && !(isActiveCosetQ q c d (c0Q q c d y % q)))

def isInB2 (q c d z : Nat) : Bool :=
  !(isActiveCosetQ q c d (z % q)) || !(isActiveCosetQ q c d (c0Q q c d (z % (q * q)) % q))

def isInD1 (q c d z : Nat) : Bool :=
  isActiveCosetQ q c d (z % q) && !(isActiveCosetQ q c d (c0Q q c d (z % (q * q)) % q))

def d1_d1_list (q c d : Nat) : List Nat :=
  (D1List q c d).filter (fun y =>
    let x1 := sigmaQ q c d (c0Q q c d y) % (q * q)
    let x2 := sigmaQ q c d x1 % (q * q)
    isInD1 q c d x1 && isInD1 q c d x2)

def c1_in_d0_list (q c d : Nat) : List Nat :=
  (D1List q c d).filter (fun y =>
    let x1 := sigmaQ q c d (c0Q q c d y) % q
    !(isActiveCosetQ q c d x1))

def b2_b2_list (q c d : Nat) : List Nat :=
  (D1List q c d).filter (fun y =>
    let x1 := sigmaQ q c d (c0Q q c d y) % (q * q)
    let x2 := sigmaQ q c d x1 % (q * q)
    isInB2 q c d x1 && isInB2 q c d x2)

def triple_b2_list (q c d : Nat) : List Nat :=
  (D1List q c d).filter (fun y =>
    let x1 := sigmaQ q c d (c0Q q c d y) % (q * q)
    let x2 := sigmaQ q c d x1 % (q * q)
    let x3 := sigmaQ q c d x2 % (q * q)
    isInB2 q c d x1 && isInB2 q c d x2 && isInB2 q c d x3)

/-- Axiom-free `decide` witness for unified mod-`9` (`q = 3, c = 1, d = 2`): shield intact. -/
theorem witness_h012_mod9 :
    D0List 3 1 2 = [0] ∧
    (D1List 3 1 2).length = 2 ∧
    (d1_d1_list 3 1 2).length = 0 ∧
    (c1_in_d0_list 3 1 2).length = 0 ∧
    (b2_b2_list 3 1 2).length = 0 := by
  decide

/-- Axiom-free `decide` witness for unified mod-`25` (`q = 5, c = 1, d = 4`): depth-2 collisions `[11, 22]`. -/
theorem witness_h012_mod25 :
    D0List 5 1 4 = [0] ∧
    (D1List 5 1 4).length = 4 ∧
    d1_d1_list 5 1 4 = [11, 22] ∧
    (c1_in_d0_list 5 1 4).length = 0 ∧
    (b2_b2_list 5 1 4).length = 2 := by
  decide

/-- Axiom-free `decide` witness for unified mod-`49` (`q = 7, c = 1, d = 3`): depth-0 collisions & triple dead chains. -/
theorem witness_h012_mod49 :
    D0List 7 1 3 = [0, 3, 5, 6] ∧
    (D1List 7 1 3).length = 12 ∧
    (d1_d1_list 7 1 3).length = 0 ∧
    (c1_in_d0_list 7 1 3).length = 6 ∧
    b2_b2_list 7 1 3 = [9, 11, 18, 29, 36] ∧
    triple_b2_list 7 1 3 = [9, 11, 18, 29] := by
  decide

end CollatzLab.H012
