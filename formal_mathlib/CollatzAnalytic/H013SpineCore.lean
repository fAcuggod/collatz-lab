module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace CollatzAnalytic

/-!
# H013 Spine Core: `[3^k]` State Space, `4m` Hamiltonian Cycle, Branch Bijections, and `qn + c` Dichotomy

This module formalizes the exact modular arithmetic and cyclic-spine structure of the
Krasikov–Lagarias state space `[3^k] = {m ∈ Z/3^k Z : m ≡ 2 (mod 3)}` (`k ≥ 2`), indexed
canonically by `Fin (3 ^ (k - 1))` via `res k i = 3 * i.val + 2`.

Main results:
* `orderOf_four_zmod`, `shift4_iter_period`, `shift4_orbit_surj`: `ord_{3^k}(4) = 3^(k-1)`
  and single Hamiltonian cycle action of `m ↦ 4m mod 3^k` on `[3^k]`.
* `tau2_bijective`, `tau8_bijective`, `tau2_lift_coverage`, `tau8_lift_coverage`:
  exact bijectivity of branch target maps onto `[3^(k-1)]` and full `Fin 3` fiber-lift
  coverage for `k ≥ 3`.
* `T5c` (`negMod3Pow_bijective_mod3`, `q5_four_disjoint_invariant_orbits`,
  `q7_three_active_disjoint_orbits`): algebraic spine-cycle dichotomy across `3n - 1`,
  `q = 5`, and `q = 7`.
-/

/-! ## 1. State space `[3^k]` and fiber lifts -/

/-- Canonical residue in `[3^k] = {m < 3^k | m ≡ 2 (mod 3)}` for index `i : Fin (3 ^ (k - 1))`. -/
def res (k : Nat) (i : Fin (3 ^ (k - 1))) : Nat :=
  3 * i.val + 2

lemma three_pow_sub_one_mul_three {k : Nat} (hk : 1 ≤ k) :
    3 * 3 ^ (k - 1) = 3 ^ k := by
  have h : k = (k - 1) + 1 := by omega
  conv_rhs => rw [h, Nat.pow_succ, Nat.mul_comm]

lemma three_pow_sub_two_mul_three {k : Nat} (hk : 2 ≤ k) :
    3 * 3 ^ (k - 2) = 3 ^ (k - 1) := by
  have h : k - 1 = (k - 2) + 1 := by omega
  conv_rhs => rw [h, Nat.pow_succ, Nat.mul_comm]

lemma three_pow_sub_three_mul_three {k : Nat} (hk : 3 ≤ k) :
    3 * 3 ^ (k - 3) = 3 ^ (k - 2) := by
  have h : k - 2 = (k - 3) + 1 := by omega
  conv_rhs => rw [h, Nat.pow_succ, Nat.mul_comm]

theorem res_lt (k : Nat) (hk : 1 ≤ k) (i : Fin (3 ^ (k - 1))) : res k i < 3 ^ k := by
  have hmul := three_pow_sub_one_mul_three hk
  have hi := i.isLt
  unfold res
  omega

theorem res_mod3 (k : Nat) (i : Fin (3 ^ (k - 1))) : res k i % 3 = 2 := by
  unfold res
  omega

theorem res_injective (k : Nat) : Function.Injective (res k) := by
  intro i j h
  unfold res at h
  exact Fin.ext (by omega)

theorem res_mod9_cases (k : Nat) (i : Fin (3 ^ (k - 1))) :
    res k i % 9 = 2 ∨ res k i % 9 = 5 ∨ res k i % 9 = 8 := by
  unfold res
  omega

theorem res_mod9_eq_two_iff (k : Nat) (i : Fin (3 ^ (k - 1))) :
    res k i % 9 = 2 ↔ i.val % 3 = 0 := by
  unfold res
  omega

theorem res_mod9_eq_five_iff (k : Nat) (i : Fin (3 ^ (k - 1))) :
    res k i % 9 = 5 ↔ i.val % 3 = 1 := by
  unfold res
  omega

theorem res_mod9_eq_eight_iff (k : Nat) (i : Fin (3 ^ (k - 1))) :
    res k i % 9 = 8 ↔ i.val % 3 = 2 := by
  unfold res
  omega

theorem res_coprime_three_pow (k : Nat) (i : Fin (3 ^ (k - 1))) (m : Nat) :
    Nat.Coprime (res k i) (3 ^ m) := by
  apply Nat.Coprime.pow_right
  have h3 : Nat.Prime 3 := by decide
  rw [Nat.Coprime, Nat.gcd_comm]
  exact h3.coprime_iff_not_dvd.mpr (by
    intro hdvd
    have hmod : res k i % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := res_mod3 k i
    omega)

/-- Fiber lift from `[3^(k-1)]` to `[3^k]`: `r + j * 3^(k-1)` in residue coordinates. -/
def lift (k : Nat) (hk : 2 ≤ k) (r : Fin (3 ^ (k - 2))) (j : Fin 3) : Fin (3 ^ (k - 1)) :=
  ⟨r.val + j.val * 3 ^ (k - 2), by
    have hmul := three_pow_sub_two_mul_three hk
    have hr := r.isLt
    have hj := j.isLt
    have hle : j.val ≤ 2 := by omega
    have hmul_le : j.val * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ hle
    omega⟩

/-- Projection from `[3^k]` to `[3^(k-1)]`: reduction modulo `3^(k-1)`. -/
def proj (k : Nat) (_hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) : Fin (3 ^ (k - 2)) :=
  ⟨i.val % 3 ^ (k - 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Fiber coordinate `j ∈ Fin 3` of `i ∈ [3^k]` above `proj k hk i ∈ [3^(k-1)]`. -/
def fiberIdx (k : Nat) (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) : Fin 3 :=
  ⟨i.val / 3 ^ (k - 2), by
    have hmul := three_pow_sub_two_mul_three hk
    have hpos : 0 < 3 ^ (k - 2) := Nat.pow_pos (by decide)
    exact (Nat.div_lt_iff_lt_mul hpos).mpr (by linarith [i.isLt])⟩

theorem res_lift (k : Nat) (hk : 2 ≤ k) (r : Fin (3 ^ (k - 2))) (j : Fin 3) :
    res k (lift k hk r j) = res (k - 1) r + j.val * 3 ^ (k - 1) := by
  have hmul := three_pow_sub_two_mul_three hk
  simp only [res, lift]
  have h1 : 3 * (r.val + j.val * 3 ^ (k - 2)) + 2 = (3 * r.val + 2) + j.val * (3 * 3 ^ (k - 2)) := by
    ring
  rw [h1, hmul]

theorem proj_lift (k : Nat) (hk : 2 ≤ k) (r : Fin (3 ^ (k - 2))) (j : Fin 3) :
    proj k hk (lift k hk r j) = r := by
  apply Fin.ext
  simp only [proj, lift]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]

theorem fiberIdx_lift (k : Nat) (hk : 2 ≤ k) (r : Fin (3 ^ (k - 2))) (j : Fin 3) :
    fiberIdx k hk (lift k hk r j) = j := by
  apply Fin.ext
  simp only [fiberIdx, lift]
  have hpos : 0 < 3 ^ (k - 2) := Nat.pow_pos (by decide)
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt r.isLt, Nat.zero_add]

theorem lift_proj_fiberIdx (k : Nat) (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) :
    lift k hk (proj k hk i) (fiberIdx k hk i) = i := by
  apply Fin.ext
  simp only [lift, proj, fiberIdx]
  have h := Nat.div_add_mod i.val (3 ^ (k - 2))
  linarith [Nat.mul_comm (3 ^ (k - 2)) (i.val / 3 ^ (k - 2))]

/-- Equivalence decomposing `[3^k]` into `[3^(k-1)] × Fin 3` via fiber lifts. -/
def fiberEquiv (k : Nat) (hk : 2 ≤ k) : Fin (3 ^ (k - 2)) × Fin 3 ≃ Fin (3 ^ (k - 1)) where
  toFun p := lift k hk p.1 p.2
  invFun i := (proj k hk i, fiberIdx k hk i)
  left_inv p := Prod.ext (proj_lift k hk p.1 p.2) (fiberIdx_lift k hk p.1 p.2)
  right_inv i := lift_proj_fiberIdx k hk i

theorem res_lift_mod9 (k : Nat) (hk : 3 ≤ k) (r : Fin (3 ^ (k - 2))) (j : Fin 3) :
    res k (lift k (by omega) r j) % 9 = res (k - 1) r % 9 := by
  rw [res_lift]
  have h9 : 9 ∣ 3 ^ (k - 1) := by
    have hpow : 3 ^ 2 ∣ 3 ^ (k - 1) := Nat.pow_dvd_pow 3 (by omega)
    simpa using hpow
  rcases h9 with ⟨m, hm⟩
  rw [hm]
  have hmul : j.val * (9 * m) = (j.val * m) * 9 := by ring
  rw [hmul, Nat.add_mul_mod_self_right]

theorem res_proj_mod9 (k : Nat) (hk : 3 ≤ k) (i : Fin (3 ^ (k - 1))) :
    res k i % 9 = res (k - 1) (proj k (by omega) i) % 9 := by
  have h := res_lift_mod9 k hk (proj k (by omega) i) (fiberIdx k (by omega) i)
  rw [lift_proj_fiberIdx] at h
  exact h

/-! ## 2. Cyclic shift `shift4`, LTE order `ord_{3^k}(4) = 3^(k-1)`, and Hamiltonian cycle -/

/-- Cyclic spine shift `m ↦ 4m mod 3^k` in `Fin (3 ^ (k - 1))` coordinates. -/
def shift4 (k : Nat) (_hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) : Fin (3 ^ (k - 1)) :=
  ⟨(4 * i.val + 2) % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem res_shift4 (k : Nat) (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) :
    res k (shift4 k hk i) = (4 * res k i) % 3 ^ k := by
  have hmul := three_pow_sub_one_mul_three (by omega : 1 ≤ k)
  unfold res shift4
  dsimp only
  generalize i.val = iv
  set M := 3 ^ (k - 1)
  have hpos : 0 < M := Nat.pow_pos (by decide)
  have hdiv := Nat.div_add_mod (4 * iv + 2) M
  have hrem : (4 * iv + 2) % M < M := Nat.mod_lt _ hpos
  have heq : 4 * (3 * iv + 2) = (3 * ((4 * iv + 2) % M) + 2) + ((4 * iv + 2) / M) * 3 ^ k := by
    rw [← hmul]
    nlinarith
  have hlt : 3 * ((4 * iv + 2) % M) + 2 < 3 ^ k := by omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem res_shift4_iter (k : Nat) (hk : 2 ≤ k) (t : Nat) (i : Fin (3 ^ (k - 1))) :
    res k ((shift4 k hk)^[t] i) = (4 ^ t * res k i) % 3 ^ k := by
  induction t generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    exact (Nat.mod_eq_of_lt (res_lt k (by omega) i)).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply', res_shift4, ih]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hpow : 4 * (4 ^ t * res k i) = 4 ^ (t + 1) * res k i := by ring
    rw [hpow]

theorem proj_shift4 (k : Nat) (hk : 3 ≤ k) (i : Fin (3 ^ (k - 1))) :
    proj k (by omega) (shift4 k (by omega) i) =
      shift4 (k - 1) (by omega) (proj k (by omega) i) := by
  apply Fin.ext
  simp only [proj, shift4]
  have hdvd : 3 ^ (k - 2) ∣ 3 ^ (k - 1) := Nat.pow_dvd_pow 3 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have h1 : (4 * i.val + 2) % 3 ^ (k - 2) = (4 * (i.val % 3 ^ (k - 2)) + 2) % 3 ^ (k - 2) := by
    rw [Nat.add_mod, Nat.mul_mod 4 i.val, Nat.add_mod (4 * (i.val % 3 ^ (k - 2))),
      Nat.mul_mod 4 (i.val % 3 ^ (k - 2)), Nat.mod_mod]
  simpa [Nat.sub_sub] using h1

/-- General helper: translating `a ^ m % N = 1` to `ZMod N` for `1 < N`. -/
lemma zmod_pow_eq_one_iff {a m N : Nat} (hN : 1 < N) :
    (a : ZMod N) ^ m = 1 ↔ a ^ m % N = 1 := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < N) := ⟨hN⟩
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  · intro h
    have hcast : ((a ^ m : Nat) : ZMod N) = ((1 : Nat) : ZMod N) := by
      rw [ZMod.natCast_eq_natCast_iff']
      rw [h, Nat.mod_eq_of_lt hN]
    simpa using hcast

/-- General order-of-element theorem for prime powers `p ^ k` (`k ≥ 2`). -/
theorem orderOf_zmod_prime_pow {p a k : Nat} (hp : Nat.Prime p) (hk : 2 ≤ k)
    (h1 : a ^ (p ^ (k - 1)) % p ^ k = 1)
    (h2 : a ^ (p ^ (k - 2)) % p ^ k ≠ 1) :
    orderOf (a : ZMod (p ^ k)) = p ^ (k - 1) := by
  have hN : 1 < p ^ k := by
    calc 1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
  have hz1 : (a : ZMod (p ^ k)) ^ (p ^ (k - 1)) = 1 := (zmod_pow_eq_one_iff hN).mpr h1
  have hz2 : (a : ZMod (p ^ k)) ^ (p ^ (k - 2)) ≠ 1 := by
    intro heq
    exact h2 ((zmod_pow_eq_one_iff hN).mp heq)
  have hdvd : orderOf (a : ZMod (p ^ k)) ∣ p ^ (k - 1) := orderOf_dvd_of_pow_eq_one hz1
  rw [Nat.dvd_prime_pow hp] at hdvd
  rcases hdvd with ⟨j, hjle, hj⟩
  by_cases hjeq : j = k - 1
  · rw [hj, hjeq]
  · exfalso
    have hjlt : j ≤ k - 2 := by omega
    have hdvd2 : orderOf (a : ZMod (p ^ k)) ∣ p ^ (k - 2) := by
      rw [hj]
      exact Nat.pow_dvd_pow p hjlt
    exact hz2 (orderOf_dvd_iff_pow_eq_one.mp hdvd2)

/-- Lifting the Exponent (LTE) for `4`: `4 ^ (3 ^ r) ≡ 1 + 3 ^ (r + 1) (mod 3 ^ (r + 2))`. -/
theorem lte_four_pow_three (r : Nat) :
    4 ^ (3 ^ r) % 3 ^ (r + 2) = 1 + 3 ^ (r + 1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    set A := 3 ^ (r + 1)
    have hmod_lt : 1 + 3 * A < 9 * A := by
      have hA : 3 ≤ A := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpow2 : 3 ^ (r + 2) = 3 * A := by
      simp only [A]
      rw [show r + 2 = (r + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpow3 : 3 ^ (r + 1 + 2) = 9 * A := by
      simp only [A]
      rw [show r + 1 + 2 = (r + 1) + 2 by omega, Nat.pow_add]
      ring
    have hpow1 : 3 ^ (r + 1 + 1) = 3 * A := by
      simp only [A]
      rw [show r + 1 + 1 = (r + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hdiv := Nat.div_add_mod (4 ^ (3 ^ r)) (3 ^ (r + 2))
    rw [ih, hpow2] at hdiv
    set c := 4 ^ (3 ^ r) / (3 * A)
    have hbase : 4 ^ (3 ^ r) = 1 + A * (1 + 3 * c) := by
      have : 3 * A * c + (1 + A) = 1 + A * (1 + 3 * c) := by ring
      linarith
    have hcube : 4 ^ (3 ^ (r + 1)) = (4 ^ (3 ^ r)) ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_mul]
    rw [hcube, hbase, hpow3, hpow1]
    set u := 1 + 3 * c
    have h3A : 3 * (A / 3) = A := by
      have h3dvd : 3 ∣ A := ⟨3 ^ r, by simp [A, Nat.pow_succ, Nat.mul_comm]⟩
      exact Nat.mul_div_cancel' h3dvd
    set B := A / 3
    have hAeq : A = 3 * B := h3A.symm
    have hexpand : (1 + A * u) ^ 3 =
        (1 + 3 * A) + (9 * A) * (c + B * u ^ 2 + B ^ 2 * u ^ 3) := by
      rw [hAeq]
      simp only [u]
      ring
    rw [hexpand, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt]

theorem four_pow_three_pred_mod (k : Nat) (hk : 2 ≤ k) :
    4 ^ (3 ^ (k - 1)) % 3 ^ k = 1 := by
  have h := lte_four_pow_three (k - 1)
  have h1 : k - 1 + 1 = k := by omega
  have h2 : k - 1 + 2 = k + 1 := by omega
  rw [h1, h2] at h
  have hdvd : 3 ^ k ∣ 3 ^ (k + 1) := Nat.pow_dvd_pow 3 (by omega)
  calc 4 ^ (3 ^ (k - 1)) % 3 ^ k
      = (4 ^ (3 ^ (k - 1)) % 3 ^ (k + 1)) % 3 ^ k := (Nat.mod_mod_of_dvd _ hdvd).symm
    _ = (1 + 3 ^ k) % 3 ^ k := by rw [h]
    _ = 1 % 3 ^ k := by rw [Nat.add_mod_right]
    _ = 1 := Nat.mod_eq_of_lt (by
        calc 1 < 3 ^ 2 := by decide
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk)

theorem four_pow_three_pred_two_ne_one (k : Nat) (hk : 2 ≤ k) :
    4 ^ (3 ^ (k - 2)) % 3 ^ k ≠ 1 := by
  have h := lte_four_pow_three (k - 2)
  have h1 : k - 2 + 1 = k - 1 := by omega
  have h2 : k - 2 + 2 = k := by omega
  rw [h1, h2] at h
  rw [h]
  have hpos : 0 < 3 ^ (k - 1) := Nat.pow_pos (by decide)
  omega

/-- Exact multiplicative order `ord_{3^k}(4) = 3^(k-1)` for all `k ≥ 2`. -/
theorem orderOf_four_zmod (k : Nat) (hk : 2 ≤ k) :
    orderOf (4 : ZMod (3 ^ k)) = 3 ^ (k - 1) :=
  orderOf_zmod_prime_pow (by decide) hk (four_pow_three_pred_mod k hk)
    (four_pow_three_pred_two_ne_one k hk)

theorem four_pow_mod_eq_one_iff (k : Nat) (hk : 2 ≤ k) (t : Nat) :
    4 ^ t % 3 ^ k = 1 ↔ 3 ^ (k - 1) ∣ t := by
  have hN : 1 < 3 ^ k := by
    calc 1 < 3 ^ 2 := by decide
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  rw [← zmod_pow_eq_one_iff hN, ← orderOf_dvd_iff_pow_eq_one]
  simpa using (Iff.of_eq (congrArg (· ∣ t) (orderOf_four_zmod k hk)))

theorem shift4_iter_period (k : Nat) (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) :
    (shift4 k hk)^[3 ^ (k - 1)] i = i := by
  apply res_injective k
  rw [res_shift4_iter, Nat.mul_mod, four_pow_three_pred_mod k hk, one_mul,
    Nat.mod_mod, Nat.mod_eq_of_lt (res_lt k (by omega) i)]

theorem shift4_orbit_injective (k : Nat) (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) :
    Function.Injective (fun t : Fin (3 ^ (k - 1)) => (shift4 k hk)^[t.val] i) := by
  intro t1 t2 h
  wlog hle : t1.val ≤ t2.val generalizing t1 t2
  · exact (this h.symm (by omega)).symm
  have hres := congrArg (res k) h
  rw [res_shift4_iter, res_shift4_iter] at hres
  have hcop_res : Nat.Coprime (res k i) (3 ^ k) := res_coprime_three_pow k i k
  have hcop_4 : Nat.Coprime (4 ^ t1.val) (3 ^ k) := by
    apply Nat.Coprime.pow
    decide
  have hdvd_diff : 3 ^ k ∣ 4 ^ t2.val * res k i - 4 ^ t1.val * res k i := by
    have hle_mul : 4 ^ t1.val * res k i ≤ 4 ^ t2.val * res k i :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle)
    exact (Nat.modEq_iff_dvd' hle_mul).mp hres
  have hfac : 4 ^ t2.val * res k i - 4 ^ t1.val * res k i =
      (4 ^ t1.val * res k i) * (4 ^ (t2.val - t1.val) - 1) := by
    have hpow : 4 ^ t2.val = 4 ^ t1.val * 4 ^ (t2.val - t1.val) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    rw [hpow]
    have h1 : 1 ≤ 4 ^ (t2.val - t1.val) := Nat.one_le_pow _ _ (by decide)
    zify [h1, Nat.mul_le_mul_right (res k i) (Nat.le_mul_of_pos_right (4 ^ t1.val) (by omega : 0 < 4 ^ (t2.val - t1.val)))]
    ring
  rw [hfac] at hdvd_diff
  have hcop : Nat.Coprime (3 ^ k) (4 ^ t1.val * res k i) :=
    (hcop_4.mul_left hcop_res).symm
  have hdvd_sub : 3 ^ k ∣ 4 ^ (t2.val - t1.val) - 1 := hcop.dvd_of_dvd_mul_left hdvd_diff
  have h1le : 1 ≤ 4 ^ (t2.val - t1.val) := Nat.one_le_pow _ _ (by decide)
  have hmod1 : 4 ^ (t2.val - t1.val) % 3 ^ k = 1 := by
    have hmodeq : 1 ≡ 4 ^ (t2.val - t1.val) [MOD 3 ^ k] :=
      (Nat.modEq_iff_dvd' h1le).mpr hdvd_sub
    have hN : 1 < 3 ^ k := by
      calc 1 < 3 ^ 2 := by decide
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    rw [Nat.ModEq, Nat.mod_eq_of_lt hN] at hmodeq
    exact hmodeq.symm
  have hdivN : 3 ^ (k - 1) ∣ t2.val - t1.val := (four_pow_mod_eq_one_iff k hk _).mp hmod1
  have hltN : t2.val - t1.val < 3 ^ (k - 1) := by omega
  have hzero : t2.val - t1.val = 0 := Nat.eq_zero_of_dvd_of_lt hdivN hltN
  exact Fin.ext (by omega)

theorem shift4_orbit_bijective (k : Nat) (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) :
    Function.Bijective (fun t : Fin (3 ^ (k - 1)) => (shift4 k hk)^[t.val] i) :=
  Finite.injective_iff_bijective.mp (shift4_orbit_injective k hk i)

/-- Single Hamiltonian cycle surjectivity: every `j` is reachable from `i` in `< 3^(k-1)` steps. -/
theorem shift4_orbit_surj (k : Nat) (hk : 2 ≤ k) (i j : Fin (3 ^ (k - 1))) :
    ∃ t < 3 ^ (k - 1), (shift4 k hk)^[t] i = j := by
  rcases (shift4_orbit_bijective k hk i).2 j with ⟨t, ht⟩
  exact ⟨t.val, t.isLt, ht⟩

theorem shift4_bijective (k : Nat) (hk : 2 ≤ k) : Function.Bijective (shift4 k hk) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro i j h
  have h1 := congrArg (fun x => (shift4 k hk)^[3 ^ (k - 1) - 1] x) h
  have hpos : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
  have hstep : ∀ x, (shift4 k hk)^[3 ^ (k - 1) - 1] (shift4 k hk x) = x := by
    intro x
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos,
      shift4_iter_period]
  rwa [hstep, hstep] at h1

/-! ## 3. Branch target maps `tau2`, `tau8`, bijectivity, and `k ≥ 3` lift coverage -/

/-- Branch target map for `m ≡ 2 (mod 9)`: encodes `(4m - 2) / 3 mod 3^(k-1)`. -/
def tau2 (k : Nat) (_hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) : Fin (3 ^ (k - 2)) :=
  ⟨(4 * (i.val / 3)) % 3 ^ (k - 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Branch target map for `m ≡ 8 (mod 9)`: encodes `(2m - 1) / 3 mod 3^(k-1)`. -/
def tau8 (k : Nat) (_hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) : Fin (3 ^ (k - 2)) :=
  ⟨(2 * (i.val / 3) + 1) % 3 ^ (k - 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem res_tau2 (k : Nat) (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) (hi : res k i % 9 = 2) :
    res (k - 1) (tau2 k hk i) = ((4 * res k i - 2) / 3) % 3 ^ (k - 1) := by
  have hi3 : i.val % 3 = 0 := (res_mod9_eq_two_iff k i).mp hi
  have hmul := three_pow_sub_two_mul_three hk
  unfold res tau2
  dsimp only
  generalize i.val = iv at hi3 ⊢
  set q := iv / 3
  have hiq : iv = 3 * q := by omega
  have hres : (4 * (3 * iv + 2) - 2) / 3 = 3 * (4 * q) + 2 := by omega
  rw [hres]
  set M := 3 ^ (k - 2)
  have hpos : 0 < M := Nat.pow_pos (by decide)
  have hdiv := Nat.div_add_mod (4 * q) M
  have hrem : (4 * q) % M < M := Nat.mod_lt _ hpos
  have heq : 3 * (4 * q) + 2 = (3 * ((4 * q) % M) + 2) + ((4 * q) / M) * 3 ^ (k - 1) := by
    rw [← hmul]
    nlinarith
  have hlt : 3 * ((4 * q) % M) + 2 < 3 ^ (k - 1) := by omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem res_tau8 (k : Nat) (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) (hi : res k i % 9 = 8) :
    res (k - 1) (tau8 k hk i) = ((2 * res k i - 1) / 3) % 3 ^ (k - 1) := by
  have hi3 : i.val % 3 = 2 := (res_mod9_eq_eight_iff k i).mp hi
  have hmul := three_pow_sub_two_mul_three hk
  unfold res tau8
  dsimp only
  generalize i.val = iv at hi3 ⊢
  set q := iv / 3
  have hiq : iv = 3 * q + 2 := by omega
  have hres : (2 * (3 * iv + 2) - 1) / 3 = 3 * (2 * q + 1) + 2 := by omega
  rw [hres]
  set M := 3 ^ (k - 2)
  have hpos : 0 < M := Nat.pow_pos (by decide)
  have hdiv := Nat.div_add_mod (2 * q + 1) M
  have hrem : (2 * q + 1) % M < M := Nat.mod_lt _ hpos
  have heq : 3 * (2 * q + 1) + 2 =
      (3 * ((2 * q + 1) % M) + 2) + ((2 * q + 1) / M) * 3 ^ (k - 1) := by
    rw [← hmul]
    nlinarith
  have hlt : 3 * ((2 * q + 1) % M) + 2 < 3 ^ (k - 1) := by omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Parameterization of `{i | res k i % 9 = 2}` by `Fin (3 ^ (k - 2))`. -/
def mod9TwoEquiv (k : Nat) (hk : 2 ≤ k) :
    Fin (3 ^ (k - 2)) ≃ {i : Fin (3 ^ (k - 1)) // res k i % 9 = 2} where
  toFun q := ⟨⟨3 * q.val, by
    have hmul := three_pow_sub_two_mul_three hk
    omega⟩, by simp [res]; omega⟩
  invFun x := ⟨x.1.val / 3, by
    have hmul := three_pow_sub_two_mul_three hk
    omega⟩
  left_inv q := Fin.ext (by dsimp; omega)
  right_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have hx3 : x.1.val % 3 = 0 := (res_mod9_eq_two_iff k x.1).mp x.2
    dsimp
    omega

/-- Parameterization of `{i | res k i % 9 = 8}` by `Fin (3 ^ (k - 2))`. -/
def mod9EightEquiv (k : Nat) (hk : 2 ≤ k) :
    Fin (3 ^ (k - 2)) ≃ {i : Fin (3 ^ (k - 1)) // res k i % 9 = 8} where
  toFun q := ⟨⟨3 * q.val + 2, by
    have hmul := three_pow_sub_two_mul_three hk
    omega⟩, by simp [res]; omega⟩
  invFun x := ⟨x.1.val / 3, by
    have hmul := three_pow_sub_two_mul_three hk
    omega⟩
  left_inv q := Fin.ext (by dsimp; omega)
  right_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have hx3 : x.1.val % 3 = 2 := (res_mod9_eq_eight_iff k x.1).mp x.2
    dsimp
    omega

/-- Exact bijectivity of `tau2` on `{i | res k i % 9 = 2}` onto `[3^(k-1)]`. -/
theorem tau2_bijective (k : Nat) (hk : 2 ≤ k) :
    Function.Bijective
      (fun x : {i : Fin (3 ^ (k - 1)) // res k i % 9 = 2} => tau2 k hk x.1) := by
  let e := mod9TwoEquiv k hk
  suffices hcomp : Function.Bijective (fun q : Fin (3 ^ (k - 2)) => tau2 k hk (e q).1) by
    have heq : (fun x : {i : Fin (3 ^ (k - 1)) // res k i % 9 = 2} => tau2 k hk x.1) =
        (fun q => tau2 k hk (e q).1) ∘ e.symm := by
      funext x
      simp [e]
    rw [heq]
    exact hcomp.comp e.symm.bijective
  refine Finite.injective_iff_bijective.mp ?_
  intro q1 q2 h
  wlog hle : q1.val ≤ q2.val generalizing q1 q2
  · exact (this h.symm (by omega)).symm
  have hval : (4 * q1.val) % 3 ^ (k - 2) = (4 * q2.val) % 3 ^ (k - 2) := by
    have h' := congrArg Fin.val h
    simpa [tau2, e, mod9TwoEquiv] using h'
  have hdvd : 3 ^ (k - 2) ∣ 4 * q2.val - 4 * q1.val :=
    (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 4 hle)).mp hval
  have hfac : 4 * q2.val - 4 * q1.val = 4 * (q2.val - q1.val) := by omega
  rw [hfac] at hdvd
  have hcop : Nat.Coprime (3 ^ (k - 2)) 4 := (Nat.Coprime.pow_left _ (by decide))
  have hdvd_diff : 3 ^ (k - 2) ∣ q2.val - q1.val := hcop.dvd_of_dvd_mul_left hdvd
  have hzero : q2.val - q1.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff (by omega)
  exact Fin.ext (by omega)

/-- Exact bijectivity of `tau8` on `{i | res k i % 9 = 8}` onto `[3^(k-1)]`. -/
theorem tau8_bijective (k : Nat) (hk : 2 ≤ k) :
    Function.Bijective
      (fun x : {i : Fin (3 ^ (k - 1)) // res k i % 9 = 8} => tau8 k hk x.1) := by
  let e := mod9EightEquiv k hk
  suffices hcomp : Function.Bijective (fun q : Fin (3 ^ (k - 2)) => tau8 k hk (e q).1) by
    have heq : (fun x : {i : Fin (3 ^ (k - 1)) // res k i % 9 = 8} => tau8 k hk x.1) =
        (fun q => tau8 k hk (e q).1) ∘ e.symm := by
      funext x
      simp [e]
    rw [heq]
    exact hcomp.comp e.symm.bijective
  refine Finite.injective_iff_bijective.mp ?_
  intro q1 q2 h
  wlog hle : q1.val ≤ q2.val generalizing q1 q2
  · exact (this h.symm (by omega)).symm
  have hval : (2 * q1.val + 1) % 3 ^ (k - 2) = (2 * q2.val + 1) % 3 ^ (k - 2) := by
    have h' := congrArg Fin.val h
    have hd1 : (3 * q1.val + 2) / 3 = q1.val := by omega
    have hd2 : (3 * q2.val + 2) / 3 = q2.val := by omega
    simpa [tau8, e, mod9EightEquiv, hd1, hd2] using h'
  have hdvd : 3 ^ (k - 2) ∣ (2 * q2.val + 1) - (2 * q1.val + 1) :=
    (Nat.modEq_iff_dvd' (by omega)).mp hval
  have hfac : (2 * q2.val + 1) - (2 * q1.val + 1) = 2 * (q2.val - q1.val) := by omega
  rw [hfac] at hdvd
  have hcop : Nat.Coprime (3 ^ (k - 2)) 2 := (Nat.Coprime.pow_left _ (by decide))
  have hdvd_diff : 3 ^ (k - 2) ∣ q2.val - q1.val := hcop.dvd_of_dvd_mul_left hdvd
  have hzero : q2.val - q1.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff (by omega)
  exact Fin.ext (by omega)

lemma lift_div_three (k : Nat) (hk : 3 ≤ k) (rv jv : Nat) :
    (rv + jv * 3 ^ (k - 2)) / 3 = rv / 3 + jv * 3 ^ (k - 3) := by
  have hmul3 := three_pow_sub_three_mul_three hk
  rw [← hmul3]
  have hmul' : jv * (3 * 3 ^ (k - 3)) = (jv * 3 ^ (k - 3)) * 3 := by ring
  rw [hmul', Nat.add_mul_div_right _ _ (by decide)]

theorem proj_tau2_lift (k : Nat) (hk : 3 ≤ k) (r : Fin (3 ^ (k - 2))) (j : Fin 3) :
    proj (k - 1) (by omega) (tau2 k (by omega) (lift k (by omega) r j)) =
      tau2 (k - 1) (by omega) r := by
  apply Fin.ext
  have hdvd : 3 ^ (k - 3) ∣ 3 ^ (k - 2) := Nat.pow_dvd_pow 3 (by omega)
  simp only [proj, tau2, lift, Nat.sub_sub]
  rw [Nat.mod_mod_of_dvd _ hdvd, lift_div_three k hk]
  have heq : 4 * (r.val / 3 + j.val * 3 ^ (k - 3)) =
      4 * (r.val / 3) + (4 * j.val) * 3 ^ (k - 3) := by ring
  rw [heq, Nat.add_mul_mod_self_right]

theorem proj_tau8_lift (k : Nat) (hk : 3 ≤ k) (r : Fin (3 ^ (k - 2))) (j : Fin 3) :
    proj (k - 1) (by omega) (tau8 k (by omega) (lift k (by omega) r j)) =
      tau8 (k - 1) (by omega) r := by
  apply Fin.ext
  have hdvd : 3 ^ (k - 3) ∣ 3 ^ (k - 2) := Nat.pow_dvd_pow 3 (by omega)
  simp only [proj, tau8, lift, Nat.sub_sub]
  rw [Nat.mod_mod_of_dvd _ hdvd, lift_div_three k hk]
  have heq : 2 * (r.val / 3 + j.val * 3 ^ (k - 3)) + 1 =
      (2 * (r.val / 3) + 1) + (2 * j.val) * 3 ^ (k - 3) := by ring
  rw [heq, Nat.add_mul_mod_self_right]

theorem proj_tau2 (k : Nat) (hk : 3 ≤ k) (i : Fin (3 ^ (k - 1))) :
    proj (k - 1) (by omega) (tau2 k (by omega) i) =
      tau2 (k - 1) (by omega) (proj k (by omega) i) := by
  have h := proj_tau2_lift k hk (proj k (by omega) i) (fiberIdx k (by omega) i)
  rw [lift_proj_fiberIdx] at h
  exact h

theorem proj_tau8 (k : Nat) (hk : 3 ≤ k) (i : Fin (3 ^ (k - 1))) :
    proj (k - 1) (by omega) (tau8 k (by omega) i) =
      tau8 (k - 1) (by omega) (proj k (by omega) i) := by
  have h := proj_tau8_lift k hk (proj k (by omega) i) (fiberIdx k (by omega) i)
  rw [lift_proj_fiberIdx] at h
  exact h

/-- `k ≥ 3` lift-coverage for `tau2`: as `j` varies over `Fin 3`, `tau2 (lift r j)` hits all 3 lifts of `tau2 r`. -/
theorem tau2_lift_coverage (k : Nat) (hk : 3 ≤ k) (r : Fin (3 ^ (k - 2))) (t : Fin 3) :
    ∃ j : Fin 3,
      tau2 k (by omega) (lift k (by omega) r j) =
        lift (k - 1) (by omega) (tau2 (k - 1) (by omega) r) t := by
  set M := 3 ^ (k - 3)
  have hMpos : 0 < M := Nat.pow_pos (by decide)
  have hmul3 : 3 * M = 3 ^ (k - 2) := three_pow_sub_three_mul_three hk
  set a := (4 * (r.val / 3)) / M
  set b := (4 * (r.val / 3)) % M
  have hdiv_ab : M * a + b = 4 * (r.val / 3) := Nat.div_add_mod (4 * (r.val / 3)) M
  have hb_lt : b < M := Nat.mod_lt _ hMpos
  let j : Fin 3 := ⟨(t.val + 3 - a % 3) % 3, Nat.mod_lt _ (by decide)⟩
  refine ⟨j, ?_⟩
  apply Fin.ext
  simp only [tau2, lift, Nat.sub_sub]
  rw [lift_div_three k hk]
  have hmod3 : (a + 4 * j.val) % 3 = t.val := by
    have hjval : j.val = (t.val + 3 - a % 3) % 3 := rfl
    have htlt : t.val < 3 := t.isLt
    omega
  have hdiv3 := Nat.div_add_mod (a + 4 * j.val) 3
  rw [hmod3] at hdiv3
  have hexpr : 4 * (r.val / 3 + j.val * M) =
      (b + t.val * M) + ((a + 4 * j.val) / 3) * 3 ^ (k - 2) := by
    nlinarith [hmul3]
  have hlt : b + t.val * M < 3 ^ (k - 2) := by
    have htle : t.val ≤ 2 := by omega
    have hmul_le : t.val * M ≤ 2 * M := Nat.mul_le_mul_right M htle
    omega
  change (4 * (r.val / 3 + j.val * M)) % 3 ^ (k - 2) = b + t.val * M
  rw [hexpr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- `k ≥ 3` lift-coverage for `tau8`: as `j` varies over `Fin 3`, `tau8 (lift r j)` hits all 3 lifts of `tau8 r`. -/
theorem tau8_lift_coverage (k : Nat) (hk : 3 ≤ k) (r : Fin (3 ^ (k - 2))) (t : Fin 3) :
    ∃ j : Fin 3,
      tau8 k (by omega) (lift k (by omega) r j) =
        lift (k - 1) (by omega) (tau8 (k - 1) (by omega) r) t := by
  set M := 3 ^ (k - 3)
  have hMpos : 0 < M := Nat.pow_pos (by decide)
  have hmul3 : 3 * M = 3 ^ (k - 2) := three_pow_sub_three_mul_three hk
  set a := (2 * (r.val / 3) + 1) / M
  set b := (2 * (r.val / 3) + 1) % M
  have hdiv_ab : M * a + b = 2 * (r.val / 3) + 1 := Nat.div_add_mod (2 * (r.val / 3) + 1) M
  have hb_lt : b < M := Nat.mod_lt _ hMpos
  let j : Fin 3 := ⟨(2 * (t.val + 3 - a % 3)) % 3, Nat.mod_lt _ (by decide)⟩
  refine ⟨j, ?_⟩
  apply Fin.ext
  simp only [tau8, lift, Nat.sub_sub]
  rw [lift_div_three k hk]
  have hmod3 : (a + 2 * j.val) % 3 = t.val := by
    have hjval : j.val = (2 * (t.val + 3 - a % 3)) % 3 := rfl
    have htlt : t.val < 3 := t.isLt
    omega
  have hdiv3 := Nat.div_add_mod (a + 2 * j.val) 3
  rw [hmod3] at hdiv3
  have hexpr : 2 * (r.val / 3 + j.val * M) + 1 =
      (b + t.val * M) + ((a + 2 * j.val) / 3) * 3 ^ (k - 2) := by
    nlinarith [hmul3]
  have hlt : b + t.val * M < 3 ^ (k - 2) := by
    have htle : t.val ≤ 2 := by omega
    have hmul_le : t.val * M ≤ 2 * M := Nat.mul_le_mul_right M htle
    omega
  change (2 * (r.val / 3 + j.val * M) + 1) % 3 ^ (k - 2) = b + t.val * M
  rw [hexpr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-! ## 4. `T5c`: Generalized `qn + c` algebraic spine-cycle dichotomy -/

/-! ### 4(i). `3n - 1` negation bijection and intertwining -/

/-- Negation modulo `3^k`: `m ↦ (3^k - m) mod 3^k`. -/
def negMod3Pow (k m : Nat) : Nat :=
  (3 ^ k - m % 3 ^ k) % 3 ^ k

lemma negMod3Pow_of_pos_lt {k m : Nat} (hpos : 0 < m) (hlt : m < 3 ^ k) :
    negMod3Pow k m = 3 ^ k - m := by
  unfold negMod3Pow
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]

lemma negMod3Pow_lt (k m : Nat) : negMod3Pow k m < 3 ^ k :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

lemma negMod3Pow_invol (k m : Nat) (hm : m < 3 ^ k) :
    negMod3Pow k (negMod3Pow k m) = m := by
  by_cases h0 : m = 0
  · subst h0
    simp [negMod3Pow]
  · have h1 : negMod3Pow k m = 3 ^ k - m := negMod3Pow_of_pos_lt (by omega) hm
    rw [h1, negMod3Pow_of_pos_lt (by omega) (by omega)]
    omega

lemma three_dvd_three_pow {k : Nat} (hk : 1 ≤ k) : 3 ∣ 3 ^ k := by
  simpa using Nat.pow_dvd_pow 3 hk

lemma nine_dvd_three_pow {k : Nat} (hk : 2 ≤ k) : 9 ∣ 3 ^ k := by
  simpa using Nat.pow_dvd_pow 3 hk

/-- `T5c (i)`: Negation `m ↦ (3^k - m) mod 3^k` bijects `[3^k]` onto `{m < 3^k | m ≡ 1 (mod 3)}`. -/
theorem negMod3Pow_bijective_mod3 (k : Nat) (hk : 1 ≤ k) :
    Function.Bijective
      (fun x : {m : Fin (3 ^ k) // m.val % 3 = 2} =>
        (⟨⟨negMod3Pow k x.1.val, negMod3Pow_lt k x.1.val⟩, by
          dsimp only
          have hpos : 0 < x.1.val := by omega
          rw [negMod3Pow_of_pos_lt hpos x.1.isLt]
          rcases three_dvd_three_pow hk with ⟨q, hq⟩
          omega⟩ : {m : Fin (3 ^ k) // m.val % 3 = 1})) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y =>
    ⟨⟨negMod3Pow k y.1.val, negMod3Pow_lt k y.1.val⟩, by
      dsimp only
      have hpos : 0 < y.1.val := by omega
      rw [negMod3Pow_of_pos_lt hpos y.1.isLt]
      rcases three_dvd_three_pow hk with ⟨q, hq⟩
      omega⟩, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    apply Fin.ext
    exact negMod3Pow_invol k x.1.val x.1.isLt
  · intro y
    apply Subtype.ext
    apply Fin.ext
    exact negMod3Pow_invol k y.1.val y.1.isLt

lemma negMod_eq_of_sum_mod_zero {N a b : Nat} (ha : a < N) (hb : b < N)
    (hsum : (a + b) % N = 0) : (N - a) % N = b := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [Nat.sub_zero, Nat.mod_self]
    rw [Nat.zero_add, Nat.mod_eq_of_lt hb] at hsum
    exact hsum.symm
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
    rcases Nat.dvd_of_mod_eq_zero hsum with ⟨q, hq⟩
    have hq_pos : 0 < q := by nlinarith
    have hq_lt : q < 2 := by nlinarith
    have hq1 : q = 1 := by omega
    rw [hq1, mul_one] at hq
    rw [show N - a = b by omega, Nat.mod_eq_of_lt hb]

/-- `T5c (i)`: Negation intertwines the cyclic spine shift `m ↦ 4m mod 3^k`. -/
theorem negMod3Pow_intertwines_mul4 (k m : Nat) :
    negMod3Pow k ((4 * m) % 3 ^ k) = (4 * negMod3Pow k m) % 3 ^ k := by
  set N := 3 ^ k
  have hNpos : 0 < N := Nat.pow_pos (by decide)
  set a := (4 * m) % N
  set b := (4 * negMod3Pow k m) % N
  have ha_lt : a < N := Nat.mod_lt _ hNpos
  have hb_lt : b < N := Nat.mod_lt _ hNpos
  have hab : (a + b) % N = 0 := by
    have h1 : (a + b) % N = (4 * (m % N) + 4 * (N - m % N)) % N := by
      simp only [a, b, negMod3Pow, N, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rw [h1]
    have hm_le : m % N ≤ N := Nat.le_of_lt (Nat.mod_lt m hNpos)
    have h2 : 4 * (m % N) + 4 * (N - m % N) = 4 * N := by omega
    rw [h2, Nat.mul_mod_left]
  unfold negMod3Pow
  rw [show (4 * m % N) % N = a by simp [a]]
  exact negMod_eq_of_sum_mod_zero ha_lt hb_lt hab

/-- `T5c (i)`: Negation maps `{2, 5, 8} mod 9` to `{7, 4, 1} mod 9`. -/
theorem negMod3Pow_mod9 (k : Nat) (hk : 2 ≤ k) (m : Nat) (hm : m < 3 ^ k) :
    (m % 9 = 2 → negMod3Pow k m % 9 = 7) ∧
    (m % 9 = 5 → negMod3Pow k m % 9 = 4) ∧
    (m % 9 = 8 → negMod3Pow k m % 9 = 1) := by
  rcases nine_dvd_three_pow hk with ⟨q, hq⟩
  refine ⟨?_, ?_, ?_⟩ <;> intro hmod <;>
    rw [negMod3Pow_of_pos_lt (by omega) hm] <;> omega

/-- `T5c (i)`: Negation intertwines the `m ≡ 2 (mod 9)` branch `(4m - 2)/3` with `(4m' + 2)/3`. -/
theorem negMod3Pow_intertwines_tau2 (k : Nat) (hk : 2 ≤ k) (m : Nat) (hm : m < 3 ^ k)
    (h2 : m % 9 = 2) :
    negMod3Pow (k - 1) (((4 * m - 2) / 3) % 3 ^ (k - 1)) =
      ((4 * negMod3Pow k m + 2) / 3) % 3 ^ (k - 1) := by
  have hpos : 0 < m := by omega
  rw [negMod3Pow_of_pos_lt hpos hm]
  have hmul := three_pow_sub_one_mul_three (by omega : 1 ≤ k)
  set N := 3 ^ (k - 1)
  have hNpos : 0 < N := Nat.pow_pos (by decide)
  set x := (4 * m - 2) / 3
  set y := (4 * (3 ^ k - m) + 2) / 3
  have hxy : x + y = 4 * N := by
    have h4m : (4 * m - 2) % 3 = 0 := by omega
    have h4m' : (4 * (3 ^ k - m) + 2) % 3 = 0 := by omega
    omega
  have hsum : (x % N + y % N) % N = 0 := by
    rw [← Nat.add_mod, hxy, Nat.mul_mod_left]
  unfold negMod3Pow
  rw [Nat.mod_mod]
  exact negMod_eq_of_sum_mod_zero (Nat.mod_lt _ hNpos) (Nat.mod_lt _ hNpos) hsum

/-- `T5c (i)`: Negation intertwines the `m ≡ 8 (mod 9)` branch `(2m - 1)/3` with `(2m' + 1)/3`. -/
theorem negMod3Pow_intertwines_tau8 (k : Nat) (hk : 2 ≤ k) (m : Nat) (hm : m < 3 ^ k)
    (h8 : m % 9 = 8) :
    negMod3Pow (k - 1) (((2 * m - 1) / 3) % 3 ^ (k - 1)) =
      ((2 * negMod3Pow k m + 1) / 3) % 3 ^ (k - 1) := by
  have hpos : 0 < m := by omega
  rw [negMod3Pow_of_pos_lt hpos hm]
  have hmul := three_pow_sub_one_mul_three (by omega : 1 ≤ k)
  set N := 3 ^ (k - 1)
  have hNpos : 0 < N := Nat.pow_pos (by decide)
  set x := (2 * m - 1) / 3
  set y := (2 * (3 ^ k - m) + 1) / 3
  have hxy : x + y = 2 * N := by
    have h2m : (2 * m - 1) % 3 = 0 := by omega
    have h2m' : (2 * (3 ^ k - m) + 1) % 3 = 0 := by omega
    omega
  have hsum : (x % N + y % N) % N = 0 := by
    rw [← Nat.add_mod, hxy, Nat.mul_mod_left]
  unfold negMod3Pow
  rw [Nat.mod_mod]
  exact negMod_eq_of_sum_mod_zero (Nat.mod_lt _ hNpos) (Nat.mod_lt _ hNpos) hsum

/-! ### 4(ii). `q = 5` four-cycle splitting under `x ↦ 16x mod 5^k` -/

/-- Lifting the Exponent for `16 = 2^4` mod `5^m`: `16 ^ (5 ^ r) ≡ 1 + 3 * 5 ^ (r + 1) (mod 5 ^ (r + 2))`. -/
theorem lte_sixteen_pow_five (r : Nat) :
    16 ^ (5 ^ r) % 5 ^ (r + 2) = 1 + 3 * 5 ^ (r + 1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    set A := 5 ^ (r + 1)
    have hA5 : 5 ≤ A := by
      calc 5 = 5 ^ 1 := by decide
        _ ≤ 5 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmod_lt : 1 + 3 * (5 * A) < 25 * A := by omega
    have hpow2 : 5 ^ (r + 2) = 5 * A := by
      simp only [A]
      rw [show r + 2 = (r + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpow3 : 5 ^ (r + 1 + 2) = 25 * A := by
      simp only [A]
      rw [show r + 1 + 2 = (r + 1) + 2 by omega, Nat.pow_add]
      ring
    have hpow1 : 5 ^ (r + 1 + 1) = 5 * A := by
      simp only [A]
      rw [show r + 1 + 1 = (r + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hdiv := Nat.div_add_mod (16 ^ (5 ^ r)) (5 ^ (r + 2))
    rw [ih, hpow2] at hdiv
    set c := 16 ^ (5 ^ r) / (5 * A)
    have hbase : 16 ^ (5 ^ r) = 1 + A * (3 + 5 * c) := by
      have : 5 * A * c + (1 + 3 * A) = 1 + A * (3 + 5 * c) := by ring
      linarith
    have h5 : 16 ^ (5 ^ (r + 1)) = (16 ^ (5 ^ r)) ^ 5 := by
      rw [Nat.pow_succ, Nat.pow_mul]
    rw [h5, hbase, hpow3, hpow1]
    set u := 3 + 5 * c
    have h5A : 5 * (A / 5) = A := by
      have h5dvd : 5 ∣ A := ⟨5 ^ r, by simp [A, Nat.pow_succ, Nat.mul_comm]⟩
      exact Nat.mul_div_cancel' h5dvd
    set B := A / 5
    have hAeq : A = 5 * B := h5A.symm
    have hexpand : (1 + A * u) ^ 5 =
        (1 + 3 * (5 * A)) +
          (25 * A) * (c + 2 * B * u ^ 2 + 10 * B ^ 2 * u ^ 3 +
            25 * B ^ 3 * u ^ 4 + 25 * B ^ 4 * u ^ 5) := by
      rw [hAeq]
      simp only [u]
      ring
    rw [hexpand, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt]

/-- `T5c (ii)`: Exact order `ord_{5^k}(16) = 5^(k-1)` for all `k ≥ 2`. -/
theorem orderOf_sixteen_zmod_five_pow (k : Nat) (hk : 2 ≤ k) :
    orderOf (16 : ZMod (5 ^ k)) = 5 ^ (k - 1) := by
  refine orderOf_zmod_prime_pow (by decide) hk ?_ ?_
  · have h := lte_sixteen_pow_five (k - 1)
    have h1 : k - 1 + 1 = k := by omega
    have h2 : k - 1 + 2 = k + 1 := by omega
    rw [h1, h2] at h
    have hdvd : 5 ^ k ∣ 5 ^ (k + 1) := Nat.pow_dvd_pow 5 (by omega)
    calc 16 ^ (5 ^ (k - 1)) % 5 ^ k
        = (16 ^ (5 ^ (k - 1)) % 5 ^ (k + 1)) % 5 ^ k := (Nat.mod_mod_of_dvd _ hdvd).symm
      _ = (1 + 3 * 5 ^ k) % 5 ^ k := by rw [h]
      _ = 1 % 5 ^ k := by rw [Nat.add_mul_mod_self_right]
      _ = 1 := Nat.mod_eq_of_lt (by
          calc 1 < 5 ^ 2 := by decide
            _ ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) hk)
  · have h := lte_sixteen_pow_five (k - 2)
    have h1 : k - 2 + 1 = k - 1 := by omega
    have h2 : k - 2 + 2 = k := by omega
    rw [h1, h2] at h
    rw [h]
    have hpos : 0 < 5 ^ (k - 1) := Nat.pow_pos (by decide)
    omega

/-- `T5c (ii)`: Multiplication by `16^t` mod `5^k` preserves `x % 5`. -/
theorem mul16_iter_preserves_mod5 (k : Nat) (hk : 1 ≤ k) (t x : Nat) :
    ((16 ^ t * x) % 5 ^ k) % 5 = x % 5 := by
  have hdvd : 5 ∣ 5 ^ k := by simpa using Nat.pow_dvd_pow 5 hk
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod]
  have h16 : 16 ^ t % 5 = 1 := by
    rw [Nat.pow_mod]
    simp
  rw [h16, one_mul, Nat.mod_mod]

/-- `T5c (ii)`: For `q = 5`, `x ↦ 16x mod 5^k` has exact order `5^(k-1)` and partitions
`(Z/5^k Z)^×` into at least 4 disjoint invariant orbits indexed by `r ∈ {1, 2, 3, 4}`. -/
theorem q5_four_disjoint_invariant_orbits (k : Nat) (hk : 2 ≤ k) :
    (∀ r : Nat, r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 →
      ∃ x < 5 ^ k, Nat.Coprime x (5 ^ k) ∧ x % 5 = r) ∧
    (∀ x y t : Nat, x % 5 ≠ y % 5 → (16 ^ t * x) % 5 ^ k ≠ y % 5 ^ k) ∧
    orderOf (16 : ZMod (5 ^ k)) = 5 ^ (k - 1) := by
  refine ⟨?_, ?_, orderOf_sixteen_zmod_five_pow k hk⟩
  · intro r hr
    have h5lt : 5 < 5 ^ k := by
      calc 5 < 5 ^ 2 := by decide
        _ ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) hk
    refine ⟨r, by omega, ?_, by omega⟩
    apply Nat.Coprime.pow_right
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  · intro x y t hne heq
    have hmod := congrArg (· % 5) heq
    have hdvd : 5 ∣ 5 ^ k := by simpa using Nat.pow_dvd_pow 5 (by omega : 1 ≤ k)
    rw [mul16_iter_preserves_mod5 k (by omega) t x, Nat.mod_mod_of_dvd _ hdvd] at hmod
    exact hne hmod

/-! ### 4(iii). `q = 7` dead coset `{3, 5, 6}` and three-cycle splitting under `x ↦ 8x mod 7^k` -/

/-- `T5c (iii)`: The multiplicative subgroup `⟨2⟩ mod 7` is strictly `{1, 2, 4}`. -/
theorem pow2_mod7_mem_active (v : Nat) :
    2 ^ v % 7 = 1 ∨ 2 ^ v % 7 = 2 ∨ 2 ^ v % 7 = 4 := by
  have h3 : 2 ^ v % 7 = 2 ^ (v % 3) % 7 := by
    have hdiv := Nat.div_add_mod v 3
    conv_lhs => rw [← hdiv, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod]
    simp
  rw [h3]
  have hcases : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
  rcases hcases with h | h | h <;> simp [h]

/-- `T5c (iii)`: `{3, 5, 6} mod 7` are dead unit classes never hit by `2^v · 1 mod 7`. -/
theorem q7_dead_unit_classes (v : Nat) :
    2 ^ v % 7 ≠ 3 ∧ 2 ^ v % 7 ≠ 5 ∧ 2 ^ v % 7 ≠ 6 := by
  rcases pow2_mod7_mem_active v with h | h | h <;> omega

/-- `T5c (iii)`: The dead unit coset `{3, 5, 6} mod 7` is invariant under `x ↦ 2x mod 7`. -/
theorem q7_dead_classes_invariant_mul2 (x : Nat)
    (hx : x % 7 = 3 ∨ x % 7 = 5 ∨ x % 7 = 6) :
    (2 * x) % 7 = 3 ∨ (2 * x) % 7 = 5 ∨ (2 * x) % 7 = 6 := by
  omega

/-- Lifting the Exponent for `8 = 2^3` mod `7^m`: `8 ^ (7 ^ r) ≡ 1 + 7 ^ (r + 1) (mod 7 ^ (r + 2))`. -/
theorem lte_eight_pow_seven (r : Nat) :
    8 ^ (7 ^ r) % 7 ^ (r + 2) = 1 + 7 ^ (r + 1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    set A := 7 ^ (r + 1)
    have hA7 : 7 ≤ A := by
      calc 7 = 7 ^ 1 := by decide
        _ ≤ 7 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmod_lt : 1 + 7 * A < 49 * A := by omega
    have hpow2 : 7 ^ (r + 2) = 7 * A := by
      simp only [A]
      rw [show r + 2 = (r + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpow3 : 7 ^ (r + 1 + 2) = 49 * A := by
      simp only [A]
      rw [show r + 1 + 2 = (r + 1) + 2 by omega, Nat.pow_add]
      ring
    have hpow1 : 7 ^ (r + 1 + 1) = 7 * A := by
      simp only [A]
      rw [show r + 1 + 1 = (r + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hdiv := Nat.div_add_mod (8 ^ (7 ^ r)) (7 ^ (r + 2))
    rw [ih, hpow2] at hdiv
    set c := 8 ^ (7 ^ r) / (7 * A)
    have hbase : 8 ^ (7 ^ r) = 1 + A * (1 + 7 * c) := by
      have : 7 * A * c + (1 + A) = 1 + A * (1 + 7 * c) := by ring
      linarith
    have h7 : 8 ^ (7 ^ (r + 1)) = (8 ^ (7 ^ r)) ^ 7 := by
      rw [Nat.pow_succ, Nat.pow_mul]
    rw [h7, hbase, hpow3, hpow1]
    set u := 1 + 7 * c
    have h7A : 7 * (A / 7) = A := by
      have h7dvd : 7 ∣ A := ⟨7 ^ r, by simp [A, Nat.pow_succ, Nat.mul_comm]⟩
      exact Nat.mul_div_cancel' h7dvd
    set B := A / 7
    have hAeq : A = 7 * B := h7A.symm
    have hexpand : (1 + A * u) ^ 7 =
        (1 + 7 * A) +
          (49 * A) * (c + 3 * B * u ^ 2 + 35 * B ^ 2 * u ^ 3 + 245 * B ^ 3 * u ^ 4 +
            1029 * B ^ 4 * u ^ 5 + 2401 * B ^ 5 * u ^ 6 + 2401 * B ^ 6 * u ^ 7) := by
      rw [hAeq]
      simp only [u]
      ring
    rw [hexpand, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt]

/-- `T5c (iii)`: Exact order `ord_{7^k}(8) = 7^(k-1)` for all `k ≥ 2`. -/
theorem orderOf_eight_zmod_seven_pow (k : Nat) (hk : 2 ≤ k) :
    orderOf (8 : ZMod (7 ^ k)) = 7 ^ (k - 1) := by
  refine orderOf_zmod_prime_pow (by decide) hk ?_ ?_
  · have h := lte_eight_pow_seven (k - 1)
    have h1 : k - 1 + 1 = k := by omega
    have h2 : k - 1 + 2 = k + 1 := by omega
    rw [h1, h2] at h
    have hdvd : 7 ^ k ∣ 7 ^ (k + 1) := Nat.pow_dvd_pow 7 (by omega)
    calc 8 ^ (7 ^ (k - 1)) % 7 ^ k
        = (8 ^ (7 ^ (k - 1)) % 7 ^ (k + 1)) % 7 ^ k := (Nat.mod_mod_of_dvd _ hdvd).symm
      _ = (1 + 7 ^ k) % 7 ^ k := by rw [h]
      _ = 1 % 7 ^ k := by rw [Nat.add_mod_right]
      _ = 1 := Nat.mod_eq_of_lt (by
          calc 1 < 7 ^ 2 := by decide
            _ ≤ 7 ^ k := Nat.pow_le_pow_right (by decide) hk)
  · have h := lte_eight_pow_seven (k - 2)
    have h1 : k - 2 + 1 = k - 1 := by omega
    have h2 : k - 2 + 2 = k := by omega
    rw [h1, h2] at h
    rw [h]
    have hpos : 0 < 7 ^ (k - 1) := Nat.pow_pos (by decide)
    omega

/-- `T5c (iii)`: Exact order `ord_{7^k}(2) = 3 * 7^(k-1)` (index 2 in `(Z/7^k Z)^×`). -/
theorem orderOf_two_zmod_seven_pow (k : Nat) (hk : 2 ≤ k) :
    orderOf (2 : ZMod (7 ^ k)) = 3 * 7 ^ (k - 1) := by
  have h8 : ((2 : ZMod (7 ^ k)) ^ 3) = (8 : ZMod (7 ^ k)) := by norm_num
  set d := orderOf (2 : ZMod (7 ^ k))
  have h2pow : (2 : ZMod (7 ^ k)) ^ (3 * 7 ^ (k - 1)) = 1 := by
    rw [pow_mul, h8, ← orderOf_eight_zmod_seven_pow k hk, pow_orderOf_eq_one]
  have hd_dvd : d ∣ 3 * 7 ^ (k - 1) := orderOf_dvd_of_pow_eq_one h2pow
  have h3_dvd : 3 ∣ d := by
    have hN : 1 < 7 ^ k := by
      calc 1 < 7 ^ 2 := by decide
        _ ≤ 7 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hd_mod7 : 2 ^ d % 7 = 1 := by
      have hd_mod : 2 ^ d % 7 ^ k = 1 :=
        (zmod_pow_eq_one_iff hN).mp (pow_orderOf_eq_one _)
      have hdvd7 : 7 ∣ 7 ^ k := by simpa using Nat.pow_dvd_pow 7 (by omega : 1 ≤ k)
      calc 2 ^ d % 7 = (2 ^ d % 7 ^ k) % 7 := (Nat.mod_mod_of_dvd _ hdvd7).symm
        _ = 1 % 7 := by rw [hd_mod]
        _ = 1 := by decide
    have h3 : 2 ^ d % 7 = 2 ^ (d % 3) % 7 := by
      have hdiv := Nat.div_add_mod d 3
      conv_lhs => rw [← hdiv, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod]
      simp
    rw [h3] at hd_mod7
    have hcases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    have h0 : d % 3 = 0 := by
      rcases hcases with h | h | h
      · exact h
      · simp [h] at hd_mod7
      · simp [h] at hd_mod7
    exact Nat.dvd_of_mod_eq_zero h0
  rcases h3_dvd with ⟨m, hm⟩
  have h8m : (8 : ZMod (7 ^ k)) ^ m = 1 := by
    rw [← h8, ← pow_mul, ← hm]
    exact pow_orderOf_eq_one _
  have h7dvd : 7 ^ (k - 1) ∣ m := by
    rw [← orderOf_eight_zmod_seven_pow k hk]
    exact orderOf_dvd_of_pow_eq_one h8m
  have hd_ge : 3 * 7 ^ (k - 1) ∣ d := by
    rw [hm]
    exact Nat.mul_dvd_mul_left 3 h7dvd
  exact Nat.dvd_antisymm hd_dvd hd_ge

/-- `T5c (iii)`: Multiplication by `8^t` mod `7^k` preserves `x % 7`. -/
theorem mul8_iter_preserves_mod7 (k : Nat) (hk : 1 ≤ k) (t x : Nat) :
    ((8 ^ t * x) % 7 ^ k) % 7 = x % 7 := by
  have hdvd : 7 ∣ 7 ^ k := by simpa using Nat.pow_dvd_pow 7 hk
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod]
  have h8 : 8 ^ t % 7 = 1 := by
    rw [Nat.pow_mod]
    simp
  rw [h8, one_mul, Nat.mod_mod]

/-- `T5c (iii)`: For `q = 7`, `{3, 5, 6} mod 7` are invariant dead unit classes never hit by
`2^v · 1 mod 7`, while `x ↦ 8x mod 7^k` preserves `x % 7`, partitioning `{1, 2, 4}` into 3
disjoint invariant orbits of order `7^(k-1)`. -/
theorem q7_three_active_disjoint_orbits (k : Nat) (hk : 2 ≤ k) :
    (∀ r : Nat, r = 1 ∨ r = 2 ∨ r = 4 →
      ∃ x < 7 ^ k, Nat.Coprime x (7 ^ k) ∧ x % 7 = r) ∧
    (∀ x y t : Nat, x % 7 ≠ y % 7 → (8 ^ t * x) % 7 ^ k ≠ y % 7 ^ k) ∧
    (∀ v : Nat, 2 ^ v % 7 ≠ 3 ∧ 2 ^ v % 7 ≠ 5 ∧ 2 ^ v % 7 ≠ 6) ∧
    orderOf (8 : ZMod (7 ^ k)) = 7 ^ (k - 1) := by
  refine ⟨?_, ?_, q7_dead_unit_classes, orderOf_eight_zmod_seven_pow k hk⟩
  · intro r hr
    have h7lt : 7 < 7 ^ k := by
      calc 7 < 7 ^ 2 := by decide
        _ ≤ 7 ^ k := Nat.pow_le_pow_right (by decide) hk
    refine ⟨r, by omega, ?_, by omega⟩
    apply Nat.Coprime.pow_right
    rcases hr with rfl | rfl | rfl <;> decide
  · intro x y t hne heq
    have hmod := congrArg (· % 7) heq
    have hdvd : 7 ∣ 7 ^ k := by simpa using Nat.pow_dvd_pow 7 (by omega : 1 ≤ k)
    rw [mul8_iter_preserves_mod7 k (by omega) t x, Nat.mod_mod_of_dvd _ hdvd] at hmod
    exact hne hmod

end CollatzAnalytic
