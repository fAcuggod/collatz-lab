module

public import CollatzAnalytic.H015BifurcationAndTiltedDual
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.IntervalCases

@[expose] public section

noncomputable section

open Finset Filter Topology Set

namespace CollatzAnalytic

/-!
# H015 Module 2: Non-Wieferich Prime `q ≥ 5` Krasikov–Lagarias Hierarchy & Tilted Linearized Duality

This module generalizes the `q = 3` spine-folded Krasikov–Lagarias hierarchy (`H013`) to every
odd prime `q ≥ 5` satisfying the non-Wieferich condition `¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)`
(with `c = +1`), and proves exact linearized `A`-duality with the tilted finite Syracuse measure:

1. **Universal Non-Wieferich Prime-Power LTE (`orderOf_two_pow_dq_zmod_prime_pow`):**
   * Exact multiplicative order `ord_{q^k}(2^{d_q}) = q^{k-1}` for every non-Wieferich prime
     `q ≥ 5` and every `k ≥ 2`, with certified witnesses for `q = 5, 7, 11, 13, 17`.
   * Single-cycle transitivity on the active coset `[q^k] = {m < q^k | 2m ≡ 1 (mod q)}`,
     exact uniform fiber stride `q^(k-2)` over `[q^(k-1)]`, and exact active/dead-leaf
     classification when `d_q < q - 1` (e.g. `q = 7, 17`).
2. **Generalized Prime `q ≥ 5` KL Operator (`T1–T4` & `T5b`):**
   * Folded operator `F_KL_q`, nonlinear operator `G_KL_q`, and fiber oscillation `fiberOsc_q`.
   * **`fiberOsc_q_identity` (`T5b`)**: exact identity
     `(∑ r, fiberOsc_q q k hq hk c r) / ((1/q) * ∑ i, c i) = 1 - phiBalance q lam`.
   * **`lambdaK_q_attained` (`T1`)**, **`lambdaK_q_lt_lamCrit` (`T2`)**,
     **`feasible_at_lambdaK_q_eq` / `lambdaK_q_unique` / `sharpness_exact_solution_Ik_q` (`T3`)**,
     and **`lambdaK_q_strictMono` (`T4`)**.
3. **Exact Linearized `A`-Duality (`A_KL_q_rhoTilted_fixed`):**
   * Column-stochasticity `A_KL_q_sum_preserve`, 1-dimensional eigenvalue-1 eigenspace
     `A_KL_q_eigenvector_unique`, recursive tilted vector `rhoTilted` with exact base-coset sum
     `ρ / (1 - (1 - ρ)^d_q)`, full tilted measure `piTilted` on `Z/q^k Z`, and exact duality
     `A_KL_q q k (rhoTilted q (rhoCrit q) k) = rhoTilted q (rhoCrit q) k`.
-/

/-! ## 1. Universal Odd-Prime Lifting the Exponent (LTE) & Certified Non-Wieferich Primes -/

/-- Multiplicative order `d_q = ord_q(2)` in `ZMod q`. -/
def dq (q : Nat) : Nat :=
  orderOf (2 : ZMod q)

lemma prime_odd_of_three_le {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) : Odd q :=
  hq.odd_of_ne_two (by omega)

lemma coprime_two_prime {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) : Nat.Coprime 2 q :=
  Nat.coprime_two_left.mpr (prime_odd_of_three_le hq hq3)

lemma isUnit_two_zmod_prime {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    IsUnit (2 : ZMod q) := by
  have h : IsUnit ((2 : Nat) : ZMod q) :=
    (ZMod.isUnit_iff_coprime 2 q).mpr (coprime_two_prime hq hq3)
  simpa using h

lemma dq_pos {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) : 0 < dq q := by
  unfold dq
  have hu := isUnit_two_zmod_prime hq hq3
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    (by
      have : Fact (Nat.Prime q) := ⟨hq⟩
      have h2ne : (2 : ZMod q) ≠ 0 := hu.ne_zero
      exact ⟨q - 1, by omega, ZMod.pow_card_sub_one_eq_one h2ne⟩))

lemma dq_dvd_pred {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) : dq q ∣ q - 1 := by
  unfold dq
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := (isUnit_two_zmod_prime hq hq3).ne_zero
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)

lemma dq_le_pred {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) : dq q ≤ q - 1 :=
  Nat.le_of_dvd (by omega) (dq_dvd_pred hq hq3)

lemma two_pow_dq_mod {q : Nat} (_hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    2 ^ dq q % q = 1 := by
  have h1 : (2 : ZMod q) ^ dq q = 1 := pow_orderOf_eq_one _
  exact (zmod_pow_eq_one_iff (by omega : 1 < q)).mp h1

lemma two_le_dq {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) : 2 ≤ dq q := by
  have hpos := dq_pos hq hq3
  by_contra hlt
  have h1 : dq q = 1 := by omega
  have hmod := two_pow_dq_mod hq hq3
  rw [h1, pow_one, Nat.mod_eq_of_lt (by omega)] at hmod
  omega

lemma prime_dvd_two_pow_dq_sub_one {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    q ∣ 2 ^ dq q - 1 := by
  have hge : 1 ≤ 2 ^ dq q := Nat.one_le_pow _ _ (by decide)
  have hmod := two_pow_dq_mod hq hq3
  have hmodeq : 1 ≡ 2 ^ dq q [MOD q] := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), hmod]
  exact (Nat.modEq_iff_dvd' hge).mp hmodeq

lemma two_pow_dq_gt_prime {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    q < 2 ^ dq q := by
  have hdvd := prime_dvd_two_pow_dq_sub_one hq hq3
  have hpos : 0 < 2 ^ dq q - 1 := by
    have h2 := two_le_dq hq hq3
    have h4 : 4 ≤ 2 ^ dq q := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ dq q := Nat.pow_le_pow_right (by decide) h2
    omega
  have hle := Nat.le_of_dvd hpos hdvd
  omega

/-- Universal odd-prime Lifting the Exponent (LTE) in `ℕ`: if `p ≥ 3` is prime and
`a = 1 + p * u₀` with `p ∤ u₀`, then for every `r : ℕ`, `a ^ (p ^ r) = 1 + p ^ (r + 1) * u`
with `p ∤ u`. -/
theorem lte_odd_prime_pow {p a : Nat} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (h1 : 1 ≤ a) (hdvd : p ∣ a - 1) (hndvd : ¬ p ^ 2 ∣ a - 1) (r : Nat) :
    ∃ u : Nat, ¬ p ∣ u ∧ a ^ (p ^ r) = 1 + p ^ (r + 1) * u := by
  induction r with
  | zero =>
    rcases hdvd with ⟨u, hu⟩
    refine ⟨u, ?_, ?_⟩
    · intro hpu
      rcases hpu with ⟨v, hv⟩
      apply hndvd
      refine ⟨v, ?_⟩
      rw [hu, hv]
      ring
    · rw [pow_zero, pow_one, zero_add, pow_one]
      omega
  | succ r ih =>
    rcases ih with ⟨u, hu_ndvd, hbase⟩
    set A := p ^ (r + 1)
    have hpow_step : a ^ (p ^ (r + 1)) = (1 + A * u) ^ p := by
      rw [Nat.pow_succ, Nat.pow_mul, hbase]
    rw [hpow_step]
    have hbinom : (1 + A * u) ^ p =
        ∑ j ∈ Finset.range (p + 1), (A * u) ^ j * (p.choose j) := by
      have h := add_pow (A * u) 1 p
      rw [add_comm] at h
      simpa using h
    rw [hbinom]
    have hsplit :
        ∑ j ∈ Finset.range (p + 1), (A * u) ^ j * p.choose j =
          1 + p * (A * u) +
            ∑ j ∈ Finset.Ico 2 (p + 1), (A * u) ^ j * p.choose j := by
      have h0 : Finset.range (p + 1) = Finset.range 2 ∪ Finset.Ico 2 (p + 1) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 (p + 1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
        omega
      rw [h0, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right, mul_comm]
    rw [hsplit]
    have htail_dvd : p ^ (r + 3) ∣ ∑ j ∈ Finset.Ico 2 (p + 1), (A * u) ^ j * p.choose j := by
      refine Finset.dvd_sum fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      rw [mul_pow]
      by_cases hj2 : j = 2
      · subst hj2
        have hch : p ∣ p.choose 2 := hp.dvd_choose_self (by omega) (by omega)
        have hA2 : p ^ (r + 2) ∣ A ^ 2 := by
          change p ^ (r + 2) ∣ (p ^ (r + 1)) ^ 2
          rw [← pow_mul]
          exact Nat.pow_dvd_pow p (by omega)
        have hprod : p ^ (r + 3) ∣ A ^ 2 * p.choose 2 := by
          have : p ^ (r + 3) = p ^ (r + 2) * p := by rw [pow_succ]
          rw [this]
          exact Nat.mul_dvd_mul hA2 hch
        have hrw : A ^ 2 * u ^ 2 * p.choose 2 = (A ^ 2 * p.choose 2) * u ^ 2 := by ring
        rw [hrw]
        exact dvd_mul_of_dvd_left hprod _
      · have hj3 : 3 ≤ j := by omega
        have hAj : p ^ (r + 3) ∣ A ^ j := by
          change p ^ (r + 3) ∣ (p ^ (r + 1)) ^ j
          rw [← pow_mul]
          have hle : r + 3 ≤ (r + 1) * j := by nlinarith
          exact Nat.pow_dvd_pow p hle
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hAj _) _
    rcases htail_dvd with ⟨w, hw⟩
    rw [hw]
    refine ⟨u + p * w, ?_, ?_⟩
    · intro hdiv
      have hpw : p ∣ p * w := dvd_mul_right p w
      have hu : p ∣ u := (Nat.dvd_add_left hpw).mp hdiv
      exact hu_ndvd hu
    · change 1 + p * (p ^ (r + 1) * u) + p ^ (r + 3) * w = 1 + p ^ (r + 2) * (u + p * w)
      have h1' : p ^ (r + 2) = p * p ^ (r + 1) := by rw [pow_succ, mul_comm]
      have h2' : p ^ (r + 3) = p ^ (r + 2) * p := by rw [pow_succ]
      rw [h2', h1']
      ring

/-- **Theorem K1 (`orderOf_two_pow_dq_zmod_prime_pow`)**: For every odd prime `q ≥ 5`
satisfying the non-Wieferich condition `¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)` and every
`k ≥ 2`, `orderOf ((2 : ZMod (q ^ k)) ^ orderOf (2 : ZMod q)) = q ^ (k - 1)`. -/
theorem orderOf_two_pow_dq_zmod_prime_pow {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    orderOf ((2 : ZMod (q ^ k)) ^ orderOf (2 : ZMod q)) = q ^ (k - 1) := by
  have hcast : ((2 : ZMod (q ^ k)) ^ orderOf (2 : ZMod q)) =
      ((2 ^ orderOf (2 : ZMod q) : Nat) : ZMod (q ^ k)) := by
    push_cast
    rfl
  rw [hcast]
  have hge : 1 ≤ 2 ^ dq q := Nat.one_le_pow _ _ (by decide)
  have hdvd := prime_dvd_two_pow_dq_sub_one hq (by omega)
  refine orderOf_zmod_prime_pow hq hk ?_ ?_
  · rcases lte_odd_prime_pow hq (by omega) hge hdvd hW (k - 1) with ⟨u, _, hu⟩
    have h1 : k - 1 + 1 = k := by omega
    rw [h1] at hu
    change (2 ^ dq q) ^ (q ^ (k - 1)) % q ^ k = 1
    rw [hu, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by
      calc 1 < q := hq.one_lt
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ k := Nat.pow_le_pow_right hq.pos (by omega))
  · rcases lte_odd_prime_pow hq (by omega) hge hdvd hW (k - 2) with ⟨u, hu_ndvd, hu⟩
    have h1 : k - 2 + 1 = k - 1 := by omega
    rw [h1] at hu
    change (2 ^ dq q) ^ (q ^ (k - 2)) % q ^ k ≠ 1
    rw [hu]
    intro hmod
    have hN : 1 < q ^ k := by
      calc 1 < q := hq.one_lt
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ k := Nat.pow_le_pow_right hq.pos (by omega)
    have hmodeq : 1 ≡ 1 + q ^ (k - 1) * u [MOD q ^ k] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hN, hmod]
    have hdvd_k : q ^ k ∣ (1 + q ^ (k - 1) * u) - 1 :=
      (Nat.modEq_iff_dvd' (by omega)).mp hmodeq
    rw [Nat.add_sub_cancel_left] at hdvd_k
    have hqk : q ^ k = q ^ (k - 1) * q := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hqk] at hdvd_k
    have hq_dvd_u : q ∣ u := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hq.pos)).mp hdvd_k
    exact hu_ndvd hq_dvd_u

/-! ### Certified non-Wieferich prime witnesses (`q = 5, 7, 11, 13, 17`, pure kernel `decide`) -/

lemma dq_eq_of_cert {q d : Nat} (hd : 0 < d) (hpow : (2 : ZMod q) ^ d = 1)
    (hmin : ∀ m : Fin d, 0 < m.val → (2 : ZMod q) ^ m.val ≠ 1) :
    dq q = d := by
  unfold dq
  rw [orderOf_eq_iff hd]
  refine ⟨hpow, fun m hm hpos => hmin ⟨m, hm⟩ hpos⟩

theorem dq_five : dq 5 = 4 := by
  refine dq_eq_of_cert (by decide) (by decide) ?_
  intro m hm
  fin_cases m <;> (dsimp at hm ⊢; first | omega | decide)

theorem dq_seven : dq 7 = 3 := by
  refine dq_eq_of_cert (by decide) (by decide) ?_
  intro m hm
  fin_cases m <;> (dsimp at hm ⊢; first | omega | decide)

theorem dq_eleven : dq 11 = 10 := by
  refine dq_eq_of_cert (by decide) (by decide) ?_
  intro m hm
  fin_cases m <;> (dsimp at hm ⊢; first | omega | decide)

theorem dq_thirteen : dq 13 = 12 := by
  refine dq_eq_of_cert (by decide) (by decide) ?_
  intro m hm
  fin_cases m <;> (dsimp at hm ⊢; first | omega | decide)

theorem dq_seventeen : dq 17 = 8 := by
  refine dq_eq_of_cert (by decide) (by decide) ?_
  intro m hm
  fin_cases m <;> (dsimp at hm ⊢; first | omega | decide)

theorem nonWieferich_five : ¬ 5 ^ 2 ∣ (2 ^ orderOf (2 : ZMod 5) - 1) := by
  change ¬ 5 ^ 2 ∣ (2 ^ dq 5 - 1)
  rw [dq_five]; decide

theorem nonWieferich_seven : ¬ 7 ^ 2 ∣ (2 ^ orderOf (2 : ZMod 7) - 1) := by
  change ¬ 7 ^ 2 ∣ (2 ^ dq 7 - 1)
  rw [dq_seven]; decide

theorem nonWieferich_eleven : ¬ 11 ^ 2 ∣ (2 ^ orderOf (2 : ZMod 11) - 1) := by
  change ¬ 11 ^ 2 ∣ (2 ^ dq 11 - 1)
  rw [dq_eleven]; decide

theorem nonWieferich_thirteen : ¬ 13 ^ 2 ∣ (2 ^ orderOf (2 : ZMod 13) - 1) := by
  change ¬ 13 ^ 2 ∣ (2 ^ dq 13 - 1)
  rw [dq_thirteen]; decide

theorem nonWieferich_seventeen : ¬ 17 ^ 2 ∣ (2 ^ orderOf (2 : ZMod 17) - 1) := by
  change ¬ 17 ^ 2 ∣ (2 ^ dq 17 - 1)
  rw [dq_seventeen]; decide

theorem orderOf_two_pow_dq_five {k : Nat} (hk : 2 ≤ k) :
    orderOf ((2 : ZMod (5 ^ k)) ^ orderOf (2 : ZMod 5)) = 5 ^ (k - 1) :=
  orderOf_two_pow_dq_zmod_prime_pow (by decide) (by decide) nonWieferich_five hk

theorem orderOf_two_pow_dq_seven {k : Nat} (hk : 2 ≤ k) :
    orderOf ((2 : ZMod (7 ^ k)) ^ orderOf (2 : ZMod 7)) = 7 ^ (k - 1) :=
  orderOf_two_pow_dq_zmod_prime_pow (by decide) (by decide) nonWieferich_seven hk

theorem orderOf_two_pow_dq_eleven {k : Nat} (hk : 2 ≤ k) :
    orderOf ((2 : ZMod (11 ^ k)) ^ orderOf (2 : ZMod 11)) = 11 ^ (k - 1) :=
  orderOf_two_pow_dq_zmod_prime_pow (by decide) (by decide) nonWieferich_eleven hk

theorem orderOf_two_pow_dq_thirteen {k : Nat} (hk : 2 ≤ k) :
    orderOf ((2 : ZMod (13 ^ k)) ^ orderOf (2 : ZMod 13)) = 13 ^ (k - 1) :=
  orderOf_two_pow_dq_zmod_prime_pow (by decide) (by decide) nonWieferich_thirteen hk

theorem orderOf_two_pow_dq_seventeen {k : Nat} (hk : 2 ≤ k) :
    orderOf ((2 : ZMod (17 ^ k)) ^ orderOf (2 : ZMod 17)) = 17 ^ (k - 1) :=
  orderOf_two_pow_dq_zmod_prime_pow (by decide) (by decide) nonWieferich_seventeen hk

/-! ## 2. Active coset `[q^k]`, fiber lifts, cyclic shift `shiftQ`, fiber stride & dead leaves -/

lemma q_pow_sub_one_mul_q {q k : Nat} (hk : 1 ≤ k) :
    q * q ^ (k - 1) = q ^ k := by
  have h : k = (k - 1) + 1 := by omega
  conv_rhs => rw [h, Nat.pow_succ, Nat.mul_comm]

lemma q_pow_sub_two_mul_q {q k : Nat} (hk : 2 ≤ k) :
    q * q ^ (k - 2) = q ^ (k - 1) := by
  have h : k - 1 = (k - 2) + 1 := by omega
  conv_rhs => rw [h, Nat.pow_succ, Nat.mul_comm]

lemma q_pow_sub_three_mul_q {q k : Nat} (hk : 3 ≤ k) :
    q * q ^ (k - 3) = q ^ (k - 2) := by
  have h : k - 2 = (k - 3) + 1 := by omega
  conv_rhs => rw [h, Nat.pow_succ, Nat.mul_comm]

/-- Canonical residue in `[q^k] = {m < q^k | 2m ≡ 1 (mod q)}` for index `i : Fin (q ^ (k - 1))`. -/
def resQ (q k : Nat) (i : Fin (q ^ (k - 1))) : Nat :=
  q * i.val + (q + 1) / 2

lemma halfMod_lt {q : Nat} (hq : 3 ≤ q) : (q + 1) / 2 < q := by omega

lemma two_mul_halfMod {q : Nat} (hodd : Odd q) : 2 * ((q + 1) / 2) = q + 1 := by
  rcases hodd with ⟨m, rfl⟩
  omega

theorem resQ_lt {q k : Nat} (hq : 3 ≤ q) (hk : 1 ≤ k) (i : Fin (q ^ (k - 1))) :
    resQ q k i < q ^ k := by
  have hmul := q_pow_sub_one_mul_q (q := q) hk
  have hi := i.isLt
  have hlt := halfMod_lt hq
  unfold resQ
  have hle : i.val + 1 ≤ q ^ (k - 1) := hi
  have h1 : q * (i.val + 1) ≤ q ^ k := by
    rw [← hmul]
    exact Nat.mul_le_mul_left q hle
  have h2 : q * (i.val + 1) = q * i.val + q := by ring
  omega

theorem resQ_mod_q {q k : Nat} (hq : 3 ≤ q) (i : Fin (q ^ (k - 1))) :
    resQ q k i % q = (q + 1) / 2 := by
  unfold resQ
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (halfMod_lt hq)]

theorem two_mul_resQ_mod_q {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    (i : Fin (q ^ (k - 1))) :
    (2 * resQ q k i) % q = 1 := by
  unfold resQ
  have h2 := two_mul_halfMod (prime_odd_of_three_le hq hq3)
  have heq : 2 * (q * i.val + (q + 1) / 2) = q * (2 * i.val + 1) + 1 := by linarith
  rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem resQ_injective {q k : Nat} (hq : 3 ≤ q) : Function.Injective (resQ q k) := by
  intro i j h
  unfold resQ at h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by omega))

theorem resQ_coprime_q_pow {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    (i : Fin (q ^ (k - 1))) (m : Nat) :
    Nat.Coprime (resQ q k i) (q ^ m) := by
  apply Nat.Coprime.pow_right
  rw [Nat.Coprime, Nat.gcd_comm]
  exact hq.coprime_iff_not_dvd.mpr fun hdvd => by
    have hmod : resQ q k i % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [resQ_mod_q hq3] at hmod
    omega

/-- Fiber lift from `[q^(k-1)]` to `[q^k]`: `r + j * q^(k-2)` in index coordinates. -/
def liftQ (q k : Nat) (_hq : 3 ≤ q) (hk : 2 ≤ k) (r : Fin (q ^ (k - 2))) (j : Fin q) :
    Fin (q ^ (k - 1)) :=
  ⟨r.val + j.val * q ^ (k - 2), by
    have hmul := q_pow_sub_two_mul_q (q := q) hk
    have hr := r.isLt
    have hj : j.val + 1 ≤ q := j.isLt
    have hle : (j.val + 1) * q ^ (k - 2) ≤ q * q ^ (k - 2) := Nat.mul_le_mul_right _ hj
    nlinarith⟩

/-- Projection from `[q^k]` to `[q^(k-1)]`: reduction modulo `q^(k-2)` in index coordinates. -/
def projQ (q k : Nat) (hq : 3 ≤ q) (_hk : 2 ≤ k) (i : Fin (q ^ (k - 1))) : Fin (q ^ (k - 2)) :=
  ⟨i.val % q ^ (k - 2), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩

/-- Fiber coordinate `j ∈ Fin q` of `i ∈ [q^k]` above `projQ q k hq hk i ∈ [q^(k-1)]`. -/
def fiberIdxQ (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) (i : Fin (q ^ (k - 1))) : Fin q :=
  ⟨i.val / q ^ (k - 2), by
    have hmul := q_pow_sub_two_mul_q (q := q) hk
    have hpos : 0 < q ^ (k - 2) := Nat.pow_pos (by omega)
    exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [hmul]; exact i.isLt)⟩

theorem resQ_liftQ {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (r : Fin (q ^ (k - 2))) (j : Fin q) :
    resQ q k (liftQ q k hq hk r j) = resQ q (k - 1) r + j.val * q ^ (k - 1) := by
  have hmul := q_pow_sub_two_mul_q (q := q) hk
  simp only [resQ, liftQ]
  have h1 : q * (r.val + j.val * q ^ (k - 2)) + (q + 1) / 2 =
      (q * r.val + (q + 1) / 2) + j.val * (q * q ^ (k - 2)) := by ring
  rw [h1, hmul]

theorem projQ_liftQ {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (r : Fin (q ^ (k - 2))) (j : Fin q) :
    projQ q k hq hk (liftQ q k hq hk r j) = r := by
  apply Fin.ext
  simp only [projQ, liftQ]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]

theorem fiberIdxQ_liftQ {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (r : Fin (q ^ (k - 2))) (j : Fin q) :
    fiberIdxQ q k hq hk (liftQ q k hq hk r j) = j := by
  apply Fin.ext
  simp only [fiberIdxQ, liftQ]
  have hpos : 0 < q ^ (k - 2) := Nat.pow_pos (by omega)
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt r.isLt, Nat.zero_add]

theorem liftQ_projQ_fiberIdxQ {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (i : Fin (q ^ (k - 1))) :
    liftQ q k hq hk (projQ q k hq hk i) (fiberIdxQ q k hq hk i) = i := by
  apply Fin.ext
  simp only [liftQ, projQ, fiberIdxQ]
  have h := Nat.div_add_mod i.val (q ^ (k - 2))
  linarith [Nat.mul_comm (q ^ (k - 2)) (i.val / q ^ (k - 2))]

/-- Equivalence decomposing `[q^k]` into `[q^(k-1)] × Fin q` via fiber lifts. -/
def fiberEquivQ (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) :
    Fin (q ^ (k - 2)) × Fin q ≃ Fin (q ^ (k - 1)) where
  toFun p := liftQ q k hq hk p.1 p.2
  invFun i := (projQ q k hq hk i, fiberIdxQ q k hq hk i)
  left_inv p := Prod.ext (projQ_liftQ hq hk p.1 p.2) (fiberIdxQ_liftQ hq hk p.1 p.2)
  right_inv i := liftQ_projQ_fiberIdxQ hq hk i

lemma liftQ_mod_q {q k : Nat} (hq : 3 ≤ q) (hk : 3 ≤ k) (r : Fin (q ^ (k - 2))) (j : Fin q) :
    (liftQ q k hq (by omega) r j).val % q = r.val % q := by
  simp only [liftQ]
  generalize r.val = rv
  have hdvd : q ∣ q ^ (k - 2) := by simpa using Nat.pow_dvd_pow q (by omega : 1 ≤ k - 2)
  rcases hdvd with ⟨m, hm⟩
  rw [hm, show j.val * (q * m) = (j.val * m) * q by ring, Nat.add_mul_mod_self_right]

lemma projQ_mod_q {q k : Nat} (hq : 3 ≤ q) (hk : 3 ≤ k) (i : Fin (q ^ (k - 1))) :
    (projQ q k hq (by omega) i).val % q = i.val % q := by
  have h := liftQ_mod_q hq hk (projQ q k hq (by omega) i) (fiberIdxQ q k hq (by omega) i)
  rw [liftQ_projQ_fiberIdxQ] at h
  exact h.symm

/-- Cyclic spine shift `m ↦ 2^{d_q} m mod q^k` in `Fin (q ^ (k - 1))` coordinates. -/
def shiftQ (q k : Nat) (hq : 3 ≤ q) (_hk : 2 ≤ k) (i : Fin (q ^ (k - 1))) : Fin (q ^ (k - 1)) :=
  ⟨(2 ^ dq q * i.val + ((2 ^ dq q - 1) / q) * ((q + 1) / 2)) % q ^ (k - 1),
    Nat.mod_lt _ (Nat.pow_pos (by omega))⟩

theorem resQ_shiftQ {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 2 ≤ k)
    (i : Fin (q ^ (k - 1))) :
    resQ q k (shiftQ q k hq3 hk i) = (2 ^ dq q * resQ q k i) % q ^ k := by
  have hmul := q_pow_sub_one_mul_q (q := q) (by omega : 1 ≤ k)
  have hdvd := prime_dvd_two_pow_dq_sub_one hq hq3
  have h1le : 1 ≤ 2 ^ dq q := Nat.one_le_pow _ _ (by decide)
  let B := 2 ^ dq q
  let s := (B - 1) / q
  have hB : B = q * s + 1 := by
    have hqs : q * s = B - 1 := Nat.mul_div_cancel' hdvd
    rw [hqs]
    exact (Nat.sub_add_cancel h1le).symm
  let h := (q + 1) / 2
  have hh_lt : h < q := halfMod_lt hq3
  let M := q ^ (k - 1)
  have hMpos : 0 < M := Nat.pow_pos (by omega)
  let X := B * i.val + s * h
  have hdiv := Nat.div_add_mod X M
  have hrem : X % M < M := Nat.mod_lt X hMpos
  have heq : B * (q * i.val + h) = (q * (X % M) + h) + (X / M) * q ^ k := by
    have hstep : B * (q * i.val + h) = q * X + h := by
      calc B * (q * i.val + h) = B * q * i.val + (q * s + 1) * h := by rw [← hB]; ring
        _ = q * (B * i.val + s * h) + h := by ring
    have h1 : q * X + h = (q * (X % M) + h) + (X / M) * (q * M) := by
      have hdm : M * (X / M) + X % M = X := hdiv
      calc q * X + h = q * (M * (X / M) + X % M) + h := by rw [hdm]
        _ = (q * (X % M) + h) + (X / M) * (q * M) := by ring
    rw [hstep, h1, hmul]
  have hlt : q * (X % M) + h < q ^ k := by
    have hle : X % M + 1 ≤ M := hrem
    have h1 : q * (X % M + 1) ≤ q ^ k := by
      rw [← hmul]
      exact Nat.mul_le_mul_left q hle
    have h2 : q * (X % M + 1) = q * (X % M) + q := by ring
    omega
  unfold resQ shiftQ
  dsimp only
  change q * (X % M) + h = (B * (q * i.val + h)) % q ^ k
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem resQ_shiftQ_iter {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 2 ≤ k)
    (t : Nat) (i : Fin (q ^ (k - 1))) :
    resQ q k ((shiftQ q k hq3 hk)^[t] i) = ((2 ^ dq q) ^ t * resQ q k i) % q ^ k := by
  induction t generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    exact (Nat.mod_eq_of_lt (resQ_lt hq3 (by omega) i)).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply', resQ_shiftQ hq hq3 hk, ih]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hpow : 2 ^ dq q * ((2 ^ dq q) ^ t * resQ q k i) =
        (2 ^ dq q) ^ (t + 1) * resQ q k i := by ring
    rw [hpow]

theorem projQ_shiftQ {q k : Nat} (hq : 3 ≤ q) (hk : 3 ≤ k) (i : Fin (q ^ (k - 1))) :
    projQ q k hq (by omega) (shiftQ q k hq (by omega) i) =
      shiftQ q (k - 1) hq (by omega) (projQ q k hq (by omega) i) := by
  apply Fin.ext
  simp only [projQ, shiftQ]
  have hdvd : q ^ (k - 2) ∣ q ^ (k - 1) := Nat.pow_dvd_pow q (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have h1 : (2 ^ dq q * i.val + (2 ^ dq q - 1) / q * ((q + 1) / 2)) % q ^ (k - 2) =
      (2 ^ dq q * (i.val % q ^ (k - 2)) + (2 ^ dq q - 1) / q * ((q + 1) / 2)) % q ^ (k - 2) := by
    rw [Nat.add_mod, Nat.mul_mod (2 ^ dq q) i.val,
      Nat.add_mod (2 ^ dq q * (i.val % q ^ (k - 2))),
      Nat.mul_mod (2 ^ dq q) (i.val % q ^ (k - 2)), Nat.mod_mod]
  simpa [Nat.sub_sub] using h1

theorem projQ_shiftQ_iter {q k : Nat} (hq : 3 ≤ q) (hk : 3 ≤ k) (t : Nat)
    (i : Fin (q ^ (k - 1))) :
    projQ q k hq (by omega) ((shiftQ q k hq (by omega))^[t] i) =
      (shiftQ q (k - 1) hq (by omega))^[t] (projQ q k hq (by omega) i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', projQ_shiftQ hq hk, ih]

lemma two_pow_dq_mod_eq_one_iff {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) (t : Nat) :
    (2 ^ dq q) ^ t % q ^ k = 1 ↔ q ^ (k - 1) ∣ t := by
  have hN : 1 < q ^ k := by
    calc 1 < q := hq.one_lt
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ k := Nat.pow_le_pow_right hq.pos (by omega)
  rw [← zmod_pow_eq_one_iff hN, ← orderOf_dvd_iff_pow_eq_one]
  have hord : orderOf ((2 ^ dq q : Nat) : ZMod (q ^ k)) = q ^ (k - 1) := by
    have h := orderOf_two_pow_dq_zmod_prime_pow hq hq5 hW hk
    simpa [dq] using h
  exact Iff.of_eq (congrArg (· ∣ t) hord)

theorem shiftQ_iter_period {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) (i : Fin (q ^ (k - 1))) :
    (shiftQ q k (by omega) hk)^[q ^ (k - 1)] i = i := by
  apply resQ_injective (by omega)
  rw [resQ_shiftQ_iter hq (by omega) hk, Nat.mul_mod,
    (two_pow_dq_mod_eq_one_iff hq hq5 hW hk (q ^ (k - 1))).mpr dvd_rfl,
    one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (resQ_lt (by omega) (by omega) i)]

theorem shiftQ_orbit_injective {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) (i : Fin (q ^ (k - 1))) :
    Function.Injective (fun t : Fin (q ^ (k - 1)) => (shiftQ q k (by omega) hk)^[t.val] i) := by
  intro t1 t2 h
  wlog hle : t1.val ≤ t2.val generalizing t1 t2
  · exact (this h.symm (by omega)).symm
  have hres := congrArg (resQ q k) h
  rw [resQ_shiftQ_iter hq (by omega) hk, resQ_shiftQ_iter hq (by omega) hk] at hres
  set B := 2 ^ dq q
  have hBpos : 0 < B := Nat.pow_pos (by decide)
  have hcop_res : Nat.Coprime (resQ q k i) (q ^ k) := resQ_coprime_q_pow hq (by omega) i k
  have hcop_B : Nat.Coprime (B ^ t1.val) (q ^ k) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact (coprime_two_prime hq (by omega)).pow_right k
  have hdvd_diff : q ^ k ∣ B ^ t2.val * resQ q k i - B ^ t1.val * resQ q k i := by
    have hle_mul : B ^ t1.val * resQ q k i ≤ B ^ t2.val * resQ q k i :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hBpos hle)
    exact (Nat.modEq_iff_dvd' hle_mul).mp hres
  have hfac : B ^ t2.val * resQ q k i - B ^ t1.val * resQ q k i =
      (B ^ t1.val * resQ q k i) * (B ^ (t2.val - t1.val) - 1) := by
    have hpow : B ^ t2.val = B ^ t1.val * B ^ (t2.val - t1.val) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    rw [hpow]
    have h1 : 1 ≤ B ^ (t2.val - t1.val) := Nat.one_le_pow _ _ hBpos
    zify [h1, Nat.mul_le_mul_right (resQ q k i)
      (Nat.le_mul_of_pos_right (B ^ t1.val) (by omega : 0 < B ^ (t2.val - t1.val)))]
    ring
  rw [hfac] at hdvd_diff
  have hcop : Nat.Coprime (q ^ k) (B ^ t1.val * resQ q k i) :=
    (hcop_B.mul_left hcop_res).symm
  have hdvd_sub : q ^ k ∣ B ^ (t2.val - t1.val) - 1 := hcop.dvd_of_dvd_mul_left hdvd_diff
  have h1le : 1 ≤ B ^ (t2.val - t1.val) := Nat.one_le_pow _ _ hBpos
  have hmod1 : B ^ (t2.val - t1.val) % q ^ k = 1 := by
    have hmodeq : 1 ≡ B ^ (t2.val - t1.val) [MOD q ^ k] :=
      (Nat.modEq_iff_dvd' h1le).mpr hdvd_sub
    have hN : 1 < q ^ k := by
      calc 1 < q := hq.one_lt
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ k := Nat.pow_le_pow_right hq.pos (by omega)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hN] at hmodeq
    exact hmodeq.symm
  have hdivN : q ^ (k - 1) ∣ t2.val - t1.val :=
    (two_pow_dq_mod_eq_one_iff hq hq5 hW hk _).mp hmod1
  have hltN : t2.val - t1.val < q ^ (k - 1) := by omega
  have hzero : t2.val - t1.val = 0 := Nat.eq_zero_of_dvd_of_lt hdivN hltN
  exact Fin.ext (by omega)

theorem shiftQ_orbit_bijective {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) (i : Fin (q ^ (k - 1))) :
    Function.Bijective (fun t : Fin (q ^ (k - 1)) => (shiftQ q k (by omega) hk)^[t.val] i) :=
  Finite.injective_iff_bijective.mp (shiftQ_orbit_injective hq hq5 hW hk i)

/-- Single-cycle transitivity on `[q^k]`: every `j` is reachable from `i` in `< q^(k-1)` steps. -/
theorem shiftQ_orbit_surj {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) (i j : Fin (q ^ (k - 1))) :
    ∃ t < q ^ (k - 1), (shiftQ q k (by omega) hk)^[t] i = j := by
  rcases (shiftQ_orbit_bijective hq hq5 hW hk i).2 j with ⟨t, ht⟩
  exact ⟨t.val, t.isLt, ht⟩

theorem shiftQ_bijective {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    Function.Bijective (shiftQ q k (by omega) hk) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro i j h
  have h1 := congrArg (fun x => (shiftQ q k (by omega) hk)^[q ^ (k - 1) - 1] x) h
  have hpos : 1 ≤ q ^ (k - 1) := Nat.one_le_pow _ _ hq.pos
  have hstep : ∀ x, (shiftQ q k (by omega) hk)^[q ^ (k - 1) - 1] (shiftQ q k (by omega) hk x) = x := by
    intro x
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos,
      shiftQ_iter_period hq hq5 hW hk]
  rwa [hstep, hstep] at h1

/-- Exact fiber stride characterization over `[q^(k-1)]`: along the single `shiftQ` cycle on
`[q^k]` (`k ≥ 3`), two iterates project to the same base residue iff their step indices are
congruent modulo `q^(k-2)`. -/
theorem projQ_shiftQ_iter_eq_iff {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 3 ≤ k)
    (i : Fin (q ^ (k - 1))) (t1 t2 : Nat) :
    projQ q k (by omega) (by omega) ((shiftQ q k (by omega) (by omega))^[t1] i) =
      projQ q k (by omega) (by omega) ((shiftQ q k (by omega) (by omega))^[t2] i) ↔
      t1 % q ^ (k - 2) = t2 % q ^ (k - 2) := by
  rw [projQ_shiftQ_iter (by omega) hk, projQ_shiftQ_iter (by omega) hk]
  let r := projQ q k (by omega) (by omega) i
  let M := q ^ (k - 2)
  have hMpos : 0 < M := Nat.pow_pos hq.pos
  have hred : ∀ t : Nat,
      (shiftQ q (k - 1) (by omega) (by omega))^[t] r =
        (shiftQ q (k - 1) (by omega) (by omega))^[t % M] r := by
    intro t
    have hdiv := Nat.div_add_mod t M
    conv_lhs => rw [← hdiv, add_comm, Function.iterate_add_apply]
    have hper1 : (shiftQ q (k - 1) (by omega) (by omega))^[M] r = r := by
      simpa [M, Nat.sub_sub] using shiftQ_iter_period hq hq5 hW (k := k - 1) (by omega) r
    have hper : ∀ m : Nat, (shiftQ q (k - 1) (by omega) (by omega))^[M * m] r = r := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hper1, ih]
    rw [hper]
  change (shiftQ q (k - 1) (by omega) (by omega))^[t1] r =
      (shiftQ q (k - 1) (by omega) (by omega))^[t2] r ↔ t1 % M = t2 % M
  rw [hred t1, hred t2]
  constructor
  · intro heq
    have hinj := shiftQ_orbit_injective hq hq5 hW (k := k - 1) (by omega) r
    have hfin : (⟨t1 % M, Nat.mod_lt t1 hMpos⟩ : Fin (q ^ (k - 1 - 1))) =
        ⟨t2 % M, Nat.mod_lt t2 hMpos⟩ := hinj heq
    exact congrArg Fin.val hfin
  · intro hmod
    rw [hmod]

/-- Exact uniform fiber stride `q^(k-2)`: `s ↦ (shiftQ)^[s * q^(k-2)] i` bijects `Fin q` onto
the fiber `{x : Fin (q^(k-1)) | projQ x = projQ i}`. -/
theorem shiftQ_fiber_stride {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 3 ≤ k) (i : Fin (q ^ (k - 1))) :
    Function.Bijective
      (fun s : Fin q =>
        (⟨(shiftQ q k (by omega) (by omega))^[s.val * q ^ (k - 2)] i, by
          have h := (projQ_shiftQ_iter_eq_iff hq hq5 hW hk i (s.val * q ^ (k - 2)) 0).mpr
            (by simp [Nat.mul_mod_left])
          simpa using h⟩ :
          {x : Fin (q ^ (k - 1)) //
            projQ q k (by omega) (by omega) x = projQ q k (by omega) (by omega) i})) := by
  have hcard : Fintype.card (Fin q) =
      Fintype.card {x : Fin (q ^ (k - 1)) //
        projQ q k (by omega) (by omega) x = projQ q k (by omega) (by omega) i} := by
    let e : Fin q ≃ {x : Fin (q ^ (k - 1)) //
        projQ q k (by omega) (by omega) x = projQ q k (by omega) (by omega) i} :=
      { toFun := fun j => ⟨liftQ q k (by omega) (by omega) (projQ q k (by omega) (by omega) i) j,
          projQ_liftQ (by omega) (by omega) _ j⟩
        invFun := fun x => fiberIdxQ q k (by omega) (by omega) x.1
        left_inv := fun j => fiberIdxQ_liftQ (by omega) (by omega) _ j
        right_inv := fun x => Subtype.ext (by
          rcases x with ⟨v, hv⟩
          dsimp only
          have h := liftQ_projQ_fiberIdxQ (q := q) (k := k) (by omega) (by omega) v
          rwa [hv] at h) }
    exact Fintype.card_congr e
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro s1 s2 h
  have hval : (shiftQ q k (by omega) (by omega))^[s1.val * q ^ (k - 2)] i =
      (shiftQ q k (by omega) (by omega))^[s2.val * q ^ (k - 2)] i := congrArg Subtype.val h
  have hmul := q_pow_sub_two_mul_q (q := q) (by omega : 2 ≤ k)
  have hlt1 : s1.val * q ^ (k - 2) < q ^ (k - 1) := by
    rw [← hmul]
    exact Nat.mul_lt_mul_of_pos_right s1.isLt (Nat.pow_pos hq.pos)
  have hlt2 : s2.val * q ^ (k - 2) < q ^ (k - 1) := by
    rw [← hmul]
    exact Nat.mul_lt_mul_of_pos_right s2.isLt (Nat.pow_pos hq.pos)
  have hinj := shiftQ_orbit_injective hq hq5 hW (by omega) i
  have hfin : (⟨s1.val * q ^ (k - 2), hlt1⟩ : Fin (q ^ (k - 1))) =
      ⟨s2.val * q ^ (k - 2), hlt2⟩ := hinj hval
  have heq : s1.val * q ^ (k - 2) = s2.val * q ^ (k - 2) := congrArg Fin.val hfin
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hq.pos) heq)

/-! ## 3. Active branch exponent `branchExpQ`, dead leaves, and target map `tauQ` -/

/-- Coset exponent `e ∈ Fin (dq q)` such that `2^(e+1) * yv ≡ 1 (mod q)`, or `none` if
`yv mod q ∉ ⟨2⟩`. -/
def cosetExpQ (q : Nat) (yv : Nat) : Option (Fin (dq q)) :=
  if h : ∃ e : Fin (dq q), (2 ^ (e.val + 1) * yv) % q = 1 then
    some (Classical.choose h)
  else none

/-- Branch exponent for residue index `iv` in `[q^k]`, determined by its ancestor `2 * iv + 1`. -/
def branchExpQ (q : Nat) (iv : Nat) : Option (Fin (dq q)) :=
  cosetExpQ q (2 * iv + 1)

lemma cosetExpQ_unique {q : Nat} (_hq : Nat.Prime q) (hq3 : 3 ≤ q) {yv : Nat}
    {e1 e2 : Fin (dq q)}
    (h1 : (2 ^ (e1.val + 1) * yv) % q = 1)
    (h2 : (2 ^ (e2.val + 1) * yv) % q = 1) : e1 = e2 := by
  wlog hle : e1.val ≤ e2.val generalizing e1 e2
  · exact (this h2 h1 (by omega)).symm
  have : NeZero q := ⟨by omega⟩
  have hz1 : (2 : ZMod q) ^ (e1.val + 1) * (yv : ZMod q) = 1 := by
    have hc : (((2 ^ (e1.val + 1) * yv : Nat) : ZMod q)) = ((1 : Nat) : ZMod q) := by
      rw [ZMod.natCast_eq_natCast_iff', h1, Nat.mod_eq_of_lt (by omega)]
    simpa using hc
  have hz2 : (2 : ZMod q) ^ (e2.val + 1) * (yv : ZMod q) = 1 := by
    have hc : (((2 ^ (e2.val + 1) * yv : Nat) : ZMod q)) = ((1 : Nat) : ZMod q) := by
      rw [ZMod.natCast_eq_natCast_iff', h2, Nat.mod_eq_of_lt (by omega)]
    simpa using hc
  have hpow : (2 : ZMod q) ^ (e2.val + 1) = (2 : ZMod q) ^ (e2.val - e1.val) * (2 : ZMod q) ^ (e1.val + 1) := by
    rw [← pow_add, show e2.val - e1.val + (e1.val + 1) = e2.val + 1 by omega]
  rw [hpow, mul_assoc, hz1, mul_one] at hz2
  have hdvd : dq q ∣ e2.val - e1.val := orderOf_dvd_of_pow_eq_one hz2
  have hzero : e2.val - e1.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  exact Fin.ext (by omega)

lemma cosetExpQ_eq_some_iff {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (yv : Nat)
    (e : Fin (dq q)) :
    cosetExpQ q yv = some e ↔ (2 ^ (e.val + 1) * yv) % q = 1 := by
  unfold cosetExpQ
  constructor
  · intro h
    by_cases hex : ∃ e' : Fin (dq q), (2 ^ (e'.val + 1) * yv) % q = 1
    · simp only [hex, ↓reduceDIte, Option.some.injEq] at h
      rw [← h]
      exact Classical.choose_spec hex
    · simp only [hex, ↓reduceDIte, reduceCtorEq] at h
  · intro h
    have hex : ∃ e' : Fin (dq q), (2 ^ (e'.val + 1) * yv) % q = 1 := ⟨e, h⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    exact cosetExpQ_unique hq hq3 (Classical.choose_spec hex) h

lemma cosetExpQ_eq_none_iff (q yv : Nat) :
    cosetExpQ q yv = none ↔ ∀ e : Fin (dq q), (2 ^ (e.val + 1) * yv) % q ≠ 1 := by
  unfold cosetExpQ
  constructor
  · intro h e he
    have hex : ∃ e' : Fin (dq q), (2 ^ (e'.val + 1) * yv) % q = 1 := ⟨e, he⟩
    simp only [hex, ↓reduceDIte, reduceCtorEq] at h
  · intro h
    have hnex : ¬ ∃ e' : Fin (dq q), (2 ^ (e'.val + 1) * yv) % q = 1 := by
      rintro ⟨e, he⟩
      exact h e he
    simp only [hnex, ↓reduceDIte]

lemma branchExpQ_eq_some_iff {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (iv : Nat)
    (e : Fin (dq q)) :
    branchExpQ q iv = some e ↔ (2 ^ (e.val + 1) * (2 * iv + 1)) % q = 1 :=
  cosetExpQ_eq_some_iff hq hq3 (2 * iv + 1) e

lemma branchExpQ_eq_none_iff (q iv : Nat) :
    branchExpQ q iv = none ↔ ∀ e : Fin (dq q), (2 ^ (e.val + 1) * (2 * iv + 1)) % q ≠ 1 :=
  cosetExpQ_eq_none_iff q (2 * iv + 1)

lemma cosetExpQ_mod (q yv : Nat) : cosetExpQ q (yv % q) = cosetExpQ q yv := by
  unfold cosetExpQ
  have heq : (fun e : Fin (dq q) => (2 ^ (e.val + 1) * (yv % q)) % q = 1) =
      (fun e : Fin (dq q) => (2 ^ (e.val + 1) * yv) % q = 1) := by
    funext e
    simp only [Nat.mul_mod, Nat.mod_mod]
  simp only [heq]

lemma branchExpQ_mod (q iv : Nat) : branchExpQ q (iv % q) = branchExpQ q iv := by
  unfold branchExpQ
  rw [← cosetExpQ_mod, ← cosetExpQ_mod q (2 * iv + 1)]
  congr 1
  rw [Nat.add_mod (2 * (iv % q)) 1 q, Nat.mul_mod 2 (iv % q) q, Nat.mod_mod,
    ← Nat.mul_mod 2 iv q, ← Nat.add_mod (2 * iv) 1 q]

lemma branchExpQ_liftQ {q k : Nat} (hq : 3 ≤ q) (hk : 3 ≤ k) (r : Fin (q ^ (k - 2))) (j : Fin q) :
    branchExpQ q (liftQ q k hq (by omega) r j).val = branchExpQ q r.val := by
  rw [← branchExpQ_mod, liftQ_mod_q hq hk r j, branchExpQ_mod]

lemma branchExpQ_projQ {q k : Nat} (hq : 3 ≤ q) (hk : 3 ≤ k) (i : Fin (q ^ (k - 1))) :
    branchExpQ q (projQ q k hq (by omega) i).val = branchExpQ q i.val := by
  rw [← branchExpQ_mod, projQ_mod_q hq hk i, branchExpQ_mod]

/-- Zero-ancestor dead leaf `(q - 1) / 2 < q`: `2 * ((q - 1) / 2) + 1 = q ≡ 0 (mod q)`. -/
theorem branchExpQ_dead_leaf {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    branchExpQ q ((q - 1) / 2) = none := by
  rw [branchExpQ_eq_none_iff]
  intro e
  have hodd := prime_odd_of_three_le hq hq3
  have h2 : 2 * ((q - 1) / 2) + 1 = q := by
    rcases hodd with ⟨m, rfl⟩
    omega
  rw [h2, Nat.mul_mod_left]
  omega

/-- Every exponent `e : Fin (dq q)` corresponds to a unique residue `r : Fin q` mod `q`. -/
lemma existsUnique_mod_q_of_branchExpQ {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    (e : Fin (dq q)) :
    ∃! r : Fin q, branchExpQ q r.val = some e := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := (isUnit_two_zmod_prime hq hq3).ne_zero
  let z : ZMod q := (((2 : ZMod q) ^ (e.val + 1))⁻¹ - 1) * (2 : ZMod q)⁻¹
  refine ⟨⟨z.val, z.val_lt⟩, ?_, ?_⟩
  · dsimp only
    rw [branchExpQ_eq_some_iff hq hq3]
    have hz_eq : (2 : ZMod q) * z + 1 = ((2 : ZMod q) ^ (e.val + 1))⁻¹ := by
      dsimp only [z]
      rw [mul_comm (2 : ZMod q), mul_assoc, inv_mul_cancel₀ h2ne, mul_one, sub_add_cancel]
    have hprod : (2 : ZMod q) ^ (e.val + 1) * (2 * (z.val : ZMod q) + 1) = 1 := by
      rw [ZMod.natCast_zmod_val, hz_eq, mul_inv_cancel₀ (pow_ne_zero _ h2ne)]
    have hval := congrArg ZMod.val hprod
    have hcast : ((2 ^ (e.val + 1) * (2 * z.val + 1) : Nat) : ZMod q) =
        (2 : ZMod q) ^ (e.val + 1) * (2 * (z.val : ZMod q) + 1) := by push_cast; rfl
    rw [← hcast, ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  · intro r hr
    rw [branchExpQ_eq_some_iff hq hq3] at hr
    have hprod : (2 : ZMod q) ^ (e.val + 1) * (2 * (r.val : ZMod q) + 1) = 1 := by
      have hc : ((2 ^ (e.val + 1) * (2 * r.val + 1) : Nat) : ZMod q) = ((1 : Nat) : ZMod q) := by
        rw [ZMod.natCast_eq_natCast_iff', hr, Nat.mod_eq_of_lt (by omega)]
      simpa using hc
    have h2r : 2 * (r.val : ZMod q) + 1 = ((2 : ZMod q) ^ (e.val + 1))⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod
    have hr_z : (r.val : ZMod q) = z := by
      dsimp only [z]
      have : 2 * (r.val : ZMod q) = ((2 : ZMod q) ^ (e.val + 1))⁻¹ - 1 := by
        linear_combination h2r
      rw [← this, mul_comm (2 : ZMod q), mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
    have hval := congrArg ZMod.val hr_z
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt] at hval
    exact Fin.ext hval

/-- Active residue count modulo `q`: exactly `dq q` of the `q` classes in `Fin q` are active. -/
theorem card_active_mod_q {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    (Finset.univ.filter (fun r : Fin q => (branchExpQ q r.val).isSome)).card = dq q := by
  let f : {r : Fin q // (branchExpQ q r.val).isSome} → Fin (dq q) :=
    fun x => (branchExpQ q x.1.val).get x.2
  have hbij : Function.Bijective f := by
    constructor
    · intro x1 x2 h
      have h1 : branchExpQ q x1.1.val = some (f x1) := (Option.some_get x1.2).symm
      have h2 : branchExpQ q x2.1.val = some (f x1) := by
        rw [h]
        exact (Option.some_get x2.2).symm
      have hu := (existsUnique_mod_q_of_branchExpQ hq hq3 (f x1)).unique h1 h2
      exact Subtype.ext hu
    · intro e
      rcases (existsUnique_mod_q_of_branchExpQ hq hq3 e).exists with ⟨r, hr⟩
      have hsome : (branchExpQ q r.val).isSome := by simp [hr]
      refine ⟨⟨r, hsome⟩, ?_⟩
      dsimp only [f]
      have : some ((branchExpQ q r.val).get hsome) = some e := by
        rw [Option.some_get, hr]
      exact Option.some.inj this
  have hcard1 : (Finset.univ.filter (fun r : Fin q => (branchExpQ q r.val).isSome)).card =
      Fintype.card {r : Fin q // (branchExpQ q r.val).isSome} := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_of_bijective hbij, Fintype.card_fin]

/-- Dead-leaf count modulo `q`: exactly `q - dq q` classes in `Fin q` are dead leaves
(`1` zero-ancestor plus `(q - 1) - dq q` dead unit classes when `dq q < q - 1`). -/
theorem card_dead_mod_q {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    (Finset.univ.filter (fun r : Fin q => (branchExpQ q r.val).isNone)).card = q - dq q := by
  set s1 := Finset.univ.filter (fun r : Fin q => (branchExpQ q r.val).isSome)
  set s2 := Finset.univ.filter (fun r : Fin q => (branchExpQ q r.val).isNone)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    cases h : branchExpQ q r.val <;> simp_all
  have hunion : s1 ∪ s2 = Finset.univ := by
    ext r
    simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases branchExpQ q r.val <;> simp
  have htot : s1.card + s2.card = q := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hs1 : s1.card = dq q := card_active_mod_q hq hq3
  omega

/-- For `q = 7` (`d_7 = 3 < 6`), there are `4` dead-leaf classes mod `7` (`1` zero + `3` dead unit). -/
theorem q7_dead_leaves :
    (Finset.univ.filter (fun r : Fin 7 => (branchExpQ 7 r.val).isNone)).card = 4 := by
  rw [card_dead_mod_q (by decide) (by decide), dq_seven]

/-- For `q = 17` (`d_17 = 8 < 16`), there are `9` dead-leaf classes mod `17` (`1` zero + `8` dead unit). -/
theorem q17_dead_leaves :
    (Finset.univ.filter (fun r : Fin 17 => (branchExpQ 17 r.val).isNone)).card = 9 := by
  rw [card_dead_mod_q (by decide) (by decide), dq_seventeen]

/-- Branch target map for exponent `e`: maps `i ∈ [q^k]` to `(2^e (2i + 1) mod q^(k-1)) / q ∈ [q^(k-1)]`. -/
def tauQOfExp (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) (e : Nat) (i : Fin (q ^ (k - 1))) :
    Fin (q ^ (k - 2)) :=
  ⟨((2 ^ e * (2 * i.val + 1)) % q ^ (k - 1)) / q, by
    have hmul := q_pow_sub_two_mul_q (q := q) hk
    have hlt : (2 ^ e * (2 * i.val + 1)) % q ^ (k - 1) < q ^ (k - 1) :=
      Nat.mod_lt _ (Nat.pow_pos (by omega))
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr
      (by rw [Nat.mul_comm (q ^ (k - 2)) q, hmul]; exact hlt)⟩

/-- Active branch target map `tauQ`: uses `branchExpQ q i.val` when active, `0` on dead leaves. -/
def tauQ (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) (i : Fin (q ^ (k - 1))) : Fin (q ^ (k - 2)) :=
  match branchExpQ q i.val with
  | some e => tauQOfExp q k hq hk e.val i
  | none => ⟨0, Nat.pow_pos (by omega)⟩

theorem resQ_tauQOfExp {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 2 ≤ k)
    {e : Fin (dq q)} {i : Fin (q ^ (k - 1))} (hi : branchExpQ q i.val = some e) :
    resQ q (k - 1) (tauQOfExp q k hq3 hk e.val i) =
      (2 ^ e.val * (2 * i.val + 1)) % q ^ (k - 1) := by
  rw [branchExpQ_eq_some_iff hq hq3] at hi
  set x := 2 ^ e.val * (2 * i.val + 1)
  have h2x : (2 * x) % q = 1 := by
    have : 2 * x = 2 ^ (e.val + 1) * (2 * i.val + 1) := by
      simp only [x, pow_succ']
      ring
    rwa [this]
  have hx_mod : x % q = (q + 1) / 2 := by
    have hodd := prime_odd_of_three_le hq hq3
    have h2h := two_mul_halfMod hodd
    have h1 : (2 * (x % q)) % q = 1 := by
      rw [Nat.mul_mod 2 (x % q) q, Nat.mod_mod, ← Nat.mul_mod 2 x q]
      exact h2x
    have hlt : x % q < q := Nat.mod_lt x (by omega)
    by_cases hsmall : 2 * (x % q) < q
    · rw [Nat.mod_eq_of_lt hsmall] at h1
      omega
    · have hsub : (2 * (x % q)) % q = 2 * (x % q) - q := by
        have hlt2 : 2 * (x % q) - q < q := by omega
        have heq : 2 * (x % q) = (2 * (x % q) - q) + 1 * q := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
      rw [hsub] at h1
      omega
  have hdvd : q ∣ q ^ (k - 1) := by simpa using Nat.pow_dvd_pow q (by omega : 1 ≤ k - 1)
  have hxm_mod : (x % q ^ (k - 1)) % q = (q + 1) / 2 := by
    rw [Nat.mod_mod_of_dvd _ hdvd, hx_mod]
  unfold resQ tauQOfExp
  dsimp only
  have hdiv := Nat.div_add_mod (x % q ^ (k - 1)) q
  rw [hxm_mod] at hdiv
  exact hdiv

/-- Exact bijectivity of `tauQOfExp` on each active branch `{i | branchExpQ q i.val = some e}`. -/
theorem tauQOfExp_bijective {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 2 ≤ k)
    (e : Fin (dq q)) :
    Function.Bijective
      (fun x : {i : Fin (q ^ (k - 1)) // branchExpQ q i.val = some e} =>
        tauQOfExp q k hq3 hk e.val x.1) := by
  rcases (existsUnique_mod_q_of_branchExpQ hq hq3 e).exists with ⟨r_e, hr_e⟩
  have hiff : ∀ i : Fin (q ^ (k - 1)), branchExpQ q i.val = some e ↔ i.val % q = r_e.val := by
    intro i
    constructor
    · intro hi
      have hmod : branchExpQ q (i.val % q) = some e := by rw [branchExpQ_mod]; exact hi
      have hu := (existsUnique_mod_q_of_branchExpQ hq hq3 e).unique
        (y₁ := ⟨i.val % q, Nat.mod_lt _ (by omega)⟩) hmod hr_e
      exact congrArg Fin.val hu
    · intro hmod
      rw [← branchExpQ_mod, hmod]
      exact hr_e
  have hcard : Fintype.card {i : Fin (q ^ (k - 1)) // branchExpQ q i.val = some e} =
      Fintype.card (Fin (q ^ (k - 2))) := by
    let eqv : Fin (q ^ (k - 2)) ≃ {i : Fin (q ^ (k - 1)) // branchExpQ q i.val = some e} :=
      { toFun := fun a => ⟨⟨q * a.val + r_e.val, by
            have hmul := q_pow_sub_two_mul_q (q := q) hk
            have ha : a.val + 1 ≤ q ^ (k - 2) := a.isLt
            have h1 : q * (a.val + 1) ≤ q ^ (k - 1) := by
              rw [← hmul]
              exact Nat.mul_le_mul_left q ha
            have h2 : q * (a.val + 1) = q * a.val + q := by ring
            have hr := r_e.isLt
            omega⟩, (hiff _).mpr (by
              dsimp only
              rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt r_e.isLt])⟩
        invFun := fun x => ⟨x.1.val / q, by
            have hmul := q_pow_sub_two_mul_q (q := q) hk
            exact (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr
              (by rw [mul_comm, hmul]; exact x.1.isLt)⟩
        left_inv := fun a => Fin.ext (by
            dsimp only
            rw [Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt r_e.isLt, add_zero])
        right_inv := fun x => Subtype.ext (Fin.ext (by
            dsimp only
            have hm := (hiff x.1).mp x.2
            have hd := Nat.div_add_mod x.1.val q
            omega)) }
    exact (Fintype.card_congr eqv).symm
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro x1 x2 h
  wlog hle : x1.1.val ≤ x2.1.val generalizing x1 x2
  · exact (this h.symm (by omega)).symm
  have hres := congrArg (resQ q (k - 1)) h
  rw [resQ_tauQOfExp hq hq3 hk x1.2, resQ_tauQOfExp hq hq3 hk x2.2] at hres
  have hdvd : q ^ (k - 1) ∣
      2 ^ e.val * (2 * x2.1.val + 1) - 2 ^ e.val * (2 * x1.1.val + 1) := by
    have hle' : 2 ^ e.val * (2 * x1.1.val + 1) ≤ 2 ^ e.val * (2 * x2.1.val + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    exact (Nat.modEq_iff_dvd' hle').mp hres
  have hfac : 2 ^ e.val * (2 * x2.1.val + 1) - 2 ^ e.val * (2 * x1.1.val + 1) =
      2 ^ (e.val + 1) * (x2.1.val - x1.1.val) := by
    zify [hle, show 2 ^ e.val * (2 * x1.1.val + 1) ≤ 2 ^ e.val * (2 * x2.1.val + 1) from
      Nat.mul_le_mul_left _ (by omega)]
    rw [pow_succ']
    ring
  rw [hfac] at hdvd
  have hcop : Nat.Coprime (q ^ (k - 1)) (2 ^ (e.val + 1)) :=
    ((coprime_two_prime hq hq3).symm.pow_left (k - 1)).pow_right (e.val + 1)
  have hdvd_diff : q ^ (k - 1) ∣ x2.1.val - x1.1.val := hcop.dvd_of_dvd_mul_left hdvd
  have hzero : x2.1.val - x1.1.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff (by omega)
  exact Subtype.ext (Fin.ext (by omega))

lemma resQ_projQ {q m : Nat} (hq : 3 ≤ q) (hm : 2 ≤ m) (u : Fin (q ^ (m - 1))) :
    resQ q (m - 1) (projQ q m hq hm u) = resQ q m u % q ^ (m - 1) := by
  have hdecomp := liftQ_projQ_fiberIdxQ hq hm u
  have hrl := resQ_liftQ hq hm (projQ q m hq hm u) (fiberIdxQ q m hq hm u)
  rw [hdecomp] at hrl
  have hlt := resQ_lt hq (by omega : 1 ≤ m - 1) (projQ q m hq hm u)
  rw [hrl, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem projQ_tauQOfExp {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 3 ≤ k)
    {e : Fin (dq q)} {i : Fin (q ^ (k - 1))} (hi : branchExpQ q i.val = some e) :
    projQ q (k - 1) hq3 (by omega) (tauQOfExp q k hq3 (by omega) e.val i) =
      tauQOfExp q (k - 1) hq3 (by omega) e.val (projQ q k hq3 (by omega) i) := by
  have hi_proj : branchExpQ q (projQ q k hq3 (by omega) i).val = some e := by
    rw [branchExpQ_projQ hq3 hk i]
    exact hi
  apply resQ_injective (q := q) (k := k - 1 - 1) hq3
  have h1 := resQ_projQ hq3 (m := k - 1) (by omega) (tauQOfExp q k hq3 (by omega) e.val i)
  have h2 := resQ_tauQOfExp hq hq3 (k := k - 1) (by omega) hi_proj
  rw [h1, h2, resQ_tauQOfExp hq hq3 (by omega) hi]
  have hdvd : q ^ (k - 1 - 1) ∣ q ^ (k - 1) := Nat.pow_dvd_pow q (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  simp only [projQ]
  rw [show k - 1 - 1 = k - 2 by omega]
  rw [Nat.mul_mod (2 ^ e.val), Nat.add_mod (2 * i.val), Nat.mul_mod 2 i.val,
    Nat.mul_mod (2 ^ e.val) (2 * (i.val % q ^ (k - 2)) + 1),
    Nat.add_mod (2 * (i.val % q ^ (k - 2))), Nat.mul_mod 2 (i.val % q ^ (k - 2)),
    Nat.mod_mod]

theorem projQ_tauQ {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 3 ≤ k)
    (i : Fin (q ^ (k - 1))) :
    projQ q (k - 1) hq3 (by omega) (tauQ q k hq3 (by omega) i) =
      tauQ q (k - 1) hq3 (by omega) (projQ q k hq3 (by omega) i) := by
  unfold tauQ
  rw [branchExpQ_projQ hq3 hk i]
  cases hbr : branchExpQ q i.val with
  | none =>
    apply Fin.ext
    simp [projQ]
  | some e =>
    exact projQ_tauQOfExp hq hq3 hk hbr

/-- Full `Fin q` lift coverage for every active branch `tauQOfExp` (`k ≥ 3`). -/
theorem tauQOfExp_lift_coverage {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 3 ≤ k)
    {e : Fin (dq q)} {r : Fin (q ^ (k - 2))} (hr : branchExpQ q r.val = some e) (t : Fin q) :
    ∃ j : Fin q,
      tauQOfExp q k hq3 (by omega) e.val (liftQ q k hq3 (by omega) r j) =
        liftQ q (k - 1) hq3 (by omega) (tauQOfExp q (k - 1) hq3 (by omega) e.val r) t := by
  let f : Fin q → Fin q := fun j =>
    fiberIdxQ q (k - 1) hq3 (by omega)
      (tauQOfExp q k hq3 (by omega) e.val (liftQ q k hq3 (by omega) r j))
  have hf_eq : ∀ j : Fin q,
      tauQOfExp q k hq3 (by omega) e.val (liftQ q k hq3 (by omega) r j) =
        liftQ q (k - 1) hq3 (by omega) (tauQOfExp q (k - 1) hq3 (by omega) e.val r) (f j) := by
    intro j
    have hbr : branchExpQ q (liftQ q k hq3 (by omega) r j).val = some e := by
      rw [branchExpQ_liftQ hq3 hk r j]; exact hr
    have hproj := projQ_tauQOfExp hq hq3 hk hbr
    rw [projQ_liftQ] at hproj
    have hdecomp := liftQ_projQ_fiberIdxQ hq3 (k := k - 1) (by omega)
      (tauQOfExp q k hq3 (by omega) e.val (liftQ q k hq3 (by omega) r j))
    rw [hproj] at hdecomp
    exact hdecomp.symm
  have hf_inj : Function.Injective f := by
    intro j1 j2 h
    have htau : tauQOfExp q k hq3 (by omega) e.val (liftQ q k hq3 (by omega) r j1) =
        tauQOfExp q k hq3 (by omega) e.val (liftQ q k hq3 (by omega) r j2) := by
      rw [hf_eq j1, hf_eq j2, h]
    have hbr1 : branchExpQ q (liftQ q k hq3 (by omega) r j1).val = some e := by
      rw [branchExpQ_liftQ hq3 hk r j1]; exact hr
    have hbr2 : branchExpQ q (liftQ q k hq3 (by omega) r j2).val = some e := by
      rw [branchExpQ_liftQ hq3 hk r j2]; exact hr
    have hsub := (tauQOfExp_bijective hq hq3 (by omega) e).1
      (a₁ := ⟨liftQ q k hq3 (by omega) r j1, hbr1⟩)
      (a₂ := ⟨liftQ q k hq3 (by omega) r j2, hbr2⟩) htau
    have hlift : liftQ q k hq3 (by omega) r j1 = liftQ q k hq3 (by omega) r j2 :=
      congrArg Subtype.val hsub
    have := congrArg (fiberIdxQ q k hq3 (by omega)) hlift
    simpa [fiberIdxQ_liftQ] using this
  rcases (Finite.injective_iff_bijective.mp hf_inj).2 t with ⟨j, hj⟩
  exact ⟨j, by rw [hf_eq j, hj]⟩

/-! ## 4. Generalized KL operators `G_KL_q`, `F_KL_q`, `fiberMin_q`, `fiberOsc_q`, and `T5b` -/

/-- Scaling exponent `α_q = log_2 q = log q / log 2`. -/
def alphaQ (q : Nat) : ℝ :=
  Real.log (q : ℝ) / Real.log 2

lemma alphaQ_gt_two {q : Nat} (hq5 : 5 ≤ q) : (2 : ℝ) < alphaQ q := by
  unfold alphaQ
  rw [lt_div_iff₀ log_two_pos]
  have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  rw [h4]
  exact Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 4 < q))

lemma two_rpow_alphaQ {q : Nat} (hq : 3 ≤ q) : (2 : ℝ) ^ alphaQ q = (q : ℝ) := by
  unfold alphaQ
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [mul_div_cancel₀ _ (ne_of_gt log_two_pos)]
  exact Real.exp_log (by positivity)

lemma finQNonempty {q : Nat} (hq : 3 ≤ q) : (Finset.univ : Finset (Fin q)).Nonempty :=
  ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- Fiber minimum `min_{j : Fin q} c (liftQ r j)`. -/
def fiberMin_q (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) (c : Fin (q ^ (k - 1)) → ℝ)
    (r : Fin (q ^ (k - 2))) : ℝ :=
  Finset.univ.inf' (finQNonempty hq) (fun j : Fin q => c (liftQ q k hq hk r j))

lemma fiberMin_q_le {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (c : Fin (q ^ (k - 1)) → ℝ)
    (r : Fin (q ^ (k - 2))) (j : Fin q) :
    fiberMin_q q k hq hk c r ≤ c (liftQ q k hq hk r j) :=
  Finset.inf'_le (fun j : Fin q => c (liftQ q k hq hk r j)) (Finset.mem_univ j)

lemma le_fiberMin_q {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (c : Fin (q ^ (k - 1)) → ℝ)
    (r : Fin (q ^ (k - 2))) {x : ℝ} (h : ∀ j : Fin q, x ≤ c (liftQ q k hq hk r j)) :
    x ≤ fiberMin_q q k hq hk c r :=
  Finset.le_inf' (finQNonempty hq) _ (fun j _ => h j)

lemma exists_fiberMin_q_eq {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (c : Fin (q ^ (k - 1)) → ℝ)
    (r : Fin (q ^ (k - 2))) :
    ∃ j : Fin q, fiberMin_q q k hq hk c r = c (liftQ q k hq hk r j) := by
  rcases Finset.exists_mem_eq_inf' (finQNonempty hq)
      (fun j : Fin q => c (liftQ q k hq hk r j)) with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

lemma fiberMin_q_mono {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) {c1 c2 : Fin (q ^ (k - 1)) → ℝ}
    (hle : ∀ i, c1 i ≤ c2 i) (r : Fin (q ^ (k - 2))) :
    fiberMin_q q k hq hk c1 r ≤ fiberMin_q q k hq hk c2 r :=
  le_fiberMin_q hq hk c2 r (fun j => (fiberMin_q_le hq hk c1 r j).trans (hle _))

lemma fiberMin_q_nonneg {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) {c : Fin (q ^ (k - 1)) → ℝ}
    (hc : ∀ i, 0 ≤ c i) (r : Fin (q ^ (k - 2))) :
    0 ≤ fiberMin_q q k hq hk c r :=
  le_fiberMin_q hq hk c r (fun _ => hc _)

lemma fiberMin_q_pos {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) {c : Fin (q ^ (k - 1)) → ℝ}
    (hc : ∀ i, 0 < c i) (r : Fin (q ^ (k - 2))) :
    0 < fiberMin_q q k hq hk c r := by
  rcases exists_fiberMin_q_eq hq hk c r with ⟨j, hj⟩
  rw [hj]
  exact hc _

lemma fiberMin_q_smul_nonneg {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) {a : ℝ} (ha : 0 ≤ a)
    (c : Fin (q ^ (k - 1)) → ℝ) (r : Fin (q ^ (k - 2))) :
    fiberMin_q q k hq hk (fun i => a * c i) r = a * fiberMin_q q k hq hk c r := by
  apply le_antisymm
  · rcases exists_fiberMin_q_eq hq hk c r with ⟨j, hj⟩
    rw [hj]
    exact fiberMin_q_le hq hk (fun i => a * c i) r j
  · refine le_fiberMin_q hq hk (fun i => a * c i) r fun j => ?_
    exact mul_le_mul_of_nonneg_left (fiberMin_q_le hq hk c r j) ha

lemma fiberMin_q_lift_const {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (c : Fin (q ^ (k - 1)) → ℝ)
    (r : Fin (q ^ (k - 1))) :
    fiberMin_q q (k + 1) hq (by omega) (fun i => c (projQ q (k + 1) hq (by omega) i)) r = c r := by
  apply le_antisymm
  · have h := fiberMin_q_le hq (k := k + 1) (by omega)
      (fun i => c (projQ q (k + 1) hq (by omega) i)) r ⟨0, by omega⟩
    simpa [projQ_liftQ] using h
  · refine le_fiberMin_q hq (k := k + 1) (by omega)
      (fun i => c (projQ q (k + 1) hq (by omega) i)) r fun j => ?_
    simp [projQ_liftQ]

/-- Fiber oscillation `osc_{q,k}(c; r) = (1/q) ∑_{j : Fin q} c(liftQ r j) - fiberMin_q c r`. -/
def fiberOsc_q (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) (c : Fin (q ^ (k - 1)) → ℝ)
    (r : Fin (q ^ (k - 2))) : ℝ :=
  (1 / (q : ℝ)) * (∑ j : Fin q, c (liftQ q k hq hk r j)) - fiberMin_q q k hq hk c r

theorem fiberOsc_q_nonneg {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (c : Fin (q ^ (k - 1)) → ℝ)
    (r : Fin (q ^ (k - 2))) : 0 ≤ fiberOsc_q q k hq hk c r := by
  unfold fiberOsc_q
  have hsum : (q : ℝ) * fiberMin_q q k hq hk c r ≤ ∑ j : Fin q, c (liftQ q k hq hk r j) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q)))
      (fun j _ => fiberMin_q_le hq hk c r j)
    simpa using h
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hdiv : fiberMin_q q k hq hk c r ≤
      (1 / (q : ℝ)) * ∑ j : Fin q, c (liftQ q k hq hk r j) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hqpos]
    linarith
  linarith

lemma fiberConst_of_fiberOsc_q_eq_zero {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k)
    (c : Fin (q ^ (k - 1)) → ℝ) (r : Fin (q ^ (k - 2)))
    (hosc : fiberOsc_q q k hq hk c r = 0) :
    ∀ j : Fin q, c (liftQ q k hq hk r j) = fiberMin_q q k hq hk c r := by
  unfold fiberOsc_q at hosc
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hsum_eq : ∑ j : Fin q, (c (liftQ q k hq hk r j) - fiberMin_q q k hq hk c r) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : ∑ j : Fin q, c (liftQ q k hq hk r j) = (q : ℝ) * fiberMin_q q k hq hk c r := by
      have h1 : (1 / (q : ℝ)) * ∑ j : Fin q, c (liftQ q k hq hk r j) = fiberMin_q q k hq hk c r := by
        linarith
      have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
      field_simp [hqne] at h1
      linarith
    linarith
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin q)),
      0 ≤ c (liftQ q k hq hk r j) - fiberMin_q q k hq hk c r :=
    fun j _ => sub_nonneg.mpr (fiberMin_q_le hq hk c r j)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hsum_eq
  intro j
  linarith [hsum_eq j (Finset.mem_univ j)]

/-- Branch forcing term `f_{q,k,λ}(c)(i)`: `λ^(α_q - (e+1)) * fiberMin_q c (tauQ i)` when active,
and `0` on dead leaves. -/
def f_KL_q (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) (lam : ℝ) (c : Fin (q ^ (k - 1)) → ℝ)
    (i : Fin (q ^ (k - 1))) : ℝ :=
  match branchExpQ q i.val with
  | some e => lam ^ (alphaQ q - ((e.val : ℝ) + 1)) *
      fiberMin_q q k hq hk c (tauQOfExp q k hq hk e.val i)
  | none => 0

lemma f_KL_q_nonneg {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    {c : Fin (q ^ (k - 1)) → ℝ} (hc : ∀ i, 0 ≤ c i) (i : Fin (q ^ (k - 1))) :
    0 ≤ f_KL_q q k hq hk lam c i := by
  unfold f_KL_q
  cases branchExpQ q i.val with
  | none => exact le_refl 0
  | some e => exact mul_nonneg (Real.rpow_nonneg hlam _) (fiberMin_q_nonneg hq hk hc _)

lemma f_KL_q_mono {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    {c1 c2 : Fin (q ^ (k - 1)) → ℝ} (hle : ∀ i, c1 i ≤ c2 i) (i : Fin (q ^ (k - 1))) :
    f_KL_q q k hq hk lam c1 i ≤ f_KL_q q k hq hk lam c2 i := by
  unfold f_KL_q
  cases branchExpQ q i.val with
  | none => exact le_refl 0
  | some e =>
    exact mul_le_mul_of_nonneg_left (fiberMin_q_mono hq hk hle _) (Real.rpow_nonneg hlam _)

lemma f_KL_q_smul_nonneg {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (lam : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (c : Fin (q ^ (k - 1)) → ℝ) (i : Fin (q ^ (k - 1))) :
    f_KL_q q k hq hk lam (fun j => a * c j) i = a * f_KL_q q k hq hk lam c i := by
  unfold f_KL_q
  cases branchExpQ q i.val with
  | none => ring
  | some e =>
    dsimp only
    rw [fiberMin_q_smul_nonneg hq hk ha]
    ring

/-- Nonlinear generalized Krasikov–Lagarias operator
`(G_KL_q q k lam c)(i) = (lam ^ dq q)⁻¹ * c (shiftQ i) + f_KL_q q k lam c i`. -/
def G_KL_q (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) (lam : ℝ) (c : Fin (q ^ (k - 1)) → ℝ)
    (i : Fin (q ^ (k - 1))) : ℝ :=
  (lam ^ dq q)⁻¹ * c (shiftQ q k hq hk i) + f_KL_q q k hq hk lam c i

lemma G_KL_q_smul_nonneg {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (lam : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (c : Fin (q ^ (k - 1)) → ℝ) (i : Fin (q ^ (k - 1))) :
    G_KL_q q k hq hk lam (fun j => a * c j) i = a * G_KL_q q k hq hk lam c i := by
  unfold G_KL_q
  rw [f_KL_q_smul_nonneg hq hk lam ha]
  ring

/-- Exact linear spine inverse `(I - r S)⁻¹ v` along the single `shiftQ` cycle on `[q^k]`. -/
def spineInv_q (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) (r : ℝ) (v : Fin (q ^ (k - 1)) → ℝ)
    (i : Fin (q ^ (k - 1))) : ℝ :=
  (1 - r ^ (q ^ (k - 1)))⁻¹ *
    ∑ t : Fin (q ^ (k - 1)), r ^ t.val * v ((shiftQ q k hq hk)^[t.val] i)

/-- Spine-folded nonlinear generalized KL operator `F_KL_q = (I - λ^(-d_q) S)⁻¹ ∘ f_KL_q`. -/
def F_KL_q (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) (lam : ℝ) (c : Fin (q ^ (k - 1)) → ℝ)
    (i : Fin (q ^ (k - 1))) : ℝ :=
  spineInv_q q k hq hk (lam ^ dq q)⁻¹ (f_KL_q q k hq hk lam c) i

/-- Feasibility of the generalized prime `q` Krasikov–Lagarias system at level `k`. -/
def IsFeasible_q (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) (lam : ℝ)
    (c : Fin (q ^ (k - 1)) → ℝ) : Prop :=
  (∀ i, 1 ≤ c i) ∧ (∀ i, c i ≤ G_KL_q q k hq hk lam c i)

/-- Set of feasible parameters `λ ∈ [1, 2]` at level `k` for prime `q`. -/
def feasibleSet_q (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) : Set ℝ :=
  {lam | 1 ≤ lam ∧ lam ≤ 2 ∧ ∃ c, IsFeasible_q q k hq hk lam c}

/-- Critical generalized Krasikov–Lagarias exponent `λ_k(q) = sup feasibleSet_q q k`. -/
def lambdaK_q (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) : ℝ :=
  sSup (feasibleSet_q q k hq hk)

/-! ### Sum identities and generalized `T5b` (`fiberOsc_q_identity`) -/

lemma sum_filter_tauQOfExp {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 2 ≤ k)
    (e : Fin (dq q)) (g : Fin (q ^ (k - 2)) → ℝ) :
    ∑ i : Fin (q ^ (k - 1)),
        (if branchExpQ q i.val = some e then g (tauQOfExp q k hq3 hk e.val i) else 0) =
      ∑ r : Fin (q ^ (k - 2)), g r := by
  rw [← Finset.sum_filter]
  have hsub :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (q ^ (k - 1)) => branchExpQ q i.val = some e),
          g (tauQOfExp q k hq3 hk e.val i) =
        ∑ x : {i : Fin (q ^ (k - 1)) // branchExpQ q i.val = some e},
          g (tauQOfExp q k hq3 hk e.val x.1) :=
    Finset.sum_subtype _ (p := fun i : Fin (q ^ (k - 1)) => branchExpQ q i.val = some e)
      (fun _ => by simp) (fun i => g (tauQOfExp q k hq3 hk e.val i))
  rw [hsub]
  exact Fintype.sum_bijective _ (tauQOfExp_bijective hq hq3 hk e) _ _ (fun _ => rfl)

lemma geom_branch_sum {q : Nat} (_hq : Nat.Prime q) (_hq3 : 3 ≤ q) {lam : ℝ} (hlam : 1 < lam) :
    ∑ e : Fin (dq q), lam ^ (alphaQ q - ((e.val : ℝ) + 1)) =
      lam ^ alphaQ q * (1 - (lam ^ dq q)⁻¹) / (lam - 1) := by
  have hlam_pos : 0 < lam := by linarith
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hlam1_ne : lam - 1 ≠ 0 := by linarith
  have hterm : ∀ e : Fin (dq q),
      lam ^ (alphaQ q - ((e.val : ℝ) + 1)) =
        lam ^ alphaQ q * (lam⁻¹ * (lam⁻¹) ^ e.val) := by
    intro e
    rw [Real.rpow_sub hlam_pos, Real.rpow_add hlam_pos, Real.rpow_natCast, Real.rpow_one, inv_pow]
    field_simp [hlam_ne]
  simp_rw [hterm, ← Finset.mul_sum]
  have hgeom : (1 - lam⁻¹) * ∑ e : Fin (dq q), (lam⁻¹) ^ e.val = 1 - (lam ^ dq q)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun t => (lam⁻¹) ^ t) (dq q)]
    rw [Finset.mul_sum]
    have hdiff : ∑ t ∈ Finset.range (dq q), (1 - lam⁻¹) * (lam⁻¹) ^ t =
        ∑ t ∈ Finset.range (dq q), ((lam⁻¹) ^ t - (lam⁻¹) ^ (t + 1)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_succ']
      ring
    rw [hdiff, sum_range_sub_shift (fun t => (lam⁻¹) ^ t) (dq q), pow_zero, inv_pow]
  have hgeom' : lam⁻¹ * ∑ e : Fin (dq q), (lam⁻¹) ^ e.val = (1 - (lam ^ dq q)⁻¹) / (lam - 1) := by
    rw [eq_div_iff hlam1_ne]
    have hmul : lam⁻¹ * (lam - 1) = 1 - lam⁻¹ := by field_simp [hlam_ne]
    calc lam⁻¹ * (∑ e : Fin (dq q), (lam⁻¹) ^ e.val) * (lam - 1)
        = (lam⁻¹ * (lam - 1)) * ∑ e : Fin (dq q), (lam⁻¹) ^ e.val := by ring
      _ = (1 - lam⁻¹) * ∑ e : Fin (dq q), (lam⁻¹) ^ e.val := by rw [hmul]
      _ = 1 - (lam ^ dq q)⁻¹ := hgeom
  rw [hgeom']
  ring

theorem sum_f_KL_q {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 2 ≤ k) (lam : ℝ)
    (c : Fin (q ^ (k - 1)) → ℝ) :
    ∑ i : Fin (q ^ (k - 1)), f_KL_q q k hq3 hk lam c i =
      (∑ e : Fin (dq q), lam ^ (alphaQ q - ((e.val : ℝ) + 1))) *
        ∑ r : Fin (q ^ (k - 2)), fiberMin_q q k hq3 hk c r := by
  have hsplit : ∀ i : Fin (q ^ (k - 1)),
      f_KL_q q k hq3 hk lam c i =
        ∑ e : Fin (dq q),
          if branchExpQ q i.val = some e then
            lam ^ (alphaQ q - ((e.val : ℝ) + 1)) *
              fiberMin_q q k hq3 hk c (tauQOfExp q k hq3 hk e.val i)
          else 0 := by
    intro i
    unfold f_KL_q
    cases hbr : branchExpQ q i.val with
    | none => simp
    | some e0 =>
      rw [Finset.sum_eq_single e0]
      · simp
      · intro e _ hne
        simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ e0)).elim
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  have hinner : ∀ e : Fin (dq q),
      ∑ i : Fin (q ^ (k - 1)),
          (if branchExpQ q i.val = some e then
            lam ^ (alphaQ q - ((e.val : ℝ) + 1)) *
              fiberMin_q q k hq3 hk c (tauQOfExp q k hq3 hk e.val i)
          else 0) =
        lam ^ (alphaQ q - ((e.val : ℝ) + 1)) *
          ∑ r : Fin (q ^ (k - 2)), fiberMin_q q k hq3 hk c r := by
    intro e
    rw [sum_filter_tauQOfExp hq hq3 hk e
      (fun r => lam ^ (alphaQ q - ((e.val : ℝ) + 1)) * fiberMin_q q k hq3 hk c r),
      ← Finset.mul_sum]
  simp_rw [hinner, ← Finset.sum_mul]

theorem sum_G_KL_q_eq_sum {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) (lam : ℝ)
    (c : Fin (q ^ (k - 1)) → ℝ) :
    ∑ i : Fin (q ^ (k - 1)), G_KL_q q k (by omega) hk lam c i =
      (lam ^ dq q)⁻¹ * (∑ i : Fin (q ^ (k - 1)), c i) +
        (∑ e : Fin (dq q), lam ^ (alphaQ q - ((e.val : ℝ) + 1))) *
          ∑ r : Fin (q ^ (k - 2)), fiberMin_q q k (by omega) hk c r := by
  unfold G_KL_q
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Fintype.sum_bijective _ (shiftQ_bijective hq hq5 hW hk) _ _ (fun _ => rfl),
    sum_f_KL_q hq (by omega) hk lam c]

theorem sum_fiberQ_eq {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (c : Fin (q ^ (k - 1)) → ℝ) :
    ∑ r : Fin (q ^ (k - 2)), ∑ j : Fin q, c (liftQ q k hq hk r j) =
      ∑ i : Fin (q ^ (k - 1)), c i := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (fiberEquivQ q k hq hk) _ _ (fun _ => rfl)

theorem sum_fiberOsc_q_eq {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (c : Fin (q ^ (k - 1)) → ℝ) :
    ∑ r : Fin (q ^ (k - 2)), fiberOsc_q q k hq hk c r =
      (1 / (q : ℝ)) * (∑ i : Fin (q ^ (k - 1)), c i) -
        ∑ r : Fin (q ^ (k - 2)), fiberMin_q q k hq hk c r := by
  unfold fiberOsc_q
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fiberQ_eq hq hk c]

/-- Key sum inequality: for any `λ > 1` and `c > 0` with `c ≤ G_KL_q lam c`,
`phiBalance q lam ≤ 1 - (∑ fiberOsc_q) / ((1/q) ∑ c)`. -/
theorem phiBalance_le_one_sub_fiberOsc_q {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    {lam : ℝ} (hlam : 1 < lam) {c : Fin (q ^ (k - 1)) → ℝ}
    (hc_pos : ∀ i, 0 < c i) (hc : ∀ i, c i ≤ G_KL_q q k (by omega) hk lam c i) :
    phiBalance (q : ℝ) lam ≤
      1 - (∑ r : Fin (q ^ (k - 2)), fiberOsc_q q k (by omega) hk c r) /
        ((1 / (q : ℝ)) * ∑ i : Fin (q ^ (k - 1)), c i) := by
  set S := ∑ i : Fin (q ^ (k - 1)), c i
  set M := ∑ r : Fin (q ^ (k - 2)), fiberMin_q q k (by omega) hk c r
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => hc_pos i)
    ⟨⟨0, Nat.pow_pos hq.pos⟩, Finset.mem_univ _⟩
  have hsum_le : S ≤ (lam ^ dq q)⁻¹ * S +
      (lam ^ alphaQ q * (1 - (lam ^ dq q)⁻¹) / (lam - 1)) * M := by
    have h1 : S ≤ ∑ i : Fin (q ^ (k - 1)), G_KL_q q k (by omega) hk lam c i :=
      Finset.sum_le_sum (fun i _ => hc i)
    rw [sum_G_KL_q_eq_sum hq hq5 hW hk lam c, geom_branch_sum hq (by omega) hlam] at h1
    exact h1
  have h1md_pos : 0 < 1 - (lam ^ dq q)⁻¹ := by
    have hgt : 1 < lam ^ dq q := one_lt_pow₀ hlam (ne_of_gt (dq_pos hq (by omega)))
    have hinv : (lam ^ dq q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    linarith
  have hlam1_pos : 0 < lam - 1 := by linarith
  have hrpow_pos : 0 < lam ^ alphaQ q := Real.rpow_pos_of_pos (by linarith) _
  have hrel : (1 - (lam ^ dq q)⁻¹) * S ≤
      (1 - (lam ^ dq q)⁻¹) * (lam ^ alphaQ q / (lam - 1) * M) := by
    have hr : lam ^ alphaQ q * (1 - (lam ^ dq q)⁻¹) / (lam - 1) * M =
        (1 - (lam ^ dq q)⁻¹) * (lam ^ alphaQ q / (lam - 1) * M) := by ring
    linarith
  have hSM : S ≤ lam ^ alphaQ q / (lam - 1) * M := le_of_mul_le_mul_left hrel h1md_pos
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hphi_le : phiBalance (q : ℝ) lam ≤ M / ((1 / (q : ℝ)) * S) := by
    unfold phiBalance
    change (q : ℝ) * (lam - 1) / lam ^ alphaQ q ≤ M / ((1 / (q : ℝ)) * S)
    rw [div_le_div_iff₀ hrpow_pos (by positivity)]
    have h1 : (lam - 1) * S ≤ lam ^ alphaQ q * M := by
      have := mul_le_mul_of_nonneg_left hSM (le_of_lt hlam1_pos)
      rwa [show (lam - 1) * (lam ^ alphaQ q / (lam - 1) * M) = lam ^ alphaQ q * M by
        field_simp [ne_of_gt hlam1_pos]] at this
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    have hlhs : (q : ℝ) * (lam - 1) * ((1 / (q : ℝ)) * S) = (lam - 1) * S := by
      field_simp [hqne]
    rw [hlhs]
    linarith
  rw [sum_fiberOsc_q_eq (by omega) hk c]
  have hden_ne : (1 / (q : ℝ)) * S ≠ 0 := by positivity
  have hsimp : 1 - ((1 / (q : ℝ)) * S - M) / ((1 / (q : ℝ)) * S) = M / ((1 / (q : ℝ)) * S) := by
    field_simp [hden_ne]
    ring
  rw [hsimp]
  exact hphi_le

/-- **Generalized `T5b` (`fiberOsc_q_identity`)**: For every non-Wieferich prime `q ≥ 5`, `k ≥ 2`,
`λ > 1`, and strictly positive fixed point `c = G_KL_q lam c`, the normalized total fiber
oscillation equals `1 - phiBalance q lam` identically. -/
theorem fiberOsc_q_identity {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    {lam : ℝ} (hlam : 1 < lam) {c : Fin (q ^ (k - 1)) → ℝ}
    (hc_pos : ∀ i, 0 < c i) (hc : ∀ i, c i = G_KL_q q k (by omega) hk lam c i) :
    (∑ r : Fin (q ^ (k - 2)), fiberOsc_q q k (by omega) hk c r) /
        ((1 / (q : ℝ)) * ∑ i : Fin (q ^ (k - 1)), c i) =
      1 - phiBalance (q : ℝ) lam := by
  set S := ∑ i : Fin (q ^ (k - 1)), c i
  set M := ∑ r : Fin (q ^ (k - 2)), fiberMin_q q k (by omega) hk c r
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => hc_pos i)
    ⟨⟨0, Nat.pow_pos hq.pos⟩, Finset.mem_univ _⟩
  have hsum_eq : S = (lam ^ dq q)⁻¹ * S +
      (lam ^ alphaQ q * (1 - (lam ^ dq q)⁻¹) / (lam - 1)) * M := by
    have h1 : S = ∑ i : Fin (q ^ (k - 1)), G_KL_q q k (by omega) hk lam c i :=
      Finset.sum_congr rfl (fun i _ => hc i)
    rw [sum_G_KL_q_eq_sum hq hq5 hW hk lam c, geom_branch_sum hq (by omega) hlam] at h1
    exact h1
  have h1md_pos : 0 < 1 - (lam ^ dq q)⁻¹ := by
    have hgt : 1 < lam ^ dq q := one_lt_pow₀ hlam (ne_of_gt (dq_pos hq (by omega)))
    have hinv : (lam ^ dq q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    linarith
  have hlam1_ne : lam - 1 ≠ 0 := by linarith
  have hrpow_ne : lam ^ alphaQ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)
  have hrel : (1 - (lam ^ dq q)⁻¹) * S =
      (1 - (lam ^ dq q)⁻¹) * (lam ^ alphaQ q / (lam - 1) * M) := by
    have hr : lam ^ alphaQ q * (1 - (lam ^ dq q)⁻¹) / (lam - 1) * M =
        (1 - (lam ^ dq q)⁻¹) * (lam ^ alphaQ q / (lam - 1) * M) := by ring
    linarith
  have hSM : S = lam ^ alphaQ q / (lam - 1) * M :=
    mul_left_cancel₀ (ne_of_gt h1md_pos) hrel
  have hM_eq : M = (lam - 1) / lam ^ alphaQ q * S := by
    rw [hSM]
    field_simp [hlam1_ne, hrpow_ne]
  rw [sum_fiberOsc_q_eq (by omega) hk c]
  change ((1 / (q : ℝ)) * S - M) / ((1 / (q : ℝ)) * S) = 1 - phiBalance (q : ℝ) lam
  rw [hM_eq]
  unfold phiBalance
  change ((1 / (q : ℝ)) * S - (lam - 1) / lam ^ alphaQ q * S) / ((1 / (q : ℝ)) * S) =
    1 - (q : ℝ) * (lam - 1) / lam ^ alphaQ q
  have hqne : (q : ℝ) ≠ 0 := by positivity
  have hSne : S ≠ 0 := ne_of_gt hS_pos
  field_simp [hqne, hSne, hrpow_ne]

/-! ## 5. Spine-folded inverse, base witness, compactness (`T1`), strict ceiling (`T2`),
exact equality & uniqueness (`T3`), and strict monotonicity (`T4`) -/

lemma inv_dq_mem_Ioo {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) {lam : ℝ} (hlam : 1 < lam) :
    0 < (lam ^ dq q)⁻¹ ∧ (lam ^ dq q)⁻¹ < 1 := by
  have hgt : 1 < lam ^ dq q := one_lt_pow₀ hlam (ne_of_gt (dq_pos hq hq3))
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hgt⟩

theorem spineInv_q_shift_identity {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) {r : ℝ}
    (hr : 1 - r ^ (q ^ (k - 1)) ≠ 0) (v : Fin (q ^ (k - 1)) → ℝ) (i : Fin (q ^ (k - 1))) :
    spineInv_q q k (by omega) hk r v i - r * spineInv_q q k (by omega) hk r v (shiftQ q k (by omega) hk i) = v i := by
  unfold spineInv_q
  have hmul :
      ∑ t : Fin (q ^ (k - 1)), r ^ t.val * v ((shiftQ q k (by omega) hk)^[t.val] i) -
        r * ∑ t : Fin (q ^ (k - 1)), r ^ t.val * v ((shiftQ q k (by omega) hk)^[t.val] (shiftQ q k (by omega) hk i)) =
      (1 - r ^ (q ^ (k - 1))) * v i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm :
        (∑ t : Fin (q ^ (k - 1)),
            (r ^ t.val * v ((shiftQ q k (by omega) hk)^[t.val] i) -
              r * (r ^ t.val * v ((shiftQ q k (by omega) hk)^[t.val] (shiftQ q k (by omega) hk i))))) =
          ∑ t ∈ Finset.range (q ^ (k - 1)),
            (r ^ t * v ((shiftQ q k (by omega) hk)^[t] i) - r ^ (t + 1) * v ((shiftQ q k (by omega) hk)^[t + 1] i)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Function.iterate_succ_apply (shiftQ q k (by omega) hk) t.val i, Nat.succ_eq_add_one, pow_succ']
      ring
    rw [hterm, sum_range_sub_shift (fun t => r ^ t * v ((shiftQ q k (by omega) hk)^[t] i)) (q ^ (k - 1))]
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]
    rw [shiftQ_iter_period hq hq5 hW hk i]
    ring
  calc (1 - r ^ (q ^ (k - 1)))⁻¹ *
          ∑ t : Fin (q ^ (k - 1)), r ^ t.val * v ((shiftQ q k (by omega) hk)^[t.val] i) -
        r * ((1 - r ^ (q ^ (k - 1)))⁻¹ *
          ∑ t : Fin (q ^ (k - 1)), r ^ t.val * v ((shiftQ q k (by omega) hk)^[t.val] (shiftQ q k (by omega) hk i)))
      = (1 - r ^ (q ^ (k - 1)))⁻¹ *
          (∑ t : Fin (q ^ (k - 1)), r ^ t.val * v ((shiftQ q k (by omega) hk)^[t.val] i) -
          r * ∑ t : Fin (q ^ (k - 1)),
            r ^ t.val * v ((shiftQ q k (by omega) hk)^[t.val] (shiftQ q k (by omega) hk i))) := by ring
    _ = (1 - r ^ (q ^ (k - 1)))⁻¹ * ((1 - r ^ (q ^ (k - 1))) * v i) := by rw [hmul]
    _ = v i := inv_mul_cancel_left₀ hr (v i)

theorem spineInv_q_self_sub_shift {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) {r : ℝ}
    (hr : 1 - r ^ (q ^ (k - 1)) ≠ 0) (c : Fin (q ^ (k - 1)) → ℝ) (i : Fin (q ^ (k - 1))) :
    spineInv_q q k (by omega) hk r (fun j => c j - r * c (shiftQ q k (by omega) hk j)) i = c i := by
  unfold spineInv_q
  dsimp only
  have hsum :
      ∑ t : Fin (q ^ (k - 1)),
        r ^ t.val * (c ((shiftQ q k (by omega) hk)^[t.val] i) -
          r * c (shiftQ q k (by omega) hk ((shiftQ q k (by omega) hk)^[t.val] i))) =
      (1 - r ^ (q ^ (k - 1))) * c i := by
    have hterm :
        (∑ t : Fin (q ^ (k - 1)),
          r ^ t.val * (c ((shiftQ q k (by omega) hk)^[t.val] i) -
            r * c (shiftQ q k (by omega) hk ((shiftQ q k (by omega) hk)^[t.val] i)))) =
          ∑ t ∈ Finset.range (q ^ (k - 1)),
            (r ^ t * c ((shiftQ q k (by omega) hk)^[t] i) - r ^ (t + 1) * c ((shiftQ q k (by omega) hk)^[t + 1] i)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Function.iterate_succ_apply' (shiftQ q k (by omega) hk) t.val i, Nat.succ_eq_add_one, pow_succ']
      ring
    rw [hterm, sum_range_sub_shift (fun t => r ^ t * c ((shiftQ q k (by omega) hk)^[t] i)) (q ^ (k - 1))]
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]
    rw [shiftQ_iter_period hq hq5 hW hk i]
    ring
  rw [hsum, inv_mul_cancel_left₀ hr (c i)]

lemma spineInv_q_sub {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (r : ℝ)
    (v w : Fin (q ^ (k - 1)) → ℝ) (i : Fin (q ^ (k - 1))) :
    spineInv_q q k hq hk r (fun j => v j - w j) i =
      spineInv_q q k hq hk r v i - spineInv_q q k hq hk r w i := by
  unfold spineInv_q
  have h : (∑ t : Fin (q ^ (k - 1)),
        r ^ t.val * (v ((shiftQ q k hq hk)^[t.val] i) - w ((shiftQ q k hq hk)^[t.val] i))) =
      (∑ t : Fin (q ^ (k - 1)), r ^ t.val * v ((shiftQ q k hq hk)^[t.val] i)) -
      (∑ t : Fin (q ^ (k - 1)), r ^ t.val * w ((shiftQ q k hq hk)^[t.val] i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [h]; ring

lemma spineInv_q_mono {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {v w : Fin (q ^ (k - 1)) → ℝ} (hle : ∀ j, v j ≤ w j) (i : Fin (q ^ (k - 1))) :
    spineInv_q q k hq hk r v i ≤ spineInv_q q k hq hk r w i := by
  unfold spineInv_q
  have hden : 0 < 1 - r ^ (q ^ (k - 1)) :=
    one_sub_pow_pos_of_mem_Ico hr0 hr1 (Nat.pow_pos (by omega))
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hden))
  refine Finset.sum_le_sum fun t _ => ?_
  exact mul_le_mul_of_nonneg_left (hle _) (pow_nonneg hr0 _)

lemma spineInv_q_nonneg {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {v : Fin (q ^ (k - 1)) → ℝ} (hv : ∀ j, 0 ≤ v j) (i : Fin (q ^ (k - 1))) :
    0 ≤ spineInv_q q k hq hk r v i := by
  have h0 : spineInv_q q k hq hk r (fun _ => 0) i = 0 := by simp [spineInv_q]
  rw [← h0]
  exact spineInv_q_mono hq hk hr0 hr1 hv i

lemma spineInv_q_pos_of_nonneg_of_pos {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {v : Fin (q ^ (k - 1)) → ℝ} (hv : ∀ j, 0 ≤ v j) (hpos : ∃ j₀, 0 < v j₀)
    (i : Fin (q ^ (k - 1))) :
    0 < spineInv_q q k (by omega) hk r v i := by
  rcases hpos with ⟨j₀, hj₀⟩
  rcases shiftQ_orbit_surj hq hq5 hW hk i j₀ with ⟨t, ht, hreach⟩
  unfold spineInv_q
  have hden : 0 < 1 - r ^ (q ^ (k - 1)) :=
    one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos)
  refine mul_pos (inv_pos.mpr hden) ?_
  have hterm_pos : 0 < r ^ t * v ((shiftQ q k (by omega) hk)^[t] i) := by
    rw [hreach]
    exact mul_pos (pow_pos hr0 t) hj₀
  have hle : r ^ t * v ((shiftQ q k (by omega) hk)^[t] i) ≤
      ∑ s : Fin (q ^ (k - 1)), r ^ s.val * v ((shiftQ q k (by omega) hk)^[s.val] i) :=
    Finset.single_le_sum
      (f := fun s : Fin (q ^ (k - 1)) => r ^ s.val * v ((shiftQ q k (by omega) hk)^[s.val] i))
      (fun s _ => mul_nonneg (pow_nonneg (le_of_lt hr0) s.val) (hv _))
      (Finset.mem_univ ⟨t, ht⟩)
  linarith

theorem F_KL_q_ge_self {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) {lam : ℝ} (hlam : 1 < lam)
    {c : Fin (q ^ (k - 1)) → ℝ} (hc : ∀ i, c i ≤ G_KL_q q k (by omega) hk lam c i) :
    ∀ i, c i ≤ F_KL_q q k (by omega) hk lam c i := by
  rcases inv_dq_mem_Ioo hq (by omega) hlam with ⟨hr0, hr1⟩
  have hden : 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos))
  intro i
  rw [← spineInv_q_self_sub_shift hq hq5 hW hk hden c i]
  refine spineInv_q_mono (by omega) hk (le_of_lt hr0) hr1 ?_ i
  intro j
  have hj := hc j
  unfold G_KL_q at hj
  linarith

theorem F_KL_q_feasible {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) {lam : ℝ} (hlam : 1 < lam)
    {c : Fin (q ^ (k - 1)) → ℝ} (hc : IsFeasible_q q k (by omega) hk lam c) :
    IsFeasible_q q k (by omega) hk lam (F_KL_q q k (by omega) hk lam c) := by
  rcases inv_dq_mem_Ioo hq (by omega) hlam with ⟨hr0, hr1⟩
  have hden : 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos))
  have hge := F_KL_q_ge_self hq hq5 hW hk hlam hc.2
  refine ⟨fun i => (hc.1 i).trans (hge i), fun i => ?_⟩
  have hid := spineInv_q_shift_identity hq hq5 hW hk hden (f_KL_q q k (by omega) hk lam c) i
  have hmono := f_KL_q_mono (lam := lam) (by omega) hk (by linarith) hge i
  unfold G_KL_q
  change spineInv_q q k (by omega) hk (lam ^ dq q)⁻¹ (f_KL_q q k (by omega) hk lam c) i ≤
    (lam ^ dq q)⁻¹ *
        spineInv_q q k (by omega) hk (lam ^ dq q)⁻¹ (f_KL_q q k (by omega) hk lam c)
          (shiftQ q k (by omega) hk i) +
      f_KL_q q k (by omega) hk lam (F_KL_q q k (by omega) hk lam c) i
  linarith

theorem F_KL_q_strict_pos_of_strict {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) {lam : ℝ} (hlam : 1 < lam)
    {c : Fin (q ^ (k - 1)) → ℝ} (hc : ∀ i, c i ≤ G_KL_q q k (by omega) hk lam c i)
    (hstrict : ∃ i₀, c i₀ < G_KL_q q k (by omega) hk lam c i₀) :
    ∀ i, c i < F_KL_q q k (by omega) hk lam c i := by
  rcases inv_dq_mem_Ioo hq (by omega) hlam with ⟨hr0, hr1⟩
  have hden : 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos))
  let v : Fin (q ^ (k - 1)) → ℝ :=
    fun j => f_KL_q q k (by omega) hk lam c j - (c j - (lam ^ dq q)⁻¹ * c (shiftQ q k (by omega) hk j))
  have hv_nonneg : ∀ j, 0 ≤ v j := by
    intro j
    have hj := hc j
    unfold G_KL_q at hj
    dsimp only [v]
    linarith
  have hv_pos : ∃ j₀, 0 < v j₀ := by
    rcases hstrict with ⟨i₀, hi₀⟩
    unfold G_KL_q at hi₀
    exact ⟨i₀, by dsimp only [v]; linarith⟩
  intro i
  have hpos := spineInv_q_pos_of_nonneg_of_pos hq hq5 hW hk hr0 hr1 hv_nonneg hv_pos i
  have hsub : spineInv_q q k (by omega) hk (lam ^ dq q)⁻¹ v i =
      F_KL_q q k (by omega) hk lam c i - c i := by
    dsimp only [v, F_KL_q]
    rw [spineInv_q_sub, spineInv_q_self_sub_shift hq hq5 hW hk hden c i]
  linarith

/-- A priori cone spread bound along the single `shiftQ` cycle on `[q^k]`. -/
theorem F_KL_q_apriori_bound {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) {lam : ℝ}
    (hlam1 : 1 < lam) (hlam2 : lam ≤ 2) {c : Fin (q ^ (k - 1)) → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ∀ i j, F_KL_q q k (by omega) hk lam c i ≤
      ((2 : ℝ) ^ dq q) ^ (q ^ (k - 1) - 1) * F_KL_q q k (by omega) hk lam c j := by
  rcases inv_dq_mem_Ioo hq (by omega) hlam1 with ⟨hr0, hr1⟩
  have hden : 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos))
  set y := F_KL_q q k (by omega) hk lam c
  have hy_nonneg : ∀ j, 0 ≤ y j := fun j =>
    spineInv_q_nonneg (by omega) hk (le_of_lt hr0) hr1
      (fun l => f_KL_q_nonneg (lam := lam) (by omega) hk (by linarith) hc l) j
  have hstep : ∀ u, y (shiftQ q k (by omega) hk u) ≤ lam ^ dq q * y u := by
    intro u
    have hid := spineInv_q_shift_identity hq hq5 hW hk hden (f_KL_q q k (by omega) hk lam c) u
    have hf0 := f_KL_q_nonneg (lam := lam) (by omega) hk (by linarith) hc u
    have hge : (lam ^ dq q)⁻¹ * y (shiftQ q k (by omega) hk u) ≤ y u := by
      change (lam ^ dq q)⁻¹ * spineInv_q q k (by omega) hk (lam ^ dq q)⁻¹ _ _ ≤
        spineInv_q q k (by omega) hk (lam ^ dq q)⁻¹ _ _
      linarith
    have hpow_pos : 0 < lam ^ dq q := pow_pos (by linarith) _
    have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hpow_pos)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpow_pos), one_mul] at hmul
  have hiter : ∀ t u, y ((shiftQ q k (by omega) hk)^[t] u) ≤ (lam ^ dq q) ^ t * y u := by
    intro t
    induction t with
    | zero => intro u; simp
    | succ t ih =>
      intro u
      rw [Function.iterate_succ_apply']
      calc y (shiftQ q k (by omega) hk ((shiftQ q k (by omega) hk)^[t] u))
          ≤ lam ^ dq q * y ((shiftQ q k (by omega) hk)^[t] u) := hstep _
        _ ≤ lam ^ dq q * ((lam ^ dq q) ^ t * y u) :=
            mul_le_mul_of_nonneg_left (ih u) (pow_nonneg (by linarith) _)
        _ = (lam ^ dq q) ^ (t + 1) * y u := by rw [pow_succ']; ring
  intro i j
  rcases shiftQ_orbit_surj hq hq5 hW hk j i with ⟨t, ht, hreach⟩
  have ht_le : t ≤ q ^ (k - 1) - 1 := by omega
  have hle_base : lam ^ dq q ≤ (2 : ℝ) ^ dq q := pow_le_pow_left₀ (by linarith) hlam2 (dq q)
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ dq q := one_le_pow₀ (by norm_num)
  have hpow_le : (lam ^ dq q) ^ t ≤ ((2 : ℝ) ^ dq q) ^ (q ^ (k - 1) - 1) := by
    calc (lam ^ dq q) ^ t
        ≤ ((2 : ℝ) ^ dq q) ^ t := pow_le_pow_left₀ (pow_nonneg (by linarith) _) hle_base t
      _ ≤ ((2 : ℝ) ^ dq q) ^ (q ^ (k - 1) - 1) := pow_le_pow_right₀ h2ge1 ht_le
  calc y i = y ((shiftQ q k (by omega) hk)^[t] j) := by rw [hreach]
    _ ≤ (lam ^ dq q) ^ t * y j := hiter t j
    _ ≤ ((2 : ℝ) ^ dq q) ^ (q ^ (k - 1) - 1) * y j :=
        mul_le_mul_of_nonneg_right hpow_le (hy_nonneg j)

/-! ### Universal base feasibility witness at `k = 2` and lifting monotonicity -/

/-- Universal explicit `k = 2` base witness: `λ₀ = min ((1 + lamCrit q)/2) (2 ^ (1 / (dq q * q)))`
is strictly greater than `1` and feasible at `k = 2` for EVERY non-Wieferich prime `q ≥ 5`. -/
def baseLamQ (q : Nat) : ℝ :=
  min ((1 + lamCrit (q : ℝ)) / 2) ((2 : ℝ) ^ (1 / ((dq q * q : Nat) : ℝ)))

lemma one_lt_baseLamQ {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q) : 1 < baseLamQ q := by
  unfold baseLamQ
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have hlc := lamCrit_mem_Ioo hq4
  have hpos_dq : 0 < dq q * q := Nat.mul_pos (dq_pos hq (by omega)) hq.pos
  have hexp_pos : (0 : ℝ) < 1 / ((dq q * q : Nat) : ℝ) := by positivity
  exact lt_min (by linarith [hlc.1]) (two_rpow_gt_one hexp_pos)

lemma baseLamQ_lt_lamCrit {q : Nat} (hq5 : 5 ≤ q) : baseLamQ q < lamCrit (q : ℝ) := by
  unfold baseLamQ
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have hlc := lamCrit_mem_Ioo hq4
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hlc.1])

theorem isFeasible_q_k2_baseLamQ {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) :
    ∃ c : Fin (q ^ (2 - 1)) → ℝ, IsFeasible_q q 2 (by omega) (by omega) (baseLamQ q) c := by
  set lam := baseLamQ q
  have hlam1 : 1 < lam := one_lt_baseLamQ hq hq5
  have hlam_pos : 0 < lam := by linarith
  let v : Fin (q ^ (2 - 1)) → ℝ := fun i =>
    match branchExpQ q i.val with
    | some e => lam ^ (alphaQ q - ((e.val : ℝ) + 1))
    | none => 0
  have hv_nonneg : ∀ i, 0 ≤ v i := by
    intro i
    dsimp only [v]
    cases branchExpQ q i.val with
    | none => exact le_refl 0
    | some e => exact Real.rpow_nonneg (le_of_lt hlam_pos) _
  let y : Fin (q ^ (2 - 1)) → ℝ := spineInv_q q 2 (by omega) (by omega) (lam ^ dq q)⁻¹ v
  rcases inv_dq_mem_Ioo hq (by omega) hlam1 with ⟨hr0, hr1⟩
  have hden_pos : 0 < 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (2 - 1)) :=
    one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos)
  have hden_ne : 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (2 - 1)) ≠ 0 := ne_of_gt hden_pos
  -- Bound `lam ^ (dq q * q) ≤ 2` so `((lam ^ dq q)⁻¹) ^ q ≥ 1 / 2`.
  have hpow_le2 : lam ^ (dq q * q) ≤ 2 := by
    have hle : lam ≤ (2 : ℝ) ^ (1 / ((dq q * q : Nat) : ℝ)) := min_le_right _ _
    have h1 : lam ^ (dq q * q) ≤ ((2 : ℝ) ^ (1 / ((dq q * q : Nat) : ℝ))) ^ (dq q * q) :=
      pow_le_pow_left₀ (le_of_lt hlam_pos) hle _
    have hpos_dq : (0 : ℝ) < ((dq q * q : Nat) : ℝ) := by
      exact_mod_cast Nat.mul_pos (dq_pos hq (by omega)) hq.pos
    have h2 : ((2 : ℝ) ^ (1 / ((dq q * q : Nat) : ℝ))) ^ (dq q * q) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        one_div_mul_cancel (ne_of_gt hpos_dq), Real.rpow_one]
    linarith
  have hrq_ge : (1 / 2 : ℝ) ≤ ((lam ^ dq q)⁻¹) ^ (q ^ (2 - 1)) := by
    rw [show q ^ (2 - 1) = q by simp, inv_pow, ← pow_mul]
    rw [one_div, inv_le_inv₀ (by norm_num) (pow_pos hlam_pos _)]
    exact hpow_le2
  -- Locate an `e = 0` active vertex in `Fin (q ^ (2 - 1))` where `v j₀ = lam ^ (alphaQ q - 1) ≥ 1`.
  have hdq_pos : 0 < dq q := dq_pos hq (by omega)
  rcases (existsUnique_mod_q_of_branchExpQ hq (by omega) ⟨0, hdq_pos⟩).exists with ⟨r0, hr0_br⟩
  let j0 : Fin (q ^ (2 - 1)) := ⟨r0.val, by simp⟩
  have hv_j0_ge1 : 1 ≤ v j0 := by
    dsimp only [v, j0]
    rw [hr0_br]
    have hexp : (0 : ℝ) ≤ alphaQ q - (((0 : Nat) : ℝ) + 1) := by
      have := alphaQ_gt_two hq5
      rw [Nat.cast_zero]
      linarith
    exact Real.one_le_rpow (le_of_lt hlam1) hexp
  have hy_ge1 : ∀ i : Fin (q ^ (2 - 1)), 1 ≤ y i := by
    intro i
    rcases shiftQ_orbit_surj hq hq5 hW (k := 2) (by omega) i j0 with ⟨t, ht, hreach⟩
    dsimp only [y, spineInv_q]
    have hterm_ge : ((lam ^ dq q)⁻¹) ^ (q ^ (2 - 1)) ≤
        ((lam ^ dq q)⁻¹) ^ t * v ((shiftQ q 2 (by omega) (by omega))^[t] i) := by
      rw [hreach]
      have hpow_ge : ((lam ^ dq q)⁻¹) ^ (q ^ (2 - 1)) ≤ ((lam ^ dq q)⁻¹) ^ t :=
        pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (le_of_lt ht)
      calc ((lam ^ dq q)⁻¹) ^ (q ^ (2 - 1))
          ≤ ((lam ^ dq q)⁻¹) ^ t := hpow_ge
        _ = ((lam ^ dq q)⁻¹) ^ t * 1 := (mul_one _).symm
        _ ≤ ((lam ^ dq q)⁻¹) ^ t * v j0 :=
            mul_le_mul_of_nonneg_left hv_j0_ge1 (pow_nonneg (le_of_lt hr0) t)
    have hsum_ge : ((lam ^ dq q)⁻¹) ^ t * v ((shiftQ q 2 (by omega) (by omega))^[t] i) ≤
        ∑ s : Fin (q ^ (2 - 1)),
          ((lam ^ dq q)⁻¹) ^ s.val * v ((shiftQ q 2 (by omega) (by omega))^[s.val] i) :=
      Finset.single_le_sum
        (f := fun s : Fin (q ^ (2 - 1)) =>
          ((lam ^ dq q)⁻¹) ^ s.val * v ((shiftQ q 2 (by omega) (by omega))^[s.val] i))
        (fun s _ => mul_nonneg (pow_nonneg (le_of_lt hr0) s.val) (hv_nonneg _))
        (Finset.mem_univ ⟨t, ht⟩)
    have hden_le : 1 - ((lam ^ dq q)⁻¹) ^ (q ^ (2 - 1)) ≤ 1 / 2 := by linarith
    have hinv_ge : 2 ≤ (1 - ((lam ^ dq q)⁻¹) ^ (q ^ (2 - 1)))⁻¹ := by
      rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ hden_pos hden_le
    calc (1 : ℝ) = 2 * (1 / 2) := by norm_num
      _ ≤ (1 - ((lam ^ dq q)⁻¹) ^ (q ^ (2 - 1)))⁻¹ *
          ∑ s : Fin (q ^ (2 - 1)),
            ((lam ^ dq q)⁻¹) ^ s.val * v ((shiftQ q 2 (by omega) (by omega))^[s.val] i) := by
          exact mul_le_mul hinv_ge (hrq_ge.trans (hterm_ge.trans hsum_ge))
            (by norm_num) (inv_nonneg.mpr (le_of_lt hden_pos))
  refine ⟨y, hy_ge1, fun i => ?_⟩
  have hid := spineInv_q_shift_identity hq hq5 hW (k := 2) (by omega) hden_ne v i
  have hf_ge : v i ≤ f_KL_q q 2 (by omega) (by omega) lam y i := by
    dsimp only [v, f_KL_q]
    cases branchExpQ q i.val with
    | none => exact le_refl 0
    | some e =>
      have hfm : 1 ≤ fiberMin_q q 2 (by omega) (by omega) y
          (tauQOfExp q 2 (by omega) (by omega) e.val i) :=
        le_fiberMin_q (by omega) (by omega) y _ (fun _ => hy_ge1 _)
      calc lam ^ (alphaQ q - ((e.val : ℝ) + 1))
          = lam ^ (alphaQ q - ((e.val : ℝ) + 1)) * 1 := (mul_one _).symm
        _ ≤ lam ^ (alphaQ q - ((e.val : ℝ) + 1)) *
            fiberMin_q q 2 (by omega) (by omega) y
              (tauQOfExp q 2 (by omega) (by omega) e.val i) :=
            mul_le_mul_of_nonneg_left hfm (Real.rpow_nonneg (le_of_lt hlam_pos) _)
  unfold G_KL_q
  change y i ≤ (lam ^ dq q)⁻¹ * y (shiftQ q 2 (by omega) (by omega) i) +
    f_KL_q q 2 (by omega) (by omega) lam y i
  linarith

/-- Fiber-constant lifting preserves feasibility from level `k` to `k + 1`. -/
theorem isFeasible_q_lift {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 2 ≤ k)
    {lam : ℝ} (hlam : 0 ≤ lam) {c : Fin (q ^ (k - 1)) → ℝ}
    (hc : IsFeasible_q q k hq3 hk lam c) :
    IsFeasible_q q (k + 1) hq3 (by omega) lam
      (fun i => c (projQ q (k + 1) hq3 (by omega) i)) := by
  let u : Fin (q ^ k) → ℝ := fun i => c (projQ q (k + 1) hq3 (by omega) i)
  refine ⟨fun i => hc.1 (projQ q (k + 1) hq3 (by omega) i), fun i => ?_⟩
  set m := projQ q (k + 1) hq3 (by omega) i
  have hm_ineq := hc.2 m
  have hsh : u (shiftQ q (k + 1) hq3 (by omega) i) = c (shiftQ q k hq3 hk m) := by
    simp only [u, m]
    congr 1
    exact projQ_shiftQ hq3 (by omega) i
  have hf_le : f_KL_q q k hq3 hk lam c m ≤ f_KL_q q (k + 1) hq3 (by omega) lam u i := by
    unfold f_KL_q
    have hbr : branchExpQ q i.val = branchExpQ q m.val :=
      (branchExpQ_projQ hq3 (by omega) i).symm
    rw [hbr]
    cases hbm : branchExpQ q m.val with
    | none => exact le_refl 0
    | some e =>
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hlam _)
      have hfm : fiberMin_q q (k + 1) hq3 (by omega) u
          (tauQOfExp q (k + 1) hq3 (by omega) e.val i) =
          c (tauQOfExp q (k + 1) hq3 (by omega) e.val i) :=
        fiberMin_q_lift_const hq3 hk c (tauQOfExp q (k + 1) hq3 (by omega) e.val i)
      rw [hfm]
      have hbi : branchExpQ q i.val = some e := hbr.trans hbm
      have hproj : projQ q k hq3 hk (tauQOfExp q (k + 1) hq3 (by omega) e.val i) =
          tauQOfExp q k hq3 hk e.val m :=
        projQ_tauQOfExp hq hq3 (k := k + 1) (by omega) hbi
      have hdecomp := liftQ_projQ_fiberIdxQ hq3 hk
        (tauQOfExp q (k + 1) hq3 (by omega) e.val i)
      rw [hproj] at hdecomp
      rw [← hdecomp]
      exact fiberMin_q_le hq3 hk c (tauQOfExp q k hq3 hk e.val m) _
  change c m ≤ G_KL_q q (k + 1) hq3 (by omega) lam u i
  unfold G_KL_q at hm_ineq ⊢
  rw [hsh]
  linarith

lemma feasibleSet_q_mono {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 2 ≤ k) :
    feasibleSet_q q k hq3 hk ⊆ feasibleSet_q q (k + 1) hq3 (by omega) := by
  intro lam ⟨h1, h2, c, hc⟩
  exact ⟨h1, h2, _, isFeasible_q_lift hq hq3 hk (by linarith) hc⟩

lemma baseLamQ_mem_feasibleSet_q {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    baseLamQ q ∈ feasibleSet_q q k (by omega) hk := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have h1 : 1 ≤ baseLamQ q := le_of_lt (one_lt_baseLamQ hq hq5)
  have h2 : baseLamQ q ≤ 2 :=
    le_of_lt ((baseLamQ_lt_lamCrit hq5).trans (lamCrit_mem_Ioo hq4).2)
  induction k, hk using Nat.le_induction with
  | base => exact ⟨h1, h2, isFeasible_q_k2_baseLamQ hq hq5 hW⟩
  | succ k hk ih => exact feasibleSet_q_mono hq (by omega) hk ih

lemma feasibleSet_q_nonempty {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    (feasibleSet_q q k (by omega) hk).Nonempty :=
  ⟨baseLamQ q, baseLamQ_mem_feasibleSet_q hq hq5 hW hk⟩

lemma feasibleSet_q_bddAbove {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) :
    BddAbove (feasibleSet_q q k hq hk) :=
  ⟨2, fun _ h => h.2.1⟩

theorem lambdaK_q_mono {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    lambdaK_q q k (by omega) hk ≤ lambdaK_q q (k + 1) (by omega) (by omega) :=
  csSup_le_csSup (feasibleSet_q_bddAbove (by omega) (by omega))
    (feasibleSet_q_nonempty hq hq5 hW hk) (feasibleSet_q_mono hq (by omega) hk)

theorem baseLamQ_le_lambdaK_q {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    baseLamQ q ≤ lambdaK_q q k (by omega) hk :=
  le_csSup (feasibleSet_q_bddAbove (by omega) hk) (baseLamQ_mem_feasibleSet_q hq hq5 hW hk)

theorem one_lt_lambdaK_q {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    1 < lambdaK_q q k (by omega) hk :=
  lt_of_lt_of_le (one_lt_baseLamQ hq hq5) (baseLamQ_le_lambdaK_q hq hq5 hW hk)

/-! ### Descent, infeasibility on `[lamCrit q, 2]`, and Theorem `T1` (`lambdaK_q_attained`) -/

theorem descent_of_fiberConst_q {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 2 ≤ k)
    (hk3 : 3 ≤ k) {lam : ℝ} {c : Fin (q ^ (k - 1)) → ℝ} {d : Fin (q ^ (k - 2)) → ℝ}
    (hc : IsFeasible_q q k hq3 hk lam c)
    (hconst : ∀ r j, c (liftQ q k hq3 hk r j) = d r) :
    IsFeasible_q q (k - 1) hq3 (by omega) lam d := by
  have hc_proj : ∀ i : Fin (q ^ (k - 1)), c i = d (projQ q k hq3 hk i) := by
    intro i
    have := hconst (projQ q k hq3 hk i) (fiberIdxQ q k hq3 hk i)
    rwa [liftQ_projQ_fiberIdxQ] at this
  have hmin_eq : ∀ r : Fin (q ^ (k - 2)), fiberMin_q q k hq3 hk c r = d r := by
    intro r
    apply le_antisymm
    · have h := fiberMin_q_le hq3 hk c r ⟨0, by omega⟩
      rwa [hconst r ⟨0, by omega⟩] at h
    · exact le_fiberMin_q hq3 hk c r (fun j => by rw [hconst r j])
  refine ⟨fun r => ?_, fun r => ?_⟩
  · rw [← hconst r ⟨0, by omega⟩]
    exact hc.1 _
  · have hshift : ∀ j : Fin q,
        c (shiftQ q k hq3 hk (liftQ q k hq3 hk r j)) =
          d (shiftQ q (k - 1) hq3 (by omega) r) := by
      intro j
      rw [hc_proj, projQ_shiftQ hq3 hk3, projQ_liftQ]
    cases hbr : branchExpQ q r.val with
    | none =>
      have hineq := hc.2 (liftQ q k hq3 hk r ⟨0, by omega⟩)
      rw [hconst r ⟨0, by omega⟩] at hineq
      unfold G_KL_q f_KL_q at hineq ⊢
      have hbr' : branchExpQ q (liftQ q k hq3 hk r ⟨0, by omega⟩).val = none := by
        rw [branchExpQ_liftQ hq3 hk3 r ⟨0, by omega⟩, hbr]
      rw [hbr'] at hineq
      rw [hbr]
      rw [hshift ⟨0, by omega⟩] at hineq
      exact hineq
    | some e =>
      rcases exists_fiberMin_q_eq hq3 (k := k - 1) (by omega) d
          (tauQOfExp q (k - 1) hq3 (by omega) e.val r) with ⟨t, ht⟩
      rcases tauQOfExp_lift_coverage hq hq3 hk3 hbr t with ⟨j, hj⟩
      have hineq := hc.2 (liftQ q k hq3 hk r j)
      rw [hconst r j] at hineq
      unfold G_KL_q f_KL_q at hineq ⊢
      have hbr' : branchExpQ q (liftQ q k hq3 hk r j).val = some e := by
        rw [branchExpQ_liftQ hq3 hk3 r j, hbr]
      rw [hbr'] at hineq
      rw [hbr]
      dsimp only at hineq ⊢
      rw [hshift j, hmin_eq, hj, ← ht] at hineq
      exact hineq

lemma not_fiberConst_q_at_k2 {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) {lam : ℝ} (hlam : 1 < lam)
    {c : Fin (q ^ (2 - 1)) → ℝ} (hc : IsFeasible_q q 2 hq3 (by omega) lam c)
    (hconst : ∀ r j, c (liftQ q 2 hq3 (by omega) r j) = fiberMin_q q 2 hq3 (by omega) c r) :
    False := by
  let i_dead : Fin (q ^ (2 - 1)) := ⟨(q - 1) / 2, by simp; omega⟩
  have hdead_br : branchExpQ q i_dead.val = none := branchExpQ_dead_leaf hq hq3
  have hall_eq : ∀ i : Fin (q ^ (2 - 1)), c i = fiberMin_q q 2 hq3 (by omega) c ⟨0, by simp⟩ := by
    intro i
    have hlift : liftQ q 2 hq3 (by omega) ⟨0, by simp⟩ ⟨i.val, by simpa using i.isLt⟩ = i := by
      apply Fin.ext
      simp [liftQ]
    rw [← hlift]
    exact hconst ⟨0, by simp⟩ ⟨i.val, by simpa using i.isLt⟩
  have hineq := hc.2 i_dead
  unfold G_KL_q f_KL_q at hineq
  rw [hdead_br] at hineq
  dsimp only at hineq
  rw [add_zero, hall_eq i_dead, hall_eq (shiftQ q 2 hq3 (by omega) i_dead)] at hineq
  have hpos : 0 < fiberMin_q q 2 hq3 (by omega) c ⟨0, by simp⟩ := by
    rw [← hall_eq i_dead]
    linarith [hc.1 i_dead]
  have hinv_lt : (lam ^ dq q)⁻¹ < 1 := (inv_dq_mem_Ioo hq hq3 hlam).2
  nlinarith

/-- Unconditional infeasibility at any `λ > 1` with `phiBalance q λ ≥ 1` (in particular, all
`λ ∈ [lamCrit q, 2]`). -/
theorem not_feasible_of_one_le_phiBalance {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) {lam : ℝ} (hlam : 1 < lam)
    (hphi : 1 ≤ phiBalance (q : ℝ) lam) :
    ¬ ∃ c, IsFeasible_q q k (by omega) hk lam c := by
  induction k, hk using Nat.le_induction with
  | base =>
    rintro ⟨c, hc⟩
    have hc_pos : ∀ i, 0 < c i := fun i => by linarith [hc.1 i]
    have hle := phiBalance_le_one_sub_fiberOsc_q hq hq5 hW (k := 2) (by omega) hlam hc_pos hc.2
    have hden_pos : 0 < (1 / (q : ℝ)) * ∑ i : Fin (q ^ (2 - 1)), c i := by
      have hS_pos : 0 < ∑ i : Fin (q ^ (2 - 1)), c i :=
        Finset.sum_pos (fun i _ => hc_pos i) ⟨⟨0, Nat.pow_pos hq.pos⟩, Finset.mem_univ _⟩
      positivity
    have hosc_le : ∑ r : Fin (q ^ (2 - 2)), fiberOsc_q q 2 (by omega) (by omega) c r ≤ 0 := by
      have hdiv : (∑ r : Fin (q ^ (2 - 2)), fiberOsc_q q 2 (by omega) (by omega) c r) /
          ((1 / (q : ℝ)) * ∑ i : Fin (q ^ (2 - 1)), c i) ≤ 0 := by linarith
      by_contra hgt
      push Not at hgt
      have := div_pos hgt hden_pos
      linarith
    have hosc_ge : 0 ≤ ∑ r : Fin (q ^ (2 - 2)), fiberOsc_q q 2 (by omega) (by omega) c r :=
      Finset.sum_nonneg (fun r _ => fiberOsc_q_nonneg (by omega) (by omega) c r)
    have hosc_zero : ∀ r : Fin (q ^ (2 - 2)), fiberOsc_q q 2 (by omega) (by omega) c r = 0 := by
      have hz := le_antisymm hosc_le hosc_ge
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun r _ => fiberOsc_q_nonneg (by omega) (by omega) c r)] at hz
      exact fun r => hz r (Finset.mem_univ r)
    exact not_fiberConst_q_at_k2 hq (by omega) hlam hc
      (fun r j => fiberConst_of_fiberOsc_q_eq_zero (by omega) (by omega) c r (hosc_zero r) j)
  | succ k hk ih =>
    rintro ⟨c, hc⟩
    have hc_pos : ∀ i, 0 < c i := fun i => by linarith [hc.1 i]
    have hle := phiBalance_le_one_sub_fiberOsc_q hq hq5 hW (k := k + 1) (by omega) hlam hc_pos hc.2
    have hden_pos : 0 < (1 / (q : ℝ)) * ∑ i : Fin (q ^ (k + 1 - 1)), c i := by
      have hS_pos : 0 < ∑ i : Fin (q ^ (k + 1 - 1)), c i :=
        Finset.sum_pos (fun i _ => hc_pos i) ⟨⟨0, Nat.pow_pos hq.pos⟩, Finset.mem_univ _⟩
      positivity
    have hosc_le : ∑ r : Fin (q ^ (k + 1 - 2)), fiberOsc_q q (k + 1) (by omega) (by omega) c r ≤ 0 := by
      have hdiv : (∑ r : Fin (q ^ (k + 1 - 2)), fiberOsc_q q (k + 1) (by omega) (by omega) c r) /
          ((1 / (q : ℝ)) * ∑ i : Fin (q ^ (k + 1 - 1)), c i) ≤ 0 := by linarith
      by_contra hgt
      push Not at hgt
      have := div_pos hgt hden_pos
      linarith
    have hosc_ge : 0 ≤ ∑ r : Fin (q ^ (k + 1 - 2)), fiberOsc_q q (k + 1) (by omega) (by omega) c r :=
      Finset.sum_nonneg (fun r _ => fiberOsc_q_nonneg (by omega) (by omega) c r)
    have hosc_zero : ∀ r : Fin (q ^ (k + 1 - 2)),
        fiberOsc_q q (k + 1) (by omega) (by omega) c r = 0 := by
      have hz := le_antisymm hosc_le hosc_ge
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun r _ => fiberOsc_q_nonneg (by omega) (by omega) c r)] at hz
      exact fun r => hz r (Finset.mem_univ r)
    have hdesc := descent_of_fiberConst_q hq (by omega) (by omega) (by omega) hc
      (fun r j => fiberConst_of_fiberOsc_q_eq_zero (by omega) (by omega) c r (hosc_zero r) j)
    exact ih ⟨_, hdesc⟩

lemma lambdaK_q_le_lamCrit {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    lambdaK_q q k (by omega) hk ≤ lamCrit (q : ℝ) := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  refine csSup_le (feasibleSet_q_nonempty hq hq5 hW hk) ?_
  intro lam ⟨h1, h2, c, hc⟩
  by_contra hgt
  push Not at hgt
  have hlam1 : 1 < lam := (lamCrit_mem_Ioo hq4).1.trans hgt
  have hphi_ge1 : 1 ≤ phiBalance (q : ℝ) lam := by
    rcases eq_or_lt_of_le h2 with rfl | hlt2
    · unfold phiBalance
      change 1 ≤ (q : ℝ) * (2 - 1) / (2 : ℝ) ^ alphaQ q
      rw [two_rpow_alphaQ (by omega)]
      have hqne : (q : ℝ) ≠ 0 := by positivity
      have heq : (q : ℝ) * (2 - 1) / (q : ℝ) = 1 := by
        field_simp [hqne]
        norm_num
      linarith
    · exact le_of_lt (phiBalance_gt_one_of_mem_Ioo hq4 hgt hlt2)
  exact not_feasible_of_one_le_phiBalance hq hq5 hW hk hlam1 hphi_ge1 ⟨c, hc⟩

/-! ### Continuity and Theorem `T1` (`lambdaK_q_attained`) -/

lemma tendsto_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ℕ → ι → ℝ} {g : ι → ℝ} (h : ∀ j ∈ s, Tendsto (fun n => f n j) atTop (𝓝 (g j))) :
    Tendsto (fun n => s.inf' hs (f n)) atTop (𝓝 (s.inf' hs g)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simp_rw [Finset.inf'_cons ht]
    exact (h a (Finset.mem_cons_self a t)).min (ih (fun j hj => h j (Finset.mem_cons_of_mem hj)))

lemma tendsto_fiberMin_q {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k)
    {cSeq : ℕ → Fin (q ^ (k - 1)) → ℝ} {c : Fin (q ^ (k - 1)) → ℝ}
    (hc : Tendsto cSeq atTop (𝓝 c)) (r : Fin (q ^ (k - 2))) :
    Tendsto (fun n => fiberMin_q q k hq hk (cSeq n) r) atTop (𝓝 (fiberMin_q q k hq hk c r)) := by
  unfold fiberMin_q
  exact tendsto_finset_inf' Finset.univ (finQNonempty hq)
    (fun j _ => (tendsto_pi_nhds.mp hc) (liftQ q k hq hk r j))

lemma tendsto_f_KL_q {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) {lamSeq : ℕ → ℝ} {L : ℝ}
    (hlam : Tendsto lamSeq atTop (𝓝 L)) (hL : 0 < L)
    {cSeq : ℕ → Fin (q ^ (k - 1)) → ℝ} {c : Fin (q ^ (k - 1)) → ℝ}
    (hc : Tendsto cSeq atTop (𝓝 c)) (i : Fin (q ^ (k - 1))) :
    Tendsto (fun n => f_KL_q q k hq hk (lamSeq n) (cSeq n) i) atTop
      (𝓝 (f_KL_q q k hq hk L c i)) := by
  unfold f_KL_q
  cases branchExpQ q i.val with
  | none => exact tendsto_const_nhds
  | some e =>
    exact (hlam.rpow_const (Or.inl (ne_of_gt hL))).mul (tendsto_fiberMin_q hq hk hc _)

lemma tendsto_G_KL_q {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) {lamSeq : ℕ → ℝ} {L : ℝ}
    (hlam : Tendsto lamSeq atTop (𝓝 L)) (hL : 0 < L)
    {cSeq : ℕ → Fin (q ^ (k - 1)) → ℝ} {c : Fin (q ^ (k - 1)) → ℝ}
    (hc : Tendsto cSeq atTop (𝓝 c)) (i : Fin (q ^ (k - 1))) :
    Tendsto (fun n => G_KL_q q k hq hk (lamSeq n) (cSeq n) i) atTop
      (𝓝 (G_KL_q q k hq hk L c i)) := by
  unfold G_KL_q
  have hpow : Tendsto (fun n => (lamSeq n ^ dq q)⁻¹) atTop (𝓝 ((L ^ dq q)⁻¹)) :=
    (hlam.pow (dq q)).inv₀ (by positivity)
  have hsh : Tendsto (fun n => cSeq n (shiftQ q k hq hk i)) atTop
      (𝓝 (c (shiftQ q k hq hk i))) :=
    (tendsto_pi_nhds.mp hc) (shiftQ q k hq hk i)
  exact (hpow.mul hsh).add (tendsto_f_KL_q hq hk hlam hL hc i)

/-- **Generalized `T1` (`lambdaK_q_attained`)**: For every non-Wieferich prime `q ≥ 5` and
`k ≥ 2`, `lambdaK_q q k` is attained by a feasible vector bounded above by `(2^d_q)^(q^(k-1)-1)`. -/
theorem lambdaK_q_attained {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    ∃ c : Fin (q ^ (k - 1)) → ℝ,
      IsFeasible_q q k (by omega) hk (lambdaK_q q k (by omega) hk) c ∧
        ∀ i, c i ≤ ((2 : ℝ) ^ dq q) ^ (q ^ (k - 1) - 1) := by
  set L := lambdaK_q q k (by omega) hk
  have hL_gt1 : 1 < L := one_lt_lambdaK_q hq hq5 hW hk
  have hL_pos : 0 < L := by linarith
  have hne := feasibleSet_q_nonempty hq hq5 hW hk
  have hbdd := feasibleSet_q_bddAbove (q := q) (k := k) (by omega) hk
  have hex : ∀ n : ℕ, ∃ lam ∈ feasibleSet_q q k (by omega) hk,
      L - min (1 / ((n : ℝ) + 1)) ((L - 1) / 2) < lam := by
    intro n
    have heps : 0 < min (1 / ((n : ℝ) + 1)) ((L - 1) / 2) :=
      lt_min (by positivity) (by linarith)
    exact exists_lt_of_lt_csSup hne
      (show L - min (1 / ((n : ℝ) + 1)) ((L - 1) / 2) < L by linarith)
  choose lamSeq hlam_mem hlam_gt using hex
  have hlam_gt1 : ∀ n, 1 < lamSeq n := fun n => by
    have : min (1 / ((n : ℝ) + 1)) ((L - 1) / 2) ≤ (L - 1) / 2 := min_le_right _ _
    linarith [hlam_gt n]
  have hlam_le_L : ∀ n, lamSeq n ≤ L := fun n => le_csSup hbdd (hlam_mem n)
  have hlam_le2 : ∀ n, lamSeq n ≤ 2 := fun n => (hlam_mem n).2.1
  have hlam_tendsto : Tendsto lamSeq atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ => L - 1 / ((n : ℝ) + 1))
      (h := fun _ : ℕ => L) ?_ tendsto_const_nhds ?_ hlam_le_L
    · simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · intro n
      have : min (1 / ((n : ℝ) + 1)) ((L - 1) / 2) ≤ 1 / ((n : ℝ) + 1) := min_le_left _ _
      linarith [hlam_gt n]
  have hex_c : ∀ n, ∃ c : Fin (q ^ (k - 1)) → ℝ, IsFeasible_q q k (by omega) hk (lamSeq n) c :=
    fun n => (hlam_mem n).2.2
  choose cSeq hcSeq using hex_c
  let ySeq : ℕ → Fin (q ^ (k - 1)) → ℝ := fun n => F_KL_q q k (by omega) hk (lamSeq n) (cSeq n)
  have hyFeas : ∀ n, IsFeasible_q q k (by omega) hk (lamSeq n) (ySeq n) :=
    fun n => F_KL_q_feasible hq hq5 hW hk (hlam_gt1 n) (hcSeq n)
  have hyBound : ∀ n i j, ySeq n i ≤ ((2 : ℝ) ^ dq q) ^ (q ^ (k - 1) - 1) * ySeq n j := fun n =>
    F_KL_q_apriori_bound hq hq5 hW hk (hlam_gt1 n) (hlam_le2 n)
      (fun i => by linarith [(hcSeq n).1 i])
  have huniv_ne : (Finset.univ : Finset (Fin (q ^ (k - 1)))).Nonempty :=
    ⟨⟨0, Nat.pow_pos hq.pos⟩, Finset.mem_univ _⟩
  let mSeq : ℕ → ℝ := fun n => Finset.univ.inf' huniv_ne (ySeq n)
  have hm_le : ∀ n i, mSeq n ≤ ySeq n i := fun n i =>
    Finset.inf'_le (ySeq n) (Finset.mem_univ i)
  have hm_exists : ∀ n, ∃ j₀ : Fin (q ^ (k - 1)), ySeq n j₀ = mSeq n := by
    intro n
    rcases Finset.exists_mem_eq_inf' huniv_ne (ySeq n) with ⟨j₀, _, hj₀⟩
    exact ⟨j₀, hj₀.symm⟩
  have hm_ge1 : ∀ n, 1 ≤ mSeq n := by
    intro n
    rcases hm_exists n with ⟨j₀, hj₀⟩
    rw [← hj₀]
    exact (hyFeas n).1 j₀
  let uSeq : ℕ → Fin (q ^ (k - 1)) → ℝ := fun n i => (mSeq n)⁻¹ * ySeq n i
  let B : Set (Fin (q ^ (k - 1)) → ℝ) :=
    Set.pi Set.univ (fun _ => Set.Icc (1 : ℝ) (((2 : ℝ) ^ dq q) ^ (q ^ (k - 1) - 1)))
  have hB_compact : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hu_mem : ∀ n, uSeq n ∈ B := by
    intro n i _
    have hm_pos : 0 < mSeq n := by linarith [hm_ge1 n]
    refine ⟨?_, ?_⟩
    · dsimp only [uSeq]
      rw [one_le_inv_mul₀ hm_pos]
      exact hm_le n i
    · dsimp only [uSeq]
      rcases hm_exists n with ⟨j₀, hj₀⟩
      have hbd : ySeq n i ≤ ((2 : ℝ) ^ dq q) ^ (q ^ (k - 1) - 1) * mSeq n := by
        rw [← hj₀]
        exact hyBound n i j₀
      calc (mSeq n)⁻¹ * ySeq n i
          ≤ (mSeq n)⁻¹ * (((2 : ℝ) ^ dq q) ^ (q ^ (k - 1) - 1) * mSeq n) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (le_of_lt hm_pos))
        _ = ((2 : ℝ) ^ dq q) ^ (q ^ (k - 1) - 1) := by
            rw [← mul_assoc, mul_comm (mSeq n)⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt hm_pos),
              mul_one]
  have hu_feas : ∀ n i, uSeq n i ≤ G_KL_q q k (by omega) hk (lamSeq n) (uSeq n) i := by
    intro n i
    have hm_pos : 0 < mSeq n := by linarith [hm_ge1 n]
    have hinv_nonneg : 0 ≤ (mSeq n)⁻¹ := inv_nonneg.mpr (le_of_lt hm_pos)
    dsimp only [uSeq]
    rw [G_KL_q_smul_nonneg (by omega) hk (lamSeq n) hinv_nonneg (ySeq n) i]
    exact mul_le_mul_of_nonneg_left ((hyFeas n).2 i) hinv_nonneg
  rcases hB_compact.tendsto_subseq hu_mem with ⟨cStar, hcStar_mem, φ, hφ_mono, hu_tendsto⟩
  have hlam_sub : Tendsto (lamSeq ∘ φ) atTop (𝓝 L) :=
    hlam_tendsto.comp hφ_mono.tendsto_atTop
  refine ⟨cStar, ⟨fun i => (hcStar_mem i (Set.mem_univ i)).1, ?_⟩,
    fun i => (hcStar_mem i (Set.mem_univ i)).2⟩
  intro i
  have h_lhs : Tendsto (fun n => uSeq (φ n) i) atTop (𝓝 (cStar i)) :=
    (tendsto_pi_nhds.mp hu_tendsto) i
  have h_rhs : Tendsto (fun n => G_KL_q q k (by omega) hk (lamSeq (φ n)) (uSeq (φ n)) i) atTop
      (𝓝 (G_KL_q q k (by omega) hk L cStar i)) :=
    tendsto_G_KL_q (by omega) hk hlam_sub hL_pos hu_tendsto i
  exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall (fun n => hu_feas (φ n) i))

/-- **Generalized `T2` (`lambdaK_q_lt_lamCrit`)**: For every non-Wieferich prime `q ≥ 5` and
`k ≥ 2`, `lambdaK_q q k < lamCrit q` strictly. -/
theorem lambdaK_q_lt_lamCrit {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    lambdaK_q q k (by omega) hk < lamCrit (q : ℝ) := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have hle := lambdaK_q_le_lamCrit hq hq5 hW hk
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    rcases lambdaK_q_attained hq hq5 hW hk with ⟨c, hc, _⟩
    rw [heq] at hc
    exact not_feasible_of_one_le_phiBalance hq hq5 hW hk (lamCrit_mem_Ioo hq4).1
      (le_of_eq (phiBalance_lamCrit hq4).symm) ⟨c, hc⟩

theorem lambdaK_q_mem_Ioo {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    lambdaK_q q k (by omega) hk ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)) :=
  ⟨one_lt_lambdaK_q hq hq5 hW hk, lambdaK_q_lt_lamCrit hq hq5 hW hk⟩

/-! ### Generalized `T3`: universal exact equality, eigenvalue uniqueness, and sharpness -/

lemma continuousAt_f_KL_q_lam {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) {L : ℝ} (hL : 0 < L)
    (c : Fin (q ^ (k - 1)) → ℝ) (i : Fin (q ^ (k - 1))) :
    ContinuousAt (fun lam => f_KL_q q k hq hk lam c i) L := by
  unfold f_KL_q
  cases branchExpQ q i.val with
  | none => exact continuousAt_const
  | some e =>
    exact (continuousAt_id.rpow_const (Or.inl (ne_of_gt hL))).mul continuousAt_const

lemma continuousAt_F_KL_q_lam {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 2 ≤ k)
    {L : ℝ} (hL : 1 < L) (c : Fin (q ^ (k - 1)) → ℝ) (i : Fin (q ^ (k - 1))) :
    ContinuousAt (fun lam => F_KL_q q k hq3 hk lam c i) L := by
  unfold F_KL_q spineInv_q
  have hL_pos : 0 < L := by linarith
  have hq_cont : ContinuousAt (fun lam : ℝ => (lam ^ dq q)⁻¹) L :=
    (continuousAt_id.pow (dq q)).inv₀ (pow_ne_zero _ (ne_of_gt hL_pos))
  rcases inv_dq_mem_Ioo hq hq3 hL with ⟨hr0, hr1⟩
  have hden_ne : 1 - ((L ^ dq q)⁻¹) ^ (q ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos))
  have hpref : ContinuousAt (fun lam : ℝ => (1 - ((lam ^ dq q)⁻¹) ^ (q ^ (k - 1)))⁻¹) L :=
    (continuousAt_const.sub (hq_cont.pow (q ^ (k - 1)))).inv₀ hden_ne
  have hsum : ContinuousAt (fun lam : ℝ =>
      ∑ t : Fin (q ^ (k - 1)),
        ((lam ^ dq q)⁻¹) ^ t.val *
          f_KL_q q k hq3 hk lam c ((shiftQ q k hq3 hk)^[t.val] i)) L := by
    refine Finset.induction_on (s := (Finset.univ : Finset (Fin (q ^ (k - 1))))) ?_ ?_
    · simpa using (continuousAt_const (y := (0 : ℝ)))
    · intro a s ha ih
      have hterm : ContinuousAt (fun lam : ℝ =>
          ((lam ^ dq q)⁻¹) ^ a.val *
            f_KL_q q k hq3 hk lam c ((shiftQ q k hq3 hk)^[a.val] i)) L :=
        (hq_cont.pow a.val).mul (continuousAt_f_KL_q_lam hq3 hk hL_pos c _)
      simp_rw [Finset.sum_insert ha]
      exact hterm.add ih
  exact hpref.mul hsum

/-- **Generalized `T3` (`feasible_at_lambdaK_q_eq`)**: Every feasible vector at `lambdaK_q q k`
satisfies exact equality `c i = G_KL_q q k (lambdaK_q q k) c i` at every residue `i`. -/
theorem feasible_at_lambdaK_q_eq {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    {c : Fin (q ^ (k - 1)) → ℝ}
    (hc : IsFeasible_q q k (by omega) hk (lambdaK_q q k (by omega) hk) c) :
    ∀ i, c i = G_KL_q q k (by omega) hk (lambdaK_q q k (by omega) hk) c i := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  set L := lambdaK_q q k (by omega) hk
  have hL_gt1 : 1 < L := one_lt_lambdaK_q hq hq5 hW hk
  have hL_lt2 : L < 2 := (lambdaK_q_lt_lamCrit hq hq5 hW hk).trans (lamCrit_mem_Ioo hq4).2
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨i₀, hi₀⟩
  have hstrict : ∃ i₀, c i₀ < G_KL_q q k (by omega) hk L c i₀ :=
    ⟨i₀, lt_of_le_of_ne (hc.2 i₀) hi₀⟩
  have hF_gt := F_KL_q_strict_pos_of_strict hq hq5 hW hk hL_gt1 hc.2 hstrict
  have hev : ∀ i, ∀ᶠ lam in 𝓝 L, c i < F_KL_q q k (by omega) hk lam c i := fun i =>
    (continuousAt_F_KL_q_lam hq (by omega) hk hL_gt1 c i).eventually (eventually_gt_nhds (hF_gt i))
  have hev_all : ∀ᶠ lam in 𝓝 L, ∀ i, c i < F_KL_q q k (by omega) hk lam c i :=
    Filter.eventually_all.mpr hev
  rw [Metric.eventually_nhds_iff] at hev_all
  rcases hev_all with ⟨δ, hδ_pos, hδ⟩
  set lam' := min 2 (L + δ / 2)
  have hlam'_gt_L : L < lam' := lt_min hL_lt2 (by linarith)
  have hlam'_gt1 : 1 < lam' := by linarith
  have hlam'_le2 : lam' ≤ 2 := min_le_left _ _
  have hdist : dist lam' L < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have : lam' ≤ L + δ / 2 := min_le_right _ _
    linarith
  have hc_lt_y' := hδ hdist
  set y' := F_KL_q q k (by omega) hk lam' c
  have hy'_ge_c : ∀ i, c i ≤ y' i := fun i => le_of_lt (hc_lt_y' i)
  rcases inv_dq_mem_Ioo hq (by omega) hlam'_gt1 with ⟨hr0, hr1⟩
  have hden' : 1 - ((lam' ^ dq q)⁻¹) ^ (q ^ (k - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos))
  have hy'_feas : IsFeasible_q q k (by omega) hk lam' y' := by
    refine ⟨fun i => (hc.1 i).trans (hy'_ge_c i), fun i => ?_⟩
    have hid := spineInv_q_shift_identity hq hq5 hW hk hden' (f_KL_q q k (by omega) hk lam' c) i
    have hmono := f_KL_q_mono (lam := lam') (by omega) hk (by linarith) hy'_ge_c i
    unfold G_KL_q
    change spineInv_q q k (by omega) hk (lam' ^ dq q)⁻¹ (f_KL_q q k (by omega) hk lam' c) i ≤
      (lam' ^ dq q)⁻¹ *
          spineInv_q q k (by omega) hk (lam' ^ dq q)⁻¹ (f_KL_q q k (by omega) hk lam' c)
            (shiftQ q k (by omega) hk i) +
        f_KL_q q k (by omega) hk lam' y' i
    linarith
  have hmem : lam' ∈ feasibleSet_q q k (by omega) hk := ⟨by linarith, hlam'_le2, y', hy'_feas⟩
  have hlam'_le_L : lam' ≤ L := le_csSup (feasibleSet_q_bddAbove (by omega) hk) hmem
  linarith

/-- Strict superadditivity of `x ↦ x^t` for `t > 1` on positive reals: `x^t + y^t < (x + y)^t`. -/
lemma rpow_add_lt_add_rpow {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 < t) :
    x ^ t + y ^ t < (x + y) ^ t := by
  have hxy : 0 < x + y := by linarith
  set a := x / (x + y)
  set b := y / (x + y)
  have ha0 : 0 < a := div_pos hx hxy
  have hb0 : 0 < b := div_pos hy hxy
  have ha1 : a < 1 := (div_lt_one hxy).mpr (by linarith)
  have hb1 : b < 1 := (div_lt_one hxy).mpr (by linarith)
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div, div_self (ne_of_gt hxy)]
  have hat : a ^ t < a := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 ht
  have hbt : b ^ t < b := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt hb0 hb1 ht
  have hsum : a ^ t + b ^ t < 1 := by linarith
  have hpow_pos : 0 < (x + y) ^ t := Real.rpow_pos_of_pos hxy t
  have hmul := mul_lt_mul_of_pos_right hsum hpow_pos
  rw [one_mul, add_mul, Real.div_rpow (le_of_lt hx) (le_of_lt hxy),
    Real.div_rpow (le_of_lt hy) (le_of_lt hxy),
    div_mul_cancel₀ _ (ne_of_gt hpow_pos), div_mul_cancel₀ _ (ne_of_gt hpow_pos)] at hmul
  exact hmul

/-- Key gauge-power comparison lemma: if `1 < λ₁ < λ₂`, `c₁ > 0` satisfies `G_KL_q λ₁ c₁ ≤ c₁`,
and `c₂ > 0` satisfies `c₂ ≤ G_KL_q λ₂ c₂`, then `False`. -/
theorem no_feasible_gt_of_superfixed {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    {lam1 lam2 : ℝ} (hlam1 : 1 < lam1) (hlt : lam1 < lam2)
    {c1 c2 : Fin (q ^ (k - 1)) → ℝ}
    (hc1_pos : ∀ i, 0 < c1 i) (hc2_pos : ∀ i, 0 < c2 i)
    (hc1 : ∀ i, G_KL_q q k (by omega) hk lam1 c1 i ≤ c1 i)
    (hc2 : ∀ i, c2 i ≤ G_KL_q q k (by omega) hk lam2 c2 i) : False := by
  have hlam1_pos : 0 < lam1 := by linarith
  have hlam2_pos : 0 < lam2 := by linarith
  set t := Real.log lam2 / Real.log lam1
  have hlog1_pos : 0 < Real.log lam1 := Real.log_pos hlam1
  have hlog_lt : Real.log lam1 < Real.log lam2 := Real.log_lt_log hlam1_pos hlt
  have ht_gt1 : 1 < t := (one_lt_div hlog1_pos).mpr hlog_lt
  have ht_pos : 0 < t := by linarith
  have hrpow_t : ∀ w : ℝ, (lam1 ^ w) ^ t = lam2 ^ w := by
    intro w
    rw [← Real.rpow_mul (le_of_lt hlam1_pos), Real.rpow_def_of_pos hlam1_pos,
      Real.rpow_def_of_pos hlam2_pos]
    congr 1
    dsimp only [t]
    field_simp [ne_of_gt hlog1_pos]
  have hinv_dq_t : ((lam1 ^ dq q)⁻¹) ^ t = (lam2 ^ dq q)⁻¹ := by
    have h1 : (lam1 ^ dq q)⁻¹ = lam1 ^ (-(dq q : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hlam1_pos), Real.rpow_natCast]
    have h2 : (lam2 ^ dq q)⁻¹ = lam2 ^ (-(dq q : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hlam2_pos), Real.rpow_natCast]
    rw [h1, h2, hrpow_t]
  have huniv_ne : (Finset.univ : Finset (Fin (q ^ (k - 1)))).Nonempty :=
    ⟨⟨0, Nat.pow_pos hq.pos⟩, Finset.mem_univ _⟩
  let ratio : Fin (q ^ (k - 1)) → ℝ := fun i => c2 i / (c1 i) ^ t
  let M : ℝ := Finset.univ.sup' huniv_ne ratio
  rcases Finset.exists_mem_eq_sup' huniv_ne ratio with ⟨i₀, _, hi₀⟩
  have hM_pos : 0 < M := by
    dsimp only [M]
    rw [hi₀]
    exact div_pos (hc2_pos i₀) (Real.rpow_pos_of_pos (hc1_pos i₀) t)
  have hle_M : ∀ i, c2 i ≤ M * (c1 i) ^ t := by
    intro i
    have h := Finset.le_sup' ratio (Finset.mem_univ i)
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (hc1_pos i) t)).mp h
  have heq_i0 : c2 i₀ = M * (c1 i₀) ^ t := by
    have h : M = c2 i₀ / (c1 i₀) ^ t := hi₀
    rw [h, div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (hc1_pos i₀) t))]
  -- Active vertex contradicts maximality; dead leaf propagates maximality along `shiftQ`.
  have hactive_contra : ∀ i, c2 i = M * (c1 i) ^ t → (branchExpQ q i.val).isSome → False := by
    intro i heqi hact
    cases hbr : branchExpQ q i.val with
    | none => simp [hbr] at hact
    | some e =>
      set r_tgt := tauQOfExp q k (by omega) hk e.val i
      rcases exists_fiberMin_q_eq (by omega) hk c1 r_tgt with ⟨j₀, hj₀⟩
      have hfm2_le : fiberMin_q q k (by omega) hk c2 r_tgt ≤
          M * (fiberMin_q q k (by omega) hk c1 r_tgt) ^ t := by
        rw [hj₀]
        exact (fiberMin_q_le (by omega) hk c2 r_tgt j₀).trans (hle_M _)
      set x := (lam1 ^ dq q)⁻¹ * c1 (shiftQ q k (by omega) hk i)
      set y := lam1 ^ (alphaQ q - ((e.val : ℝ) + 1)) * fiberMin_q q k (by omega) hk c1 r_tgt
      have hx_pos : 0 < x := mul_pos (inv_pos.mpr (pow_pos hlam1_pos _)) (hc1_pos _)
      have hy_pos : 0 < y :=
        mul_pos (Real.rpow_pos_of_pos hlam1_pos _) (fiberMin_q_pos (by omega) hk hc1_pos r_tgt)
      have hxy_le : x + y ≤ c1 i := by
        have h1 := hc1 i
        unfold G_KL_q f_KL_q at h1
        rw [hbr] at h1
        exact h1
      have hstrict_pow : x ^ t + y ^ t < (c1 i) ^ t :=
        (rpow_add_lt_add_rpow hx_pos hy_pos ht_gt1).trans_le
          (Real.rpow_le_rpow (by linarith) hxy_le (le_of_lt ht_pos))
      have hxt : x ^ t = (lam2 ^ dq q)⁻¹ * (c1 (shiftQ q k (by omega) hk i)) ^ t := by
        dsimp only [x]
        rw [Real.mul_rpow (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam1_pos) _))
          (le_of_lt (hc1_pos _)), hinv_dq_t]
      have hyt : y ^ t = lam2 ^ (alphaQ q - ((e.val : ℝ) + 1)) *
          (fiberMin_q q k (by omega) hk c1 r_tgt) ^ t := by
        dsimp only [y]
        rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hlam1_pos _))
          (le_of_lt (fiberMin_q_pos (by omega) hk hc1_pos r_tgt)), hrpow_t]
      have h2 := hc2 i
      unfold G_KL_q f_KL_q at h2
      rw [hbr] at h2
      dsimp only at h2
      have hbound : c2 i ≤ M * (x ^ t + y ^ t) := by
        have h1' : (lam2 ^ dq q)⁻¹ * c2 (shiftQ q k (by omega) hk i) ≤
            (lam2 ^ dq q)⁻¹ * (M * (c1 (shiftQ q k (by omega) hk i)) ^ t) :=
          mul_le_mul_of_nonneg_left (hle_M _) (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam2_pos) _))
        have h2' : lam2 ^ (alphaQ q - ((e.val : ℝ) + 1)) * fiberMin_q q k (by omega) hk c2 r_tgt ≤
            lam2 ^ (alphaQ q - ((e.val : ℝ) + 1)) *
              (M * (fiberMin_q q k (by omega) hk c1 r_tgt) ^ t) :=
          mul_le_mul_of_nonneg_left hfm2_le (le_of_lt (Real.rpow_pos_of_pos hlam2_pos _))
        rw [hxt, hyt]
        linarith
      have hlt_M : M * (x ^ t + y ^ t) < M * (c1 i) ^ t :=
        mul_lt_mul_of_pos_left hstrict_pow hM_pos
      linarith
  have hdead_step : ∀ i, c2 i = M * (c1 i) ^ t → branchExpQ q i.val = none →
      c2 (shiftQ q k (by omega) hk i) = M * (c1 (shiftQ q k (by omega) hk i)) ^ t := by
    intro i heqi hnone
    have h1 := hc1 i
    have h2 := hc2 i
    unfold G_KL_q f_KL_q at h1 h2
    rw [hnone] at h1 h2
    dsimp only at h1 h2
    rw [add_zero] at h1 h2
    have h1t : (lam2 ^ dq q)⁻¹ * (c1 (shiftQ q k (by omega) hk i)) ^ t ≤ (c1 i) ^ t := by
      have hp := Real.rpow_le_rpow
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam1_pos) _)) (le_of_lt (hc1_pos _)))
        h1 (le_of_lt ht_pos)
      rwa [Real.mul_rpow (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam1_pos) _))
        (le_of_lt (hc1_pos _)), hinv_dq_t] at hp
    have hM1 : (lam2 ^ dq q)⁻¹ * (M * (c1 (shiftQ q k (by omega) hk i)) ^ t) ≤ M * (c1 i) ^ t := by
      have := mul_le_mul_of_nonneg_left h1t (le_of_lt hM_pos)
      linarith
    have hle_sh := hle_M (shiftQ q k (by omega) hk i)
    have hpos_coef : 0 < (lam2 ^ dq q)⁻¹ := inv_pos.mpr (pow_pos hlam2_pos _)
    have heq_mul : (lam2 ^ dq q)⁻¹ * c2 (shiftQ q k (by omega) hk i) =
        (lam2 ^ dq q)⁻¹ * (M * (c1 (shiftQ q k (by omega) hk i)) ^ t) := by
      have hle_mul := mul_le_mul_of_nonneg_left hle_sh (le_of_lt hpos_coef)
      linarith
    exact mul_left_cancel₀ (ne_of_gt hpos_coef) heq_mul
  -- Reach an active vertex along the single `shiftQ` orbit from `i₀`.
  have hdq_pos : 0 < dq q := dq_pos hq (by omega)
  rcases (existsUnique_mod_q_of_branchExpQ hq (by omega) ⟨0, hdq_pos⟩).exists with ⟨r0, hr0_br⟩
  have hr0_lt : r0.val < q ^ (k - 1) := by
    calc r0.val < q := r0.isLt
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (k - 1) := Nat.pow_le_pow_right hq.pos (by omega)
  let i_act : Fin (q ^ (k - 1)) := ⟨r0.val, hr0_lt⟩
  have hi_act : (branchExpQ q i_act.val).isSome := by simp [i_act, hr0_br]
  rcases shiftQ_orbit_surj hq hq5 hW hk i₀ i_act with ⟨n, _, hn⟩
  have hprop : ∀ m : Nat, m ≤ n → c2 ((shiftQ q k (by omega) hk)^[m] i₀) =
      M * (c1 ((shiftQ q k (by omega) hk)^[m] i₀)) ^ t := by
    intro m hm
    induction m with
    | zero => simpa using heq_i0
    | succ m ih =>
      have hm' := ih (by omega)
      cases hbr : branchExpQ q ((shiftQ q k (by omega) hk)^[m] i₀).val with
      | some e =>
        exfalso
        exact hactive_contra _ hm' (by simp [hbr])
      | none =>
        rw [Function.iterate_succ_apply']
        exact hdead_step _ hm' hbr
  have heq_act := hprop n (le_refl n)
  rw [hn] at heq_act
  exact hactive_contra i_act heq_act hi_act

/-- **Uniqueness of `lambdaK_q`**: For every non-Wieferich prime `q ≥ 5` and `k ≥ 2`,
`lambdaK_q q k` is the UNIQUE `λ > 1` admitting a strictly positive fixed point
`c = G_KL_q q k λ c`. -/
theorem lambdaK_q_unique {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    {lam : ℝ} (hlam : 1 < lam) {c : Fin (q ^ (k - 1)) → ℝ}
    (hc_pos : ∀ i, 0 < c i) (hc_eq : ∀ i, c i = G_KL_q q k (by omega) hk lam c i) :
    lam = lambdaK_q q k (by omega) hk := by
  set L := lambdaK_q q k (by omega) hk
  have hL_gt1 : 1 < L := one_lt_lambdaK_q hq hq5 hW hk
  rcases lambdaK_q_attained hq hq5 hW hk with ⟨cStar, hcStar, _⟩
  have hcStar_eq := feasible_at_lambdaK_q_eq hq hq5 hW hk hcStar
  have hcStar_pos : ∀ i, 0 < cStar i := fun i => by linarith [hcStar.1 i]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact no_feasible_gt_of_superfixed hq hq5 hW hk hlam hlt hc_pos hcStar_pos
      (fun i => le_of_eq (hc_eq i).symm) (fun i => le_of_eq (hcStar_eq i))
  · exact no_feasible_gt_of_superfixed hq hq5 hW hk hL_gt1 hgt hcStar_pos hc_pos
      (fun i => le_of_eq (hcStar_eq i).symm) (fun i => le_of_eq (hc_eq i))

/-- Existence and uniqueness of `lambdaK_q q k ∈ (1, lamCrit q)` admitting a positive fixed point
of `G_KL_q q k`. -/
theorem existsUnique_lambdaK_q {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    ∃! lam : ℝ, lam ∈ Set.Ioo (1 : ℝ) (lamCrit (q : ℝ)) ∧
      ∃ c : Fin (q ^ (k - 1)) → ℝ, (∀ i, 0 < c i) ∧
        (∀ i, c i = G_KL_q q k (by omega) hk lam c i) := by
  rcases lambdaK_q_attained hq hq5 hW hk with ⟨cStar, hcStar, _⟩
  refine ⟨lambdaK_q q k (by omega) hk,
    ⟨lambdaK_q_mem_Ioo hq hq5 hW hk, cStar, fun i => by linarith [hcStar.1 i],
      feasible_at_lambdaK_q_eq hq hq5 hW hk hcStar⟩, ?_⟩
  intro lam ⟨hmem, c, hc_pos, hc_eq⟩
  exact lambdaK_q_unique hq hq5 hW hk hmem.1 hc_pos hc_eq

/-- Exact generalized Krasikov–Lagarias exponential test function `φ_{q,k}^i(y) = c(i) · λ_k(q)^y`. -/
def phiExact_q (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) (c : Fin (q ^ (k - 1)) → ℝ)
    (i : Fin (q ^ (k - 1))) (y : ℝ) : ℝ :=
  c i * (lambdaK_q q k hq hk) ^ y

/-- **Generalized `T3` Sharpness (`sharpness_exact_solution_Ik_q`)**: For every non-Wieferich
prime `q ≥ 5`, `k ≥ 2`, and feasible `c` at `λ_k(q)`, `phiExact_q` is strictly positive, monotone,
and solves the generalized min-form difference system `I_{q,k}` with exact equality for all `y`. -/
theorem sharpness_exact_solution_Ik_q {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    {c : Fin (q ^ (k - 1)) → ℝ}
    (hc : IsFeasible_q q k (by omega) hk (lambdaK_q q k (by omega) hk) c) :
    (∀ i y, 0 < phiExact_q q k (by omega) hk c i y) ∧
    (∀ i, Monotone (phiExact_q q k (by omega) hk c i)) ∧
    (∀ i y,
      match branchExpQ q i.val with
      | some e =>
        phiExact_q q k (by omega) hk c i y =
          phiExact_q q k (by omega) hk c (shiftQ q k (by omega) hk i) (y - (dq q : ℝ)) +
            fiberMin_q q k (by omega) hk
              (fun j => phiExact_q q k (by omega) hk c j (y + alphaQ q - ((e.val : ℝ) + 1)))
              (tauQOfExp q k (by omega) hk e.val i)
      | none =>
        phiExact_q q k (by omega) hk c i y =
          phiExact_q q k (by omega) hk c (shiftQ q k (by omega) hk i) (y - (dq q : ℝ))) := by
  set L := lambdaK_q q k (by omega) hk
  have hL_gt1 : 1 < L := one_lt_lambdaK_q hq hq5 hW hk
  have hL_pos : 0 < L := by linarith
  have heq_all := feasible_at_lambdaK_q_eq hq hq5 hW hk hc
  refine ⟨?_, ?_, ?_⟩
  · intro i y
    exact mul_pos (by linarith [hc.1 i]) (Real.rpow_pos_of_pos hL_pos y)
  · intro i y1 y2 hle
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_of_lt hL_gt1) hle) (by linarith [hc.1 i])
  · intro i y
    have hci := heq_all i
    have hshift_rpow : (L ^ dq q)⁻¹ * L ^ y = L ^ (y - (dq q : ℝ)) := by
      have hneg : (L ^ dq q)⁻¹ = L ^ (-(dq q : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hL_pos), Real.rpow_natCast]
      rw [hneg, ← Real.rpow_add hL_pos]
      congr 1; ring
    unfold G_KL_q f_KL_q at hci
    cases hbr : branchExpQ q i.val with
    | none =>
      rw [hbr] at hci
      dsimp only at hci
      rw [add_zero] at hci
      dsimp only
      unfold phiExact_q
      calc c i * L ^ y = ((L ^ dq q)⁻¹ * c (shiftQ q k (by omega) hk i)) * L ^ y := by rw [hci]
        _ = c (shiftQ q k (by omega) hk i) * ((L ^ dq q)⁻¹ * L ^ y) := by ring
        _ = c (shiftQ q k (by omega) hk i) * L ^ (y - (dq q : ℝ)) := by rw [hshift_rpow]
    | some e =>
      rw [hbr] at hci
      dsimp only at hci ⊢
      have hrpow_e : L ^ (alphaQ q - ((e.val : ℝ) + 1)) * L ^ y =
          L ^ (y + alphaQ q - ((e.val : ℝ) + 1)) := by
        rw [← Real.rpow_add hL_pos]
        congr 1; ring
      have hmin_scale :
          fiberMin_q q k (by omega) hk
              (fun j => phiExact_q q k (by omega) hk c j (y + alphaQ q - ((e.val : ℝ) + 1)))
              (tauQOfExp q k (by omega) hk e.val i) =
            L ^ (y + alphaQ q - ((e.val : ℝ) + 1)) *
              fiberMin_q q k (by omega) hk c (tauQOfExp q k (by omega) hk e.val i) := by
        have hfun :
            (fun j => phiExact_q q k (by omega) hk c j (y + alphaQ q - ((e.val : ℝ) + 1))) =
            (fun j => L ^ (y + alphaQ q - ((e.val : ℝ) + 1)) * c j) := by
          funext j
          unfold phiExact_q
          ring
        rw [hfun, fiberMin_q_smul_nonneg (by omega) hk
          (le_of_lt (Real.rpow_pos_of_pos hL_pos _))]
      rw [hmin_scale]
      unfold phiExact_q
      calc c i * L ^ y
          = ((L ^ dq q)⁻¹ * c (shiftQ q k (by omega) hk i) +
              L ^ (alphaQ q - ((e.val : ℝ) + 1)) *
                fiberMin_q q k (by omega) hk c (tauQOfExp q k (by omega) hk e.val i)) * L ^ y := by
            rw [hci]
        _ = c (shiftQ q k (by omega) hk i) * ((L ^ dq q)⁻¹ * L ^ y) +
              (L ^ (alphaQ q - ((e.val : ℝ) + 1)) * L ^ y) *
                fiberMin_q q k (by omega) hk c (tauQOfExp q k (by omega) hk e.val i) := by ring
        _ = c (shiftQ q k (by omega) hk i) * L ^ (y - (dq q : ℝ)) +
              L ^ (y + alphaQ q - ((e.val : ℝ) + 1)) *
                fiberMin_q q k (by omega) hk c (tauQOfExp q k (by omega) hk e.val i) := by
            rw [hshift_rpow, hrpow_e]

/-- No exponential lower bound `Δ · μ^y` with `Δ > 0` and `μ > λ_k(q)` can hold for `phiExact_q`. -/
theorem sharpness_no_larger_exponent_q {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    {c : Fin (q ^ (k - 1)) → ℝ} (i : Fin (q ^ (k - 1))) {Δ μ : ℝ}
    (hΔ : 0 < Δ) (hμ : lambdaK_q q k (by omega) hk < μ) :
    ¬ (∀ y : ℝ, 2 ≤ y → Δ * μ ^ y ≤ phiExact_q q k (by omega) hk c i y) := by
  intro hbound
  set L := lambdaK_q q k (by omega) hk
  have hL_pos : 0 < L := by linarith [one_lt_lambdaK_q hq hq5 hW hk]
  have hratio_gt1 : 1 < μ / L := (one_lt_div hL_pos).mpr hμ
  set x := μ / L - 1
  have hx_pos : 0 < x := by linarith
  rcases exists_nat_gt (max 2 ((c i / Δ) / x)) with ⟨n, hn⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := le_of_lt ((le_max_left _ _).trans_lt hn)
  have hn_big : (c i / Δ) / x < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hbern : 1 + (n : ℝ) * x ≤ (μ / L) ^ n := by
    have h1 : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := one_add_mul_le_pow (by linarith) n
    simpa [x] using h1
  have hpow_gt : c i / Δ < (μ / L) ^ n := by
    have hnx : c i / Δ < (n : ℝ) * x := by
      have := (div_lt_iff₀ hx_pos).mp hn_big
      linarith
    linarith
  have hbn := hbound (n : ℝ) hn2
  unfold phiExact_q at hbn
  rw [Real.rpow_natCast, Real.rpow_natCast] at hbn
  have hdiv_le : (μ / L) ^ n ≤ c i / Δ := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hL_pos n) hΔ]
    linarith
  linarith

/-! ### Generalized `T4`: Strict monotonicity `lambdaK_q q k < lambdaK_q q (k + 1)` -/

lemma fiberConst_q_of_lambdaK_eq {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    (heq : lambdaK_q q (k + 1) (by omega) (by omega) = lambdaK_q q k (by omega) hk)
    {c : Fin (q ^ (k - 1)) → ℝ}
    (hc : IsFeasible_q q k (by omega) hk (lambdaK_q q k (by omega) hk) c) :
    ∀ r j, c (liftQ q k (by omega) hk r j) = fiberMin_q q k (by omega) hk c r := by
  set L := lambdaK_q q k (by omega) hk
  have hL_pos : 0 < L := by linarith [one_lt_lambdaK_q hq hq5 hW hk]
  let u : Fin (q ^ k) → ℝ := fun i => c (projQ q (k + 1) (by omega) (by omega) i)
  have hu_feas : IsFeasible_q q (k + 1) (by omega) (by omega) L u :=
    isFeasible_q_lift hq (by omega) hk (le_of_lt hL_pos) hc
  have hu_eq : ∀ M : Fin (q ^ k), u M = G_KL_q q (k + 1) (by omega) (by omega) L u M := by
    have h := feasible_at_lambdaK_q_eq hq hq5 hW (k := k + 1) (by omega) (heq.symm ▸ hu_feas)
    simpa [heq] using h
  have hc_eq := feasible_at_lambdaK_q_eq hq hq5 hW hk hc
  have hdq_pos : 0 < dq q := dq_pos hq (by omega)
  let e0 : Fin (dq q) := ⟨0, hdq_pos⟩
  intro r t
  rcases (tauQOfExp_bijective hq (by omega) hk e0).2 r with ⟨⟨m, hm_br⟩, htau_m⟩
  rcases tauQOfExp_lift_coverage hq (by omega) (k := k + 1) (by omega) hm_br t with ⟨j, hj⟩
  set M := liftQ q (k + 1) (by omega) (by omega) m j
  have hM_eq := hu_eq M
  have hm_eq := hc_eq m
  have huM : u M = c m := by simp only [u, M, projQ_liftQ]
  have hu_sh : u (shiftQ q (k + 1) (by omega) (by omega) M) = c (shiftQ q k (by omega) hk m) := by
    simp only [u, M]
    congr 1
    rw [projQ_shiftQ (by omega) (by omega), projQ_liftQ]
    rfl
  have hM_br : branchExpQ q M.val = some e0 := by
    dsimp only [M]
    rw [branchExpQ_liftQ (k := k + 1) (by omega) (by omega) m j, hm_br]
  have hfm : fiberMin_q q (k + 1) (by omega) (by omega) u
      (tauQOfExp q (k + 1) (by omega) (by omega) e0.val M) =
      c (tauQOfExp q (k + 1) (by omega) (by omega) e0.val M) :=
    fiberMin_q_lift_const (q := q) (k := k) (by omega) hk c
      (tauQOfExp q (k + 1) (by omega) (by omega) e0.val M)
  unfold G_KL_q f_KL_q at hM_eq hm_eq
  rw [hM_br] at hM_eq
  rw [hm_br] at hm_eq
  dsimp only at hM_eq hm_eq
  rw [huM, hu_sh, hfm] at hM_eq
  have hpow_pos : 0 < L ^ (alphaQ q - ((e0.val : ℝ) + 1)) := Real.rpow_pos_of_pos hL_pos _
  have hprod : L ^ (alphaQ q - ((e0.val : ℝ) + 1)) *
        c (tauQOfExp q (k + 1) (by omega) (by omega) e0.val M) =
      L ^ (alphaQ q - ((e0.val : ℝ) + 1)) *
        fiberMin_q q k (by omega) hk c (tauQOfExp q k (by omega) hk e0.val m) :=
    add_left_cancel (hM_eq.symm.trans hm_eq)
  have hcancel := mul_left_cancel₀ (ne_of_gt hpow_pos) hprod
  rw [hj] at hcancel
  dsimp only at htau_m
  change c (liftQ q k (by omega) hk (tauQOfExp q k (by omega) hk e0.val m) t) =
    fiberMin_q q k (by omega) hk c (tauQOfExp q k (by omega) hk e0.val m) at hcancel
  rw [htau_m] at hcancel
  exact hcancel

/-- **Generalized `T4` (`lambdaK_q_strictMono`)**: For every non-Wieferich prime `q ≥ 5` and
`k ≥ 2`, `lambdaK_q q k < lambdaK_q q (k + 1)` strictly. -/
theorem lambdaK_q_strictMono {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    lambdaK_q q k (by omega) hk < lambdaK_q q (k + 1) (by omega) (by omega) := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  induction k, hk using Nat.le_induction with
  | base =>
    by_contra hnot
    have heq : lambdaK_q q 3 (by omega) (by omega) = lambdaK_q q 2 (by omega) (by omega) :=
      le_antisymm (by linarith) (lambdaK_q_mono hq hq5 hW (by omega))
    rcases lambdaK_q_attained hq hq5 hW (k := 2) (by omega) with ⟨c, hc, _⟩
    have hconst := fiberConst_q_of_lambdaK_eq hq hq5 hW (k := 2) (by omega) heq hc
    exact not_fiberConst_q_at_k2 hq (by omega) (one_lt_lambdaK_q hq hq5 hW (k := 2) (by omega))
      hc hconst
  | succ k hk ih =>
    by_contra hnot
    have heq : lambdaK_q q (k + 1 + 1) (by omega) (by omega) =
        lambdaK_q q (k + 1) (by omega) (by omega) :=
      le_antisymm (by linarith) (lambdaK_q_mono hq hq5 hW (by omega))
    rcases lambdaK_q_attained hq hq5 hW (k := k + 1) (by omega) with ⟨c, hc, _⟩
    have hconst := fiberConst_q_of_lambdaK_eq hq hq5 hW (k := k + 1) (by omega) heq hc
    have hdesc := descent_of_fiberConst_q hq (by omega) (by omega) (by omega) hc hconst
    have hmem : lambdaK_q q (k + 1) (by omega) (by omega) ∈ feasibleSet_q q k (by omega) hk :=
      ⟨le_of_lt (one_lt_lambdaK_q hq hq5 hW (by omega)),
        le_of_lt ((lambdaK_q_lt_lamCrit hq hq5 hW (by omega)).trans (lamCrit_mem_Ioo hq4).2),
        _, hdesc⟩
    have hle : lambdaK_q q (k + 1) (by omega) (by omega) ≤ lambdaK_q q k (by omega) hk :=
      le_csSup (feasibleSet_q_bddAbove (by omega) hk) hmem
    linarith

/-! ## 6. Exact Linearized `A`-Duality & Tilted Finite Syracuse Measure (`A_KL_q_rhoTilted_fixed`) -/

/-- Uniform `q`-lift fiber average `(1/q) ∑_{j : Fin q} v (liftQ r j)`. -/
def fiberAvg_q (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) (v : Fin (q ^ (k - 1)) → ℝ)
    (r : Fin (q ^ (k - 2))) : ℝ :=
  (1 / (q : ℝ)) * ∑ j : Fin q, v (liftQ q k hq hk r j)

/-- Linearized fiber-average Krasikov–Lagarias operator `A_KL_q` on `Fin (q^(k-1)) → ℝ`
evaluated at the critical eigenvalue `λ = lamCrit q`. -/
def A_KL_q (q k : Nat) (hq : 3 ≤ q) (hk : 2 ≤ k) (v : Fin (q ^ (k - 1)) → ℝ)
    (i : Fin (q ^ (k - 1))) : ℝ :=
  ((lamCrit (q : ℝ)) ^ dq q)⁻¹ * v (shiftQ q k hq hk i) +
    match branchExpQ q i.val with
    | some e => (lamCrit (q : ℝ)) ^ (alphaQ q - ((e.val : ℝ) + 1)) *
        fiberAvg_q q k hq hk v (tauQOfExp q k hq hk e.val i)
    | none => 0

lemma inv_lamCrit_pow_dq (q : Nat) :
    ((lamCrit (q : ℝ)) ^ dq q)⁻¹ = (1 - rhoCrit (q : ℝ)) ^ dq q := by
  rw [one_sub_rhoCrit_eq_inv_lamCrit, inv_pow]

lemma lamCrit_branch_weight {q : Nat} (hq5 : 5 ≤ q) (e : Nat) :
    (lamCrit (q : ℝ)) ^ (alphaQ q - ((e : ℝ) + 1)) =
      (q : ℝ) * rhoCrit (q : ℝ) * (1 - rhoCrit (q : ℝ)) ^ e := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  set L := lamCrit (q : ℝ)
  have hL_pos : 0 < L := by linarith [(lamCrit_mem_Ioo hq4).1]
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hphi := phiBalance_lamCrit hq4
  unfold phiBalance at hphi
  change (q : ℝ) * (L - 1) / L ^ alphaQ q = 1 at hphi
  have hpow_pos : 0 < L ^ alphaQ q := Real.rpow_pos_of_pos hL_pos _
  have hL_alpha : L ^ alphaQ q = (q : ℝ) * (L - 1) :=
    ((div_eq_one_iff_eq (ne_of_gt hpow_pos)).mp hphi).symm
  rw [Real.rpow_sub hL_pos, Real.rpow_add hL_pos, Real.rpow_natCast, Real.rpow_one,
    hL_alpha, one_sub_rhoCrit_eq_inv_lamCrit, rhoCrit_eq_one_sub_inv_lamCrit]
  change (q : ℝ) * (L - 1) / (L ^ e * L) = (q : ℝ) * (1 - L⁻¹) * (L⁻¹) ^ e
  rw [inv_pow]
  field_simp [hL_ne]

lemma A_KL_q_eq_tilted {q k : Nat} (hq5 : 5 ≤ q) (hk : 2 ≤ k)
    (v : Fin (q ^ (k - 1)) → ℝ) (i : Fin (q ^ (k - 1))) :
    A_KL_q q k (by omega) hk v i =
      (1 - rhoCrit (q : ℝ)) ^ dq q * v (shiftQ q k (by omega) hk i) +
        match branchExpQ q i.val with
        | some e => rhoCrit (q : ℝ) * (1 - rhoCrit (q : ℝ)) ^ e.val *
            ∑ j : Fin q, v (liftQ q k (by omega) hk (tauQOfExp q k (by omega) hk e.val i) j)
        | none => 0 := by
  unfold A_KL_q fiberAvg_q
  rw [inv_lamCrit_pow_dq]
  congr 1
  cases branchExpQ q i.val with
  | none => rfl
  | some e =>
    dsimp only
    rw [lamCrit_branch_weight hq5 e.val]
    have hqne : (q : ℝ) ≠ 0 := by positivity
    field_simp [hqne]

lemma geom_rho_sum (d : Nat) (ρ : ℝ) :
    ∑ e : Fin d, ρ * (1 - ρ) ^ e.val = 1 - (1 - ρ) ^ d := by
  rw [Fin.sum_univ_eq_sum_range (fun t => ρ * (1 - ρ) ^ t) d]
  have hterm : ∑ t ∈ Finset.range d, ρ * (1 - ρ) ^ t =
      ∑ t ∈ Finset.range d, ((1 - ρ) ^ t - (1 - ρ) ^ (t + 1)) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pow_succ']
    ring
  rw [hterm, sum_range_sub_shift (fun t => (1 - ρ) ^ t) d, pow_zero]

lemma A_KL_q_sub {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k)
    (v w : Fin (q ^ (k - 1)) → ℝ) (i : Fin (q ^ (k - 1))) :
    A_KL_q q k hq hk (fun j => v j - w j) i = A_KL_q q k hq hk v i - A_KL_q q k hq hk w i := by
  unfold A_KL_q fiberAvg_q
  cases branchExpQ q i.val with
  | none => dsimp only; ring
  | some e =>
    dsimp only
    rw [Finset.sum_sub_distrib]
    ring

lemma A_KL_q_smul {q k : Nat} (hq : 3 ≤ q) (hk : 2 ≤ k) (t : ℝ)
    (v : Fin (q ^ (k - 1)) → ℝ) (i : Fin (q ^ (k - 1))) :
    A_KL_q q k hq hk (fun j => t * v j) i = t * A_KL_q q k hq hk v i := by
  unfold A_KL_q fiberAvg_q
  cases branchExpQ q i.val with
  | none => dsimp only; ring
  | some e =>
    dsimp only
    rw [← Finset.mul_sum]
    ring

/-- **Column-stochasticity of `A_KL_q`**: total sum over `[q^k]` is preserved identically for
every non-Wieferich prime `q ≥ 5` and `k ≥ 2`. -/
theorem A_KL_q_sum_preserve {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    (v : Fin (q ^ (k - 1)) → ℝ) :
    ∑ i : Fin (q ^ (k - 1)), A_KL_q q k (by omega) hk v i = ∑ i : Fin (q ^ (k - 1)), v i := by
  set ρ := rhoCrit (q : ℝ)
  have hcongr : ∑ i : Fin (q ^ (k - 1)), A_KL_q q k (by omega) hk v i =
      ∑ i : Fin (q ^ (k - 1)),
        ((1 - ρ) ^ dq q * v (shiftQ q k (by omega) hk i) +
          ∑ e : Fin (dq q),
            if branchExpQ q i.val = some e then
              ρ * (1 - ρ) ^ e.val *
                ∑ j : Fin q, v (liftQ q k (by omega) hk (tauQOfExp q k (by omega) hk e.val i) j)
            else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [A_KL_q_eq_tilted hq5 hk v i]
    congr 1
    cases hbr : branchExpQ q i.val with
    | none => simp
    | some e0 =>
      rw [Finset.sum_eq_single e0]
      · dsimp only [ρ]; simp
      · intro e _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ e0)).elim
  rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum,
    Fintype.sum_bijective _ (shiftQ_bijective hq hq5 hW hk) _ _ (fun _ => rfl),
    Finset.sum_comm]
  have hinner : ∀ e : Fin (dq q),
      ∑ i : Fin (q ^ (k - 1)),
          (if branchExpQ q i.val = some e then
            ρ * (1 - ρ) ^ e.val *
              ∑ j : Fin q, v (liftQ q k (by omega) hk (tauQOfExp q k (by omega) hk e.val i) j)
          else 0) =
        ρ * (1 - ρ) ^ e.val * ∑ i : Fin (q ^ (k - 1)), v i := by
    intro e
    rw [sum_filter_tauQOfExp hq (by omega) hk e
      (fun r => ρ * (1 - ρ) ^ e.val * ∑ j : Fin q, v (liftQ q k (by omega) hk r j)),
      ← Finset.mul_sum, sum_fiberQ_eq (by omega) hk v]
  simp_rw [hinner, ← Finset.sum_mul, geom_rho_sum]
  ring

/-- **1-dimensionality of the eigenvalue-1 right eigenspace of `A_KL_q`**: any fixed point `w` of
`A_KL_q` is a scalar multiple of any strictly positive fixed point `v`. -/
theorem A_KL_q_eigenvector_unique {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k)
    {v w : Fin (q ^ (k - 1)) → ℝ}
    (hv : A_KL_q q k (by omega) hk v = v) (hw : A_KL_q q k (by omega) hk w = w)
    (hv_pos : ∀ i, 0 < v i) :
    ∃ t : ℝ, ∀ i, w i = t * v i := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  have hρ := rhoCrit_mem_Ioo hq4
  have huniv_ne : (Finset.univ : Finset (Fin (q ^ (k - 1)))).Nonempty :=
    ⟨⟨0, Nat.pow_pos hq.pos⟩, Finset.mem_univ _⟩
  let r : Fin (q ^ (k - 1)) → ℝ := fun i => w i / v i
  let t : ℝ := Finset.univ.sup' huniv_ne r
  rcases Finset.exists_mem_eq_sup' huniv_ne r with ⟨i₀, _, hi₀⟩
  let u : Fin (q ^ (k - 1)) → ℝ := fun i => t * v i - w i
  have hu_nonneg : ∀ i, 0 ≤ u i := by
    intro i
    have hle : w i / v i ≤ t := Finset.le_sup' r (Finset.mem_univ i)
    have hmul := (div_le_iff₀ (hv_pos i)).mp hle
    dsimp only [u]; linarith
  have hu_i0 : u i₀ = 0 := by
    dsimp only [u]
    have ht_eq : t = w i₀ / v i₀ := hi₀
    rw [ht_eq, div_mul_cancel₀ _ (ne_of_gt (hv_pos i₀)), sub_self]
  have hu_fix : ∀ i, A_KL_q q k (by omega) hk u i = u i := by
    intro i
    dsimp only [u]
    rw [A_KL_q_sub, A_KL_q_smul, hv, hw]
  have hstep : ∀ i, u i = 0 → u (shiftQ q k (by omega) hk i) = 0 := by
    intro i hui
    have hfix := hu_fix i
    rw [hui, A_KL_q_eq_tilted hq5 hk] at hfix
    have hbr_nonneg :
        0 ≤ match branchExpQ q i.val with
          | some e => rhoCrit (q : ℝ) * (1 - rhoCrit (q : ℝ)) ^ e.val *
              ∑ j : Fin q, u (liftQ q k (by omega) hk (tauQOfExp q k (by omega) hk e.val i) j)
          | none => 0 := by
      cases branchExpQ q i.val with
      | none => exact le_refl 0
      | some e =>
        exact mul_nonneg (mul_nonneg (le_of_lt hρ.1) (pow_nonneg (by linarith [hρ.2]) _))
          (Finset.sum_nonneg (fun _ _ => hu_nonneg _))
    have h1mr_pos : 0 < (1 - rhoCrit (q : ℝ)) ^ dq q := pow_pos (by linarith [hρ.2]) _
    have hsh_nonneg := hu_nonneg (shiftQ q k (by omega) hk i)
    have hprod_le : (1 - rhoCrit (q : ℝ)) ^ dq q * u (shiftQ q k (by omega) hk i) ≤ 0 := by linarith
    have hprod_ge : 0 ≤ (1 - rhoCrit (q : ℝ)) ^ dq q * u (shiftQ q k (by omega) hk i) :=
      mul_nonneg (le_of_lt h1mr_pos) hsh_nonneg
    have hprod_eq : (1 - rhoCrit (q : ℝ)) ^ dq q * u (shiftQ q k (by omega) hk i) = 0 :=
      le_antisymm hprod_le hprod_ge
    exact (mul_eq_zero.mp hprod_eq).resolve_left (ne_of_gt h1mr_pos)
  have hiter : ∀ n : Nat, u ((shiftQ q k (by omega) hk)^[n] i₀) = 0 := by
    intro n
    induction n with
    | zero => simpa using hu_i0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  refine ⟨t, fun i => ?_⟩
  rcases shiftQ_orbit_surj hq hq5 hW hk i₀ i with ⟨n, _, hn⟩
  have hui : u i = 0 := by rw [← hn]; exact hiter n
  dsimp only [u] at hui
  linarith

/-! ### Recursive tilted finite Syracuse base-coset vector `rhoTilted` -/

/-- Tilted spine-folded branch forcing term at level `n + 2` from level `n + 1`. -/
def tiltedBranch (q : Nat) (hq : 3 ≤ q) (ρ : ℝ) (n : Nat) (prev : Fin (q ^ n) → ℝ)
    (j : Fin (q ^ (n + 1))) : ℝ :=
  match branchExpQ q j.val with
  | some e => ρ * (1 - ρ) ^ e.val * prev (tauQOfExp q (n + 2) hq (by omega) e.val j)
  | none => 0

/-- Recursive tilted finite Syracuse base-coset vector on `[q^(n+1)] = Fin (q^n)`. -/
def rhoTiltedAux (q : Nat) (hq : 3 ≤ q) (ρ : ℝ) : (n : Nat) → Fin (q ^ n) → ℝ
  | 0, _ => ρ / (1 - (1 - ρ) ^ dq q)
  | n + 1, i =>
    spineInv_q q (n + 2) hq (by omega) ((1 - ρ) ^ dq q)
      (tiltedBranch q hq ρ n (rhoTiltedAux q hq ρ n)) i

/-- Tilted finite Syracuse base-coset vector `rhoTilted q hq ρ k hk` on `[q^k]` (`k ≥ 1`). -/
def rhoTilted (q : Nat) (hq : 3 ≤ q) (ρ : ℝ) (k : Nat) (_hk : 1 ≤ k) :
    Fin (q ^ (k - 1)) → ℝ :=
  rhoTiltedAux q hq ρ (k - 1)

lemma one_sub_rho_pow_dq_mem_Ioo {q : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < (1 - ρ) ^ dq q ∧ (1 - ρ) ^ dq q < 1 :=
  ⟨pow_pos (by linarith) _, pow_lt_one₀ (by linarith) (by linarith) (ne_of_gt (dq_pos hq hq3))⟩

lemma rhoTiltedAux_step {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (n : Nat) (i : Fin (q ^ (n + 1))) :
    rhoTiltedAux q (by omega) ρ (n + 1) i -
      (1 - ρ) ^ dq q * rhoTiltedAux q (by omega) ρ (n + 1) (shiftQ q (n + 2) (by omega) (by omega) i) =
      tiltedBranch q (by omega) ρ n (rhoTiltedAux q (by omega) ρ n) i := by
  rcases one_sub_rho_pow_dq_mem_Ioo hq (by omega) hρ0 hρ1 with ⟨hr0, hr1⟩
  have hden : 1 - ((1 - ρ) ^ dq q) ^ (q ^ (n + 2 - 1)) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos))
  unfold rhoTiltedAux
  exact spineInv_q_shift_identity hq hq5 hW (k := n + 2) (by omega) hden
    (tiltedBranch q (by omega) ρ n (rhoTiltedAux q (by omega) ρ n)) i

lemma rhoTiltedAux_pos {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (n : Nat) : ∀ i : Fin (q ^ n), 0 < rhoTiltedAux q (by omega) ρ n i := by
  rcases one_sub_rho_pow_dq_mem_Ioo hq (by omega) hρ0 hρ1 with ⟨hr0, hr1⟩
  induction n with
  | zero =>
    intro i
    unfold rhoTiltedAux
    exact div_pos hρ0 (by linarith)
  | succ n ih =>
    intro i
    unfold rhoTiltedAux
    refine spineInv_q_pos_of_nonneg_of_pos hq hq5 hW (k := n + 2) (by omega) hr0 hr1 ?_ ?_ i
    · intro j
      unfold tiltedBranch
      cases branchExpQ q j.val with
      | none => exact le_refl 0
      | some e =>
        exact mul_nonneg (mul_nonneg (le_of_lt hρ0) (pow_nonneg (by linarith) _))
          (le_of_lt (ih _))
    · have hdq_pos : 0 < dq q := dq_pos hq (by omega)
      rcases (existsUnique_mod_q_of_branchExpQ hq (by omega) ⟨0, hdq_pos⟩).exists with ⟨r0, hr0_br⟩
      have hr0_lt : r0.val < q ^ (n + 1) := by
        calc r0.val < q := r0.isLt
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (n + 1) := Nat.pow_le_pow_right hq.pos (by omega)
      refine ⟨⟨r0.val, hr0_lt⟩, ?_⟩
      unfold tiltedBranch
      dsimp only
      rw [hr0_br]
      exact mul_pos (mul_pos hρ0 (pow_pos (by linarith) _)) (ih _)

/-- Strict positivity of `rhoTilted` for every `ρ ∈ (0, 1)`, non-Wieferich prime `q ≥ 5`, `k ≥ 1`. -/
theorem rhoTilted_pos {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 1 ≤ k) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (i : Fin (q ^ (k - 1))) :
    0 < rhoTilted q (by omega) ρ k hk i :=
  rhoTiltedAux_pos hq hq5 hW hρ0 hρ1 (k - 1) i

lemma sum_liftQ_shiftQ {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 3 ≤ k)
    (v : Fin (q ^ (k - 1)) → ℝ) (r : Fin (q ^ (k - 2))) :
    ∑ j : Fin q, v (shiftQ q k (by omega) (by omega) (liftQ q k (by omega) (by omega) r j)) =
      ∑ t : Fin q, v (liftQ q k (by omega) (by omega) (shiftQ q (k - 1) (by omega) (by omega) r) t) := by
  let f : Fin q → Fin q := fun j =>
    fiberIdxQ q k (by omega) (by omega)
      (shiftQ q k (by omega) (by omega) (liftQ q k (by omega) (by omega) r j))
  have hf_eq : ∀ j : Fin q,
      shiftQ q k (by omega) (by omega) (liftQ q k (by omega) (by omega) r j) =
        liftQ q k (by omega) (by omega) (shiftQ q (k - 1) (by omega) (by omega) r) (f j) := by
    intro j
    have hproj : projQ q k (by omega) (by omega)
        (shiftQ q k (by omega) (by omega) (liftQ q k (by omega) (by omega) r j)) =
        shiftQ q (k - 1) (by omega) (by omega) r := by
      rw [projQ_shiftQ (by omega) hk, projQ_liftQ]
    have hdecomp := liftQ_projQ_fiberIdxQ (by omega) (by omega)
      (shiftQ q k (by omega) (by omega) (liftQ q k (by omega) (by omega) r j))
    rw [hproj] at hdecomp
    exact hdecomp.symm
  have hf_bij : Function.Bijective f := by
    refine Finite.injective_iff_bijective.mp ?_
    intro j1 j2 h
    have hsh : shiftQ q k (by omega) (by omega) (liftQ q k (by omega) (by omega) r j1) =
        shiftQ q k (by omega) (by omega) (liftQ q k (by omega) (by omega) r j2) := by
      rw [hf_eq j1, hf_eq j2, h]
    have hlift := (shiftQ_bijective hq hq5 hW (k := k) (by omega)).1 hsh
    have := congrArg (fiberIdxQ q k (by omega) (by omega)) hlift
    simpa [fiberIdxQ_liftQ] using this
  have hcongr : ∑ j : Fin q,
        v (shiftQ q k (by omega) (by omega) (liftQ q k (by omega) (by omega) r j)) =
      ∑ j : Fin q,
        v (liftQ q k (by omega) (by omega) (shiftQ q (k - 1) (by omega) (by omega) r) (f j)) :=
    Finset.sum_congr rfl (fun j _ => by rw [hf_eq j])
  rw [hcongr]
  exact Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)

lemma sum_liftQ_tauQOfExp {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 3 ≤ k)
    {e : Fin (dq q)} (v : Fin (q ^ (k - 2)) → ℝ) {r : Fin (q ^ (k - 2))}
    (hr : branchExpQ q r.val = some e) :
    ∑ j : Fin q, v (tauQOfExp q k hq3 (by omega) e.val (liftQ q k hq3 (by omega) r j)) =
      ∑ t : Fin q, v (liftQ q (k - 1) hq3 (by omega) (tauQOfExp q (k - 1) hq3 (by omega) e.val r) t) := by
  let f : Fin q → Fin q := fun j =>
    fiberIdxQ q (k - 1) hq3 (by omega)
      (tauQOfExp q k hq3 (by omega) e.val (liftQ q k hq3 (by omega) r j))
  have hf_eq : ∀ j : Fin q,
      tauQOfExp q k hq3 (by omega) e.val (liftQ q k hq3 (by omega) r j) =
        liftQ q (k - 1) hq3 (by omega) (tauQOfExp q (k - 1) hq3 (by omega) e.val r) (f j) := by
    intro j
    have hbr : branchExpQ q (liftQ q k hq3 (by omega) r j).val = some e := by
      rw [branchExpQ_liftQ hq3 hk r j, hr]
    have hproj := projQ_tauQOfExp hq hq3 hk hbr
    rw [projQ_liftQ] at hproj
    have hdecomp := liftQ_projQ_fiberIdxQ hq3 (k := k - 1) (by omega)
      (tauQOfExp q k hq3 (by omega) e.val (liftQ q k hq3 (by omega) r j))
    rw [hproj] at hdecomp
    exact hdecomp.symm
  have hf_bij : Function.Bijective f := by
    refine Finite.surjective_iff_bijective.mp ?_
    intro t
    rcases tauQOfExp_lift_coverage hq hq3 hk hr t with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    dsimp only [f]
    rw [hj, fiberIdxQ_liftQ]
  have hcongr : ∑ j : Fin q, v (tauQOfExp q k hq3 (by omega) e.val (liftQ q k hq3 (by omega) r j)) =
      ∑ j : Fin q,
        v (liftQ q (k - 1) hq3 (by omega) (tauQOfExp q (k - 1) hq3 (by omega) e.val r) (f j)) :=
    Finset.sum_congr rfl (fun j _ => by rw [hf_eq j])
  rw [hcongr]
  exact Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)

lemma rhoTiltedAux_marginal_consistent {q : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (n : Nat) :
    ∀ r : Fin (q ^ n),
      ∑ j : Fin q, rhoTiltedAux q (by omega) ρ (n + 1) (liftQ q (n + 2) (by omega) (by omega) r j) =
        rhoTiltedAux q (by omega) ρ n r := by
  rcases one_sub_rho_pow_dq_mem_Ioo hq (by omega) hρ0 hρ1 with ⟨hr0, hr1⟩
  induction n with
  | zero =>
    intro r
    have hr : r = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
    subst hr
    have hlift_eq : ∀ j : Fin q,
        liftQ q 2 (by omega) (by omega) ⟨0, by simp⟩ j = ⟨j.val, by simp⟩ := by
      intro j; apply Fin.ext; simp [liftQ]
    let eFin : Fin q ≃ Fin (q ^ (2 - 1)) :=
      { toFun := fun j => ⟨j.val, by simp⟩
        invFun := fun i => ⟨i.val, by simpa using i.isLt⟩
        left_inv := fun j => Fin.ext rfl
        right_inv := fun i => Fin.ext rfl }
    have hsum_eq : ∑ j : Fin q,
          rhoTiltedAux q (by omega) ρ 1 (liftQ q 2 (by omega) (by omega) ⟨0, by simp⟩ j) =
        ∑ i : Fin (q ^ 1), rhoTiltedAux q (by omega) ρ 1 i := by
      have h1 : ∑ j : Fin q,
            rhoTiltedAux q (by omega) ρ 1 (liftQ q 2 (by omega) (by omega) ⟨0, by simp⟩ j) =
          ∑ j : Fin q, rhoTiltedAux q (by omega) ρ 1 (eFin j) :=
        Finset.sum_congr rfl (fun j _ => by rw [hlift_eq j]; rfl)
      rw [h1]
      exact Fintype.sum_equiv eFin _ _ (fun _ => rfl)
    rw [hsum_eq]
    have hsum_step :
        ∑ i : Fin (q ^ 1),
          (rhoTiltedAux q (by omega) ρ 1 i -
            (1 - ρ) ^ dq q * rhoTiltedAux q (by omega) ρ 1
              (shiftQ q 2 (by omega) (by omega) i)) =
        ∑ i : Fin (q ^ 1), tiltedBranch q (by omega) ρ 0 (rhoTiltedAux q (by omega) ρ 0) i :=
      Finset.sum_congr rfl (fun i _ => rhoTiltedAux_step hq hq5 hW hρ0 hρ1 0 i)
    have hsh : ∑ i : Fin (q ^ 1),
          rhoTiltedAux q (by omega) ρ 1 (shiftQ q 2 (by omega) (by omega) i) =
        ∑ i : Fin (q ^ 1), rhoTiltedAux q (by omega) ρ 1 i :=
      Fintype.sum_bijective _ (shiftQ_bijective hq hq5 hW (k := 2) (by omega)) _ _ (fun _ => rfl)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsh] at hsum_step
    have hrhs : ∑ i : Fin (q ^ 1),
          tiltedBranch q (by omega) ρ 0 (rhoTiltedAux q (by omega) ρ 0) i =
        (1 - (1 - ρ) ^ dq q) * rhoTiltedAux q (by omega) ρ 0 ⟨0, by simp⟩ := by
      have hsplit : ∀ i : Fin (q ^ 1),
          tiltedBranch q (by omega) ρ 0 (rhoTiltedAux q (by omega) ρ 0) i =
            ∑ e : Fin (dq q),
              if branchExpQ q i.val = some e then
                ρ * (1 - ρ) ^ e.val *
                  rhoTiltedAux q (by omega) ρ 0 (tauQOfExp q 2 (by omega) (by omega) e.val i)
              else 0 := by
        intro i
        unfold tiltedBranch
        cases hbr : branchExpQ q i.val with
        | none => simp
        | some e0 =>
          rw [Finset.sum_eq_single e0]
          · simp
          · intro e _ hne; simp [hne.symm]
          · intro h; exact (h (Finset.mem_univ e0)).elim
      simp_rw [hsplit]
      rw [Finset.sum_comm]
      have hinner : ∀ e : Fin (dq q),
          ∑ i : Fin (q ^ 1),
              (if branchExpQ q i.val = some e then
                ρ * (1 - ρ) ^ e.val *
                  rhoTiltedAux q (by omega) ρ 0 (tauQOfExp q 2 (by omega) (by omega) e.val i)
              else 0) =
            ρ * (1 - ρ) ^ e.val * rhoTiltedAux q (by omega) ρ 0 ⟨0, by simp⟩ := by
        intro e
        rw [sum_filter_tauQOfExp hq (by omega) (k := 2) (by omega) e
          (fun r => ρ * (1 - ρ) ^ e.val * rhoTiltedAux q (by omega) ρ 0 r)]
        rw [show (∑ r : Fin (q ^ (2 - 2)), ρ * (1 - ρ) ^ e.val * rhoTiltedAux q (by omega) ρ 0 r) =
            ρ * (1 - ρ) ^ e.val * rhoTiltedAux q (by omega) ρ 0 ⟨0, by simp⟩ by
          rw [Finset.sum_eq_single ⟨0, by simp⟩]
          · intro b _ hb; exfalso; exact hb (Fin.ext (by have := b.isLt; simp at this; omega))
          · intro h; exact (h (Finset.mem_univ _)).elim]
      simp_rw [hinner, ← Finset.sum_mul, geom_rho_sum]
    rw [hrhs] at hsum_step
    have hmul_eq : (1 - (1 - ρ) ^ dq q) * ∑ i : Fin (q ^ 1), rhoTiltedAux q (by omega) ρ 1 i =
        (1 - (1 - ρ) ^ dq q) * rhoTiltedAux q (by omega) ρ 0 ⟨0, by simp⟩ := by linarith
    exact mul_left_cancel₀ (by linarith : 1 - (1 - ρ) ^ dq q ≠ 0) hmul_eq
  | succ m ih =>
    let S : Fin (q ^ (m + 1)) → ℝ :=
      fun r => ∑ j : Fin q, rhoTiltedAux q (by omega) ρ (m + 2)
        (liftQ q (m + 3) (by omega) (by omega) r j)
    have hS_step : ∀ r : Fin (q ^ (m + 1)),
        S r - (1 - ρ) ^ dq q * S (shiftQ q (m + 2) (by omega) (by omega) r) =
          tiltedBranch q (by omega) ρ m (rhoTiltedAux q (by omega) ρ m) r := by
      intro r
      have hsh :
          ∑ j : Fin q, rhoTiltedAux q (by omega) ρ (m + 2)
              (shiftQ q (m + 3) (by omega) (by omega)
                (liftQ q (m + 3) (by omega) (by omega) r j)) =
            ∑ t : Fin q, rhoTiltedAux q (by omega) ρ (m + 2)
              (liftQ q (m + 3) (by omega) (by omega)
                (shiftQ q (m + 2) (by omega) (by omega) r) t) :=
        sum_liftQ_shiftQ hq hq5 hW (k := m + 3) (by omega)
          (rhoTiltedAux q (by omega) ρ (m + 2)) r
      have hdiff : S r - (1 - ρ) ^ dq q * S (shiftQ q (m + 2) (by omega) (by omega) r) =
          ∑ j : Fin q,
            (rhoTiltedAux q (by omega) ρ (m + 2) (liftQ q (m + 3) (by omega) (by omega) r j) -
              (1 - ρ) ^ dq q * rhoTiltedAux q (by omega) ρ (m + 2)
                (shiftQ q (m + 3) (by omega) (by omega)
                  (liftQ q (m + 3) (by omega) (by omega) r j))) := by
        dsimp only [S]
        rw [← hsh, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hdiff]
      have hbr :
          ∑ j : Fin q,
            (rhoTiltedAux q (by omega) ρ (m + 2) (liftQ q (m + 3) (by omega) (by omega) r j) -
              (1 - ρ) ^ dq q * rhoTiltedAux q (by omega) ρ (m + 2)
                (shiftQ q (m + 3) (by omega) (by omega)
                  (liftQ q (m + 3) (by omega) (by omega) r j))) =
          ∑ j : Fin q,
            tiltedBranch q (by omega) ρ (m + 1) (rhoTiltedAux q (by omega) ρ (m + 1))
              (liftQ q (m + 3) (by omega) (by omega) r j) :=
        Finset.sum_congr rfl (fun j _ => rhoTiltedAux_step hq hq5 hW hρ0 hρ1 (m + 1) _)
      rw [hbr]
      cases hbr_r : branchExpQ q r.val with
      | none =>
        have hzero : ∑ j : Fin q,
            tiltedBranch q (by omega) ρ (m + 1) (rhoTiltedAux q (by omega) ρ (m + 1))
              (liftQ q (m + 3) (by omega) (by omega) r j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          unfold tiltedBranch
          have hl : branchExpQ q (liftQ q (m + 3) (by omega) (by omega) r j).val = none := by
            rw [branchExpQ_liftQ (k := m + 3) (by omega) (by omega) r j, hbr_r]
          rw [hl]
        rw [hzero]
        unfold tiltedBranch
        rw [hbr_r]
      | some e =>
        have hcongr : ∑ j : Fin q,
            tiltedBranch q (by omega) ρ (m + 1) (rhoTiltedAux q (by omega) ρ (m + 1))
              (liftQ q (m + 3) (by omega) (by omega) r j) =
            ρ * (1 - ρ) ^ e.val *
              ∑ j : Fin q, rhoTiltedAux q (by omega) ρ (m + 1)
                (tauQOfExp q (m + 3) (by omega) (by omega) e.val
                  (liftQ q (m + 3) (by omega) (by omega) r j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold tiltedBranch
          have hl : branchExpQ q (liftQ q (m + 3) (by omega) (by omega) r j).val = some e := by
            rw [branchExpQ_liftQ (k := m + 3) (by omega) (by omega) r j, hbr_r]
          rw [hl]
        have htau :
            ∑ j : Fin q, rhoTiltedAux q (by omega) ρ (m + 1)
                (tauQOfExp q (m + 3) (by omega) (by omega) e.val
                  (liftQ q (m + 3) (by omega) (by omega) r j)) =
              ∑ t : Fin q, rhoTiltedAux q (by omega) ρ (m + 1)
                (liftQ q (m + 2) (by omega) (by omega)
                  (tauQOfExp q (m + 2) (by omega) (by omega) e.val r) t) :=
          sum_liftQ_tauQOfExp hq (by omega) (k := m + 3) (by omega)
            (rhoTiltedAux q (by omega) ρ (m + 1)) hbr_r
        rw [hcongr, htau, ih (tauQOfExp q (m + 2) (by omega) (by omega) e.val r)]
        unfold tiltedBranch
        rw [hbr_r]
    intro r
    have hden : 1 - ((1 - ρ) ^ dq q) ^ (q ^ (m + 2 - 1)) ≠ 0 :=
      ne_of_gt (one_sub_pow_pos_of_mem_Ico (le_of_lt hr0) hr1 (Nat.pow_pos hq.pos))
    have hinv := spineInv_q_self_sub_shift hq hq5 hW (k := m + 2) (by omega) hden S r
    have hcongr :
        spineInv_q q (m + 2) (by omega) (by omega) ((1 - ρ) ^ dq q)
            (fun j => S j - (1 - ρ) ^ dq q * S (shiftQ q (m + 2) (by omega) (by omega) j)) r =
          spineInv_q q (m + 2) (by omega) (by omega) ((1 - ρ) ^ dq q)
            (tiltedBranch q (by omega) ρ m (rhoTiltedAux q (by omega) ρ m)) r := by
      congr 1
      exact funext hS_step
    rw [hcongr] at hinv
    exact hinv.symm

/-- Cross-level marginal consistency of `rhoTilted` for every `ρ ∈ (0, 1)` and `k ≥ 2`. -/
theorem rhoTilted_marginal_consistent {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (r : Fin (q ^ (k - 2))) :
    ∑ j : Fin q, rhoTilted q (by omega) ρ k (by omega) (liftQ q k (by omega) hk r j) =
      rhoTilted q (by omega) ρ (k - 1) (by omega) r := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  exact rhoTiltedAux_marginal_consistent hq hq5 hW hρ0 hρ1 n r

/-- Exact base-coset sum of `rhoTilted`: `∑ i, rhoTilted q ρ k i = ρ / (1 - (1 - ρ) ^ d_q)`. -/
theorem rhoTilted_sum {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 1 ≤ k) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∑ i : Fin (q ^ (k - 1)), rhoTilted q (by omega) ρ k hk i =
      ρ / (1 - (1 - ρ) ^ dq q) := by
  induction k, hk using Nat.le_induction with
  | base =>
    change ∑ _ : Fin (q ^ 0), ρ / (1 - (1 - ρ) ^ dq q) = ρ / (1 - (1 - ρ) ^ dq q)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_smul]
  | succ k hk ih =>
    rw [← sum_fiberQ_eq (by omega) (by omega) (rhoTilted q (by omega) ρ (k + 1) (by omega))]
    have hcongr :
        ∑ r : Fin (q ^ (k + 1 - 2)),
          ∑ j : Fin q, rhoTilted q (by omega) ρ (k + 1) (by omega)
            (liftQ q (k + 1) (by omega) (by omega) r j) =
        ∑ r : Fin (q ^ (k - 1)), rhoTilted q (by omega) ρ k hk r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      exact rhoTilted_marginal_consistent hq hq5 hW (k := k + 1) (by omega) hρ0 hρ1 r
    rw [hcongr, ih]

/-- **Theorem K3 (`A_KL_q_rhoTilted_fixed`)**: At `ρ = rhoCrit q`, the tilted finite Syracuse
base-coset vector `rhoTilted q (rhoCrit q) k` is an exact strictly positive fixed point of the
linearized fiber-average operator `A_KL_q q k` (hence spans its unique 1-dimensional eigenspace). -/
theorem A_KL_q_rhoTilted_fixed {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) :
    A_KL_q q k (by omega) hk (rhoTilted q (by omega) (rhoCrit (q : ℝ)) k (by omega)) =
      rhoTilted q (by omega) (rhoCrit (q : ℝ)) k (by omega) := by
  have hq4 : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 4 < q)
  rcases rhoCrit_mem_Ioo hq4 with ⟨hρ0, hρhalf⟩
  have hρ1 : rhoCrit (q : ℝ) < 1 := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  funext i
  rw [A_KL_q_eq_tilted hq5 (by omega)]
  have hstep := rhoTiltedAux_step hq hq5 hW hρ0 hρ1 n i
  have hmarg : ∀ r : Fin (q ^ n),
      ∑ j : Fin q, rhoTiltedAux q (by omega) (rhoCrit (q : ℝ)) (n + 1)
        (liftQ q (n + 2) (by omega) (by omega) r j) =
      rhoTiltedAux q (by omega) (rhoCrit (q : ℝ)) n r :=
    rhoTiltedAux_marginal_consistent hq hq5 hW hρ0 hρ1 n
  unfold tiltedBranch at hstep
  change (1 - rhoCrit (q : ℝ)) ^ dq q *
      rhoTiltedAux q (by omega) (rhoCrit (q : ℝ)) (n + 1)
        (shiftQ q (n + 2) (by omega) (by omega) i) +
      (match branchExpQ q i.val with
      | some e => rhoCrit (q : ℝ) * (1 - rhoCrit (q : ℝ)) ^ e.val *
          ∑ j : Fin q, rhoTiltedAux q (by omega) (rhoCrit (q : ℝ)) (n + 1)
            (liftQ q (n + 2) (by omega) (by omega)
              (tauQOfExp q (n + 2) (by omega) (by omega) e.val i) j)
      | none => 0) =
    rhoTiltedAux q (by omega) (rhoCrit (q : ℝ)) (n + 1) i
  cases hbr : branchExpQ q i.val with
  | none =>
    rw [hbr] at hstep
    dsimp only at hstep ⊢
    linarith
  | some e =>
    rw [hbr] at hstep
    dsimp only at hstep ⊢
    rw [hmarg]
    linarith

/-! ### Full tilted finite Syracuse probability distribution `piTilted` on `Z/q^k Z` -/

lemma div_q_lt_pow_pred {q k x : Nat} (hq : 0 < q) (hk : 1 ≤ k) (hx : x < q ^ k) :
    x / q < q ^ (k - 1) := by
  have hmul := q_pow_sub_one_mul_q (q := q) hk
  exact (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_comm, hmul]; exact hx)

/-- Full tilted finite Syracuse distribution `π_k^{(q, ρ)}` on `Fin (q^k)` (`k ≥ 1`), extending
`rhoTilted` by `(1 - ρ)^e` across the active subgroup `⟨2⟩ mod q` and `0` on dead classes. -/
def piTilted (q : Nat) (hq : 3 ≤ q) (ρ : ℝ) (k : Nat) (hk : 1 ≤ k) (y : Fin (q ^ k)) : ℝ :=
  match cosetExpQ q y.val with
  | some e =>
    (1 - ρ) ^ e.val *
      rhoTilted q hq ρ k hk
        ⟨((2 ^ e.val * y.val) % q ^ k) / q,
          div_q_lt_pow_pred (by omega) hk (Nat.mod_lt _ (Nat.pow_pos (by omega)))⟩
  | none => 0

theorem piTilted_resQ {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 1 ≤ k) (ρ : ℝ)
    (i : Fin (q ^ (k - 1))) :
    piTilted q hq3 ρ k hk ⟨resQ q k i, resQ_lt hq3 hk i⟩ = rhoTilted q hq3 ρ k hk i := by
  have hcos : cosetExpQ q (resQ q k i) = some ⟨0, dq_pos hq hq3⟩ := by
    rw [cosetExpQ_eq_some_iff hq hq3]
    simpa using two_mul_resQ_mod_q hq hq3 i
  unfold piTilted
  dsimp only
  rw [hcos]
  dsimp only
  rw [pow_zero, one_mul]
  congr 1
  apply Fin.ext
  dsimp only
  rw [pow_zero, one_mul, Nat.mod_eq_of_lt (resQ_lt hq3 hk i)]
  unfold resQ
  rw [Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt (halfMod_lt hq3), add_zero]

lemma coset_mul_pow2_bijective {q k : Nat} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hk : 1 ≤ k)
    (e : Fin (dq q)) :
    Function.Bijective
      (fun x : {y : Fin (q ^ k) // cosetExpQ q y.val = some e} =>
        (⟨((2 ^ e.val * x.1.val) % q ^ k) / q,
          div_q_lt_pow_pred (by omega) hk (Nat.mod_lt _ (Nat.pow_pos (by omega)))⟩ :
          Fin (q ^ (k - 1)))) := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := (isUnit_two_zmod_prime hq hq3).ne_zero
  let r_e : ZMod q := ((2 : ZMod q) ^ (e.val + 1))⁻¹
  have hiff : ∀ y : Fin (q ^ k), cosetExpQ q y.val = some e ↔ y.val % q = r_e.val := by
    intro y
    rw [cosetExpQ_eq_some_iff hq hq3]
    constructor
    · intro h
      have hprod : (2 : ZMod q) ^ (e.val + 1) * (y.val : ZMod q) = 1 := by
        have hc : ((2 ^ (e.val + 1) * y.val : Nat) : ZMod q) = ((1 : Nat) : ZMod q) := by
          rw [ZMod.natCast_eq_natCast_iff', h, Nat.mod_eq_of_lt (by omega)]
        simpa using hc
      have hyz : (y.val : ZMod q) = r_e := eq_inv_of_mul_eq_one_right hprod
      have hval := congrArg ZMod.val hyz
      rwa [ZMod.val_natCast] at hval
    · intro hmod
      have hyz : (y.val : ZMod q) = r_e := by
        have : ((y.val % q : Nat) : ZMod q) = ((r_e.val : Nat) : ZMod q) := by rw [hmod]
        rwa [ZMod.natCast_mod, ZMod.natCast_zmod_val] at this
      have hprod : (2 : ZMod q) ^ (e.val + 1) * (y.val : ZMod q) = 1 := by
        rw [hyz]; exact mul_inv_cancel₀ (pow_ne_zero _ h2ne)
      have hval := congrArg ZMod.val hprod
      have hcast : ((2 ^ (e.val + 1) * y.val : Nat) : ZMod q) =
          (2 : ZMod q) ^ (e.val + 1) * (y.val : ZMod q) := by push_cast; rfl
      rw [← hcast, ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
  have hcard : Fintype.card {y : Fin (q ^ k) // cosetExpQ q y.val = some e} =
      Fintype.card (Fin (q ^ (k - 1))) := by
    let eqv : Fin (q ^ (k - 1)) ≃ {y : Fin (q ^ k) // cosetExpQ q y.val = some e} :=
      { toFun := fun a => ⟨⟨q * a.val + r_e.val, by
            have hmul := q_pow_sub_one_mul_q (q := q) hk
            have ha : a.val + 1 ≤ q ^ (k - 1) := a.isLt
            have h1 : q * (a.val + 1) ≤ q ^ k := by rw [← hmul]; exact Nat.mul_le_mul_left q ha
            have h2 : q * (a.val + 1) = q * a.val + q := by ring
            have hr := r_e.val_lt
            omega⟩, (hiff _).mpr (by
              dsimp only
              rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt r_e.val_lt])⟩
        invFun := fun x => ⟨x.1.val / q, div_q_lt_pow_pred (by omega) hk x.1.isLt⟩
        left_inv := fun a => Fin.ext (by
            dsimp only
            rw [Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt r_e.val_lt, add_zero])
        right_inv := fun x => Subtype.ext (Fin.ext (by
            dsimp only
            have hm := (hiff x.1).mp x.2
            have hd := Nat.div_add_mod x.1.val q
            omega)) }
    exact (Fintype.card_congr eqv).symm
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro x1 x2 h
  wlog hle : x1.1.val ≤ x2.1.val generalizing x1 x2
  · exact (this h.symm (by omega)).symm
  have hdiv_eq : ((2 ^ e.val * x1.1.val) % q ^ k) / q = ((2 ^ e.val * x2.1.val) % q ^ k) / q :=
    congrArg Fin.val h
  have hmod_half : ∀ x : {y : Fin (q ^ k) // cosetExpQ q y.val = some e},
      ((2 ^ e.val * x.1.val) % q ^ k) % q = (q + 1) / 2 := by
    intro x
    have hx := (cosetExpQ_eq_some_iff hq hq3 x.1.val e).mp x.2
    have hdvd : q ∣ q ^ k := by simpa using Nat.pow_dvd_pow q hk
    rw [Nat.mod_mod_of_dvd _ hdvd]
    set z := 2 ^ e.val * x.1.val
    have h2z : (2 * z) % q = 1 := by
      have : 2 * z = 2 ^ (e.val + 1) * x.1.val := by simp only [z, pow_succ']; ring
      rwa [this]
    have h1 : (2 * (z % q)) % q = 1 := by
      rw [Nat.mul_mod 2 (z % q) q, Nat.mod_mod, ← Nat.mul_mod 2 z q]
      exact h2z
    have hodd := prime_odd_of_three_le hq hq3
    have h2h := two_mul_halfMod hodd
    have hlt : z % q < q := Nat.mod_lt z (by omega)
    by_cases hsmall : 2 * (z % q) < q
    · rw [Nat.mod_eq_of_lt hsmall] at h1; omega
    · have hsub : (2 * (z % q)) % q = 2 * (z % q) - q := by
        have hlt2 : 2 * (z % q) - q < q := by omega
        have heq : 2 * (z % q) = (2 * (z % q) - q) + 1 * q := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
      rw [hsub] at h1; omega
  have hmod_eq : (2 ^ e.val * x1.1.val) % q ^ k = (2 ^ e.val * x2.1.val) % q ^ k := by
    have d1 := Nat.div_add_mod ((2 ^ e.val * x1.1.val) % q ^ k) q
    have d2 := Nat.div_add_mod ((2 ^ e.val * x2.1.val) % q ^ k) q
    rw [hmod_half x1, hdiv_eq] at d1
    rw [hmod_half x2] at d2
    linarith
  have hdvd : q ^ k ∣ 2 ^ e.val * x2.1.val - 2 ^ e.val * x1.1.val :=
    (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp hmod_eq
  have hfac : 2 ^ e.val * x2.1.val - 2 ^ e.val * x1.1.val = 2 ^ e.val * (x2.1.val - x1.1.val) := by
    zify [hle, Nat.mul_le_mul_left (2 ^ e.val) hle]; ring
  rw [hfac] at hdvd
  have hcop : Nat.Coprime (q ^ k) (2 ^ e.val) :=
    ((coprime_two_prime hq hq3).symm.pow_left k).pow_right e.val
  have hdvd_diff : q ^ k ∣ x2.1.val - x1.1.val := hcop.dvd_of_dvd_mul_left hdvd
  have hzero : x2.1.val - x1.1.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff (by omega)
  exact Subtype.ext (Fin.ext (by omega))

/-- Full probability normalization of `piTilted` on `Z/q^k Z`: `∑ y, piTilted q ρ k y = 1`. -/
theorem piTilted_sum_one {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 1 ≤ k) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∑ y : Fin (q ^ k), piTilted q (by omega) ρ k hk y = 1 := by
  have hsplit : ∀ y : Fin (q ^ k),
      piTilted q (by omega) ρ k hk y =
        ∑ e : Fin (dq q),
          if cosetExpQ q y.val = some e then
            (1 - ρ) ^ e.val * rhoTilted q (by omega) ρ k hk
              ⟨((2 ^ e.val * y.val) % q ^ k) / q,
                div_q_lt_pow_pred hq.pos hk (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩
          else 0 := by
    intro y
    unfold piTilted
    cases hbr : cosetExpQ q y.val with
    | none => simp
    | some e0 =>
      rw [Finset.sum_eq_single e0]
      · simp
      · intro e _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ e0)).elim
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  have hinner : ∀ e : Fin (dq q),
      ∑ y : Fin (q ^ k),
          (if cosetExpQ q y.val = some e then
            (1 - ρ) ^ e.val * rhoTilted q (by omega) ρ k hk
              ⟨((2 ^ e.val * y.val) % q ^ k) / q,
                div_q_lt_pow_pred hq.pos hk (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩
          else 0) =
        (1 - ρ) ^ e.val * (ρ / (1 - (1 - ρ) ^ dq q)) := by
    intro e
    rw [← Finset.sum_filter]
    have hsub :
        ∑ y ∈ Finset.univ.filter (fun y : Fin (q ^ k) => cosetExpQ q y.val = some e),
            (1 - ρ) ^ e.val * rhoTilted q (by omega) ρ k hk
              ⟨((2 ^ e.val * y.val) % q ^ k) / q,
                div_q_lt_pow_pred hq.pos hk (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩ =
          ∑ x : {y : Fin (q ^ k) // cosetExpQ q y.val = some e},
            (1 - ρ) ^ e.val * rhoTilted q (by omega) ρ k hk
              ⟨((2 ^ e.val * x.1.val) % q ^ k) / q,
                div_q_lt_pow_pred hq.pos hk (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩ :=
      Finset.sum_subtype _ (p := fun y : Fin (q ^ k) => cosetExpQ q y.val = some e)
        (fun _ => by simp) _
    rw [hsub,
      Fintype.sum_bijective _ (coset_mul_pow2_bijective hq (by omega) hk e) _
        (fun i => (1 - ρ) ^ e.val * rhoTilted q (by omega) ρ k hk i) (fun _ => rfl),
      ← Finset.mul_sum, rhoTilted_sum hq hq5 hW hk hρ0 hρ1]
  simp_rw [hinner]
  have hsum_rho : ∑ e : Fin (dq q), (1 - ρ) ^ e.val * (ρ / (1 - (1 - ρ) ^ dq q)) =
      (∑ e : Fin (dq q), ρ * (1 - ρ) ^ e.val) / (1 - (1 - ρ) ^ dq q) := by
    conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [hsum_rho, geom_rho_sum]
  rcases one_sub_rho_pow_dq_mem_Ioo hq (by omega) hρ0 hρ1 with ⟨_, hr1⟩
  exact div_self (by linarith)

/-- Exact tilted finite Syracuse transfer equation on `Z/q^k Z` (`k ≥ 2`) for every `ρ ∈ (0, 1)`. -/
theorem piTilted_transfer_eq {q k : Nat} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) (hk : 2 ≤ k) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (y : Fin (q ^ k)) :
    piTilted q (by omega) ρ k (by omega) y =
      (1 - ρ) * piTilted q (by omega) ρ k (by omega)
          ⟨(2 * y.val) % q ^ k, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ +
        if (2 * y.val) % q = 1 then
          ρ * piTilted q (by omega) ρ (k - 1) (by omega)
            ⟨(((2 * y.val) % q ^ k) - 1) / q,
              div_q_lt_pow_pred hq.pos (by omega)
                (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.pow_pos hq.pos)))⟩
        else 0 := by
  have hdvd : q ∣ q ^ k := by simpa using Nat.pow_dvd_pow q (by omega : 1 ≤ k)
  cases hcos : cosetExpQ q y.val with
  | none =>
    have hnot1 : (2 * y.val) % q ≠ 1 := by
      have hnone := (cosetExpQ_eq_none_iff q y.val).mp hcos
      simpa using hnone ⟨0, dq_pos hq (by omega)⟩
    have hcos2 : cosetExpQ q ((2 * y.val) % q ^ k) = none := by
      rw [cosetExpQ_eq_none_iff]
      intro e he
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.mul_mod] at he
      have hnone := (cosetExpQ_eq_none_iff q y.val).mp hcos
      by_cases hlt : e.val + 1 < dq q
      · apply hnone ⟨e.val + 1, hlt⟩
        have : 2 ^ (e.val + 1 + 1) * y.val = 2 ^ (e.val + 1) * (2 * y.val) := by
          rw [pow_succ]; ring
        rwa [this]
      · have heq : e.val + 1 = dq q := by omega
        apply hnone ⟨0, dq_pos hq (by omega)⟩
        have h1 : (2 ^ dq q * (2 * y.val)) % q = (2 * y.val) % q := by
          rw [Nat.mul_mod, two_pow_dq_mod hq (by omega), one_mul, Nat.mod_mod]
        rw [heq] at he
        simpa [h1] using he
    unfold piTilted
    dsimp only
    rw [hcos, hcos2]
    simp [hnot1]
  | some e =>
    by_cases he0 : e.val = 0
    · -- Active base coset `2 * y ≡ 1 (mod q)`
      have h2y1 : (2 * y.val) % q = 1 := by
        have h := (cosetExpQ_eq_some_iff hq (by omega) y.val e).mp hcos
        simpa [he0] using h
      have hy_mod : y.val % q = (q + 1) / 2 := by
        have hodd := prime_odd_of_three_le hq (by omega)
        have h2h := two_mul_halfMod hodd
        have h1 : (2 * (y.val % q)) % q = 1 := by
          rw [Nat.mul_mod 2 (y.val % q) q, Nat.mod_mod, ← Nat.mul_mod 2 y.val q]
          exact h2y1
        have hlt : y.val % q < q := Nat.mod_lt y.val hq.pos
        by_cases hsmall : 2 * (y.val % q) < q
        · rw [Nat.mod_eq_of_lt hsmall] at h1; omega
        · have hsub : (2 * (y.val % q)) % q = 2 * (y.val % q) - q := by
            have hlt2 : 2 * (y.val % q) - q < q := by omega
            have heq : 2 * (y.val % q) = (2 * (y.val % q) - q) + 1 * q := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
          rw [hsub] at h1; omega
      let i : Fin (q ^ (k - 1)) := ⟨y.val / q, div_q_lt_pow_pred hq.pos (by omega) y.isLt⟩
      have hy_res : y = ⟨resQ q k i, resQ_lt (by omega) (by omega) i⟩ := by
        apply Fin.ext
        dsimp only [resQ, i]
        have hd := Nat.div_add_mod y.val q
        omega
      rw [hy_res, piTilted_resQ hq (by omega) (by omega) ρ i]
      have h2res_mod : (2 * resQ q k i) % q = 1 := two_mul_resQ_mod_q hq (by omega) i
      simp only [h2res_mod, ↓reduceIte]
      have hdq_pos : 0 < dq q := dq_pos hq (by omega)
      let eLast : Fin (dq q) := ⟨dq q - 1, by omega⟩
      have hcos2 : cosetExpQ q ((2 * resQ q k i) % q ^ k) = some eLast := by
        rw [cosetExpQ_eq_some_iff hq (by omega)]
        rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.mul_mod]
        have hexp : eLast.val + 1 = dq q := by dsimp only [eLast]; omega
        rw [hexp, Nat.mul_mod, two_pow_dq_mod hq (by omega), one_mul, Nat.mod_mod]
        exact h2res_mod
      have hpi2 : piTilted q (by omega) ρ k (by omega)
          ⟨(2 * resQ q k i) % q ^ k, Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ =
          (1 - ρ) ^ (dq q - 1) *
            rhoTilted q (by omega) ρ k (by omega) (shiftQ q k (by omega) hk i) := by
        unfold piTilted
        dsimp only
        rw [hcos2]
        dsimp only [eLast]
        congr 1
        apply congrArg (rhoTilted q (by omega) ρ k (by omega))
        apply Fin.ext
        dsimp only
        have hmul_eq : (2 ^ (dq q - 1) * ((2 * resQ q k i) % q ^ k)) % q ^ k =
            resQ q k (shiftQ q k (by omega) hk i) := by
          rw [resQ_shiftQ hq (by omega) hk i, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          congr 1
          have : 2 ^ (dq q - 1) * (2 * resQ q k i) = 2 ^ dq q * resQ q k i := by
            have h1 : dq q = (dq q - 1) + 1 := by omega
            conv_rhs => rw [h1, pow_succ]
            ring
          exact this
        rw [hmul_eq]
        unfold resQ
        rw [Nat.mul_add_div hq.pos, Nat.div_eq_of_lt (halfMod_lt (by omega)), add_zero]
      have hanc_eq : (((2 * resQ q k i) % q ^ k) - 1) / q = (2 * i.val + 1) % q ^ (k - 1) := by
        have hodd := prime_odd_of_three_le hq (by omega)
        have h2h := two_mul_halfMod hodd
        have h2res : 2 * resQ q k i = q * (2 * i.val + 1) + 1 := by
          unfold resQ; linarith
        have hmul := q_pow_sub_one_mul_q (q := q) (by omega : 1 ≤ k)
        let M := q ^ (k - 1)
        have hMpos : 0 < M := Nat.pow_pos hq.pos
        have hdiv := Nat.div_add_mod (2 * i.val + 1) M
        have hrem : (2 * i.val + 1) % M < M := Nat.mod_lt _ hMpos
        have hlt_qk : q * ((2 * i.val + 1) % M) + 1 < q ^ k := by
          have hle : (2 * i.val + 1) % M + 1 ≤ M := hrem
          have h1 : q * ((2 * i.val + 1) % M + 1) ≤ q ^ k := by
            rw [← hmul]; exact Nat.mul_le_mul_left q hle
          have h2 : q * ((2 * i.val + 1) % M + 1) = q * ((2 * i.val + 1) % M) + q := by ring
          omega
        have hexp : 2 * resQ q k i =
            (q * ((2 * i.val + 1) % M) + 1) + ((2 * i.val + 1) / M) * q ^ k := by
          rw [h2res, ← hmul]
          have : q * (M * ((2 * i.val + 1) / M) + (2 * i.val + 1) % M) + 1 =
              (q * ((2 * i.val + 1) % M) + 1) + ((2 * i.val + 1) / M) * (q * M) := by ring
          rwa [hdiv] at this
        rw [hexp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_qk, Nat.add_sub_cancel,
          Nat.mul_div_right _ hq.pos]
      have hstep : rhoTilted q (by omega) ρ k (by omega) i -
          (1 - ρ) ^ dq q * rhoTilted q (by omega) ρ k (by omega) (shiftQ q k (by omega) hk i) =
          match branchExpQ q i.val with
          | some eb => ρ * (1 - ρ) ^ eb.val *
              rhoTilted q (by omega) ρ (k - 1) (by omega) (tauQOfExp q k (by omega) hk eb.val i)
          | none => 0 := by
        obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
        exact rhoTiltedAux_step hq hq5 hW hρ0 hρ1 n i
      have hpi_anc :
          ρ * piTilted q (by omega) ρ (k - 1) (by omega)
              ⟨(((2 * resQ q k i) % q ^ k) - 1) / q,
                div_q_lt_pow_pred hq.pos (by omega)
                  (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.pow_pos hq.pos)))⟩ =
          match branchExpQ q i.val with
          | some eb => ρ * (1 - ρ) ^ eb.val *
              rhoTilted q (by omega) ρ (k - 1) (by omega) (tauQOfExp q k (by omega) hk eb.val i)
          | none => 0 := by
        have hfin_anc :
            (⟨(((2 * resQ q k i) % q ^ k) - 1) / q,
              div_q_lt_pow_pred hq.pos (by omega)
                (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.pow_pos hq.pos)))⟩ :
              Fin (q ^ (k - 1))) =
            ⟨(2 * i.val + 1) % q ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos hq.pos)⟩ :=
          Fin.ext hanc_eq
        rw [hfin_anc]
        unfold piTilted
        dsimp only
        have hdvd_prev : q ∣ q ^ (k - 1) := by simpa using Nat.pow_dvd_pow q (by omega : 1 ≤ k - 1)
        have hcos_anc : cosetExpQ q ((2 * i.val + 1) % q ^ (k - 1)) = branchExpQ q i.val := by
          unfold branchExpQ
          rw [← cosetExpQ_mod, Nat.mod_mod_of_dvd _ hdvd_prev, cosetExpQ_mod]
        rw [hcos_anc]
        cases hbr : branchExpQ q i.val with
        | none => dsimp only; ring
        | some eb =>
          dsimp only
          have htau_eq : ((2 ^ eb.val * ((2 * i.val + 1) % q ^ (k - 1))) % q ^ (k - 1)) / q =
              (tauQOfExp q k (by omega) hk eb.val i).val := by
            unfold tauQOfExp
            dsimp only
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have hfin : (⟨((2 ^ eb.val * ((2 * i.val + 1) % q ^ (k - 1))) % q ^ (k - 1)) / q,
              div_q_lt_pow_pred hq.pos (by omega) (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩ :
              Fin (q ^ (k - 1 - 1))) = tauQOfExp q k (by omega) hk eb.val i := Fin.ext htau_eq
          rw [hfin]
          ring
      rw [hpi2, hpi_anc]
      have hpow_dq : (1 - ρ) * (1 - ρ) ^ (dq q - 1) = (1 - ρ) ^ dq q := by
        have h1 : dq q = (dq q - 1) + 1 := by omega
        conv_rhs => rw [h1, pow_succ']
      have hmul_sh : (1 - ρ) * ((1 - ρ) ^ (dq q - 1) *
          rhoTilted q (by omega) ρ k (by omega) (shiftQ q k (by omega) hk i)) =
          (1 - ρ) ^ dq q * rhoTilted q (by omega) ρ k (by omega) (shiftQ q k (by omega) hk i) := by
        rw [← mul_assoc, hpow_dq]
      rw [hmul_sh]
      linarith
    · -- Non-base active coset `e.val ≥ 1`, so `2 * y ≢ 1 (mod q)` and `cosetExpQ (2y) = e - 1`
      have hnot1 : (2 * y.val) % q ≠ 1 := by
        intro h1
        have h0 : cosetExpQ q y.val = some ⟨0, dq_pos hq (by omega)⟩ :=
          (cosetExpQ_eq_some_iff hq (by omega) y.val ⟨0, dq_pos hq (by omega)⟩).mpr (by simpa using h1)
        rw [hcos] at h0
        have heq := congrArg Fin.val (Option.some.inj h0)
        exact he0 heq
      let ePrev : Fin (dq q) := ⟨e.val - 1, by omega⟩
      have hcos2 : cosetExpQ q ((2 * y.val) % q ^ k) = some ePrev := by
        rw [cosetExpQ_eq_some_iff hq (by omega)]
        rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.mul_mod]
        have h := (cosetExpQ_eq_some_iff hq (by omega) y.val e).mp hcos
        have heq : 2 ^ (ePrev.val + 1) * (2 * y.val) = 2 ^ (e.val + 1) * y.val := by
          dsimp only [ePrev]
          have h1 : e.val - 1 + 1 = e.val := by omega
          rw [h1, pow_succ]
          ring
        rwa [heq]
      unfold piTilted
      dsimp only
      rw [hcos, hcos2]
      simp only [hnot1, ↓reduceIte, add_zero]
      have hidx_eq : ((2 ^ e.val * y.val) % q ^ k) / q =
          ((2 ^ ePrev.val * ((2 * y.val) % q ^ k)) % q ^ k) / q := by
        congr 1
        rw [Nat.mul_mod (2 ^ ePrev.val), Nat.mod_mod, ← Nat.mul_mod]
        congr 1
        dsimp only [ePrev]
        have h1 : e.val = (e.val - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        ring
      have hfin : (⟨((2 ^ e.val * y.val) % q ^ k) / q,
          div_q_lt_pow_pred hq.pos (by omega) (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩ :
          Fin (q ^ (k - 1))) =
        ⟨((2 ^ ePrev.val * ((2 * y.val) % q ^ k)) % q ^ k) / q,
          div_q_lt_pow_pred hq.pos (by omega) (Nat.mod_lt _ (Nat.pow_pos hq.pos))⟩ := Fin.ext hidx_eq
      rw [hfin]
      have hpow_e : (1 - ρ) ^ e.val = (1 - ρ) * (1 - ρ) ^ ePrev.val := by
        dsimp only [ePrev]
        have h1 : e.val = (e.val - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ']
      rw [hpow_e]
      ring

end CollatzAnalytic
