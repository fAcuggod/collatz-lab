import CollatzLab.H006Spectrum

/-!
# CollatzLab.H007Resonance

Pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`)
machine-checked formalization of the algebraic core of Hypothesis `H007`:
1. Sharp `A_{SS}` nilpotency core (Theorem 1):
   - `balLift`, `step0`, `step1` on odd modulus `d` with odd multiplier `a ≥ 3`.
   - Odd small residues `r` (and symmetric `d - r`) strictly exit `S(1 / (a + 2))` under
     both `step0` and `step1` (`d < (a + 2) * balLift d _`).
   - Even small residues `r = 2 * q` strictly halve under `step0` and multiply by `a / 2`
     under `step1`, strictly decrementing the 2-adic valuation `v2 (balLift d z)` at
     every transition inside `S(1 / (a + 2)) \ {0}` (`ass_nilpotent_walk_bound`).
   - Axiom-free `decide` cycle witness mod `19` (`5 -> 17 -> 16 -> 5`) showing sharpness
     above `1 / 5`.
2. Split-word & smooth-anchor cancellation core (Theorem 3):
   - `caWord_append_general`: exact split identity for `caWord a (v1 ++ v2)`.
   - `smooth_anchor_split_mod`: exact modular cancellation of the first-half `a ^ countOnes v1`
     exponent under a smooth anchor `2 ^ (|v1| + |v2|) ≡ a ^ (|v1|_1 + |v2|_1) (mod d)`.
   - Axiom-free `decide` witness at smooth anchor `2^16 ≡ 3^10 (mod 6487)`.
-/

namespace CollatzLab.H007

open CollatzLab.H006

/-! ## Section 1 — Balanced Lift & Sharp `A_{SS}` Exit / Halving Core (Theorem 1) -/

/-- Balanced modular residue distance to `0 (mod d)`: `min (z % d) (d - z % d)`. -/
def balLift (d z : Nat) : Nat :=
  min (z % d) (d - z % d)

/-- `0`-branch modular transition `z ↦ 2⁻¹ z (mod d)`. -/
def step0 (inv2 d z : Nat) : Nat :=
  (inv2 * z) % d

/-- `1`-branch modular transition `z ↦ 2⁻¹ a z (mod d)`. -/
def step1 (inv2 a d z : Nat) : Nat :=
  (inv2 * a * z) % d

/-- Membership in the small-residue band `S(1/(a+2)) \ {0}`: `0 < |z|_d` and `(a+2)|z|_d < d`. -/
def inSmallNZ (a d z : Nat) : Prop :=
  0 < balLift d z ∧ (a + 2) * balLift d z < d

/-- Strict exit from `S(1/(a+2))`: `d < (a+2)|z|_d`. -/
def outOfSmall (a d z : Nat) : Prop :=
  d < (a + 2) * balLift d z

theorem balLift_mod (d z : Nat) : balLift d (z % d) = balLift d z := by
  simp [balLift]

theorem balLift_sub {d z : Nat} (hz : z ≤ d) : balLift d (d - z) = balLift d z := by
  by_cases hd : d = 0
  · subst hd
    simp [balLift]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    by_cases hz0 : z = 0
    · subst hz0
      simp [balLift]
    · by_cases hzd : z = d
      · subst hzd
        simp [balLift]
      · have hz_pos : 0 < z := Nat.pos_of_ne_zero hz0
        have hz_lt : z < d := Nat.lt_of_le_of_ne hz hzd
        have hdz_lt : d - z < d := by omega
        rw [balLift, balLift, Nat.mod_eq_of_lt hdz_lt, Nat.mod_eq_of_lt hz_lt]
        have hsub : d - (d - z) = z := by omega
        rw [hsub, Nat.min_comm]

theorem balLift_eq_self {d r : Nat} (h2r : 2 * r ≤ d) : balLift d r = r := by
  by_cases hd : d = 0
  · subst hd
    have hr : r = 0 := by omega
    subst hr
    simp [balLift]
  · have hr_lt : r < d := by omega
    rw [balLift, Nat.mod_eq_of_lt hr_lt]
    exact Nat.min_eq_left (by omega)

theorem balLift_cases {d z : Nat} (hd : 0 < d) :
    z % d = balLift d z ∨ z % d = d - balLift d z := by
  have hz_lt : z % d < d := Nat.mod_lt z hd
  rw [balLift]
  by_cases h : z % d ≤ d - z % d
  · left
    exact (Nat.min_eq_left h).symm
  · right
    have hgt : d - z % d ≤ z % d := by omega
    rw [Nat.min_eq_right hgt]
    omega

theorem step0_mod (inv2 d z : Nat) : step0 inv2 d (z % d) = step0 inv2 d z := by
  simp [step0, Nat.mul_mod]

theorem step1_mod (inv2 a d z : Nat) : step1 inv2 a d (z % d) = step1 inv2 a d z := by
  simp [step1, Nat.mul_mod]

private theorem mul_sub_add_mod_zero (c d r : Nat) (hr : r ≤ d) :
    ((c * (d - r)) % d + (c * r) % d) % d = 0 := by
  rw [← Nat.add_mod, ← Nat.mul_add, Nat.sub_add_cancel hr, Nat.mul_mod_left]

private theorem balLift_mul_sub {c d r : Nat} (hr : r ≤ d) :
    balLift d ((c * (d - r)) % d) = balLift d ((c * r) % d) := by
  by_cases hd : d = 0
  · subst hd
    simp [balLift]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let x := (c * r) % d
    let y := (c * (d - r)) % d
    have hx_lt : x < d := Nat.mod_lt _ hd_pos
    have hy_lt : y < d := Nat.mod_lt _ hd_pos
    have hsum : (y + x) % d = 0 := mul_sub_add_mod_zero c d r hr
    by_cases hx0 : x = 0
    · have hy0 : y = 0 := by
        rw [hx0, Nat.add_zero, Nat.mod_eq_of_lt hy_lt] at hsum
        exact hsum
      change balLift d y = balLift d x
      rw [hx0, hy0]
    · have hx_pos : 0 < x := Nat.pos_of_ne_zero hx0
      have hy_pos : 0 < y := by
        if hy0 : y = 0 then
          rw [hy0, Nat.zero_add, Nat.mod_eq_of_lt hx_lt] at hsum
          omega
        else
          exact Nat.pos_of_ne_zero hy0
      have hyx_lt : y + x < 2 * d := by omega
      have hyx_ge : d ≤ y + x := by
        if hlt : y + x < d then
          rw [Nat.mod_eq_of_lt hlt] at hsum
          omega
        else
          omega
      have hyd : y + x = d := by
        have hmod : y + x - d < d := by omega
        have hzero : (y + x - d) % d = 0 := by
          have : y + x = (y + x - d) + d := by omega
          rw [this, Nat.add_mod_right] at hsum
          exact hsum
        rw [Nat.mod_eq_of_lt hmod] at hzero
        omega
      have hy_eq : y = d - x := by omega
      change balLift d y = balLift d x
      rw [hy_eq]
      exact balLift_sub (Nat.le_of_lt hx_lt)

theorem balLift_step0_sub {inv2 d r : Nat} (hr : r ≤ d) :
    balLift d (step0 inv2 d (d - r)) = balLift d (step0 inv2 d r) :=
  balLift_mul_sub hr

theorem balLift_step1_sub {inv2 a d r : Nat} (hr : r ≤ d) :
    balLift d (step1 inv2 a d (d - r)) = balLift d (step1 inv2 a d r) := by
  simpa [step1, Nat.mul_assoc] using balLift_mul_sub (c := inv2 * a) (d := d) hr

private theorem odd_sum_div2_mul {d m : Nat} (hd : d % 2 = 1) (hm : m % 2 = 1) :
    2 * ((d + m) / 2) = d + m := by
  omega

private theorem odd_sub_div2_mul {d m : Nat} (hd : d % 2 = 1) (hm : m % 2 = 1) (hle : m ≤ d) :
    2 * ((d - m) / 2) = d - m := by
  omega

/-- Exact formula for `step0` on an odd residue `0 < m < d` when `d` is odd. -/
theorem step0_odd_exact {inv2 d m : Nat} (hd : d % 2 = 1) (hm_odd : m % 2 = 1)
    (_hm_pos : 0 < m) (hm_lt : m < d) (hinv : (inv2 * 2) % d = 1) :
    step0 inv2 d m = (d + m) / 2 := by
  have h2k : 2 * ((d + m) / 2) = d + m := odd_sum_div2_mul hd hm_odd
  have hk_lt : (d + m) / 2 < d := by omega
  calc
    step0 inv2 d m = (inv2 * m) % d := rfl
    _ = (inv2 * d + inv2 * m) % d := by rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
    _ = (inv2 * (d + m)) % d := by rw [← Nat.mul_add]
    _ = (inv2 * (2 * ((d + m) / 2))) % d := by rw [h2k]
    _ = ((inv2 * 2) * ((d + m) / 2)) % d := by rw [Nat.mul_assoc]
    _ = (((inv2 * 2) % d) * (((d + m) / 2) % d)) % d := Nat.mul_mod _ _ d
    _ = (1 * ((d + m) / 2)) % d := by rw [hinv, Nat.mod_eq_of_lt hk_lt]
    _ = (d + m) / 2 := by rw [Nat.one_mul, Nat.mod_eq_of_lt hk_lt]

/-- Balanced lift of `step0` on an odd residue `0 < m < d` equals `(d - m) / 2`. -/
theorem balLift_step0_odd {inv2 d m : Nat} (hd : d % 2 = 1) (hm_odd : m % 2 = 1)
    (hm_pos : 0 < m) (hm_lt : m < d) (hinv : (inv2 * 2) % d = 1) :
    balLift d (step0 inv2 d m) = (d - m) / 2 := by
  rw [step0_odd_exact hd hm_odd hm_pos hm_lt hinv]
  have hk_lt : (d + m) / 2 < d := by omega
  have hsub : d - (d + m) / 2 = (d - m) / 2 := by omega
  rw [balLift, Nat.mod_eq_of_lt hk_lt, hsub]
  exact Nat.min_eq_right (by omega)

/-- Odd small residues (`r` and `d - r`) strictly exit `S(1/(a+2))` under `step0`. -/
theorem step0_odd_exits {inv2 a d r : Nat}
    (hd : d % 2 = 1) (ha : 3 ≤ a) (hr_odd : r % 2 = 1)
    (hr_pos : 0 < r) (hr_small : (a + 2) * r < d) (hinv : (inv2 * 2) % d = 1) :
    outOfSmall a d (step0 inv2 d r) ∧ outOfSmall a d (step0 inv2 d (d - r)) := by
  have hd_pos : 0 < d := by
    have : r ≤ (a + 2) * r := Nat.le_mul_of_pos_left r (by omega)
    omega
  have hr_lt : r < d := by
    have : r ≤ (a + 2) * r := Nat.le_mul_of_pos_left r (by omega)
    omega
  have hbal : balLift d (step0 inv2 d r) = (d - r) / 2 :=
    balLift_step0_odd hd hr_odd hr_pos hr_lt hinv
  have hsub : balLift d (step0 inv2 d (d - r)) = balLift d (step0 inv2 d r) :=
    balLift_step0_sub (Nat.le_of_lt hr_lt)
  have h2sub : 2 * ((d - r) / 2) = d - r := odd_sub_div2_mul hd hr_odd (Nat.le_of_lt hr_lt)
  have hineq2 : 2 * d < 2 * ((a + 2) * ((d - r) / 2)) := by
    have hmul : 2 * ((a + 2) * ((d - r) / 2)) = (a + 2) * (d - r) := by
      calc 2 * ((a + 2) * ((d - r) / 2))
          = (a + 2) * (2 * ((d - r) / 2)) := Nat.mul_left_comm _ _ _
        _ = (a + 2) * (d - r) := by rw [h2sub]
    have hsplit : (a + 2) * (d - r) + (a + 2) * r = (a + 2) * d := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hr_lt)]
    have had : 3 * d ≤ a * d := Nat.mul_le_mul_right d ha
    have hadd : (a + 2) * d = a * d + 2 * d := Nat.add_mul a 2 d
    omega
  have hout : outOfSmall a d (step0 inv2 d r) := by
    rw [outOfSmall, hbal]
    omega
  refine ⟨hout, ?_⟩
  rw [outOfSmall, hsub]
  exact hout

/-- Odd small residues (`r` and `d - r`) strictly exit `S(1/(a+2))` under `step1`. -/
theorem step1_odd_exits {inv2 a d r : Nat}
    (hd : d % 2 = 1) (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hr_odd : r % 2 = 1)
    (hr_pos : 0 < r) (hr_small : (a + 2) * r < d) (hinv : (inv2 * 2) % d = 1) :
    outOfSmall a d (step1 inv2 a d r) ∧ outOfSmall a d (step1 inv2 a d (d - r)) := by
  have har_pos : 0 < a * r := Nat.mul_pos (by omega) hr_pos
  have har_lt : a * r < d := by
    have : a * r ≤ (a + 2) * r := Nat.mul_le_mul_right r (by omega)
    omega
  have har_odd : (a * r) % 2 = 1 := by
    rw [Nat.mul_mod, ha_odd, hr_odd]
  have hr_lt : r < d := by
    have : r ≤ (a + 2) * r := Nat.le_mul_of_pos_left r (by omega)
    omega
  have hstep1_eq : step1 inv2 a d r = step0 inv2 d (a * r) := by
    simp [step1, step0, Nat.mul_assoc]
  have hbal : balLift d (step1 inv2 a d r) = (d - a * r) / 2 := by
    rw [hstep1_eq]
    exact balLift_step0_odd hd har_odd har_pos har_lt hinv
  have hsub : balLift d (step1 inv2 a d (d - r)) = balLift d (step1 inv2 a d r) :=
    balLift_step1_sub (Nat.le_of_lt hr_lt)
  have h2sub : 2 * ((d - a * r) / 2) = d - a * r :=
    odd_sub_div2_mul hd har_odd (Nat.le_of_lt har_lt)
  have hineq2 : 2 * d < 2 * ((a + 2) * ((d - a * r) / 2)) := by
    have hmul : 2 * ((a + 2) * ((d - a * r) / 2)) = (a + 2) * (d - a * r) := by
      calc 2 * ((a + 2) * ((d - a * r) / 2))
          = (a + 2) * (2 * ((d - a * r) / 2)) := Nat.mul_left_comm _ _ _
        _ = (a + 2) * (d - a * r) := by rw [h2sub]
    have hsplit : (a + 2) * (d - a * r) + (a + 2) * (a * r) = (a + 2) * d := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt har_lt)]
    have hcomm : (a + 2) * (a * r) = a * ((a + 2) * r) := Nat.mul_left_comm _ _ _
    have hbound : a * ((a + 2) * r) < a * d := Nat.mul_lt_mul_of_pos_left hr_small (by omega)
    have hadd : (a + 2) * d = a * d + 2 * d := Nat.add_mul a 2 d
    omega
  have hout : outOfSmall a d (step1 inv2 a d r) := by
    rw [outOfSmall, hbal]
    omega
  refine ⟨hout, ?_⟩
  rw [outOfSmall, hsub]
  exact hout

private theorem mul_sub_complement {c d r x : Nat}
    (hr : r ≤ d) (hx_pos : 0 < x) (hx_lt : x < d) (hx_eq : (c * r) % d = x) :
    (c * (d - r)) % d = d - x := by
  have hd_pos : 0 < d := Nat.lt_trans hx_pos hx_lt
  have hsum : ((c * (d - r)) % d + x) % d = 0 := by
    rw [← hx_eq]
    exact mul_sub_add_mod_zero c d r hr
  let y := (c * (d - r)) % d
  have hy_lt : y < d := Nat.mod_lt _ hd_pos
  have hy_pos : 0 < y := by
    if hy0 : y = 0 then
      change (y + x) % d = 0 at hsum
      rw [hy0, Nat.zero_add, Nat.mod_eq_of_lt hx_lt] at hsum
      omega
    else
      exact Nat.pos_of_ne_zero hy0
  have hyx_ge : d ≤ y + x := by
    if hlt : y + x < d then
      change (y + x) % d = 0 at hsum
      rw [Nat.mod_eq_of_lt hlt] at hsum
      omega
    else
      omega
  have hyx_lt : y + x < 2 * d := by omega
  have hmod : y + x - d < d := by omega
  have hzero : (y + x - d) % d = 0 := by
    have : y + x = (y + x - d) + d := by omega
    change (y + x) % d = 0 at hsum
    rw [this, Nat.add_mod_right] at hsum
    exact hsum
  rw [Nat.mod_eq_of_lt hmod] at hzero
  change y = d - x
  omega

/-- Even small residues `r = 2 * q` strictly halve under `step0` (for both `r` and `d - r`). -/
theorem step0_even_halves {inv2 a d q : Nat}
    (ha : 3 ≤ a) (hq_pos : 0 < q) (hr_small : (a + 2) * (2 * q) < d)
    (hinv : (inv2 * 2) % d = 1) :
    step0 inv2 d (2 * q) = q ∧
    step0 inv2 d (d - 2 * q) = d - q ∧
    q < 2 * q ∧
    balLift d (step0 inv2 d (2 * q)) = q ∧
    balLift d (step0 inv2 d (d - 2 * q)) = q := by
  have h2q_lt : 2 * q < d := by
    have : 2 * q ≤ (a + 2) * (2 * q) := Nat.le_mul_of_pos_left (2 * q) (by omega)
    omega
  have hq_lt : q < d := by omega
  have hs0 : step0 inv2 d (2 * q) = q := by
    calc
      step0 inv2 d (2 * q) = ((inv2 * 2) * q) % d := by simp [step0, Nat.mul_assoc]
      _ = (((inv2 * 2) % d) * (q % d)) % d := Nat.mul_mod _ _ d
      _ = (1 * q) % d := by rw [hinv, Nat.mod_eq_of_lt hq_lt]
      _ = q := by rw [Nat.one_mul, Nat.mod_eq_of_lt hq_lt]
  have hs0_sub : step0 inv2 d (d - 2 * q) = d - q :=
    mul_sub_complement (Nat.le_of_lt h2q_lt) hq_pos hq_lt hs0
  have hbal1 : balLift d (step0 inv2 d (2 * q)) = q := by
    rw [hs0]
    exact balLift_eq_self (Nat.le_of_lt h2q_lt)
  have hbal2 : balLift d (step0 inv2 d (d - 2 * q)) = q := by
    rw [balLift_step0_sub (Nat.le_of_lt h2q_lt), hbal1]
  exact ⟨hs0, hs0_sub, by omega, hbal1, hbal2⟩

/-- Even small residues `r = 2 * q` map to `a * q` (or `d - a * q`) under `step1`. -/
theorem step1_even_mul {inv2 a d q : Nat}
    (ha : 3 ≤ a) (hq_pos : 0 < q) (hr_small : (a + 2) * (2 * q) < d)
    (hinv : (inv2 * 2) % d = 1) :
    step1 inv2 a d (2 * q) = a * q ∧
    step1 inv2 a d (d - 2 * q) = d - a * q ∧
    2 * (a * q) < d ∧
    balLift d (step1 inv2 a d (2 * q)) = a * q ∧
    balLift d (step1 inv2 a d (d - 2 * q)) = a * q := by
  have h2q_lt : 2 * q < d := by
    have : 2 * q ≤ (a + 2) * (2 * q) := Nat.le_mul_of_pos_left (2 * q) (by omega)
    omega
  have h2aq_lt : 2 * (a * q) < d := by
    have : 2 * (a * q) = a * (2 * q) := Nat.mul_left_comm _ _ _
    have hle : a * (2 * q) ≤ (a + 2) * (2 * q) := Nat.mul_le_mul_right (2 * q) (by omega)
    omega
  have haq_pos : 0 < a * q := Nat.mul_pos (by omega) hq_pos
  have haq_lt : a * q < d := by omega
  have hs1 : step1 inv2 a d (2 * q) = a * q := by
    calc
      step1 inv2 a d (2 * q) = ((inv2 * 2) * (a * q)) % d := by
        simp [step1, Nat.mul_assoc, Nat.mul_left_comm a 2 q]
      _ = (((inv2 * 2) % d) * ((a * q) % d)) % d := Nat.mul_mod _ _ d
      _ = (1 * (a * q)) % d := by rw [hinv, Nat.mod_eq_of_lt haq_lt]
      _ = a * q := by rw [Nat.one_mul, Nat.mod_eq_of_lt haq_lt]
  have hs1_sub : step1 inv2 a d (d - 2 * q) = d - a * q := by
    simpa [step1, Nat.mul_assoc] using
      mul_sub_complement (c := inv2 * a) (Nat.le_of_lt h2q_lt) haq_pos haq_lt (by simpa [step1, Nat.mul_assoc] using hs1)
  have hbal1 : balLift d (step1 inv2 a d (2 * q)) = a * q := by
    rw [hs1]
    exact balLift_eq_self (Nat.le_of_lt h2aq_lt)
  have hbal2 : balLift d (step1 inv2 a d (d - 2 * q)) = a * q := by
    rw [balLift_step1_sub (Nat.le_of_lt h2q_lt), hbal1]
  exact ⟨hs1, hs1_sub, h2aq_lt, hbal1, hbal2⟩

/-! ## Section 2 — 2-Adic Valuation Termination & Walk Bound for `A_{SS}` -/

/-- Exact 2-adic valuation `v_2(n)` on `Nat` (with `v2 0 = 0`). -/
def v2 : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + v2 ((n + 1) / 2) else 0

theorem v2_two_mul {q : Nat} (hq : 0 < q) : v2 (2 * q) = 1 + v2 q := by
  cases h2q : 2 * q with
  | zero => omega
  | succ m =>
    have hm_even : (m + 1) % 2 = 0 := by omega
    have hm_div : (m + 1) / 2 = q := by omega
    simp [v2, hm_even, hm_div]

theorem v2_odd_mul {a : Nat} (ha : a % 2 = 1) : ∀ q : Nat, v2 (a * q) = v2 q
  | 0 => by simp [v2]
  | q + 1 => by
    by_cases hq_odd : (q + 1) % 2 = 1
    · have haq_odd : (a * (q + 1)) % 2 = 1 := by
        rw [Nat.mul_mod, ha, hq_odd]
      have haq_ne : a * (q + 1) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.succ_pos q))
      cases h : a * (q + 1) with
      | zero => exact absurd h haq_ne
      | succ m =>
        have hm_odd : (m + 1) % 2 = 1 := by rw [← h]; exact haq_odd
        have hm_ne : (m + 1) % 2 ≠ 0 := by omega
        have hq_ne : (q + 1) % 2 ≠ 0 := by omega
        simp [v2, hm_ne, hq_ne]
    · have hq_even : (q + 1) % 2 = 0 := by omega
      let q' := (q + 1) / 2
      have hq'_pos : 0 < q' := by omega
      have hq_eq : q + 1 = 2 * q' := by omega
      have hq'_lt : q' < q + 1 := by omega
      have ih := v2_odd_mul ha q'
      rw [hq_eq, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc,
          v2_two_mul (Nat.mul_pos (by omega) hq'_pos), v2_two_mul hq'_pos, ih]
termination_by q => q

theorem two_pow_v2_le : ∀ n : Nat, 0 < n → 2 ^ v2 n ≤ n
  | 0, hn => by omega
  | n + 1, _ => by
    by_cases heven : (n + 1) % 2 = 0
    · have hq_pos : 0 < (n + 1) / 2 := by omega
      have hq_lt : (n + 1) / 2 < n + 1 := by omega
      have ih := two_pow_v2_le ((n + 1) / 2) hq_pos
      simp only [v2, heven, ↓reduceIte]
      rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm _ 2]
      omega
    · simp only [v2, heven, ↓reduceIte, Nat.pow_zero]
      omega
termination_by n => n

private theorem pow2_lt_iff_exp_lt {k t : Nat} : 2 ^ k < 2 ^ t → k < t := by
  intro hlt
  if hle : t ≤ k then
    have hpow : 2 ^ t ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
    omega
  else
    omega

/-- Single `A_{SS}` transition selected by `b : Bool` (`false` = `step0`, `true` = `step1`). -/
def applySSStep (inv2 a d z : Nat) (b : Bool) : Nat :=
  if b then step1 inv2 a d z else step0 inv2 d z

/-- Execute a sequence of `A_{SS}` transitions along `w : List Bool`. -/
def runSSWalk (inv2 a d : Nat) : Nat → List Bool → Nat
  | z, [] => z
  | z, b :: rest => runSSWalk inv2 a d (applySSStep inv2 a d z b) rest

/-- Every vertex along the walk starting at `z` remains in `S(1/(a+2)) \ {0}`. -/
def AllInSmallNZ (inv2 a d : Nat) : Nat → List Bool → Prop
  | z, [] => inSmallNZ a d z
  | z, b :: rest => inSmallNZ a d z ∧ AllInSmallNZ inv2 a d (applySSStep inv2 a d z b) rest

private theorem applySSStep_mod (inv2 a d z : Nat) (b : Bool) :
    applySSStep inv2 a d (z % d) b = applySSStep inv2 a d z b := by
  cases b <;> simp [applySSStep, step0_mod, step1_mod]

/-- Every single step staying in `S(1/(a+2)) \ {0}` strictly decrements `v2 (balLift d z)` by `1`. -/
theorem ass_step_v2_decr {inv2 a d z : Nat} (b : Bool)
    (hd : d % 2 = 1) (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hinv : (inv2 * 2) % d = 1)
    (hz : inSmallNZ a d z) (hnext : inSmallNZ a d (applySSStep inv2 a d z b)) :
    v2 (balLift d (applySSStep inv2 a d z b)) + 1 = v2 (balLift d z) := by
  have hd_pos : 0 < d := by
    have := hz.2
    omega
  let r := balLift d z
  have hr_pos : 0 < r := hz.1
  have hr_small : (a + 2) * r < d := hz.2
  have hcases : z % d = r ∨ z % d = d - r := balLift_cases hd_pos
  have hr_even : r % 2 = 0 := by
    if hr_odd : r % 2 = 1 then
      have hout : outOfSmall a d (applySSStep inv2 a d z b) := by
        rw [← applySSStep_mod]
        cases b
        · have h0 := step0_odd_exits (inv2 := inv2) hd ha hr_odd hr_pos hr_small hinv
          rcases hcases with hz_eq | hz_eq
          · simpa [applySSStep, hz_eq] using h0.1
          · simpa [applySSStep, hz_eq] using h0.2
        · have h1 := step1_odd_exits (inv2 := inv2) hd ha ha_odd hr_odd hr_pos hr_small hinv
          rcases hcases with hz_eq | hz_eq
          · simpa [applySSStep, hz_eq] using h1.1
          · simpa [applySSStep, hz_eq] using h1.2
      exact absurd hout (Nat.not_lt.mpr (Nat.le_of_lt hnext.2))
    else
      omega
  let q := r / 2
  have hq_pos : 0 < q := by omega
  have hr_eq : r = 2 * q := by omega
  have hr_small' : (a + 2) * (2 * q) < d := by simpa [hr_eq] using hr_small
  rw [← applySSStep_mod]
  cases b
  · have hs0 := step0_even_halves (inv2 := inv2) ha hq_pos hr_small' hinv
    have hbal_next : balLift d (applySSStep inv2 a d (z % d) false) = q := by
      rcases hcases with hz_eq | hz_eq
      · simpa [applySSStep, hz_eq, hr_eq] using hs0.2.2.2.1
      · simpa [applySSStep, hz_eq, hr_eq] using hs0.2.2.2.2
    change v2 (balLift d (applySSStep inv2 a d (z % d) false)) + 1 = v2 r
    rw [hbal_next, hr_eq, v2_two_mul hq_pos, Nat.add_comm]
  · have hs1 := step1_even_mul (inv2 := inv2) ha hq_pos hr_small' hinv
    have hbal_next : balLift d (applySSStep inv2 a d (z % d) true) = a * q := by
      rcases hcases with hz_eq | hz_eq
      · simpa [applySSStep, hz_eq, hr_eq] using hs1.2.2.2.1
      · simpa [applySSStep, hz_eq, hr_eq] using hs1.2.2.2.2
    change v2 (balLift d (applySSStep inv2 a d (z % d) true)) + 1 = v2 r
    rw [hbal_next, v2_odd_mul ha_odd q, hr_eq, v2_two_mul hq_pos, Nat.add_comm]

private theorem allInSmallNZ_head {inv2 a d z : Nat} :
    ∀ {w : List Bool}, AllInSmallNZ inv2 a d z w → inSmallNZ a d z
  | [], h => h
  | _ :: _, h => h.1

/-- Exact nilpotency length conservation along any walk staying in `S(1/(a+2)) \ {0}`. -/
theorem ass_nilpotent_walk_exact {inv2 a d : Nat}
    (hd : d % 2 = 1) (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hinv : (inv2 * 2) % d = 1) :
    ∀ (z : Nat) (w : List Bool),
      AllInSmallNZ inv2 a d z w →
      w.length + v2 (balLift d (runSSWalk inv2 a d z w)) = v2 (balLift d z)
  | z, [], _ => by simp [runSSWalk]
  | z, b :: rest, h => by
    have ih := ass_nilpotent_walk_exact hd ha ha_odd hinv (applySSStep inv2 a d z b) rest h.2
    have hstep := ass_step_v2_decr b hd ha ha_odd hinv h.1 (allInSmallNZ_head h.2)
    calc
      (b :: rest).length + v2 (balLift d (runSSWalk inv2 a d z (b :: rest)))
          = (rest.length + v2 (balLift d (runSSWalk inv2 a d (applySSStep inv2 a d z b) rest))) + 1 := by
              simp [runSSWalk]
              omega
      _ = v2 (balLift d (applySSStep inv2 a d z b)) + 1 := by rw [ih]
      _ = v2 (balLift d z) := hstep

/-- Theorem 1 (`A_{SS}` Nilpotency Walk Bound): any valid walk `w` inside `S(1/(a+2)) \ {0}`
starting at `z` has length `w.length ≤ v2 (balLift d z)`, hence `w.length < t` whenever
`balLift d z < 2 ^ t`, and the sharp bound `w.length ≤ Nat.log2 (balLift d z)`. In particular,
every walk of length `L_max = Nat.log2 (balLift d z) + 1` exits `S(1/(a+2))` (`A_{SS}^{L_max} = 0`). -/
theorem ass_nilpotent_walk_bound {inv2 a d z t : Nat} (w : List Bool)
    (hd : d % 2 = 1) (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hinv : (inv2 * 2) % d = 1)
    (hwalk : AllInSmallNZ inv2 a d z w) (hlt : balLift d z < 2 ^ t) :
    w.length ≤ v2 (balLift d z) ∧ w.length < t ∧ w.length ≤ Nat.log2 (balLift d z) := by
  have hex := ass_nilpotent_walk_exact hd ha ha_odd hinv z w hwalk
  have hle_v2 : w.length ≤ v2 (balLift d z) := by omega
  have hz_pos : 0 < balLift d z := (allInSmallNZ_head hwalk).1
  have h2pow : 2 ^ v2 (balLift d z) ≤ balLift d z := two_pow_v2_le (balLift d z) hz_pos
  have hv2_lt : v2 (balLift d z) < t := pow2_lt_iff_exp_lt (Nat.lt_of_le_of_lt h2pow hlt)
  have hlog : balLift d z < 2 ^ (Nat.log2 (balLift d z) + 1) :=
    Nat.lt_log2_self
  have hv2_le_log : v2 (balLift d z) ≤ Nat.log2 (balLift d z) := by
    have := pow2_lt_iff_exp_lt (Nat.lt_of_le_of_lt h2pow hlog)
    omega
  exact ⟨hle_v2, Nat.lt_of_le_of_lt hle_v2 hv2_lt, Nat.le_trans hle_v2 hv2_le_log⟩

/-- Universal sharpness of the `1 / (a + 2)` nilpotency threshold: for every odd `a ≥ 3`,
at `d = a + 2` (so `(a + 2) * balLift d 1 = d`), the `step1` orbit `1 -> a + 1 -> 1` forms
a 2-cycle of balanced lift `1`. -/
theorem sharpness_cycle_a_plus_2 {a : Nat} (ha : 3 ≤ a) (ha_odd : a % 2 = 1) :
    let d := a + 2
    let inv2 := (a + 3) / 2
    d % 2 = 1 ∧
    (inv2 * 2) % d = 1 ∧
    step1 inv2 a d 1 = a + 1 ∧
    step1 inv2 a d (a + 1) = 1 ∧
    balLift d 1 = 1 ∧
    balLift d (a + 1) = 1 := by
  intro d inv2
  have hd_odd : d % 2 = 1 := by dsimp [d]; omega
  have hd_gt1 : 1 < d := by dsimp [d]; omega
  have h2inv : inv2 * 2 = d + 1 := by dsimp [inv2, d]; omega
  have hinv : (inv2 * 2) % d = 1 := by
    rw [h2inv, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hd_gt1]
  have hinv2_ge2 : 2 ≤ inv2 := by dsimp [inv2]; omega
  have hmul_id : inv2 * a = (inv2 - 2) * d + (a + 1) := by
    have h1 : inv2 * d = inv2 * a + inv2 * 2 := by
      dsimp [d]
      rw [Nat.mul_add]
    have h2 : (inv2 - 2) * d + d + d = inv2 * d := by
      have hsub : (inv2 - 2) + 2 = inv2 := Nat.sub_add_cancel hinv2_ge2
      calc
        (inv2 - 2) * d + d + d = (inv2 - 2) * d + 2 * d := by omega
        _ = ((inv2 - 2) + 2) * d := (Nat.add_mul _ _ _).symm
        _ = inv2 * d := by rw [hsub]
    have hd_def : d = a + 2 := rfl
    omega
  have hs1_1 : step1 inv2 a d 1 = a + 1 := by
    have ha1_lt : a + 1 < d := by dsimp [d]; omega
    calc
      step1 inv2 a d 1 = (inv2 * a) % d := by simp [step1]
      _ = ((inv2 - 2) * d + (a + 1)) % d := by rw [hmul_id]
      _ = (a + 1) % d := by rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
      _ = a + 1 := Nat.mod_eq_of_lt ha1_lt
  have hsq_id : (a + 1) * (a + 1) = a * d + 1 := by
    dsimp [d]
    have : a * (a + 2) + 1 = (a + 1) * (a + 1) := by
      calc
        a * (a + 2) + 1 = a * a + a * 2 + 1 := by rw [Nat.mul_add, Nat.add_assoc]
        _ = (a * a + a) + (a + 1) := by omega
        _ = a * (a + 1) + 1 * (a + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.one_mul]
        _ = (a + 1) * (a + 1) := (Nat.add_mul _ _ _).symm
    exact this.symm
  have hs1_a1 : step1 inv2 a d (a + 1) = 1 := by
    calc
      step1 inv2 a d (a + 1) = ((inv2 * a) * (a + 1)) % d := rfl
      _ = (((inv2 * a) % d) * ((a + 1) % d)) % d := Nat.mul_mod _ _ d
      _ = ((a + 1) * (a + 1)) % d := by
            have ha1_eq : (inv2 * a) % d = a + 1 := by simpa [step1] using hs1_1
            have ha1_lt : a + 1 < d := by dsimp [d]; omega
            rw [ha1_eq, Nat.mod_eq_of_lt ha1_lt]
      _ = (a * d + 1) % d := by rw [hsq_id]
      _ = 1 := by
            rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hd_gt1]
  have hbal1 : balLift d 1 = 1 := balLift_eq_self (by dsimp [d]; omega)
  have hbala1 : balLift d (a + 1) = 1 := by
    have : a + 1 = d - 1 := rfl
    rw [this, balLift_sub (by dsimp [d]; omega)]
    exact hbal1
  exact ⟨hd_odd, hinv, hs1_1, hs1_a1, hbal1, hbala1⟩

/-- Axiom-free `decide` sharpness witness at `d = 5, a = 3, inv2 = 3`:
`(3 * 2) % 5 = 1` and `1 -> 4 -> 1` is a 2-cycle with `balLift 5 z = 1`. -/
theorem witness_h007_d5_cycle :
    (3 * 2) % 5 = 1 ∧
    step1 3 3 5 1 = 4 ∧
    step1 3 3 5 4 = 1 ∧
    balLift 5 1 = 1 ∧
    balLift 5 4 = 1 := by
  decide

/-- Sharpness witness mod `19`: above `1/5`, the `step1` orbit `5 -> 17 -> 16 -> 5` forms a
3-cycle with every vertex satisfying `balLift 19 z ≤ 5` (`5/19 < 0.27 < 1/3`). -/
theorem witness_h007_p19_cycle :
    (10 * 2) % 19 = 1 ∧
    step1 10 3 19 5 = 17 ∧
    step1 10 3 19 17 = 16 ∧
    step1 10 3 19 16 = 5 ∧
    balLift 19 5 ≤ 5 ∧
    balLift 19 17 ≤ 5 ∧
    balLift 19 16 ≤ 5 := by
  decide

/-! ## Section 3 — Split-Word & Smooth-Anchor Cancellation Core (Theorem 3) -/

theorem countOnes_append_general : ∀ (v1 v2 : List Bool),
    countOnes (v1 ++ v2) = countOnes v1 + countOnes v2
  | [], v2 => by simp [countOnes]
  | false :: rest, v2 => by
    simp [List.cons_append, countOnes, countOnes_append_general rest v2]
  | true :: rest, v2 => by
    simp [List.cons_append, countOnes, countOnes_append_general rest v2, Nat.add_assoc]

/-- Exact split-word formula for `caWord a (v1 ++ v2)`. -/
theorem caWord_append_general (a : Nat) : ∀ (v1 v2 : List Bool),
    caWord a (v1 ++ v2) = a ^ countOnes v2 * caWord a v1 + 2 ^ v1.length * caWord a v2
  | [], v2 => by simp [caWord]
  | false :: rest, v2 => by
    have ih := caWord_append_general a rest v2
    calc
      caWord a ((false :: rest) ++ v2)
          = 2 * caWord a (rest ++ v2) := rfl
      _ = 2 * (a ^ countOnes v2 * caWord a rest + 2 ^ rest.length * caWord a v2) := by rw [ih]
      _ = 2 * (a ^ countOnes v2 * caWord a rest) + 2 * (2 ^ rest.length * caWord a v2) := Nat.mul_add _ _ _
      _ = a ^ countOnes v2 * (2 * caWord a rest) + (2 ^ rest.length * 2) * caWord a v2 := by
          ac_rfl
      _ = a ^ countOnes v2 * caWord a (false :: rest) + 2 ^ (false :: rest).length * caWord a v2 := by
          simp [caWord, List.length_cons, Nat.pow_succ]
  | true :: rest, v2 => by
    have ih := caWord_append_general a rest v2
    calc
      caWord a ((true :: rest) ++ v2)
          = a ^ countOnes (rest ++ v2) + 2 * caWord a (rest ++ v2) := rfl
      _ = a ^ (countOnes rest + countOnes v2) +
            2 * (a ^ countOnes v2 * caWord a rest + 2 ^ rest.length * caWord a v2) := by
          rw [countOnes_append_general, ih]
      _ = a ^ countOnes v2 * a ^ countOnes rest +
            (a ^ countOnes v2 * (2 * caWord a rest) + (2 ^ rest.length * 2) * caWord a v2) := by
          rw [Nat.pow_add, Nat.mul_comm (a ^ countOnes rest) (a ^ countOnes v2), Nat.mul_add]
          ac_rfl
      _ = a ^ countOnes v2 * (a ^ countOnes rest + 2 * caWord a rest) +
            2 ^ (true :: rest).length * caWord a v2 := by
          rw [← Nat.add_assoc, ← Nat.mul_add]
          simp [List.length_cons, Nat.pow_succ]

private theorem gt_one_of_inv2 {inv2 d : Nat} (hinv : (inv2 * 2) % d = 1) : 1 < d := by
  if hle : d ≤ 1 then
    have h01 : d = 0 ∨ d = 1 := by omega
    rcases h01 with rfl | rfl
    · rw [Nat.mod_zero] at hinv
      omega
    · rw [Nat.mod_one] at hinv
      omega
  else
    omega

private theorem inv2_pow_mul_two_pow {inv2 d : Nat} (hinv : (inv2 * 2) % d = 1) :
    ∀ k : Nat, (inv2 ^ k * 2 ^ k) % d = 1
  | 0 => by
    have hd : 1 < d := gt_one_of_inv2 hinv
    simp [Nat.mod_eq_of_lt hd]
  | k + 1 => by
    have ih := inv2_pow_mul_two_pow hinv k
    have hd : 1 < d := gt_one_of_inv2 hinv
    calc
      (inv2 ^ (k + 1) * 2 ^ (k + 1)) % d
          = ((inv2 ^ k * inv2) * (2 ^ k * 2)) % d := by rw [Nat.pow_succ, Nat.pow_succ]
      _ = ((inv2 * 2) * (inv2 ^ k * 2 ^ k)) % d := by
          have : (inv2 ^ k * inv2) * (2 ^ k * 2) = (inv2 * 2) * (inv2 ^ k * 2 ^ k) := by
            ac_rfl
          rw [this]
      _ = (((inv2 * 2) % d) * ((inv2 ^ k * 2 ^ k) % d)) % d := Nat.mul_mod _ _ d
      _ = 1 := by rw [hinv, ih, Nat.one_mul, Nat.mod_eq_of_lt hd]

/-- Theorem 3 (Smooth-Anchor Split Cancellation): when `2 ^ (|v1| + |v2|) ≡ a ^ (|v1|_1 + |v2|_1) (mod d)`,
multiplying `(2^u * a^|v1|_1) * caWord a (v1 ++ v2)` by `inv2^(|v1| + |v2|)` cancels the first-half
`a^|v1|_1` exponent cleanly modulo `d`. -/
theorem smooth_anchor_split_mod {d a inv2 u : Nat} (v1 v2 : List Bool)
    (hinv : (inv2 * 2) % d = 1)
    (hanchor : (2 ^ v1.length * 2 ^ v2.length) % d =
               (a ^ countOnes v1 * a ^ countOnes v2) % d) :
    (inv2 ^ (v1.length + v2.length) * ((2 ^ u * a ^ countOnes v1) * caWord a (v1 ++ v2))) % d =
    (2 ^ u * caWord a v1 + inv2 ^ v2.length * (2 ^ u * a ^ countOnes v1 * caWord a v2)) % d := by
  let n1 := v1.length
  let n2 := v2.length
  let j1 := countOnes v1
  let j2 := countOnes v2
  have hsplit : caWord a (v1 ++ v2) = a ^ j2 * caWord a v1 + 2 ^ n1 * caWord a v2 :=
    caWord_append_general a v1 v2
  have h1 : (inv2 ^ (n1 + n2) * ((2 ^ u * a ^ j1) * (a ^ j2 * caWord a v1))) % d =
      (2 ^ u * caWord a v1) % d := by
    have hrearr :
        inv2 ^ (n1 + n2) * ((2 ^ u * a ^ j1) * (a ^ j2 * caWord a v1)) =
        inv2 ^ (n1 + n2) * ((a ^ j1 * a ^ j2) * (2 ^ u * caWord a v1)) := by
      ac_rfl
    have hrearr2 :
        inv2 ^ (n1 + n2) * ((2 ^ n1 * 2 ^ n2) * (2 ^ u * caWord a v1)) =
        (inv2 ^ (n1 + n2) * 2 ^ (n1 + n2)) * (2 ^ u * caWord a v1) := by
      rw [← Nat.pow_add 2 n1 n2]
      ac_rfl
    calc
      (inv2 ^ (n1 + n2) * ((2 ^ u * a ^ j1) * (a ^ j2 * caWord a v1))) % d
          = (inv2 ^ (n1 + n2) * ((a ^ j1 * a ^ j2) * (2 ^ u * caWord a v1))) % d := by rw [hrearr]
      _ = ((inv2 ^ (n1 + n2) % d) * (((a ^ j1 * a ^ j2) % d) * ((2 ^ u * caWord a v1) % d) % d)) % d := by
          rw [Nat.mul_mod, Nat.mul_mod (a ^ j1 * a ^ j2) _ d]
      _ = ((inv2 ^ (n1 + n2) % d) * (((2 ^ n1 * 2 ^ n2) % d) * ((2 ^ u * caWord a v1) % d) % d)) % d := by
          rw [← hanchor]
      _ = (inv2 ^ (n1 + n2) * ((2 ^ n1 * 2 ^ n2) * (2 ^ u * caWord a v1))) % d := by
          rw [← Nat.mul_mod (2 ^ n1 * 2 ^ n2) _ d, ← Nat.mul_mod]
      _ = ((inv2 ^ (n1 + n2) * 2 ^ (n1 + n2)) * (2 ^ u * caWord a v1)) % d := by rw [hrearr2]
      _ = (((inv2 ^ (n1 + n2) * 2 ^ (n1 + n2)) % d) * ((2 ^ u * caWord a v1) % d)) % d := Nat.mul_mod _ _ d
      _ = (2 ^ u * caWord a v1) % d := by
          rw [inv2_pow_mul_two_pow hinv (n1 + n2), Nat.one_mul, Nat.mod_mod]
  have h2 : (inv2 ^ (n1 + n2) * ((2 ^ u * a ^ j1) * (2 ^ n1 * caWord a v2))) % d =
      (inv2 ^ n2 * (2 ^ u * a ^ j1 * caWord a v2)) % d := by
    have hrearr :
        inv2 ^ (n1 + n2) * ((2 ^ u * a ^ j1) * (2 ^ n1 * caWord a v2)) =
        (inv2 ^ n1 * 2 ^ n1) * (inv2 ^ n2 * (2 ^ u * a ^ j1 * caWord a v2)) := by
      rw [Nat.pow_add]
      ac_rfl
    calc
      (inv2 ^ (n1 + n2) * ((2 ^ u * a ^ j1) * (2 ^ n1 * caWord a v2))) % d
          = ((inv2 ^ n1 * 2 ^ n1) * (inv2 ^ n2 * (2 ^ u * a ^ j1 * caWord a v2))) % d := by rw [hrearr]
      _ = (((inv2 ^ n1 * 2 ^ n1) % d) * ((inv2 ^ n2 * (2 ^ u * a ^ j1 * caWord a v2)) % d)) % d := Nat.mul_mod _ _ d
      _ = (inv2 ^ n2 * (2 ^ u * a ^ j1 * caWord a v2)) % d := by
          rw [inv2_pow_mul_two_pow hinv n1, Nat.one_mul, Nat.mod_mod]
  calc
    (inv2 ^ (n1 + n2) * ((2 ^ u * a ^ j1) * caWord a (v1 ++ v2))) % d
        = (inv2 ^ (n1 + n2) * ((2 ^ u * a ^ j1) * (a ^ j2 * caWord a v1)) +
           inv2 ^ (n1 + n2) * ((2 ^ u * a ^ j1) * (2 ^ n1 * caWord a v2))) % d := by
          rw [hsplit, Nat.mul_add, Nat.mul_add]
    _ = ((inv2 ^ (n1 + n2) * ((2 ^ u * a ^ j1) * (a ^ j2 * caWord a v1))) % d +
         (inv2 ^ (n1 + n2) * ((2 ^ u * a ^ j1) * (2 ^ n1 * caWord a v2))) % d) % d := Nat.add_mod _ _ d
    _ = ((2 ^ u * caWord a v1) % d + (inv2 ^ n2 * (2 ^ u * a ^ j1 * caWord a v2)) % d) % d := by
          rw [h1, h2]
    _ = (2 ^ u * caWord a v1 + inv2 ^ n2 * (2 ^ u * a ^ j1 * caWord a v2)) % d := (Nat.add_mod _ _ d).symm

/-- Kernel `decide` witness for the smooth anchor `2^16 ≡ 3^10 (mod 6487)`, `(243 * 3^5) ≡ 2^16 (mod 6487)`,
and `smooth_anchor_split_mod` on a split `8+8`-bit weight-`10` word. -/
theorem witness_h007_anchor_243_d6487 :
    let v1 := [true, false, true, false, true, false, true, true]
    let v2 := [false, true, true, false, true, true, false, true]
    2 ^ 16 % 6487 = 3 ^ 10 % 6487 ∧
    (243 * 3 ^ 5) % 6487 = 2 ^ 16 % 6487 ∧
    (3244 * 2) % 6487 = 1 ∧
    v1.length = 8 ∧ v2.length = 8 ∧
    countOnes v1 = 5 ∧ countOnes v2 = 5 ∧
    (3244 ^ (v1.length + v2.length) * ((2 ^ 0 * 3 ^ countOnes v1) * caWord 3 (v1 ++ v2))) % 6487 =
      (2 ^ 0 * caWord 3 v1 + 3244 ^ v2.length * (2 ^ 0 * 3 ^ countOnes v1 * caWord 3 v2)) % 6487 := by
  decide

end CollatzLab.H007
