/-!
# CollatzLab.H005Spectral

Pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`)
machine-checked formalization of the analytic core of Hypothesis `H005`:
1. Deterministic 2-adic Escape Lemma on `S = {z != 0 : (a^2 + 4)|z|_d < d}` (valid for all odd
   composite moduli `d`, including `gcd(z, d) > 1`).
2. Exact integer-scaled Telescoping Contraction `||Q^{T+1}||_inf <= D^T * (D - p_kill)`.
3. Elementary Binomial Mode Inequality `(k + 1) * binom(k, m) * m^m * (k - m)^(k - m) >= k^k`.
4. Integer Perron–Frobenius Certificate Soundness across iterations and exact `decide` witnesses
   for `p = 5`, `p = 7`, `p = 13`, and exact integer density bracket inequalities.
-/

namespace CollatzLab.H005

/-! ## Section 1 — Deterministic 2-adic Escape Lemma -/

/-- Balanced small-zone predicate `z ≠ 0` and `(a^2 + 4) * |z| < d`. -/
def InSmallZone (a d : Nat) (z : Int) : Prop :=
  z ≠ 0 ∧ ((a * a + 4 : Nat) : Int) * (z.natAbs : Int) < (d : Int)

/-- If `(d : Int) ∣ x` and `x.natAbs < d`, then `x = 0`. -/
theorem int_eq_zero_of_dvd_natAbs_lt {d : Nat} {x : Int}
    (hdvd : (d : Int) ∣ x) (hlt : x.natAbs < d) : x = 0 := by
  rcases hdvd with ⟨q, hq⟩
  have hmul : x.natAbs = d * q.natAbs := by
    rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
  have hq0 : q.natAbs = 0 := by
    by_cases hpos : q.natAbs = 0
    · exact hpos
    · have hge : 1 ≤ q.natAbs := Nat.pos_of_ne_zero hpos
      have hle : d ≤ d * q.natAbs := Nat.le_mul_of_pos_right d hge
      omega
  have hqzero : q = 0 := Int.natAbs_eq_zero.mp hq0
  rw [hq, hqzero, Int.mul_zero]

private theorem pow_le_sq_of_le_two {a x : Nat} (ha : 1 ≤ a) (hx : x ≤ 2) : a ^ x ≤ a * a := by
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx' with rfl | rfl | rfl
  · simp
    exact Nat.mul_pos ha ha
  · simp
    exact Nat.le_mul_of_pos_right a ha
  · simp [Nat.pow_succ]

/-- Single-step exact lift: if `z₀, z₁ ∈ S` and `d ∣ (4 * z₁ - a^x * z₀)` with `x ≤ 2`,
then exact integer equality `4 * z₁ = a^x * z₀` holds in `Int`. -/
theorem step_exact_equality {a d : Nat} {z₀ z₁ : Int} {x : Nat}
    (ha : 1 ≤ a) (hx : x ≤ 2)
    (hs0 : InSmallZone a d z₀) (hs1 : InSmallZone a d z₁)
    (hdvd : (d : Int) ∣ (4 * z₁ - ((a ^ x : Nat) : Int) * z₀)) :
    4 * z₁ = ((a ^ x : Nat) : Int) * z₀ := by
  have hb0 : (a * a + 4) * z₀.natAbs < d := by
    have h := hs0.2
    rw [← Int.natCast_mul] at h
    exact Int.ofNat_lt.mp h
  have hb1 : (a * a + 4) * z₁.natAbs < d := by
    have h := hs1.2
    rw [← Int.natCast_mul] at h
    exact Int.ofNat_lt.mp h
  have hax : a ^ x ≤ a * a := pow_le_sq_of_le_two ha hx
  have habs : (4 * z₁ - ((a ^ x : Nat) : Int) * z₀).natAbs ≤
      4 * z₁.natAbs + (a * a) * z₀.natAbs := by
    have hsub : (4 * z₁ - ((a ^ x : Nat) : Int) * z₀).natAbs ≤
        (4 * z₁).natAbs + (((a ^ x : Nat) : Int) * z₀).natAbs := by
      have := Int.natAbs_add_le (4 * z₁) (-(((a ^ x : Nat) : Int) * z₀))
      simpa [Int.sub_eq_add_neg, Int.natAbs_neg] using this
    have h4 : (4 * z₁).natAbs = 4 * z₁.natAbs := by
      rw [Int.natAbs_mul]; rfl
    have haabs : (((a ^ x : Nat) : Int) * z₀).natAbs = a ^ x * z₀.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hmulle : a ^ x * z₀.natAbs ≤ (a * a) * z₀.natAbs :=
      Nat.mul_le_mul_right z₀.natAbs hax
    omega
  have hscaled : (a * a + 4) * (4 * z₁.natAbs + (a * a) * z₀.natAbs) < (a * a + 4) * d := by
    calc
      (a * a + 4) * (4 * z₁.natAbs + (a * a) * z₀.natAbs)
          = 4 * ((a * a + 4) * z₁.natAbs) + (a * a) * ((a * a + 4) * z₀.natAbs) := by
            rw [Nat.mul_add]
            have t1 : (a * a + 4) * (4 * z₁.natAbs) = 4 * ((a * a + 4) * z₁.natAbs) := by ac_rfl
            have t2 : (a * a + 4) * ((a * a) * z₀.natAbs) = (a * a) * ((a * a + 4) * z₀.natAbs) := by ac_rfl
            rw [t1, t2]
      _ < 4 * d + (a * a) * d := by
            apply Nat.add_lt_add_of_lt_of_le
            · exact Nat.mul_lt_mul_of_pos_left hb1 (by decide)
            · exact Nat.mul_le_mul_left (a * a) (Nat.le_of_lt hb0)
      _ = (a * a + 4) * d := by
            rw [← Nat.add_mul, Nat.add_comm 4 (a * a)]
  have hlt_mul : (4 * z₁.natAbs + (a * a) * z₀.natAbs) < d :=
    Nat.lt_of_mul_lt_mul_left hscaled
  have hlt : (4 * z₁ - ((a ^ x : Nat) : Int) * z₀).natAbs < d := Nat.lt_of_le_of_lt habs hlt_mul
  have hdiff0 : 4 * z₁ - ((a ^ x : Nat) : Int) * z₀ = 0 :=
    int_eq_zero_of_dvd_natAbs_lt hdvd hlt
  omega

/-- Partial sum of `x t` for `0 ≤ t < T`. -/
def sumSteps (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => sumSteps x t + x t

/-- Iterated exact lift identity along any path staying inside `S` through time `T`. -/
theorem iterated_exact_identity {a d : Nat} (ha : 1 ≤ a)
    (z : Nat → Int) (x : Nat → Nat) :
    ∀ T : Nat,
      (∀ t : Nat, t ≤ T → InSmallZone a d (z t)) →
      (∀ t : Nat, t < T → x t ≤ 2 ∧ (d : Int) ∣ (4 * z (t + 1) - ((a ^ x t : Nat) : Int) * z t)) →
      ((4 ^ T : Nat) : Int) * z T = ((a ^ sumSteps x T : Nat) : Int) * z 0
  | 0, _, _ => by simp [sumSteps]
  | t + 1, hs, hstep => by
    have ih := iterated_exact_identity ha z x t
      (fun s hsle => hs s (Nat.le_trans hsle (Nat.le_succ t)))
      (fun s hslt => hstep s (Nat.lt_trans hslt (Nat.lt_succ_self t)))
    have hs_t := hs t (Nat.le_succ t)
    have hs_t1 := hs (t + 1) (Nat.le_refl (t + 1))
    have hst := hstep t (Nat.lt_succ_self t)
    have heq := step_exact_equality ha hst.1 hs_t hs_t1 hst.2
    have h4eq : ((4 ^ (t + 1) : Nat) : Int) * z (t + 1) = ((4 ^ t : Nat) : Int) * (4 * z (t + 1)) := by
      rw [Nat.pow_succ, Int.natCast_mul]
      change ((4 ^ t : Nat) : Int) * (4 : Int) * z (t + 1) = ((4 ^ t : Nat) : Int) * (4 * z (t + 1))
      rw [Int.mul_assoc]
    calc
      ((4 ^ (t + 1) : Nat) : Int) * z (t + 1)
          = ((4 ^ t : Nat) : Int) * (4 * z (t + 1)) := h4eq
      _ = ((4 ^ t : Nat) : Int) * (((a ^ x t : Nat) : Int) * z t) := by rw [heq]
      _ = ((a ^ x t : Nat) : Int) * (((4 ^ t : Nat) : Int) * z t) := by ac_rfl
      _ = ((a ^ x t : Nat) : Int) * (((a ^ sumSteps x t : Nat) : Int) * z 0) := by rw [ih]
      _ = ((a ^ sumSteps x (t + 1) : Nat) : Int) * z 0 := by
            simp only [sumSteps, Nat.pow_add, Int.natCast_mul]
            ac_rfl

private theorem coprime_two_of_odd {a : Nat} (ha : a % 2 = 1) : Nat.Coprime 2 a := by
  unfold Nat.Coprime
  have hd1 : Nat.gcd 2 a ∣ 2 := Nat.gcd_dvd_left 2 a
  have hd2 : Nat.gcd 2 a ∣ a := Nat.gcd_dvd_right 2 a
  have hle : Nat.gcd 2 a ≤ 2 := Nat.le_of_dvd (by decide) hd1
  have hpos : 0 < Nat.gcd 2 a := Nat.gcd_pos_of_pos_left a (by decide)
  have hcases : Nat.gcd 2 a = 1 ∨ Nat.gcd 2 a = 2 := by omega
  rcases hcases with h1 | h2
  · exact h1
  · exfalso
    rw [h2] at hd2
    rcases hd2 with ⟨q, hq⟩
    omega

private theorem coprime_four_of_odd {a : Nat} (ha : a % 2 = 1) : Nat.Coprime 4 a := by
  have hc2 := coprime_two_of_odd ha
  have h4 : 4 = 2 * 2 := rfl
  rw [h4]
  exact Nat.Coprime.mul_left hc2 hc2

/-- **Deterministic 2-adic Escape Theorem (`[PROVEN]`):**
For any odd `a`, any valid `T`-step path inside `S` forces `(a^2 + 4) * 4^T < d`
even on arbitrary composite `d` where `gcd(z 0, d) > 1`. -/
theorem deterministic_2adic_escape {a d T : Nat} (ha_odd : a % 2 = 1)
    (z : Nat → Int) (x : Nat → Nat)
    (hs : ∀ t : Nat, t ≤ T → InSmallZone a d (z t))
    (hstep : ∀ t : Nat, t < T → x t ≤ 2 ∧ (d : Int) ∣ (4 * z (t + 1) - ((a ^ x t : Nat) : Int) * z t)) :
    (a * a + 4) * 4 ^ T < d := by
  have ha1 : 1 ≤ a := by omega
  have hid := iterated_exact_identity ha1 z x T hs hstep
  have hnat : 4 ^ T * (z T).natAbs = a ^ sumSteps x T * (z 0).natAbs := by
    have h := congrArg Int.natAbs hid
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hdvd_mul : 4 ^ T ∣ a ^ sumSteps x T * (z 0).natAbs := ⟨(z T).natAbs, hnat.symm⟩
  have hcop : Nat.Coprime (4 ^ T) (a ^ sumSteps x T) :=
    Nat.Coprime.pow T (sumSteps x T) (coprime_four_of_odd ha_odd)
  have hdvd_z0 : 4 ^ T ∣ (z 0).natAbs := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hz0_ne : (z 0).natAbs ≠ 0 := by
    intro h0
    exact (hs 0 (Nat.zero_le T)).1 (Int.natAbs_eq_zero.mp h0)
  have hz0_pos : 0 < (z 0).natAbs := Nat.pos_of_ne_zero hz0_ne
  have hpow_le : 4 ^ T ≤ (z 0).natAbs := Nat.le_of_dvd hz0_pos hdvd_z0
  have hlt0 : (a * a + 4) * (z 0).natAbs < d := by
    have h := (hs 0 (Nat.zero_le T)).2
    rw [← Int.natCast_mul] at h
    exact Int.ofNat_lt.mp h
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (a * a + 4) hpow_le) hlt0

/-- Contrapositive form: whenever `d ≤ (a^2 + 4) * 4^T`, no `T`-step path can remain in `S`. -/
theorem no_escape_path_of_le {a d T : Nat} (ha_odd : a % 2 = 1)
    (hle : d ≤ (a * a + 4) * 4 ^ T) :
    ¬ ∃ (z : Nat → Int) (x : Nat → Nat),
      (∀ t : Nat, t ≤ T → InSmallZone a d (z t)) ∧
      (∀ t : Nat, t < T → x t ≤ 2 ∧ (d : Int) ∣ (4 * z (t + 1) - ((a ^ x t : Nat) : Int) * z t)) := by
  rintro ⟨z, x, hs, hstep⟩
  have hlt := deterministic_2adic_escape ha_odd z x hs hstep
  omega

/-! ## Section 2 — Exact Algebraic Telescoping Contraction (`||(Q/D)^{T+1}||_inf <= 1 - p_kill/D`) -/

/-- Sum `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

@[simp] theorem sumRange_zero (f : Nat → Nat) : sumRange 0 f = 0 := rfl
@[simp] theorem sumRange_succ (n : Nat) (f : Nat → Nat) : sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_mono {n : Nat} {f g : Nat → Nat} (h : ∀ j, j < n → f j ≤ g j) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have ih' := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    have hlast := h n (Nat.lt_succ_self n)
    rw [sumRange_succ, sumRange_succ]
    omega

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ j, j < n → f j = g j) :
    sumRange n f = sumRange n g :=
  Nat.le_antisymm
    (sumRange_mono (fun j hj => Nat.le_of_eq (h j hj)))
    (sumRange_mono (fun j hj => Nat.le_of_eq (h j hj).symm))

theorem sumRange_const_mul {n c : Nat} {f : Nat → Nat} :
    sumRange n (fun j => c * f j) = c * sumRange n f := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.mul_add]

theorem sumRange_mul_const {n c : Nat} {f : Nat → Nat} :
    sumRange n (fun j => f j * c) = sumRange n f * c := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.add_mul]

theorem sumRange_add {n : Nat} {f g : Nat → Nat} :
    sumRange n (fun j => f j + g j) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [ih]
    omega

/-- Matrix-vector product `(M * v)_i = ∑_{j < n} M i j * v j`. -/
def matVec (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (i : Nat) : Nat :=
  sumRange n (fun j => M i j * v j)

/-- Iterated matrix action `M^t v`. -/
def vecIter (n : Nat) (M : Nat → Nat → Nat) : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, v => v
  | t + 1, v => matVec n M (vecIter n M t v)

theorem matVec_mono {n : Nat} (M : Nat → Nat → Nat) {v w : Nat → Nat}
    (h : ∀ j, j < n → v j ≤ w j) (i : Nat) :
    matVec n M v i ≤ matVec n M w i :=
  sumRange_mono (fun j hj => Nat.mul_le_mul_left (M i j) (h j hj))

theorem vecIter_le_pow {n D : Nat} (M : Nat → Nat → Nat) (hrow : ∀ i, i < n → sumRange n (M i) ≤ D) :
    ∀ (t : Nat) {v : Nat → Nat} (_hv : ∀ j, j < n → v j ≤ 1) (i : Nat), i < n →
      vecIter n M t v i ≤ D ^ t
  | 0, v, hv, i, hi => by simpa [vecIter] using hv i hi
  | t + 1, v, hv, i, hi => by
    have ih : ∀ j, j < n → vecIter n M t v j ≤ D ^ t :=
      fun j hj => vecIter_le_pow M hrow t hv j hj
    calc
      vecIter n M (t + 1) v i
          = sumRange n (fun j => M i j * vecIter n M t v j) := rfl
      _ ≤ sumRange n (fun j => M i j * D ^ t) := sumRange_mono (fun j hj => Nat.mul_le_mul_left _ (ih j hj))
      _ = sumRange n (M i) * D ^ t := sumRange_mul_const
      _ ≤ D * D ^ t := Nat.mul_le_mul_right _ (hrow i hi)
      _ = D ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Sub-matrix restricted to `inS`: `(Q_S)_{i,j} = Q_{i,j}` if `inS i ∧ inS j`, else `0`. -/
def restrictMat (inS : Nat → Bool) (Q : Nat → Nat → Nat) (i j : Nat) : Nat :=
  if inS i && inS j then Q i j else 0

/-- Surviving small-zone weight vector `surv(τ, i)`. -/
def survVec (n : Nat) (inS : Nat → Bool) (Q : Nat → Nat → Nat) (τ i : Nat) : Nat :=
  if inS i then vecIter n (restrictMat inS Q) τ (fun j => if inS j then 1 else 0) i else 0

theorem restrictMat_row_le {n : Nat} (inS : Nat → Bool) (Q : Nat → Nat → Nat)
    {D : Nat} (hrow : ∀ i, i < n → sumRange n (Q i) ≤ D) (i : Nat) (hi : i < n) :
    sumRange n (restrictMat inS Q i) ≤ D := by
  refine Nat.le_trans (sumRange_mono (fun j _ => ?_)) (hrow i hi)
  unfold restrictMat
  split <;> omega

theorem survVec_le_pow {n D : Nat} (inS : Nat → Bool) (Q : Nat → Nat → Nat)
    (hrow : ∀ i, i < n → sumRange n (Q i) ≤ D) (τ i : Nat) (hi : i < n) :
    survVec n inS Q τ i ≤ D ^ τ := by
  unfold survVec
  split
  · exact vecIter_le_pow (restrictMat inS Q) (restrictMat_row_le inS Q hrow) τ
      (fun j _ => by split <;> omega) i hi
  · exact Nat.zero_le _

theorem survVec_succ_of_inS {n : Nat} (inS : Nat → Bool) (Q : Nat → Nat → Nat) (τ i : Nat)
    (hiS : inS i = true) :
    sumRange n (fun j => Q i j * survVec n inS Q τ j) = survVec n inS Q (τ + 1) i := by
  have heq : sumRange n (fun j => Q i j * survVec n inS Q τ j) =
      sumRange n (fun j => restrictMat inS Q i j * vecIter n (restrictMat inS Q) τ (fun r => if inS r then 1 else 0) j) := by
    refine sumRange_congr (fun j _ => ?_)
    cases hSj : inS j
    · simp [survVec, restrictMat, hiS, hSj]
    · simp [survVec, restrictMat, hiS, hSj]
  rw [heq]
  simp [survVec, hiS, vecIter, matVec]

/-- Core algebraic telescoping invariant (for `D = M_row + p_kill`):
`vecIter n Q (τ + 1) 1 i ≤ D^τ * M_row + p_kill * survVec n inS Q τ i`. -/
theorem telescoping_invariant {n M_row p_kill : Nat} (inS : Nat → Bool) (Q : Nat → Nat → Nat)
    (hrow_all : ∀ i, i < n → sumRange n (Q i) ≤ M_row + p_kill)
    (hrow_macro : ∀ i, i < n → inS i = false → sumRange n (Q i) ≤ M_row) :
    ∀ τ i : Nat, i < n →
      vecIter n Q (τ + 1) (fun _ => 1) i ≤
        (M_row + p_kill) ^ τ * M_row + p_kill * survVec n inS Q τ i
  | 0, i, hi => by
    have hu : vecIter n Q 1 (fun _ => 1) i = sumRange n (Q i) := by
      simp [vecIter, matVec]
    rw [hu, Nat.pow_zero, Nat.one_mul]
    cases hSi : inS i
    · have hm := hrow_macro i hi hSi
      simp [survVec, hSi]; omega
    · have ha := hrow_all i hi
      simp [survVec, hSi, vecIter]; omega
  | τ + 1, i, hi => by
    let D := M_row + p_kill
    have ih : ∀ j, j < n →
        vecIter n Q (τ + 1) (fun _ => 1) j ≤ D ^ τ * M_row + p_kill * survVec n inS Q τ j :=
      fun j hj => telescoping_invariant inS Q hrow_all hrow_macro τ j hj
    have hstep : vecIter n Q (τ + 2) (fun _ => 1) i ≤
        D ^ τ * M_row * sumRange n (Q i) +
        p_kill * sumRange n (fun j => Q i j * survVec n inS Q τ j) := by
      calc
        vecIter n Q (τ + 2) (fun _ => 1) i
            = sumRange n (fun j => Q i j * vecIter n Q (τ + 1) (fun _ => 1) j) := rfl
        _ ≤ sumRange n (fun j => Q i j * (D ^ τ * M_row + p_kill * survVec n inS Q τ j)) :=
              sumRange_mono (fun j hj => Nat.mul_le_mul_left _ (ih j hj))
        _ = sumRange n (fun j => Q i j * (D ^ τ * M_row) + Q i j * (p_kill * survVec n inS Q τ j)) :=
              sumRange_congr (fun j _ => Nat.mul_add _ _ _)
        _ = sumRange n (fun j => Q i j * (D ^ τ * M_row)) +
            sumRange n (fun j => p_kill * (Q i j * survVec n inS Q τ j)) := by
              rw [sumRange_add]
              congr 1
              exact sumRange_congr (fun j _ => Nat.mul_left_comm _ _ _)
        _ = sumRange n (Q i) * (D ^ τ * M_row) +
            p_kill * sumRange n (fun j => Q i j * survVec n inS Q τ j) := by
              rw [sumRange_mul_const, sumRange_const_mul]
        _ = D ^ τ * M_row * sumRange n (Q i) +
            p_kill * sumRange n (fun j => Q i j * survVec n inS Q τ j) := by
              rw [Nat.mul_comm (sumRange n (Q i)) (D ^ τ * M_row)]
    cases hSi : inS i
    · have hrow_m : sumRange n (Q i) ≤ M_row := hrow_macro i hi hSi
      have hsurv_bd : sumRange n (fun j => Q i j * survVec n inS Q τ j) ≤ D ^ τ * M_row := by
        calc
          sumRange n (fun j => Q i j * survVec n inS Q τ j)
              ≤ sumRange n (fun j => Q i j * D ^ τ) :=
                sumRange_mono (fun j hj => Nat.mul_le_mul_left _ (survVec_le_pow inS Q hrow_all τ j hj))
          _ = sumRange n (Q i) * D ^ τ := sumRange_mul_const
          _ ≤ M_row * D ^ τ := Nat.mul_le_mul_right _ hrow_m
          _ = D ^ τ * M_row := Nat.mul_comm _ _
      calc
        vecIter n Q (τ + 2) (fun _ => 1) i
            ≤ D ^ τ * M_row * M_row + p_kill * (D ^ τ * M_row) := by
              apply Nat.le_trans hstep
              exact Nat.add_le_add
                (Nat.mul_le_mul_left _ hrow_m)
                (Nat.mul_le_mul_left _ hsurv_bd)
        _ = (M_row + p_kill) * (D ^ τ * M_row) := by
              rw [Nat.add_mul, Nat.mul_comm (D ^ τ * M_row) M_row]
        _ = D ^ (τ + 1) * M_row := by
              rw [Nat.pow_succ]; ac_rfl
        _ ≤ D ^ (τ + 1) * M_row + p_kill * survVec n inS Q (τ + 1) i := Nat.le_add_right _ _
    · have hrow_a : sumRange n (Q i) ≤ D := hrow_all i hi
      have hsuc : sumRange n (fun j => Q i j * survVec n inS Q τ j) = survVec n inS Q (τ + 1) i :=
        survVec_succ_of_inS inS Q τ i hSi
      rw [hsuc] at hstep
      have hpref : D ^ τ * M_row * sumRange n (Q i) ≤ D ^ (τ + 1) * M_row := by
        calc
          D ^ τ * M_row * sumRange n (Q i)
              ≤ D ^ τ * M_row * D := Nat.mul_le_mul_left _ hrow_a
          _ = D ^ (τ + 1) * M_row := by
              rw [Nat.pow_succ]; ac_rfl
      exact Nat.le_trans hstep (Nat.add_le_add_right hpref _)

/-- **Telescoping Contraction Theorem (`[PROVEN]`):**
If `Q_S^T = 0` (`survVec n inS Q T i = 0` for all `i < n`), then every row sum of `Q^{T+1}`
is bounded by `(M_row + p_kill)^T * M_row`, i.e., `||(Q/D)^{T+1}||_∞ ≤ 1 - p_kill / D`. -/
theorem telescoping_contraction {n M_row p_kill T : Nat} (inS : Nat → Bool) (Q : Nat → Nat → Nat)
    (hrow_all : ∀ i, i < n → sumRange n (Q i) ≤ M_row + p_kill)
    (hrow_macro : ∀ i, i < n → inS i = false → sumRange n (Q i) ≤ M_row)
    (hnil : ∀ i, i < n → survVec n inS Q T i = 0)
    (i : Nat) (hi : i < n) :
    vecIter n Q (T + 1) (fun _ => 1) i ≤ (M_row + p_kill) ^ T * M_row := by
  have h := telescoping_invariant inS Q hrow_all hrow_macro T i hi
  rw [hnil i hi, Nat.mul_zero, Nat.add_zero] at h
  exact h

/-! ## Section 3 — Elementary Binomial Mode Lower Bound (`(k+1) * binom(k,m) * m^m * (k-m)^(k-m) >= k^k`) -/

/-- Self-contained binomial coefficient. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

@[simp] theorem binom_zero (n : Nat) : binom n 0 = 1 := by cases n <;> rfl
@[simp] theorem binom_succ_zero (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_one : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by simp [binom, binom_one n, Nat.add_comm]

theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, k + 1, _ => rfl
  | 0, 0, h => by omega
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    unfold binom
    have h1 := binom_eq_zero_of_lt n k (by omega)
    have h2 := binom_eq_zero_of_lt n (k + 1) (by omega)
    omega

theorem sumRange_shift {n : Nat} {f : Nat → Nat} :
    sumRange (n + 1) f = f 0 + sumRange n (fun j => f (j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumRange_succ, ih, sumRange_succ]
    omega

/-- Binomial theorem in pure `Init`: `(a + b)^k = ∑_{j ≤ k} binom(k, j) * a^j * b^(k - j)`. -/
theorem binom_theorem (a b : Nat) : ∀ k : Nat,
    (a + b) ^ k = sumRange (k + 1) (fun j => binom k j * a ^ j * b ^ (k - j))
  | 0 => by simp
  | k + 1 => by
    have ih := binom_theorem a b k
    have hexpand : (a + b) ^ (k + 1) =
        a * sumRange (k + 1) (fun j => binom k j * a ^ j * b ^ (k - j)) +
        b * sumRange (k + 1) (fun j => binom k j * a ^ j * b ^ (k - j)) := by
      rw [Nat.pow_succ, Nat.mul_comm _ (a + b), Nat.add_mul, ih]
    have hS1 : a * sumRange (k + 1) (fun j => binom k j * a ^ j * b ^ (k - j)) =
        sumRange (k + 1) (fun j => binom k j * a ^ (j + 1) * b ^ (k - j)) := by
      rw [← sumRange_const_mul]
      refine sumRange_congr (fun j _ => ?_)
      rw [Nat.pow_succ]; ac_rfl
    have hS2 : b * sumRange (k + 1) (fun j => binom k j * a ^ j * b ^ (k - j)) =
        sumRange (k + 1) (fun j => binom k j * a ^ j * b ^ (k + 1 - j)) := by
      rw [← sumRange_const_mul]
      refine sumRange_congr (fun j hj => ?_)
      have hksub : k + 1 - j = (k - j) + 1 := by omega
      rw [hksub, Nat.pow_succ]; ac_rfl
    have hR : sumRange (k + 2) (fun j => binom (k + 1) j * a ^ j * b ^ (k + 1 - j)) =
        sumRange (k + 1) (fun j => binom k j * a ^ (j + 1) * b ^ (k - j)) +
        sumRange (k + 1) (fun j => binom k j * a ^ j * b ^ (k + 1 - j)) := by
      rw [sumRange_shift]
      have hsplit : sumRange (k + 1) (fun j => binom (k + 1) (j + 1) * a ^ (j + 1) * b ^ (k + 1 - (j + 1))) =
          sumRange (k + 1) (fun j => binom k j * a ^ (j + 1) * b ^ (k - j)) +
          sumRange (k + 1) (fun j => binom k (j + 1) * a ^ (j + 1) * b ^ (k - j)) := by
        rw [← sumRange_add]
        refine sumRange_congr (fun j _ => ?_)
        have hk1 : k + 1 - (j + 1) = k - j := by omega
        rw [hk1, binom, Nat.add_mul, Nat.add_mul]
      rw [hsplit]
      have htop : binom k (k + 1) * a ^ (k + 1) * b ^ (k - k) = 0 := by
        rw [binom_eq_zero_of_lt k (k + 1) (Nat.lt_succ_self k)]; simp
      have hS2_shift : sumRange (k + 1) (fun j => binom k j * a ^ j * b ^ (k + 1 - j)) =
          binom (k + 1) 0 * a ^ 0 * b ^ (k + 1 - 0) +
          sumRange (k + 1) (fun j => binom k (j + 1) * a ^ (j + 1) * b ^ (k - j)) := by
        rw [sumRange_shift]
        have hstep1 : sumRange k (fun j => binom k (j + 1) * a ^ (j + 1) * b ^ (k + 1 - (j + 1))) +
            binom k (k + 1) * a ^ (k + 1) * b ^ (k - k) =
            sumRange (k + 1) (fun j => binom k (j + 1) * a ^ (j + 1) * b ^ (k - j)) := by
          rw [sumRange_succ]
          have heq : sumRange k (fun j => binom k (j + 1) * a ^ (j + 1) * b ^ (k + 1 - (j + 1))) =
              sumRange k (fun j => binom k (j + 1) * a ^ (j + 1) * b ^ (k - j)) := by
            refine sumRange_congr (fun j _ => ?_)
            have hk1 : k + 1 - (j + 1) = k - j := by omega
            rw [hk1]
          rw [heq, binom_eq_zero_of_lt k (k + 1) (Nat.lt_succ_self k), Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
        rw [← hstep1, htop, Nat.add_zero]
        simp [binom_zero]
      rw [hS2_shift]
      omega
    rw [hexpand, hS1, hS2, ← hR]

/-- Absorption identity `(j + 1) * binom n (j + 1) = (n - j) * binom n j`. -/
theorem succ_mul_binom_succ : ∀ (n j : Nat),
    (j + 1) * binom n (j + 1) = (n - j) * binom n j
  | 0, _ => by simp
  | n + 1, 0 => by simp [binom, binom_one n, Nat.add_comm]
  | n + 1, j + 1 => by
    by_cases hj : n < j + 1
    · have hL : binom (n + 1) (j + 2) = 0 := binom_eq_zero_of_lt (n + 1) (j + 2) (by omega)
      rw [hL, Nat.mul_zero]
      have hsub : n + 1 - (j + 1) = 0 := by omega
      rw [hsub, Nat.zero_mul]
    · have ih1 := succ_mul_binom_succ n j
      have ih2 := succ_mul_binom_succ n (j + 1)
      have hsub1 : n - j = (n - (j + 1)) + 1 := by omega
      unfold binom
      rw [Nat.mul_add]
      have hlhs1 : (j + 2) * binom n (j + 1) = (j + 1) * binom n (j + 1) + binom n (j + 1) :=
        Nat.succ_mul (j + 1) (binom n (j + 1))
      rw [hlhs1, ih1, ih2]
      have hR : (n + 1 - (j + 1)) * (binom n j + binom n (j + 1)) =
          (n - j) * binom n j + (n - j) * binom n (j + 1) := by
        have hnj : n + 1 - (j + 1) = n - j := by omega
        rw [hnj, Nat.mul_add]
      have hsplit : (n - j) * binom n (j + 1) =
          (n - (j + 1)) * binom n (j + 1) + binom n (j + 1) := by
        rw [hsub1, Nat.succ_mul]
      rw [hR, hsplit]
      omega

/-- Adjacent ratio step: for `j < m`, `term j ≤ term (j + 1)`. -/
theorem binom_term_step_up {k m j : Nat} (_hm : m ≤ k) (hj : j < m) :
    binom k j * m ^ j * (k - m) ^ (k - j) ≤
      binom k (j + 1) * m ^ (j + 1) * (k - m) ^ (k - (j + 1)) := by
  have hk_j : k - j = (k - (j + 1)) + 1 := by omega
  have hmul : (j + 1) * (binom k j * m ^ j * (k - m) ^ (k - j)) ≤
      (j + 1) * (binom k (j + 1) * m ^ (j + 1) * (k - m) ^ (k - (j + 1))) := by
    have hL : (j + 1) * (binom k j * m ^ j * (k - m) ^ (k - j)) =
        (j + 1) * (k - m) * (binom k j * m ^ j * (k - m) ^ (k - (j + 1))) := by
      rw [hk_j, Nat.pow_succ]; ac_rfl
    have hR : (j + 1) * (binom k (j + 1) * m ^ (j + 1) * (k - m) ^ (k - (j + 1))) =
        (k - j) * m * (binom k j * m ^ j * (k - m) ^ (k - (j + 1))) := by
      have habs := succ_mul_binom_succ k j
      rw [Nat.pow_succ]
      calc
        (j + 1) * (binom k (j + 1) * (m ^ j * m) * (k - m) ^ (k - (j + 1)))
            = ((j + 1) * binom k (j + 1)) * (m ^ j * m) * (k - m) ^ (k - (j + 1)) := by ac_rfl
        _ = ((k - j) * binom k j) * (m ^ j * m) * (k - m) ^ (k - (j + 1)) := by rw [habs]
        _ = (k - j) * m * (binom k j * m ^ j * (k - m) ^ (k - (j + 1))) := by ac_rfl
    rw [hL, hR]
    apply Nat.mul_le_mul_right
    have h1 : (j + 1) * (k - m) ≤ (j + 1) * (k - j) :=
      Nat.mul_le_mul_left (j + 1) (by omega)
    have h2 : (j + 1) * (k - j) ≤ m * (k - j) :=
      Nat.mul_le_mul_right (k - j) (by omega)
    have h3 := Nat.le_trans h1 h2
    rwa [Nat.mul_comm m (k - j)] at h3
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)

/-- Adjacent ratio step: for `m ≤ j < k`, `term (j + 1) ≤ term j`. -/
theorem binom_term_step_down {k m j : Nat} (_hm : m ≤ k) (hjm : m ≤ j) (hjk : j < k) :
    binom k (j + 1) * m ^ (j + 1) * (k - m) ^ (k - (j + 1)) ≤
      binom k j * m ^ j * (k - m) ^ (k - j) := by
  have hk_j : k - j = (k - (j + 1)) + 1 := by omega
  have hmul : (j + 1) * (binom k (j + 1) * m ^ (j + 1) * (k - m) ^ (k - (j + 1))) ≤
      (j + 1) * (binom k j * m ^ j * (k - m) ^ (k - j)) := by
    have habs := succ_mul_binom_succ k j
    have hL : (j + 1) * (binom k (j + 1) * m ^ (j + 1) * (k - m) ^ (k - (j + 1))) =
        (k - j) * m * (binom k j * m ^ j * (k - m) ^ (k - (j + 1))) := by
      rw [Nat.pow_succ]
      calc
        (j + 1) * (binom k (j + 1) * (m ^ j * m) * (k - m) ^ (k - (j + 1)))
            = ((j + 1) * binom k (j + 1)) * (m ^ j * m) * (k - m) ^ (k - (j + 1)) := by ac_rfl
        _ = ((k - j) * binom k j) * (m ^ j * m) * (k - m) ^ (k - (j + 1)) := by rw [habs]
        _ = (k - j) * m * (binom k j * m ^ j * (k - m) ^ (k - (j + 1))) := by ac_rfl
    have hR : (j + 1) * (binom k j * m ^ j * (k - m) ^ (k - j)) =
        (j + 1) * (k - m) * (binom k j * m ^ j * (k - m) ^ (k - (j + 1))) := by
      rw [hk_j, Nat.pow_succ]; ac_rfl
    rw [hL, hR]
    apply Nat.mul_le_mul_right
    have h1 : (k - j) * m ≤ (k - m) * m :=
      Nat.mul_le_mul_right m (by omega)
    have h2 : (k - m) * m ≤ (k - m) * (j + 1) :=
      Nat.mul_le_mul_left (k - m) (by omega)
    have h3 := Nat.le_trans h1 h2
    rwa [Nat.mul_comm (k - m) (j + 1)] at h3
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)

private theorem binom_walk_up {k m : Nat} (hm : m ≤ k) :
    ∀ (d j : Nat), j + d ≤ m →
      binom k j * m ^ j * (k - m) ^ (k - j) ≤
        binom k (j + d) * m ^ (j + d) * (k - m) ^ (k - (j + d))
  | 0, _, _ => Nat.le_refl _
  | d + 1, j, hle => by
    have h1 := binom_walk_up hm d j (by omega)
    have h2 := binom_term_step_up hm (by omega : j + d < m)
    have hstep : j + (d + 1) = (j + d) + 1 := by omega
    rw [hstep]
    exact Nat.le_trans h1 h2

private theorem binom_walk_down {k m : Nat} (hm : m ≤ k) :
    ∀ (d : Nat), m + d ≤ k →
      binom k (m + d) * m ^ (m + d) * (k - m) ^ (k - (m + d)) ≤
        binom k m * m ^ m * (k - m) ^ (k - m)
  | 0, _ => Nat.le_refl _
  | d + 1, hle => by
    have h1 := binom_term_step_down hm (by omega : m ≤ m + d) (by omega : m + d < k)
    have h2 := binom_walk_down hm d (by omega)
    have hstep : m + (d + 1) = (m + d) + 1 := by omega
    rw [hstep]
    exact Nat.le_trans h1 h2

theorem binom_term_le_mode {k m : Nat} (hm : m ≤ k) :
    ∀ j : Nat, j ≤ k →
      binom k j * m ^ j * (k - m) ^ (k - j) ≤ binom k m * m ^ m * (k - m) ^ (k - m) := by
  intro j hj
  by_cases hjm : j ≤ m
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjm
    have hwalk := binom_walk_up hm d j (by omega)
    simpa [← hd] using hwalk
  · have hmj : m ≤ j := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmj
    have hwalk := binom_walk_down hm d (by omega)
    simpa [← hd] using hwalk

/-- **Exact Elementary Binomial Mode Inequality (`[PROVEN]`):**
For all `m ≤ k`, `(k + 1) * binom(k, m) * m^m * (k - m)^(k - m) ≥ k^k`. -/
theorem binomial_central_lower_bound {k m : Nat} (hm : m ≤ k) :
    k ^ k ≤ (k + 1) * (binom k m * m ^ m * (k - m) ^ (k - m)) := by
  have hsum : k ^ k = sumRange (k + 1) (fun j => binom k j * m ^ j * (k - m) ^ (k - j)) := by
    have hadd : m + (k - m) = k := Nat.add_sub_cancel' hm
    simpa [hadd] using binom_theorem m (k - m) k
  rw [hsum]
  calc
    sumRange (k + 1) (fun j => binom k j * m ^ j * (k - m) ^ (k - j))
        ≤ sumRange (k + 1) (fun _ => binom k m * m ^ m * (k - m) ^ (k - m)) :=
          sumRange_mono (fun j hj => binom_term_le_mode hm j (by omega))
    _ = (k + 1) * (binom k m * m ^ m * (k - m) ^ (k - m)) := by
          have hconst : ∀ (N C : Nat), sumRange N (fun _ => C) = N * C := by
            intro N C
            induction N with
            | zero => simp
            | succ N ih => simp [ih, Nat.succ_mul, Nat.add_comm]
          exact hconst (k + 1) _

/-! ## Section 4 — Integer Perron–Frobenius Certificate Soundness & Kernel `decide` Witnesses -/

/-- Checkable integer Perron–Frobenius certificate across iterations. -/
theorem pf_cert_iterated_bound {n lamNum : Nat} (Q : Nat → Nat → Nat) (h : Nat → Nat)
    (hstep : ∀ i, i < n → matVec n Q h i ≤ lamNum * h i) :
    ∀ t i : Nat, i < n → vecIter n Q t h i ≤ lamNum ^ t * h i
  | 0, i, _ => by simp [vecIter]
  | t + 1, i, hi => by
    have ih : ∀ j, j < n → vecIter n Q t h j ≤ lamNum ^ t * h j :=
      fun j hj => pf_cert_iterated_bound Q h hstep t j hj
    calc
      vecIter n Q (t + 1) h i
          = matVec n Q (vecIter n Q t h) i := rfl
      _ ≤ matVec n Q (fun j => lamNum ^ t * h j) i := matVec_mono Q ih i
      _ = lamNum ^ t * matVec n Q h i := by
            unfold matVec
            rw [← sumRange_const_mul]
            exact sumRange_congr (fun j _ => Nat.mul_left_comm _ _ _)
      _ ≤ lamNum ^ t * (lamNum * h i) := Nat.mul_le_mul_left _ (hstep i hi)
      _ = lamNum ^ (t + 1) * h i := by rw [Nat.pow_succ]; ac_rfl

/-- Corollary for row sums via `h_min ≤ h j`. -/
theorem pf_cert_rowsum_bound {n lamNum h_min : Nat} (Q : Nat → Nat → Nat) (h : Nat → Nat)
    (hmin : ∀ j, j < n → h_min ≤ h j)
    (hstep : ∀ i, i < n → matVec n Q h i ≤ lamNum * h i)
    (t i : Nat) (hi : i < n) :
    h_min * vecIter n Q t (fun _ => 1) i ≤ lamNum ^ t * h i := by
  have h1 : ∀ j, j < n → h_min * 1 ≤ h j := fun j hj => by simpa using hmin j hj
  have hiter : ∀ s r, r < n → h_min * vecIter n Q s (fun _ => 1) r ≤ vecIter n Q s h r := by
    intro s
    induction s with
    | zero => intro r hr; simpa [vecIter] using h1 r hr
    | succ s ih =>
      intro r hr
      calc
        h_min * vecIter n Q (s + 1) (fun _ => 1) r
            = sumRange n (fun j => Q r j * (h_min * vecIter n Q s (fun _ => 1) j)) := by
              change h_min * sumRange n (fun j => Q r j * vecIter n Q s (fun _ => 1) j) = _
              rw [← sumRange_const_mul]
              exact sumRange_congr (fun j _ => Nat.mul_left_comm _ _ _)
        _ ≤ sumRange n (fun j => Q r j * vecIter n Q s h j) :=
              sumRange_mono (fun j hj => Nat.mul_le_mul_left _ (ih j hj))
        _ = vecIter n Q (s + 1) h r := rfl
  exact Nat.le_trans (hiter t i hi) (pf_cert_iterated_bound Q h hstep t i hi)

/-! ### End-to-End Link: 2-adic Escape -> `survVec = 0` -> `telescoping_contraction` -/

/-- Positive sum over `[0, n)` yields a positive index. -/
theorem sumRange_pos_exists : ∀ {n : Nat} {f : Nat → Nat},
    0 < sumRange n f → ∃ j, j < n ∧ 0 < f j
  | 0, _, h => by simp at h
  | n + 1, f, h => by
    rw [sumRange_succ] at h
    by_cases hf : 0 < f n
    · exact ⟨n, Nat.lt_succ_self n, hf⟩
    · have hs : 0 < sumRange n f := by omega
      obtain ⟨j, hj, hfj⟩ := sumRange_pos_exists hs
      exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self n), hfj⟩

/-- Balanced signed integer representative of `r` mod `d`: `r` if `2*r ≤ d`, else `r - d`. -/
def balLift (d r : Nat) : Int :=
  if 2 * r ≤ d then (r : Int) else (r : Int) - (d : Int)

theorem balLift_dvd_sub (d r : Nat) : (d : Int) ∣ (balLift d r - (r : Int)) := by
  unfold balLift
  split
  · simp
  · refine ⟨-1, ?_⟩
    omega

theorem balLift_ne_zero {d r : Nat} (hr1 : 1 ≤ r) (hr2 : r < d) : balLift d r ≠ 0 := by
  unfold balLift
  split <;> omega

theorem balLift_natAbs {d r : Nat} (hr2 : r < d) :
    (balLift d r).natAbs = min r (d - r) := by
  unfold balLift
  by_cases h : 2 * r ≤ d
  · simp only [h, ↓reduceIte, Int.natAbs_natCast]
    omega
  · simp only [h, ↓reduceIte]
    have hneg : (r : Int) - (d : Int) = -((d - r : Nat) : Int) := by omega
    rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]
    omega

/-- Small-zone Boolean predicate indexed by `i ∈ [0, d - 2]` (`z = i + 1`). -/
def inSmallIdx (a d i : Nat) : Bool :=
  decide ((a * a + 4) * min (i + 1) (d - (i + 1)) < d)

theorem inSmallZone_of_inSmallIdx {a d i : Nat} (hi : i < d - 1) (hb : inSmallIdx a d i = true) :
    InSmallZone a d (balLift d (i + 1)) := by
  have hr1 : 1 ≤ i + 1 := Nat.succ_pos i
  have hr2 : i + 1 < d := by omega
  refine ⟨balLift_ne_zero hr1 hr2, ?_⟩
  have hlt : (a * a + 4) * min (i + 1) (d - (i + 1)) < d := by
    simpa [inSmallIdx] using hb
  rw [← Int.natCast_mul, balLift_natAbs hr2]
  exact Int.ofNat_lt.mpr hlt

/-- Extract an actual path inside `S` from `0 < vecIter n (restrictMat inS Q) t v i`. -/
theorem vecIter_restrict_pos_path {n : Nat} (inS : Nat → Bool) (Q : Nat → Nat → Nat) :
    ∀ (t i : Nat), i < n →
      0 < vecIter n (restrictMat inS Q) t (fun j => if inS j then 1 else 0) i →
      ∃ p : Nat → Nat, p 0 = i ∧ (∀ s, s ≤ t → p s < n ∧ inS (p s) = true) ∧
        (∀ s, s < t → 0 < Q (p s) (p (s + 1)))
  | 0, i, hi, hpos => by
    have hSi : inS i = true := by
      by_cases h : inS i = true
      · exact h
      · simp [vecIter, h] at hpos
    refine ⟨fun _ => i, rfl, fun _ _ => ⟨hi, hSi⟩, fun s hs => by omega⟩
  | t + 1, i, hi, hpos => by
    change 0 < sumRange n (fun j => restrictMat inS Q i j *
      vecIter n (restrictMat inS Q) t (fun j => if inS j then 1 else 0) j) at hpos
    obtain ⟨j, hj, hprod⟩ := sumRange_pos_exists hpos
    have hres_pos : 0 < restrictMat inS Q i j := by
      by_cases hz : restrictMat inS Q i j = 0
      · rw [hz, Nat.zero_mul] at hprod; omega
      · exact Nat.pos_of_ne_zero hz
    have hv_pos : 0 < vecIter n (restrictMat inS Q) t (fun r => if inS r then 1 else 0) j := by
      by_cases hz : vecIter n (restrictMat inS Q) t (fun r => if inS r then 1 else 0) j = 0
      · rw [hz, Nat.mul_zero] at hprod; omega
      · exact Nat.pos_of_ne_zero hz
    have hSi : inS i = true := by
      unfold restrictMat at hres_pos
      cases h : inS i <;> simp [h] at hres_pos
      rfl
    have hQpos : 0 < Q i j := by
      unfold restrictMat at hres_pos
      cases h1 : inS i <;> cases h2 : inS j <;> simp [h1, h2] at hres_pos
      exact hres_pos
    obtain ⟨q, hq0, hqs, hqstep⟩ := vecIter_restrict_pos_path inS Q t j hj hv_pos
    refine ⟨fun s => match s with | 0 => i | s + 1 => q s, rfl, ?_, ?_⟩
    · intro s hs
      cases s with
      | zero => exact ⟨hi, hSi⟩
      | succ s => exact hqs s (by omega)
    · intro s hs
      cases s with
      | zero => simpa [hq0] using hQpos
      | succ s => exact hqstep s (by omega)

theorem dvd_balLift_step {d a x r y : Nat}
    (hdvd : (d : Int) ∣ (4 * (y : Int) - ((a ^ x : Nat) : Int) * (r : Int))) :
    (d : Int) ∣ (4 * balLift d y - ((a ^ x : Nat) : Int) * balLift d r) := by
  have hy := balLift_dvd_sub d y
  have hr := balLift_dvd_sub d r
  have hid : 4 * balLift d y - ((a ^ x : Nat) : Int) * balLift d r =
      (4 * (y : Int) - ((a ^ x : Nat) : Int) * (r : Int)) +
      4 * (balLift d y - (y : Int)) -
      ((a ^ x : Nat) : Int) * (balLift d r - (r : Int)) := by
    rw [Int.mul_sub (4 : Int), Int.mul_sub ((a ^ x : Nat) : Int)]
    omega
  rw [hid]
  exact Int.dvd_sub (Int.dvd_add hdvd (Int.dvd_mul_of_dvd_right hy))
    (Int.dvd_mul_of_dvd_right hr)

/-- **End-to-End Unified Theorem 1 Contraction (`[PROVEN]`):**
Directly links `no_escape_path_of_le` (`deterministic_2adic_escape`) to `telescoping_contraction`:
for any odd `a`, any majorant `Q` supported on `4*(j+1) ≡ a^x*(i+1) mod d`, and `d ≤ (a^2+4)*4^T`,
`survVec = 0` holds unconditionally and forces `||(Q/D)^{T+1}||_∞ ≤ 1 - p_kill/D`. -/
theorem telescoping_2adic_contraction {a d T M_row p_kill : Nat}
    (ha_odd : a % 2 = 1) (hle : d ≤ (a * a + 4) * 4 ^ T)
    (Q : Nat → Nat → Nat)
    (hsupport : ∀ i j, i < d - 1 → j < d - 1 → 0 < Q i j →
      ∃ x, x ≤ 2 ∧ (d : Int) ∣ (4 * ((j + 1 : Nat) : Int) - ((a ^ x : Nat) : Int) * ((i + 1 : Nat) : Int)))
    (hrow_all : ∀ i, i < d - 1 → sumRange (d - 1) (Q i) ≤ M_row + p_kill)
    (hrow_macro : ∀ i, i < d - 1 → inSmallIdx a d i = false → sumRange (d - 1) (Q i) ≤ M_row)
    (i : Nat) (hi : i < d - 1) :
    vecIter (d - 1) Q (T + 1) (fun _ => 1) i ≤ (M_row + p_kill) ^ T * M_row := by
  have hnil : ∀ u, u < d - 1 → survVec (d - 1) (inSmallIdx a d) Q T u = 0 := by
    intro u hu
    by_cases hnz : survVec (d - 1) (inSmallIdx a d) Q T u = 0
    · exact hnz
    · exfalso
      have hpos : 0 < survVec (d - 1) (inSmallIdx a d) Q T u := Nat.pos_of_ne_zero hnz
      unfold survVec at hpos
      split at hpos
      · obtain ⟨p, _, hps, hstep⟩ := vecIter_restrict_pos_path (inSmallIdx a d) Q T u hu hpos
        apply no_escape_path_of_le ha_odd hle
        refine ⟨fun s => balLift d (p s + 1),
          fun s => if hlt : s < T then
            Classical.choose (hsupport (p s) (p (s + 1)) (hps s (by omega)).1 (hps (s + 1) (by omega)).1 (hstep s hlt))
          else 0, ?_, ?_⟩
        · intro s hs
          exact inSmallZone_of_inSmallIdx (hps s hs).1 (hps s hs).2
        · intro s hs
          simp only [hs, ↓reduceDIte]
          have hspec := Classical.choose_spec
            (hsupport (p s) (p (s + 1)) (hps s (by omega)).1 (hps (s + 1) (by omega)).1 (hstep s hs))
          exact ⟨hspec.1, dvd_balLift_step hspec.2⟩
      · omega
  exact telescoping_contraction (inSmallIdx a d) Q hrow_all hrow_macro hnil i hi

/-! ### Axiom-Free Kernel `decide` Witnesses + Verified Soundness Theorem `checkEnvelopePf_sound` -/

/-- Exact integer log brackets for `a = 3, 5, 7` checked directly by Lean kernel reduction. -/
theorem witness_exact_log_brackets :
    (3 ^ 41 < 2 ^ 65) ∧ (2 ^ 84 < 3 ^ 53) ∧
    (5 ^ 31 < 2 ^ 72) ∧ (2 ^ 65 < 5 ^ 28) ∧
    (7 ^ 26 < 2 ^ 73) ∧ (2 ^ 87 < 7 ^ 31) := by
  decide

/-- Compute modular inverse `a^{-1} mod d`. -/
def invMod (a d : Nat) : Nat :=
  let rec go (fuel x : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f + 1 => if (a * x) % d = 1 then x else go f (x + 1)
  go d 0

/-- Certified rational upper bound `1 - x_-^2 / 2 + x_-^4 / 24` rounded up to `10^{-6}`
using `π_- = 314159 / 100000 < π`. -/
def cosTaylorNum1e6 (z d : Nat) : Nat :=
  let za := min (z % d) (d - z % d)
  let xNum := 314159 * za
  let xDen := 100000 * d
  let x2Num := xNum * xNum
  let x2Den := xDen * xDen
  let num := (24 * x2Den * x2Den + x2Num * x2Num) - 12 * x2Num * x2Den
  let den := 24 * x2Den * x2Den
  (num * 1000000 + den - 1) / den

/-- Exact integer-scaled `Q_hat^*` majorant matrix at rational density `θ = thN / thD`
(scaled by `thD^2 * 10^6`). -/
def matQHatScaled (d a thN thD i j : Nat) : Nat :=
  if i < d - 1 ∧ j < d - 1 then
    let z := i + 1
    let y := j + 1
    let inv4 := invMod 4 d
    let inv4a := (inv4 * a) % d
    let inv4a2 := (inv4a * a) % d
    let u := thD - thN
    (if y = (inv4 * z) % d then u * u * 1000000 else 0) +
    (if y = (inv4a * z) % d then 2 * thN * u * cosTaylorNum1e6 z d else 0) +
    (if y = (inv4a2 * z) % d then thN * thN * 1000000 else 0)
  else 0

/-- Monotonic interval PF envelope checker over `[loN/loD, hiN/hiD] ⊆ [1/2, 1]`
with full bounds, invertibility, and positive vector guards. -/
def checkEnvelopePf (d a : Nat) (h : Array Nat)
    (loN loD hiN hiD lamNum lamDen : Nat) : Bool :=
  let inv4 := invMod 4 d
  let inva := invMod a d
  let inv4a := (inv4 * a) % d
  let inv4a2 := (inv4a * a) % d
  (3 ≤ d) &&
  (h.size == d - 1) &&
  (0 < loD) && (0 < hiD) && (0 < lamDen) &&
  (loD ≤ 2 * loN) && (loN ≤ loD) && (hiN ≤ hiD) && (loN * hiD ≤ hiN * loD) &&
  ((4 * inv4) % d == 1) && ((a * inva) % d == 1) &&
  (List.range (d - 1)).all (fun i => 0 < h[i]!) &&
  (List.range (d - 1)).all (fun i =>
    let z := i + 1
    let hz := h[i]!
    let h0 := h[((inv4 * z) % d) - 1]!
    let h1 := h[((inv4a * z) % d) - 1]!
    let h2 := h[((inv4a2 * z) % d) - 1]!
    let cz := cosTaylorNum1e6 z d
    let uLo := loD - loN
    let envLhs :=
      (uLo * uLo * hiD * hiD * h0 * 1000000 +
       2 * loN * uLo * hiD * hiD * cz * h1 +
       hiN * hiN * loD * loD * h2 * 1000000) * lamDen
    let envRhs := hz * loD * loD * hiD * hiD * 1000000 * lamNum
    envLhs ≤ envRhs)

private theorem sumRange_ite_add {n : Nat}
    (t : Nat) (ht : t < n) (w : Nat) (f : Nat → Nat) :
    sumRange n (fun j => (if j = t then w else 0) * f j) = w * f t := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumRange_succ]
    by_cases htn : t = n
    · subst htn
      have hzero : sumRange t (fun j => (if j = t then w else 0) * f j) = 0 := by
        have hz : ∀ j, j < t → (if j = t then w else 0) * f j = 0 := fun j hj => by
          have : j ≠ t := by omega
          simp [this]
        have hle := sumRange_congr hz
        have h0 : sumRange t (fun _ => 0) = 0 := by
          clear hle hz
          induction t with
          | zero => simp
          | succ m ihm => simp [ihm]
        rw [hle, h0]
      simp [hzero]
    · have ht' : t < n := by omega
      have hne : n ≠ t := by omega
      simp [hne, ih ht']

private theorem all_range_true {n : Nat} {p : Nat → Bool}
    (hall : (List.range n).all p = true) {i : Nat} (hi : i < n) : p i = true := by
  rw [List.all_eq_true] at hall
  exact hall i (List.mem_range.mpr hi)

private theorem mod_mul_ne_zero {x inv d z : Nat}
    (_hd : 3 ≤ d) (hinv : (x * inv) % d = 1) (hz1 : 1 ≤ z) (hz2 : z < d) :
    (inv * z) % d ≠ 0 := by
  intro h0
  have h1 : (x * ((inv * z) % d)) % d = (((x * inv) % d) * z) % d := by
    rw [Nat.mul_mod x ((inv * z) % d) d, Nat.mod_mod, ← Nat.mul_mod x (inv * z) d]
    rw [← Nat.mul_assoc, Nat.mul_mod (x * inv) z d, Nat.mod_eq_of_lt hz2]
  rw [h0, hinv, Nat.mul_zero, Nat.zero_mod, Nat.one_mul] at h1
  have hzmod : z % d = z := Nat.mod_eq_of_lt hz2
  rw [hzmod] at h1
  omega

private theorem inv_step_bounds {d a inv4 inva z : Nat}
    (hd : 3 ≤ d) (h4 : (4 * inv4) % d = 1) (ha : (a * inva) % d = 1) (hz1 : 1 ≤ z) (hz2 : z < d) :
    1 ≤ (inv4 * z) % d ∧ (inv4 * z) % d < d ∧
    1 ≤ (((inv4 * a) % d) * z) % d ∧ (((inv4 * a) % d) * z) % d < d ∧
    1 ≤ ((((inv4 * a) % d * a) % d) * z) % d ∧ ((((inv4 * a) % d * a) % d) * z) % d < d := by
  have hdpos : 0 < d := by omega
  have h0ne : (inv4 * z) % d ≠ 0 := mod_mul_ne_zero hd h4 hz1 hz2
  have h0lt : (inv4 * z) % d < d := Nat.mod_lt _ hdpos
  have h01 : 1 ≤ (inv4 * z) % d := Nat.pos_of_ne_zero h0ne
  have ha_comm : (inva * a) % d = 1 := by rwa [Nat.mul_comm]
  have h1eq : (((inv4 * a) % d) * z) % d = (a * ((inv4 * z) % d)) % d := by
    rw [Nat.mul_mod ((inv4 * a) % d) z d, Nat.mod_mod, ← Nat.mul_mod (inv4 * a) z d]
    have hm : (inv4 * a) * z = a * (inv4 * z) := by ac_rfl
    rw [hm, Nat.mul_mod a (inv4 * z) d, Nat.mul_mod a ((inv4 * z) % d) d, Nat.mod_mod]
  have h1ne : (((inv4 * a) % d) * z) % d ≠ 0 := by
    rw [h1eq]
    exact mod_mul_ne_zero hd ha_comm h01 h0lt
  have h1lt : (((inv4 * a) % d) * z) % d < d := Nat.mod_lt _ hdpos
  have h11 : 1 ≤ (((inv4 * a) % d) * z) % d := Nat.pos_of_ne_zero h1ne
  have h2eq : ((((inv4 * a) % d * a) % d) * z) % d = (a * ((((inv4 * a) % d) * z) % d)) % d := by
    rw [Nat.mul_mod (((inv4 * a) % d * a) % d) z d, Nat.mod_mod, ← Nat.mul_mod ((inv4 * a) % d * a) z d]
    have hm : ((inv4 * a) % d * a) * z = a * (((inv4 * a) % d) * z) := by ac_rfl
    rw [hm, Nat.mul_mod a (((inv4 * a) % d) * z) d, Nat.mul_mod a ((((inv4 * a) % d) * z) % d) d, Nat.mod_mod]
  have h2ne : ((((inv4 * a) % d * a) % d) * z) % d ≠ 0 := by
    rw [h2eq]
    exact mod_mul_ne_zero hd ha_comm h11 h1lt
  have h2lt : ((((inv4 * a) % d * a) % d) * z) % d < d := Nat.mod_lt _ hdpos
  have h21 : 1 ≤ ((((inv4 * a) % d * a) % d) * z) % d := Nat.pos_of_ne_zero h2ne
  exact ⟨h01, h0lt, h11, h1lt, h21, h2lt⟩

private theorem sub_mul_le_of_ratio {loN loD thN thD : Nat}
    (hlo : loN ≤ loD) (hth : thN ≤ thD) (hcmp : loN * thD ≤ thN * loD) :
    (thD - thN) * loD ≤ (loD - loN) * thD := by
  have h1 : (thD - thN) * loD + thN * loD = thD * loD := by
    rw [Nat.sub_mul]
    have : thN * loD ≤ thD * loD := Nat.mul_le_mul_right loD hth
    omega
  have h2 : (loD - loN) * thD + loN * thD = loD * thD := by
    rw [Nat.sub_mul]
    have : loN * thD ≤ loD * thD := Nat.mul_le_mul_right thD hlo
    omega
  rw [Nat.mul_comm thD loD] at h1
  omega

private theorem mid_prod_le_of_half {loN loD thN thD : Nat}
    (hhalf : loD ≤ 2 * loN) (hlo : loN ≤ loD) (hth : thN ≤ thD) (hcmp : loN * thD ≤ thN * loD) :
    thN * (thD - thN) * loD * loD ≤ loN * (loD - loN) * thD * thD := by
  have hsub : (thD - thN) * loD ≤ thD * loD := by
    rw [Nat.sub_mul]; exact Nat.sub_le _ _
  have hInt : ((thN * (thD - thN) * loD * loD : Nat) : Int) ≤
      ((loN * (loD - loN) * thD * thD : Nat) : Int) := by
    let A : Int := (thN : Int) * (loD : Int)
    let B : Int := (loN : Int) * (thD : Int)
    let C : Int := (loD : Int) * (thD : Int)
    have hAB : B ≤ A := by
      change ((loN * thD : Nat) : Int) ≤ ((thN * loD : Nat) : Int)
      exact Int.ofNat_le.mpr hcmp
    have hBC : C ≤ 2 * B := by
      have hm : loD * thD ≤ (2 * loN) * thD := Nat.mul_le_mul_right thD hhalf
      have hcast : ((loD * thD : Nat) : Int) ≤ ((2 * (loN * thD) : Nat) : Int) := by
        refine Int.ofNat_le.mpr ?_
        calc
          loD * thD ≤ (2 * loN) * thD := hm
          _ = 2 * (loN * thD) := Nat.mul_assoc 2 loN thD
      simpa [C, B, Int.natCast_mul] using hcast
    have hprod : 0 ≤ (A - B) * (A + B - C) := by
      have h1 : 0 ≤ A - B := by omega
      have h2 : 0 ≤ A + B - C := by omega
      exact Int.mul_nonneg h1 h2
    have hL : ((thN * (thD - thN) * loD * loD : Nat) : Int) = A * (C - A) := by
      have hu : (((thD - thN : Nat) : Int)) = (thD : Int) - (thN : Int) := Int.ofNat_sub hth
      simp only [Int.natCast_mul, hu, A, C]
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_sub]
      have s1 : (thN : Int) * (thD : Int) * (loD : Int) * (loD : Int) =
          ((thN : Int) * (loD : Int)) * ((loD : Int) * (thD : Int)) := by ac_rfl
      have s2 : (thN : Int) * (thN : Int) * (loD : Int) * (loD : Int) =
          ((thN : Int) * (loD : Int)) * ((thN : Int) * (loD : Int)) := by ac_rfl
      rw [s1, s2]
    have hR : ((loN * (loD - loN) * thD * thD : Nat) : Int) = B * (C - B) := by
      have hu : (((loD - loN : Nat) : Int)) = (loD : Int) - (loN : Int) := Int.ofNat_sub hlo
      simp only [Int.natCast_mul, hu, B, C]
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_sub]
      have s1 : (loN : Int) * (loD : Int) * (thD : Int) * (thD : Int) =
          ((loN : Int) * (thD : Int)) * ((loD : Int) * (thD : Int)) := by ac_rfl
      have s2 : (loN : Int) * (loN : Int) * (thD : Int) * (thD : Int) =
          ((loN : Int) * (thD : Int)) * ((loN : Int) * (thD : Int)) := by ac_rfl
      rw [s1, s2]
    have hdiff : B * (C - B) - A * (C - A) = (A - B) * (A + B - C) := by
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
      have c1 : B * A = A * B := Int.mul_comm B A
      omega
    rw [hL, hR]
    omega
  exact Int.ofNat_le.mp hInt

private theorem ite_congr_zero {P Q : Prop} [Decidable P] [Decidable Q] (v : Nat)
    (h : P ↔ Q) : (if P then v else 0) = (if Q then v else 0) := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp [hp, hq]
  · have hq : ¬Q := fun x => hp (h.mpr x)
    simp [hp, hq]

/-- **Soundness of `checkEnvelopePf` (`[PROVEN]`):**
Connecting any kernel `decide` witness `checkEnvelopePf d a h loN loD hiN hiD lamNum lamDen = true`
directly into `pf_cert_rowsum_bound` for **every** rational density `θ = thN / thD ∈ [loN/loD, hiN/hiD]`
and every iteration `t ≥ 0`. -/
theorem checkEnvelopePf_sound {d a : Nat} {h : Array Nat}
    {loN loD hiN hiD lamNum lamDen hMin : Nat}
    (hchk : checkEnvelopePf d a h loN loD hiN hiD lamNum lamDen = true)
    (hhMin : ∀ j, j < d - 1 → hMin ≤ h[j]!)
    {thN thD : Nat} (_hthD : 0 < thD) (hth : thN ≤ thD)
    (hloCmp : loN * thD ≤ thN * loD) (hhiCmp : thN * hiD ≤ hiN * thD)
    (t i : Nat) (hi : i < d - 1) :
    hMin * (loD * loD * hiD * hiD * lamDen) ^ t *
      vecIter (d - 1) (matQHatScaled d a thN thD) t (fun _ => 1) i ≤
    (loD * loD * hiD * hiD * thD * thD * 1000000 * lamNum) ^ t * h[i]! := by
  unfold checkEnvelopePf at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd3, hsize⟩, hloDpos⟩, hhiDpos⟩, hlamDpos⟩, hhalf⟩, hloLe⟩, hhiLe⟩, _⟩, h4inv⟩, hainv⟩, _⟩, henv⟩
  let Qfull : Nat → Nat → Nat := fun r c =>
    (loD * loD * hiD * hiD * lamDen) * matQHatScaled d a thN thD r c
  let lamFull : Nat := loD * loD * hiD * hiD * thD * thD * 1000000 * lamNum
  let hFn : Nat → Nat := fun idx => h[idx]!
  have hstep : ∀ idx, idx < d - 1 → matVec (d - 1) Qfull hFn idx ≤ lamFull * hFn idx := by
    intro idx hidx
    let z := idx + 1
    have hz1 : 1 ≤ z := Nat.succ_pos idx
    have hz2 : z < d := by omega
    obtain ⟨hb0a, hb0b, hb1a, hb1b, hb2a, hb2b⟩ := inv_step_bounds hd3 h4inv hainv hz1 hz2
    have hidx0 : ((invMod 4 d * z) % d) - 1 < d - 1 := by omega
    have hidx1 : (((invMod 4 d * a) % d * z) % d) - 1 < d - 1 := by omega
    have hidx2 : ((((invMod 4 d * a) % d * a) % d) * z) % d - 1 < d - 1 := by omega
    have hsum : matVec (d - 1) (matQHatScaled d a thN thD) hFn idx =
        (thD - thN) * (thD - thN) * 1000000 * hFn (((invMod 4 d * z) % d) - 1) +
        2 * thN * (thD - thN) * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1) +
        thN * thN * 1000000 * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1) := by
      unfold matVec
      have hcongr : sumRange (d - 1) (fun j => matQHatScaled d a thN thD idx j * hFn j) =
          sumRange (d - 1) (fun j =>
            (if j = ((invMod 4 d * z) % d) - 1 then (thD - thN) * (thD - thN) * 1000000 else 0) * hFn j +
            (if j = (((invMod 4 d * a) % d * z) % d) - 1 then 2 * thN * (thD - thN) * cosTaylorNum1e6 z d else 0) * hFn j +
            (if j = ((((invMod 4 d * a) % d * a) % d) * z) % d - 1 then thN * thN * 1000000 else 0) * hFn j) := by
        refine sumRange_congr (fun j hj => ?_)
        have he0 : (j + 1 = (invMod 4 d * z) % d) ↔ (j = ((invMod 4 d * z) % d) - 1) := by omega
        have he1 : (j + 1 = ((invMod 4 d * a) % d * z) % d) ↔ (j = (((invMod 4 d * a) % d * z) % d) - 1) := by omega
        have he2 : (j + 1 = (((invMod 4 d * a) % d * a) % d * z) % d) ↔ (j = ((((invMod 4 d * a) % d * a) % d) * z) % d - 1) := by omega
        dsimp only [matQHatScaled]
        simp only [hidx, hj, and_self, ↓reduceIte]
        rw [Nat.add_mul, Nat.add_mul, ite_congr_zero _ he0, ite_congr_zero _ he1, ite_congr_zero _ he2]
      rw [hcongr, sumRange_add, sumRange_add]
      rw [sumRange_ite_add _ hidx0, sumRange_ite_add _ hidx1, sumRange_ite_add _ hidx2]
    have hQeq : matVec (d - 1) Qfull hFn idx =
        (loD * loD * hiD * hiD * lamDen) * matVec (d - 1) (matQHatScaled d a thN thD) hFn idx := by
      unfold matVec
      rw [← sumRange_const_mul]
      exact sumRange_congr (fun j _ => by simp only [Qfull]; ac_rfl)
    have hRow := all_range_true henv hidx
    simp only [decide_eq_true_eq] at hRow
    -- Monotonic bounds across terms:
    have hu : (thD - thN) * loD ≤ (loD - loN) * thD := sub_mul_le_of_ratio hloLe hth hloCmp
    have hu2 : (thD - thN) * (thD - thN) * loD * loD ≤ (loD - loN) * (loD - loN) * thD * thD := by
      have hsq := Nat.mul_le_mul hu hu
      calc
        (thD - thN) * (thD - thN) * loD * loD = ((thD - thN) * loD) * ((thD - thN) * loD) := by ac_rfl
        _ ≤ ((loD - loN) * thD) * ((loD - loN) * thD) := hsq
        _ = (loD - loN) * (loD - loN) * thD * thD := by ac_rfl
    have hth2 : thN * thN * hiD * hiD ≤ hiN * hiN * thD * thD := by
      have hsq := Nat.mul_le_mul hhiCmp hhiCmp
      calc
        thN * thN * hiD * hiD = (thN * hiD) * (thN * hiD) := by ac_rfl
        _ ≤ (hiN * thD) * (hiN * thD) := hsq
        _ = hiN * hiN * thD * thD := by ac_rfl
    have hmid : thN * (thD - thN) * loD * loD ≤ loN * (loD - loN) * thD * thD :=
      mid_prod_le_of_half hhalf hloLe hth hloCmp
    have hT0 : loD * loD * hiD * hiD * ((thD - thN) * (thD - thN) * 1000000 * hFn (((invMod 4 d * z) % d) - 1)) ≤
        thD * thD * ((loD - loN) * (loD - loN) * hiD * hiD * hFn (((invMod 4 d * z) % d) - 1) * 1000000) := by
      have h := Nat.mul_le_mul_right (hiD * hiD * 1000000 * hFn (((invMod 4 d * z) % d) - 1)) hu2
      calc
        loD * loD * hiD * hiD * ((thD - thN) * (thD - thN) * 1000000 * hFn (((invMod 4 d * z) % d) - 1))
            = (thD - thN) * (thD - thN) * loD * loD * (hiD * hiD * 1000000 * hFn (((invMod 4 d * z) % d) - 1)) := by ac_rfl
        _ ≤ (loD - loN) * (loD - loN) * thD * thD * (hiD * hiD * 1000000 * hFn (((invMod 4 d * z) % d) - 1)) := h
        _ = thD * thD * ((loD - loN) * (loD - loN) * hiD * hiD * hFn (((invMod 4 d * z) % d) - 1) * 1000000) := by ac_rfl
    have hT1 : loD * loD * hiD * hiD * (2 * thN * (thD - thN) * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1)) ≤
        thD * thD * (2 * loN * (loD - loN) * hiD * hiD * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1)) := by
      have h := Nat.mul_le_mul_right (2 * hiD * hiD * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1)) hmid
      calc
        loD * loD * hiD * hiD * (2 * thN * (thD - thN) * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1))
            = thN * (thD - thN) * loD * loD * (2 * hiD * hiD * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1)) := by ac_rfl
        _ ≤ loN * (loD - loN) * thD * thD * (2 * hiD * hiD * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1)) := h
        _ = thD * thD * (2 * loN * (loD - loN) * hiD * hiD * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1)) := by ac_rfl
    have hT2 : loD * loD * hiD * hiD * (thN * thN * 1000000 * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1)) ≤
        thD * thD * (hiN * hiN * loD * loD * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1) * 1000000) := by
      have h := Nat.mul_le_mul_right (loD * loD * 1000000 * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1)) hth2
      calc
        loD * loD * hiD * hiD * (thN * thN * 1000000 * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1))
            = thN * thN * hiD * hiD * (loD * loD * 1000000 * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1)) := by ac_rfl
        _ ≤ hiN * hiN * thD * thD * (loD * loD * 1000000 * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1)) := h
        _ = thD * thD * (hiN * hiN * loD * loD * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1) * 1000000) := by ac_rfl
    have hComb : matVec (d - 1) Qfull hFn idx ≤
        thD * thD * ((loD - loN) * (loD - loN) * hiD * hiD * hFn (((invMod 4 d * z) % d) - 1) * 1000000 +
          2 * loN * (loD - loN) * hiD * hiD * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1) +
          hiN * hiN * loD * loD * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1) * 1000000) * lamDen := by
      rw [hQeq, hsum]
      calc
        loD * loD * hiD * hiD * lamDen *
            ((thD - thN) * (thD - thN) * 1000000 * hFn (((invMod 4 d * z) % d) - 1) +
             2 * thN * (thD - thN) * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1) +
             thN * thN * 1000000 * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1))
            = (loD * loD * hiD * hiD * ((thD - thN) * (thD - thN) * 1000000 * hFn (((invMod 4 d * z) % d) - 1)) +
               loD * loD * hiD * hiD * (2 * thN * (thD - thN) * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1)) +
               loD * loD * hiD * hiD * (thN * thN * 1000000 * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1))) * lamDen := by
                simp only [Nat.mul_add, Nat.add_mul]
                ac_rfl
        _ ≤ (thD * thD * ((loD - loN) * (loD - loN) * hiD * hiD * hFn (((invMod 4 d * z) % d) - 1) * 1000000) +
             thD * thD * (2 * loN * (loD - loN) * hiD * hiD * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1)) +
             thD * thD * (hiN * hiN * loD * loD * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1) * 1000000)) * lamDen :=
              Nat.mul_le_mul_right lamDen (Nat.add_le_add (Nat.add_le_add hT0 hT1) hT2)
        _ = thD * thD * ((loD - loN) * (loD - loN) * hiD * hiD * hFn (((invMod 4 d * z) % d) - 1) * 1000000 +
              2 * loN * (loD - loN) * hiD * hiD * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1) +
              hiN * hiN * loD * loD * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1) * 1000000) * lamDen := by
              simp only [Nat.mul_add, Nat.add_mul]
    have hRowScaled := Nat.mul_le_mul_left (thD * thD) hRow
    have hFin : thD * thD * ((loD - loN) * (loD - loN) * hiD * hiD * hFn (((invMod 4 d * z) % d) - 1) * 1000000 +
        2 * loN * (loD - loN) * hiD * hiD * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1) +
        hiN * hiN * loD * loD * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1) * 1000000) * lamDen ≤
        lamFull * hFn idx := by
      have hL : thD * thD * ((loD - loN) * (loD - loN) * hiD * hiD * hFn (((invMod 4 d * z) % d) - 1) * 1000000 +
          2 * loN * (loD - loN) * hiD * hiD * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1) +
          hiN * hiN * loD * loD * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1) * 1000000) * lamDen =
          thD * thD * (((loD - loN) * (loD - loN) * hiD * hiD * hFn (((invMod 4 d * z) % d) - 1) * 1000000 +
          2 * loN * (loD - loN) * hiD * hiD * cosTaylorNum1e6 z d * hFn ((((invMod 4 d * a) % d * z) % d) - 1) +
          hiN * hiN * loD * loD * hFn (((((invMod 4 d * a) % d * a) % d) * z) % d - 1) * 1000000) * lamDen) := by
        rw [Nat.mul_assoc]
      have hR : thD * thD * (hFn idx * loD * loD * hiD * hiD * 1000000 * lamNum) = lamFull * hFn idx := by
        simp only [lamFull]; ac_rfl
      rw [hL, ← hR]
      exact hRowScaled
    exact Nat.le_trans hComb hFin
  have hbound := pf_cert_rowsum_bound Qfull hFn hhMin hstep t i hi
  have hQpow : vecIter (d - 1) Qfull t (fun _ => 1) i =
      (loD * loD * hiD * hiD * lamDen) ^ t * vecIter (d - 1) (matQHatScaled d a thN thD) t (fun _ => 1) i := by
    clear hbound hstep hMin hhMin
    induction t generalizing i with
    | zero => simp [vecIter]
    | succ t ih =>
      have hcongr : sumRange (d - 1) (fun j => Qfull i j * vecIter (d - 1) Qfull t (fun _ => 1) j) =
          sumRange (d - 1) (fun j => (loD * loD * hiD * hiD * lamDen) ^ (t + 1) *
            (matQHatScaled d a thN thD i j * vecIter (d - 1) (matQHatScaled d a thN thD) t (fun _ => 1) j)) := by
        refine sumRange_congr (fun j hj => ?_)
        rw [ih j hj, Nat.pow_succ]
        simp only [Qfull]; ac_rfl
      change sumRange (d - 1) (fun j => Qfull i j * vecIter (d - 1) Qfull t (fun _ => 1) j) = _
      rw [hcongr, sumRange_const_mul]
      rfl
  rw [hQpow] at hbound
  have hEqL : hMin * (loD * loD * hiD * hiD * lamDen) ^ t *
      vecIter (d - 1) (matQHatScaled d a thN thD) t (fun _ => 1) i =
      hMin * ((loD * loD * hiD * hiD * lamDen) ^ t * vecIter (d - 1) (matQHatScaled d a thN thD) t (fun _ => 1) i) := by
    rw [Nat.mul_assoc]
  rw [hEqL]
  exact hbound

/-- Kernel `decide` proof that `p = 5` satisfies `checkEnvelopePf` (`λ ≤ 78/100`) on `[4059/6500, 53/84]`. -/
theorem witness_pf_p5 :
    checkEnvelopePf 5 3 #[1000, 618, 618, 1000] 4059 6500 53 84 78 100 = true := by
  decide

/-- Kernel `decide` proof that `p = 7` satisfies `checkEnvelopePf` (`λ ≤ 84/100`) on `[4059/6500, 53/84]`. -/
theorem witness_pf_p7 :
    checkEnvelopePf 7 3 #[1000, 922, 697, 697, 922, 1000] 4059 6500 53 84 84 100 = true := by
  decide

/-- Kernel `decide` proof that `p = 13` satisfies `checkEnvelopePf` (`λ ≤ 90/100`) on `[4059/6500, 53/84]`. -/
theorem witness_pf_p13 :
    checkEnvelopePf 13 3 #[1000, 1000, 939, 792, 646, 444, 444, 646, 792, 939, 1000, 1000] 4059 6500 53 84 90 100 = true := by
  decide

end CollatzLab.H005

