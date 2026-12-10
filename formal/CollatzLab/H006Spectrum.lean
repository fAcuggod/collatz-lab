/-!
# CollatzLab.H006Spectrum

Pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`)
machine-checked formalization of the algebraic & combinatorial core of Hypothesis `H006`:
1. `caWord`, strict exponential upper bound `caWord a u < a ^ u.length` (`a ≥ 3`), and
   2-adic fixed-weight injectivity `caWord_injective_fixed_weight` (Theorem 3c).
2. Exact natural-number phase-sum congruence `phase_sum_eq_caWord_rev` (Theorem 2).
3. Unique affine fixed point `affine_fixed_point_unique` underlying `Tr_{V0}(P_0^* P_1) = 0` (Theorem 3a).
4. Coprime `gcd` and multiplicative `<2, a>`-coset invariance `step_preserves_gcd_and_coset` (Theorem 4).
5. Wavepacket non-wrapping arithmetic `wavepacket_distinct_and_small` (Theorem 1).
6. Axiom-free `decide` witnesses for concrete moduli (`d = 83, 1909, 502829`).
-/

namespace CollatzLab.H006

/-! ## Section 1 — `caWord`, Upper Bound, and Fixed-Weight 2-Adic Injectivity -/

/-- Count of `true` bits in a parity list. -/
def countOnes : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + countOnes rest

/-- Exact Collatz/Terras word sum `C_a(v) = ∑_{j} v_j 2^j a^{∑_{i > j} v_i}` over `List Bool`. -/
def caWord (a : Nat) : List Bool → Nat
  | [] => 0
  | false :: rest => 2 * caWord a rest
  | true :: rest => a ^ countOnes rest + 2 * caWord a rest

theorem countOnes_le_length : ∀ u : List Bool, countOnes u ≤ u.length
  | [] => by simp [countOnes]
  | b :: rest => by
    have ih := countOnes_le_length rest
    cases b <;> simp [countOnes] <;> omega

theorem caWord_lt_pow {a : Nat} (ha : 3 ≤ a) : ∀ u : List Bool, caWord a u < a ^ u.length
  | [] => by simp [caWord]
  | false :: rest => by
    have ih := caWord_lt_pow ha rest
    have hmul : 2 * caWord a rest < 2 * a ^ rest.length := by omega
    have hpow : 2 * a ^ rest.length ≤ a * a ^ rest.length :=
      Nat.mul_le_mul_right (a ^ rest.length) (by omega)
    simpa [caWord, Nat.pow_succ, Nat.mul_comm] using Nat.lt_of_lt_of_le hmul hpow
  | true :: rest => by
    have ih := caWord_lt_pow ha rest
    have hco : countOnes rest ≤ rest.length := countOnes_le_length rest
    have hpow_le : a ^ countOnes rest ≤ a ^ rest.length :=
      Nat.pow_le_pow_right (by omega) hco
    have hsum : a ^ countOnes rest + 2 * caWord a rest < 3 * a ^ rest.length := by omega
    have hmul : 3 * a ^ rest.length ≤ a * a ^ rest.length :=
      Nat.mul_le_mul_right (a ^ rest.length) ha
    simpa [caWord, Nat.pow_succ, Nat.mul_comm] using Nat.lt_of_lt_of_le hsum hmul

private theorem odd_pow_mod2 {a k : Nat} (ha : a % 2 = 1) : (a ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, ha]

theorem caWord_mod2 {a : Nat} (ha : a % 2 = 1) : ∀ (b : Bool) (rest : List Bool),
    caWord a (b :: rest) % 2 = if b then 1 else 0
  | false, rest => by simp [caWord]
  | true, rest => by
    have hodd := odd_pow_mod2 (k := countOnes rest) ha
    simp only [caWord, ↓reduceIte]
    omega

/-- Fixed-weight 2-adic injectivity of `u ↦ C_a(u)` over `List Bool` for any odd `a`. -/
theorem caWord_injective_fixed_weight {a : Nat} (ha : a % 2 = 1) :
    ∀ (u v : List Bool), u.length = v.length → countOnes u = countOnes v →
      caWord a u = caWord a v → u = v
  | [], [], _, _, _ => rfl
  | b₁ :: r₁, b₂ :: r₂, hlen, hwt, hc => by
    have hmod : caWord a (b₁ :: r₁) % 2 = caWord a (b₂ :: r₂) % 2 := congrArg (· % 2) hc
    rw [caWord_mod2 ha b₁ r₁, caWord_mod2 ha b₂ r₂] at hmod
    have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
    subst hb
    have hlen' : r₁.length = r₂.length := by simp_all
    cases b₁ with
    | false =>
      have hwt' : countOnes r₁ = countOnes r₂ := by simpa [countOnes] using hwt
      have hc' : caWord a r₁ = caWord a r₂ := by simp only [caWord] at hc; omega
      exact congrArg (false :: ·) (caWord_injective_fixed_weight ha r₁ r₂ hlen' hwt' hc')
    | true =>
      have hwt' : countOnes r₁ = countOnes r₂ := by simpa [countOnes] using hwt
      have hc' : caWord a r₁ = caWord a r₂ := by simp only [caWord, hwt'] at hc; omega
      exact congrArg (true :: ·) (caWord_injective_fixed_weight ha r₁ r₂ hlen' hwt' hc')

/-! ## Section 2 — Exact Fourier Phase-Sum Identity (Theorem 2) -/

theorem countOnes_append (u : List Bool) (b : Bool) :
    countOnes (u ++ [b]) = countOnes u + (if b then 1 else 0) := by
  induction u with
  | nil => cases b <;> simp [countOnes]
  | cons x xs ih =>
    cases x <;> simp [List.cons_append, countOnes, ih] <;> omega

theorem caWord_append_false (a : Nat) (u : List Bool) :
    caWord a (u ++ [false]) = caWord a u := by
  induction u with
  | nil => simp [caWord]
  | cons x xs ih => cases x <;> simp [List.cons_append, caWord, countOnes_append, ih]

theorem caWord_append_true (a : Nat) (u : List Bool) :
    caWord a (u ++ [true]) = 2 ^ u.length + a * caWord a u := by
  induction u with
  | nil => simp only [List.nil_append, caWord, countOnes, Nat.pow_zero, List.length_nil, Nat.mul_zero, Nat.add_zero]
  | cons x xs ih =>
    cases x
    · calc
        caWord a ((false :: xs) ++ [true])
            = 2 * caWord a (xs ++ [true]) := rfl
        _ = 2 * (2 ^ xs.length + a * caWord a xs) := by rw [ih]
        _ = 2 * 2 ^ xs.length + 2 * (a * caWord a xs) := Nat.mul_add _ _ _
        _ = 2 ^ xs.length * 2 + a * (2 * caWord a xs) := by
            rw [Nat.mul_comm 2 (2 ^ xs.length), Nat.mul_left_comm 2 a _]
        _ = 2 ^ (false :: xs).length + a * caWord a (false :: xs) := by
            simp [List.length_cons, Nat.pow_succ, caWord]
    · calc
        caWord a ((true :: xs) ++ [true])
            = a ^ countOnes (xs ++ [true]) + 2 * caWord a (xs ++ [true]) := rfl
        _ = a ^ (countOnes xs + 1) + 2 * (2 ^ xs.length + a * caWord a xs) := by
            rw [countOnes_append xs true]; simp [ih]
        _ = a * a ^ countOnes xs + (2 * 2 ^ xs.length + 2 * (a * caWord a xs)) := by
            rw [Nat.pow_succ, Nat.mul_comm (a ^ countOnes xs) a, Nat.mul_add]
        _ = 2 ^ xs.length * 2 + (a * a ^ countOnes xs + a * (2 * caWord a xs)) := by
            rw [Nat.mul_comm 2 (2 ^ xs.length), Nat.mul_left_comm 2 a _]
            omega
        _ = 2 ^ (true :: xs).length + a * caWord a (true :: xs) := by
            rw [← Nat.mul_add]
            simp [List.length_cons, Nat.pow_succ, caWord]

/-- Fourier phase sum `∑_{w_t = 1} 2^{|w|-1-t} a^{s + s_t}` along forward word `w`. -/
def phaseSumAcc (a s : Nat) : List Bool → Nat
  | [] => 0
  | false :: rest => phaseSumAcc a s rest
  | true :: rest => 2 ^ rest.length * a ^ s + phaseSumAcc a (s + 1) rest

theorem phaseSumAcc_eq_pow_mul_caWord_rev (a : Nat) : ∀ (w : List Bool) (s : Nat),
    phaseSumAcc a s w = a ^ s * caWord a w.reverse
  | [], s => by simp [phaseSumAcc, caWord]
  | false :: rest, s => by
    simp only [phaseSumAcc, List.reverse_cons, caWord_append_false]
    exact phaseSumAcc_eq_pow_mul_caWord_rev a rest s
  | true :: rest, s => by
    have ih := phaseSumAcc_eq_pow_mul_caWord_rev a rest (s + 1)
    calc
      phaseSumAcc a s (true :: rest)
          = 2 ^ rest.length * a ^ s + phaseSumAcc a (s + 1) rest := rfl
      _ = a ^ s * 2 ^ rest.length + a ^ (s + 1) * caWord a rest.reverse := by
            rw [ih, Nat.mul_comm (2 ^ rest.length) (a ^ s)]
      _ = a ^ s * 2 ^ rest.length + a ^ s * (a * caWord a rest.reverse) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
      _ = a ^ s * (2 ^ rest.length + a * caWord a rest.reverse) := (Nat.mul_add _ _ _).symm
      _ = a ^ s * caWord a (true :: rest).reverse := by
            simp [List.reverse_cons, caWord_append_true, List.length_reverse]

/-- Theorem 2 core identity: exact `Nat` phase sum equals `C_a(rev(w))`. -/
theorem phase_sum_eq_caWord_rev (a : Nat) (w : List Bool) :
    phaseSumAcc a 0 w = caWord a w.reverse := by
  simpa using phaseSumAcc_eq_pow_mul_caWord_rev a w 0

/-! ## Section 3 — Affine Fixed-Point Uniqueness (Theorem 3a Core) -/

private theorem affine_shift_fixed_point_le {m b d x y : Nat}
    (hm : 1 ≤ m) (hcop : Nat.Coprime (m - 1) d)
    (hx : x < d) (hle : y ≤ x)
    (hfx : (m * x + b) % d = x) (hfy : (m * y + b) % d = y) : x = y := by
  let qx := (m * x + b) / d
  let qy := (m * y + b) / d
  have hdivx : d * qx + x = m * x + b := by simpa [qx, hfx] using Nat.div_add_mod (m * x + b) d
  have hdivy : d * qy + y = m * y + b := by simpa [qy, hfy] using Nat.div_add_mod (m * y + b) d
  have h1 : (m - 1) * (x - y) + (x - y) = m * (x - y) := by
    calc (m - 1) * (x - y) + (x - y)
        = (m - 1) * (x - y) + 1 * (x - y) := by rw [Nat.one_mul]
    _ = ((m - 1) + 1) * (x - y) := (Nat.add_mul _ _ _).symm
    _ = m * (x - y) := by rw [Nat.sub_add_cancel hm]
  have h2 : m * (x - y) + m * y = m * x := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have hsum : (m - 1) * (x - y) + (x - y) + (m * y + b) = m * x + b := by
    calc (m - 1) * (x - y) + (x - y) + (m * y + b)
        = (m * (x - y) + m * y) + b := by rw [h1]; omega
    _ = m * x + b := by rw [h2]
  have heq : (m - 1) * (x - y) + (x - y) + (d * qy + y) = d * qx + x := by
    rw [hdivy, hsum, ← hdivx]
  have hclean : (m - 1) * (x - y) + d * qy = d * qx := by omega
  have hq_le : qy ≤ qx :=
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left m hle) b)
  have hd_le : d ∣ ((m - 1) * (x - y)) := by
    refine ⟨qx - qy, ?_⟩
    have hdm : d * (qx - qy) + d * qy = d * qx := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hq_le]
    omega
  have hd_xy : d ∣ (x - y) := hcop.symm.dvd_of_dvd_mul_left hd_le
  rcases hd_xy with ⟨q, hq⟩
  cases q with
  | zero => simp at hq; omega
  | succ q' =>
    have : d ≤ x - y := by rw [hq]; exact Nat.le_mul_of_pos_right d (Nat.succ_pos q')
    omega

/-- General Theorem 3(2) fixed-point uniqueness: whenever `gcd(m - 1, d) = 1`, any affine
permutation `x ↦ (m * x + b) % d` has at most one fixed point in `[0, d)`. -/
theorem affine_shift_fixed_point_unique {m b d x y : Nat}
    (hm : 1 ≤ m) (hcop : Nat.Coprime (m - 1) d)
    (hx : x < d) (hy : y < d)
    (hfx : (m * x + b) % d = x) (hfy : (m * y + b) % d = y) : x = y := by
  by_cases hle : y ≤ x
  · exact affine_shift_fixed_point_le hm hcop hx hle hfx hfy
  · exact (affine_shift_fixed_point_le hm hcop hy (Nat.le_of_lt (Nat.lt_of_not_ge hle)) hfy hfx).symm

/-- Whenever `gcd(a - 1, d) = 1`, `x ↦ (a * x + 1) % d` has at most one fixed point in `[0, d)`. -/
theorem affine_fixed_point_unique {a d x y : Nat}
    (ha : 1 ≤ a) (hcop : Nat.Coprime (a - 1) d)
    (hx : x < d) (hy : y < d)
    (hfx : (a * x + 1) % d = x) (hfy : (a * y + 1) % d = y) : x = y :=
  affine_shift_fixed_point_unique ha hcop hx hy hfx hfy

/-! ## Section 4 — Orthogonal `gcd` and `<2, a>`-Coset Invariance (Theorem 4 Core) -/

/-- Multiplying by a residue coprime to `d` preserves `Nat.gcd _ d`. -/
theorem gcd_mod_mul_coprime {d m z : Nat} (hcop : Nat.Coprime m d) :
    Nat.gcd ((m * z) % d) d = Nat.gcd z d := by
  calc
    Nat.gcd ((m * z) % d) d = Nat.gcd d (m * z) := (Nat.gcd_rec d (m * z)).symm
    _ = Nat.gcd (m * z) d := Nat.gcd_comm d (m * z)
    _ = Nat.gcd z d := hcop.gcd_mul_left_cancel z

/-- Multiplicative `<2, a>`-coset membership modulo `d`: `∃ p q, (z * 2^p) % d = (c * a^q) % d`. -/
def InCoset (d a c z : Nat) : Prop :=
  ∃ p q : Nat, (z * 2 ^ p) % d = (c * a ^ q) % d

theorem inCoset_refl (d a c : Nat) : InCoset d a c c :=
  ⟨0, 0, by simp⟩

/-- Both frequency transitions `inv2 * z` and `inv2 * a * z` preserve `gcd(_, d)` and `<2, a>`-cosets. -/
theorem step_preserves_gcd_and_coset {d a inv2 c z : Nat}
    (hcop2 : Nat.Coprime inv2 d) (hcopa : Nat.Coprime a d)
    (hinv : (inv2 * 2) % d = 1) (hcos : InCoset d a c z) :
    Nat.gcd ((inv2 * z) % d) d = Nat.gcd z d ∧
    Nat.gcd ((inv2 * a * z) % d) d = Nat.gcd z d ∧
    InCoset d a c ((inv2 * z) % d) ∧
    InCoset d a c ((inv2 * a * z) % d) := by
  have hg1 : Nat.gcd ((inv2 * z) % d) d = Nat.gcd z d := gcd_mod_mul_coprime hcop2
  have hg2 : Nat.gcd ((inv2 * a * z) % d) d = Nat.gcd z d := by
    rw [Nat.mul_assoc]
    exact (gcd_mod_mul_coprime hcop2).trans (hcopa.gcd_mul_left_cancel z)
  rcases hcos with ⟨p, q, hpq⟩
  have h1 : InCoset d a c ((inv2 * z) % d) := by
    refine ⟨p + 1, q, ?_⟩
    have hassoc : inv2 * z * (2 ^ p * 2) = (inv2 * 2) * (z * 2 ^ p) := by
      calc inv2 * z * (2 ^ p * 2)
          = inv2 * z * (2 * 2 ^ p) := by rw [Nat.mul_comm (2 ^ p) 2]
      _ = inv2 * (z * (2 * 2 ^ p)) := Nat.mul_assoc _ _ _
      _ = inv2 * (2 * (z * 2 ^ p)) := by rw [Nat.mul_left_comm z 2 (2 ^ p)]
      _ = (inv2 * 2) * (z * 2 ^ p) := (Nat.mul_assoc _ _ _).symm
    calc
      ((inv2 * z) % d * 2 ^ (p + 1)) % d
          = ((inv2 * z) * 2 ^ (p + 1)) % d := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((inv2 * 2) * (z * 2 ^ p)) % d := by rw [Nat.pow_succ, hassoc]
      _ = (((inv2 * 2) % d) * ((z * 2 ^ p) % d)) % d := Nat.mul_mod _ _ d
      _ = (1 * ((c * a ^ q) % d)) % d := by rw [hinv, hpq]
      _ = (c * a ^ q) % d := by rw [Nat.one_mul, Nat.mod_mod]
  have h2 : InCoset d a c ((inv2 * a * z) % d) := by
    refine ⟨p + 1, q + 1, ?_⟩
    have hassoc : (inv2 * a * z) * (2 ^ p * 2) = (inv2 * 2) * (a * (z * 2 ^ p)) := by
      calc (inv2 * a * z) * (2 ^ p * 2)
          = (inv2 * (a * z)) * (2 * 2 ^ p) := by rw [Nat.mul_assoc inv2 a z, Nat.mul_comm (2 ^ p) 2]
      _ = inv2 * ((a * z) * (2 * 2 ^ p)) := Nat.mul_assoc _ _ _
      _ = inv2 * (2 * (a * z * 2 ^ p)) := by rw [Nat.mul_left_comm (a * z) 2 (2 ^ p)]
      _ = (inv2 * 2) * (a * (z * 2 ^ p)) := by rw [Nat.mul_assoc inv2 2 _, Nat.mul_assoc a z (2 ^ p)]
    calc
      ((inv2 * a * z) % d * 2 ^ (p + 1)) % d
          = ((inv2 * a * z) * 2 ^ (p + 1)) % d := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((inv2 * 2) * (a * (z * 2 ^ p))) % d := by rw [Nat.pow_succ, hassoc]
      _ = (((inv2 * 2) % d) * ((a * (z * 2 ^ p)) % d)) % d := Nat.mul_mod _ _ d
      _ = ((a * (z * 2 ^ p)) % d) % d := by rw [hinv, Nat.one_mul]
      _ = (a * (z * 2 ^ p)) % d := Nat.mod_mod _ d
      _ = ((a % d) * ((z * 2 ^ p) % d)) % d := Nat.mul_mod a (z * 2 ^ p) d
      _ = ((a % d) * ((c * a ^ q) % d)) % d := by rw [hpq]
      _ = (a * (c * a ^ q)) % d := (Nat.mul_mod a (c * a ^ q) d).symm
      _ = (c * a ^ (q + 1)) % d := by rw [Nat.pow_succ, Nat.mul_left_comm a c (a ^ q), Nat.mul_comm a (a ^ q)]
  exact ⟨hg1, hg2, h1, h2⟩

/-! ## Section 5 — Wavepacket Non-Wrapping Arithmetic Core (Theorem 1) -/

private theorem pow_strict_mono {a : Nat} (ha : 2 ≤ a) : ∀ {r₁ r₂ : Nat},
    r₁ < r₂ → a ^ r₁ < a ^ r₂ := by
  intro r₁ r₂ hlt
  induction r₂ with
  | zero => omega
  | succ r₂ ih =>
    by_cases heq : r₁ = r₂
    · subst heq
      have hpos : 0 < a ^ r₁ := Nat.pow_pos (by omega)
      calc a ^ r₁ = a ^ r₁ * 1 := (Nat.mul_one _).symm
      _ < a ^ r₁ * a := Nat.mul_lt_mul_of_pos_left ha hpos
      _ = a ^ (r₁ + 1) := (Nat.pow_succ a r₁).symm
    · have h1 := ih (by omega)
      have hpos : 0 < a ^ r₂ := Nat.pow_pos (by omega)
      have h2 : a ^ r₂ < a ^ (r₂ + 1) := by
        calc a ^ r₂ = a ^ r₂ * 1 := (Nat.mul_one _).symm
        _ < a ^ r₂ * a := Nat.mul_lt_mul_of_pos_left ha hpos
        _ = a ^ (r₂ + 1) := (Nat.pow_succ a r₂).symm
      exact Nat.lt_trans h1 h2

/-- Under `2^n * a^R < d` (`a ≥ 2`, `n ≥ 1`), wavepacket supports `a^r % d` are strictly ordered
in `[1, d)` and all intermediate frequencies `2^t * a^{r + s}` (`r + n ≤ R`, `t < n`, `s < n`,
covering every path prefix weight including `s = n - 1` at `t = 0`) stay strictly un-wrapped
below `d` with total phase-sum budget `< n * (2^n * a^R)`. -/
theorem wavepacket_distinct_and_small {a n R d : Nat}
    (ha : 2 ≤ a) (hn : 1 ≤ n) (hcap : 2 ^ n * a ^ R < d) :
    (∀ r₁ r₂, r₁ < r₂ → r₂ < R →
      1 ≤ a ^ r₁ % d ∧ a ^ r₁ % d < a ^ r₂ % d ∧ a ^ r₂ % d < d) ∧
    (∀ r t s, r + n ≤ R → t < n → s < n →
      1 ≤ 2 ^ t * a ^ (r + s) ∧
      2 * (2 ^ t * a ^ (r + s)) < d ∧
      2 * n * (2 ^ t * a ^ (r + s)) < n * (2 ^ n * a ^ R)) := by
  constructor
  · intro r₁ r₂ h12 h2R
    have hp1 : 1 ≤ a ^ r₁ := Nat.pow_pos (by omega)
    have h12_pow : a ^ r₁ < a ^ r₂ := pow_strict_mono ha h12
    have h2R_pow : a ^ r₂ < a ^ R := pow_strict_mono ha h2R
    have hpow2 : 1 ≤ 2 ^ n := Nat.pow_pos (by omega)
    have hR_lt_d : a ^ R < d := by
      have : a ^ R ≤ 2 ^ n * a ^ R := Nat.le_mul_of_pos_left (a ^ R) hpow2
      omega
    have hmod1 : a ^ r₁ % d = a ^ r₁ := Nat.mod_eq_of_lt (by omega)
    have hmod2 : a ^ r₂ % d = a ^ r₂ := Nat.mod_eq_of_lt (by omega)
    rw [hmod1, hmod2]
    exact ⟨hp1, h12_pow, by omega⟩
  · intro r t s hrn ht hs
    have hpos2 : 1 ≤ 2 ^ t := Nat.pow_pos (by omega)
    have hposa : 1 ≤ a ^ (r + s) := Nat.pow_pos (by omega)
    have hlow : 1 ≤ 2 ^ t * a ^ (r + s) := Nat.mul_pos hpos2 hposa
    have ht1 : t + 1 ≤ n := by omega
    have h2le : 2 * 2 ^ t ≤ 2 ^ n := by
      rw [Nat.mul_comm 2 (2 ^ t), ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by omega) ht1
    have hrs_lt : r + s < R := by omega
    have halt : a ^ (r + s) < a ^ R := pow_strict_mono ha hrs_lt
    have hmul1 : (2 * 2 ^ t) * a ^ (r + s) < (2 * 2 ^ t) * a ^ R :=
      Nat.mul_lt_mul_of_pos_left halt (Nat.mul_pos (by omega) hpos2)
    have hmul2 : (2 * 2 ^ t) * a ^ R ≤ 2 ^ n * a ^ R := Nat.mul_le_mul_right (a ^ R) h2le
    have hstrict : 2 * (2 ^ t * a ^ (r + s)) < 2 ^ n * a ^ R := by
      rw [← Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le hmul1 hmul2
    have hphase : 2 * n * (2 ^ t * a ^ (r + s)) < n * (2 ^ n * a ^ R) := by
      rw [Nat.mul_comm 2 n, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hstrict hn
    exact ⟨hlow, Nat.lt_trans hstrict hcap, hphase⟩

/-! ## Section 6 — Axiom-Free Kernel `decide` Witnesses & Fixed-Point Uniqueness -/

/-- Exhaustive fixed-point check on `d = 83` + exact fixed-point equations on `1909` and `502829`. -/
theorem witness_h006_fixed_points :
    ((List.range 83).filter (fun x => (3 * x + 1) % 83 == x)).length = 1 ∧
    (3 * 954 + 1) % 1909 = 954 ∧ Nat.Coprime 2 1909 ∧
    (3 * 251414 + 1) % 502829 = 251414 ∧ Nat.Coprime 2 502829 := by
  decide

/-- Unique fixed point theorem applied directly to `d = 1909` (`D3(12, 7)`). -/
theorem witness_h006_fixed_point_1909 {y : Nat} (hy : y < 1909) (hfy : (3 * y + 1) % 1909 = y) :
    y = 954 :=
  (affine_fixed_point_unique (a := 3) (d := 1909) (x := 954) (y := y)
    (by decide) witness_h006_fixed_points.2.2.1 (by decide) hy witness_h006_fixed_points.2.1 hfy).symm

/-- Unique fixed point theorem applied directly to `d = 502829` (prime `D3(21, 13)`). -/
theorem witness_h006_fixed_point_502829 {y : Nat} (hy : y < 502829)
    (hfy : (3 * y + 1) % 502829 = y) : y = 251414 :=
  (affine_fixed_point_unique (a := 3) (d := 502829) (x := 251414) (y := y)
    (by decide) witness_h006_fixed_points.2.2.2.2 (by decide) hy
    witness_h006_fixed_points.2.2.2.1 hfy).symm

/-- Concrete `phase_sum = C_3(rev(w))` checks on `H006` test words (`[]` axioms). -/
theorem witness_h006_phase_sum :
    phaseSumAcc 3 0 [true, false, true, true, false, true] =
      caWord 3 [true, false, true, true, false, true].reverse ∧
    caWord 3 [true, false, true, true] < 3 ^ 4 := by
  decide

/-- At `t = 4`, `3^4 = 81 ≤ 83`, so all 16 length-4 words across every weight `j = 0..4` are
collision-free modulo `83`. -/
theorem witness_h006_collision_free_p83 :
    let w0 := [[false, false, false, false]]
    let w1 := [[true, false, false, false], [false, true, false, false],
               [false, false, true, false], [false, false, false, true]]
    let w2 := [[true, true, false, false], [true, false, true, false], [true, false, false, true],
               [false, true, true, false], [false, true, false, true], [false, false, true, true]]
    let w3 := [[true, true, true, false], [true, true, false, true],
               [true, false, true, true], [false, true, true, true]]
    let w4 := [[true, true, true, true]]
    (w0.map (fun u => caWord 3 u % 83)).eraseDups.length = 1 ∧
    (w1.map (fun u => caWord 3 u % 83)).eraseDups.length = 4 ∧
    (w2.map (fun u => caWord 3 u % 83)).eraseDups.length = 6 ∧
    (w3.map (fun u => caWord 3 u % 83)).eraseDups.length = 4 ∧
    (w4.map (fun u => caWord 3 u % 83)).eraseDups.length = 1 := by
  decide

end CollatzLab.H006
