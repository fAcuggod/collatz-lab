import CollatzLab.Basic

/-!
# CollatzLab.H003Soundness

Pure Lean 4 formalization of H003 Track 1:
1. Strong-induction soundness of coalescence sieving (zero circularity).
2. Contraction (`A < Q`), downward slope-1 (`A = Q, B < 0`), and backtracking exclusion (`B = 0`).
3. Dead-leaf invariance (`3 | y` forbids `U1`).
4. Exact affine inverse invariant `3^b * applyWord w y + D_w = 2^|w| * y`.
5. Necessary-and-sufficient ternary precision `b <= m + r` and exact branch-and-bound pruning.
-/

namespace CollatzLab

/-- Count of `U0` steps in an inverse word. -/
def wordA : List InvStep → Nat
  | [] => 0
  | .u0 :: rest => wordA rest + 1
  | .u1 :: rest => wordA rest

/-- Count of `U1` steps in an inverse word. -/
def wordB : List InvStep → Nat
  | [] => 0
  | .u0 :: rest => wordB rest
  | .u1 :: rest => wordB rest + 1

/-- Left fold computing `(wordB w, wordD w)` cleanly without non-structural recursion. -/
def wordBD (w : List InvStep) : Nat × Nat :=
  w.foldl
    (fun (b, d) s =>
      match s with
      | .u0 => (b, 2 * d)
      | .u1 => (b + 1, 2 * d + 3 ^ b))
    (0, 0)

/-- Recursive numerator offset `D_w` satisfying `D_ε = 0`, `D_{w0} = 2 D_w`, `D_{w1} = 2 D_w + 3^{b(w)}`. -/
def wordD (w : List InvStep) : Nat :=
  (wordBD w).2

@[simp] theorem wordA_nil : wordA [] = 0 := rfl
@[simp] theorem wordB_nil : wordB [] = 0 := rfl
@[simp] theorem wordD_nil : wordD [] = 0 := rfl

theorem wordA_append_singleton (p : List InvStep) (s : InvStep) :
    wordA (p ++ [s]) = wordA p + (match s with | .u0 => 1 | .u1 => 0) := by
  induction p with
  | nil => cases s <;> rfl
  | cons x xs ih =>
    cases x <;> simp [wordA, ih] <;> omega

theorem wordB_append_singleton (p : List InvStep) (s : InvStep) :
    wordB (p ++ [s]) = wordB p + (match s with | .u0 => 0 | .u1 => 1) := by
  induction p with
  | nil => cases s <;> rfl
  | cons x xs ih =>
    cases x <;> simp [wordB, ih] <;> omega

theorem wordA_add_wordB (w : List InvStep) : wordA w + wordB w = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [wordA, wordB] <;> omega

theorem wordBD_fst_eq_wordB (w : List InvStep) : (wordBD w).1 = wordB w := by
  induction w using list_reverseRecOn with
  | nil => rfl
  | append_singleton p s ih =>
    cases s <;> simp [wordBD, List.foldl_append, wordB_append_singleton] at * <;> omega

theorem wordD_append_u0 (p : List InvStep) :
    wordD (p ++ [.u0]) = 2 * wordD p := by
  simp [wordD, wordBD, List.foldl_append]

theorem wordD_append_u1 (p : List InvStep) :
    wordD (p ++ [.u1]) = 2 * wordD p + 3 ^ wordB p := by
  simp only [wordD, wordBD, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [← wordBD_fst_eq_wordB p]
  rfl

/-- Strong-induction soundness theorem for H003 coalescence sieves (`[PROVEN]`). -/
theorem strong_induction_sieve (thr : Nat)
    (hBase : ∀ n, 1 ≤ n → n ≤ thr → ReachesOne n)
    (hStep : ∀ n, thr < n →
      ReachesOne n ∨ ∃ n' j L, 1 ≤ n' ∧ n' < n ∧ T_iter j n = T_iter L n') :
    ∀ n, 1 ≤ n → ReachesOne n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hle : n ≤ thr
    · exact hBase n hn hle
    · have hgt : thr < n := Nat.lt_of_not_ge hle
      rcases hStep n hgt with hDirect | ⟨n', j, L, hn'1, hn'lt, hCoal⟩
      · exact hDirect
      · exact reachesOne_of_coalescence hCoal (ih n' hn'lt hn'1)

/-- Strict contraction `A < Q` gives `(A * n + B) / Q < n` above `cutoff = max 0 (B / (Q - A))`. -/
theorem contraction_cutoff_lt (A B Q n : Int)
    (hA : 0 ≤ A) (hAQ : A < Q) (hDiv : Q ∣ A * n + B)
    (hGt : (if B ≤ 0 then 0 else B / (Q - A)) < n) :
    (A * n + B) / Q < n := by
  have hQpos : 0 < Q := Int.lt_of_le_of_lt hA hAQ
  have hQApos : 0 < Q - A := Int.sub_pos.mpr hAQ
  have hB_lt : B < (Q - A) * n := by
    by_cases hB : B ≤ 0
    · simp [hB] at hGt
      have hpos : 0 < (Q - A) * n := Int.mul_pos hQApos hGt
      exact Int.lt_of_le_of_lt hB hpos
    · simp [hB] at hGt
      have hle : B / (Q - A) + 1 ≤ n := hGt
      have hmul : (Q - A) * (B / (Q - A) + 1) ≤ (Q - A) * n :=
        Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hQApos)
      have hmod : B % (Q - A) < Q - A := Int.emod_lt_of_pos B hQApos
      have heq : (Q - A) * (B / (Q - A)) + B % (Q - A) = B := Int.mul_ediv_add_emod B (Q - A)
      have hBstrict : B < (Q - A) * (B / (Q - A) + 1) := by
        rw [Int.mul_add, Int.mul_one]
        omega
      exact Int.lt_of_lt_of_le hBstrict hmul
  have hNumLt : A * n + B < Q * n := by
    rw [Int.sub_mul] at hB_lt
    omega
  have hCancel : Q * ((A * n + B) / Q) = A * n + B := Int.mul_ediv_cancel' hDiv
  have hQMulLt : Q * ((A * n + B) / Q) < Q * n := by
    rw [hCancel]
    exact hNumLt
  exact Int.lt_of_mul_lt_mul_left hQMulLt (Int.le_of_lt hQpos)

/-- Downward slope-1 translation (`A = Q` and `B < 0`) strictly decreases every integer (`cutoff = 0`). -/
theorem slope1_translation_lt (B Q n : Int)
    (hQ : 0 < Q) (hB : B < 0) (hDiv : Q ∣ Q * n + B) :
    (Q * n + B) / Q < n := by
  have hCancel : Q * ((Q * n + B) / Q) = Q * n + B := Int.mul_ediv_cancel' hDiv
  have hLt : Q * ((Q * n + B) / Q) < Q * n := by omega
  exact Int.lt_of_mul_lt_mul_left hLt (Int.le_of_lt hQ)

/-- Trivial backtracking (`A = Q, B = 0`) yields `n' = n` and never strictly decreases. -/
theorem backtracking_not_lt (Q n : Int) (hQ : 0 < Q) : ¬ ((Q * n + 0) / Q < n) := by
  have hQne : Q ≠ 0 := Int.ne_of_gt hQ
  simp [Int.mul_ediv_cancel_left n hQne]

/-- Multiples of `3` are closed under doubling `U0` and forbid `U1` forever (dead-leaf invariant). -/
theorem dead_leaf_no_u1 {w : List InvStep} {y : Nat}
    (h3 : y % 3 = 0) (hu1 : InvStep.u1 ∈ w) : ¬ ValidWord w y := by
  induction w generalizing y with
  | nil => simp at hu1
  | cons s rest ih =>
    intro hv
    simp only [ValidWord] at hv
    rcases hv with ⟨hStep, hRest⟩
    cases s with
    | u0 =>
      simp only [List.mem_cons] at hu1
      rcases hu1 with hEq | hIn
      · cases hEq
      · have h3_next : applyStep .u0 y % 3 = 0 := by
          dsimp [applyStep, U0]
          omega
        exact ih h3_next hIn hRest
    | u1 =>
      simp only [ValidStep] at hStep
      omega

/-- Exact inverse affine identity `3^b * applyWord w y + D_w = 2^|w| * y`. -/
theorem applyWord_affine {w : List InvStep} {y : Nat} (hv : ValidWord w y) :
    3 ^ wordB w * applyWord w y + wordD w = 2 ^ w.length * y := by
  induction w using list_reverseRecOn generalizing y with
  | nil =>
    rw [applyWord_nil, wordB_nil, wordD_nil, List.length_nil]
    simp
  | append_singleton p s ih =>
    rw [ValidWord_append_singleton] at hv
    have ihp := ih hv.1
    rw [applyWord_append_singleton, wordB_append_singleton, List.length_append, List.length_singleton]
    cases s with
    | u0 =>
      rw [wordD_append_u0]
      dsimp [applyStep, U0]
      rw [Nat.add_zero, Nat.pow_succ]
      have hAssoc : 3 ^ wordB p * (2 * applyWord p y) = 2 * (3 ^ wordB p * applyWord p y) :=
        Nat.mul_left_comm (3 ^ wordB p) 2 (applyWord p y)
      rw [hAssoc, ← Nat.mul_add, ihp]
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ p.length)]
    | u1 =>
      rw [wordD_append_u1]
      have hs : applyWord p y % 3 = 2 := hv.2
      dsimp [applyStep, U1]
      have h3 : 3 * ((2 * applyWord p y - 1) / 3) = 2 * applyWord p y - 1 := by omega
      have h2pos : 1 ≤ 2 * applyWord p y := by omega
      rw [Nat.pow_succ 3 (wordB p), Nat.pow_succ 2 p.length]
      have h1 : 3 ^ wordB p * (2 * applyWord p y - 1) + 3 ^ wordB p =
                3 ^ wordB p * (2 * applyWord p y) := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h2pos]
      calc
        3 ^ wordB p * 3 * ((2 * applyWord p y - 1) / 3) + (2 * wordD p + 3 ^ wordB p)
            = 3 ^ wordB p * (3 * ((2 * applyWord p y - 1) / 3)) + 3 ^ wordB p + 2 * wordD p := by
              rw [Nat.mul_assoc]; omega
        _ = 3 ^ wordB p * (2 * applyWord p y - 1) + 3 ^ wordB p + 2 * wordD p := by rw [h3]
        _ = 3 ^ wordB p * (2 * applyWord p y) + 2 * wordD p := by
              have hEq := congrArg (· + 2 * wordD p) h1
              exact hEq
        _ = 2 * (3 ^ wordB p * applyWord p y + wordD p) := by
              rw [Nat.mul_add, Nat.mul_left_comm 2 (3 ^ wordB p)]
        _ = 2 * (2 ^ p.length * y) := by rw [ihp]
        _ = 2 ^ p.length * 2 * y := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ p.length)]

private theorem three_pow_dvd_two_mul {b x : Nat} (h : 3 ^ b ∣ 2 * x) : 3 ^ b ∣ x := by
  induction b generalizing x with
  | zero => simp
  | succ b ih =>
    have h3 : 3 ∣ 2 * x := Nat.dvd_trans ⟨3 ^ b, by rw [Nat.pow_succ, Nat.mul_comm]⟩ h
    have hx3 : x % 3 = 0 := by
      have : (2 * x) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3
      omega
    obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero hx3
    have hmul : 3 * 3 ^ b ∣ 3 * (2 * y) := by
      have h1 : 3 ^ (b + 1) = 3 * 3 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : 2 * x = 3 * (2 * y) := by rw [hy]; omega
      rwa [← h1, ← h2]
    have hsub : 3 ^ b ∣ 2 * y := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hmul
    have hyb : 3 ^ b ∣ y := ih hsub
    rw [hy, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_dvd_mul_left 3 hyb

private theorem three_pow_dvd_two_pow_mul {e b x : Nat} (h : 3 ^ b ∣ 2 ^ e * x) :
    3 ^ b ∣ x := by
  induction e generalizing x with
  | zero => simpa using h
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc] at h
    exact ih (three_pow_dvd_two_mul h)

private theorem three_pow_strictMono {a b : Nat} (h : a < b) : 3 ^ a < 3 ^ b :=
  Nat.pow_lt_pow_right (by decide : 1 < 3) h

private theorem three_pow_dvd_iff_le (b c : Nat) : 3 ^ b ∣ 3 ^ c ↔ b ≤ c := by
  constructor
  · intro h
    exact Decidable.byContradiction fun hnot => by
      have hcb : c < b := Nat.lt_of_not_ge hnot
      have hlt : 3 ^ c < 3 ^ b := three_pow_strictMono hcb
      have hle : 3 ^ b ≤ 3 ^ c := Nat.le_of_dvd (Nat.pow_pos (by decide : 0 < 3)) h
      omega
  · intro h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd, Nat.pow_add]
    exact ⟨3 ^ d, rfl⟩

/-- Necessary and sufficient ternary precision: `3^b ∣ 2^e * 3^(m+r) ↔ b ≤ m + r`. -/
theorem ternary_precision_iff (e m r b : Nat) :
    3 ^ b ∣ 2 ^ e * 3 ^ (m + r) ↔ b ≤ m + r := by
  constructor
  · intro h
    exact (three_pow_dvd_iff_le b (m + r)).mp (three_pow_dvd_two_pow_mul h)
  · intro h
    have hd : 3 ^ b ∣ 3 ^ (m + r) := (three_pow_dvd_iff_le b (m + r)).mpr h
    exact Nat.dvd_trans hd ⟨2 ^ e, Nat.mul_comm _ _⟩

/-- Exact integer branch-and-bound pruning condition `2^(a+m+r) ≤ 2^j * 3^r`. -/
theorem branch_and_bound_necessary (a b j m r : Nat)
    (hb : b ≤ m + r) (hSlope : 2 ^ (a + b) * 3 ^ m ≤ 2 ^ j * 3 ^ b) :
    2 ^ (a + m + r) ≤ 2 ^ j * 3 ^ r := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hb
  have h23 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide : 2 ≤ 3) d
  have hMul : 2 ^ (a + b) * 3 ^ m * 2 ^ d ≤ 2 ^ j * 3 ^ b * 3 ^ d :=
    Nat.mul_le_mul hSlope h23
  have hL : 2 ^ (a + m + r) * 3 ^ m = 2 ^ (a + b) * 3 ^ m * 2 ^ d := by
    have hexp : a + m + r = a + b + d := by omega
    rw [hexp, Nat.pow_add, Nat.mul_right_comm]
  have hR : 2 ^ j * 3 ^ r * 3 ^ m = 2 ^ j * 3 ^ b * 3 ^ d := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add]
    have hexp : r + m = b + d := by omega
    rw [hexp]
  rw [← hL, ← hR] at hMul
  exact Nat.le_of_mul_le_mul_right hMul (Nat.pow_pos (by decide : 0 < 3))

/-! ### Congruence Invariance & End-to-End Certificate Soundness (`[PROVEN]`) -/

/-- Forward Terras affine pair `(m, C)` along `j` steps from `x`:
`2^j * T_iter j x = 3^m * x + C`. -/
def terrasForward : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | j + 1, x =>
    let (m, c) := terrasForward j x
    if T_iter j x % 2 = 0 then (m, c) else (m + 1, 3 * c + 2 ^ j)

/-- Exact forward affine identity `2^j * T_iter j x = 3^(terrasForward j x).1 * x + (terrasForward j x).2`. -/
theorem T_iter_forward_affine (j x : Nat) :
    2 ^ j * T_iter j x = 3 ^ (terrasForward j x).1 * x + (terrasForward j x).2 := by
  induction j with
  | zero => simp [terrasForward]
  | succ j ih =>
    simp only [terrasForward, T_iter_succ]
    by_cases hEven : T_iter j x % 2 = 0
    · simp only [hEven, ↓reduceIte]
      have hT : T (T_iter j x) = T_iter j x / 2 := by unfold T; simp [hEven]
      rw [hT, Nat.pow_succ]
      have h2 : 2 * (T_iter j x / 2) = T_iter j x := by omega
      calc
        2 ^ j * 2 * (T_iter j x / 2) = 2 ^ j * (2 * (T_iter j x / 2)) := by rw [Nat.mul_assoc]
        _ = 2 ^ j * T_iter j x := by rw [h2]
        _ = 3 ^ (terrasForward j x).1 * x + (terrasForward j x).2 := ih
    · simp only [hEven, ↓reduceIte]
      have hT : T (T_iter j x) = (3 * T_iter j x + 1) / 2 := by unfold T; simp [hEven]
      rw [hT, Nat.pow_succ 2 j, Nat.pow_succ 3]
      have hOdd : 2 * ((3 * T_iter j x + 1) / 2) = 3 * T_iter j x + 1 := by omega
      calc
        2 ^ j * 2 * ((3 * T_iter j x + 1) / 2)
            = 2 ^ j * (2 * ((3 * T_iter j x + 1) / 2)) := by rw [Nat.mul_assoc]
        _ = 2 ^ j * (3 * T_iter j x + 1) := by rw [hOdd]
        _ = 3 * (2 ^ j * T_iter j x) + 2 ^ j := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
        _ = 3 * (3 ^ (terrasForward j x).1 * x + (terrasForward j x).2) + 2 ^ j := by rw [ih]
        _ = 3 ^ (terrasForward j x).1 * 3 * x + (3 * (terrasForward j x).2 + 2 ^ j) := by
            have h3assoc : 3 * (3 ^ (terrasForward j x).1 * x) =
                3 ^ (terrasForward j x).1 * 3 * x := by
              rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ (terrasForward j x).1)]
            omega

private theorem two_mul_add_div_two (K r : Nat) : (2 * K + r) / 2 = K + r / 2 := by
  omega

private theorem two_mul_add_sub_one_div_three {K R : Nat} (hR : 1 ≤ R) :
    (2 * (3 * K + R) - 1) / 3 = 2 * K + (2 * R - 1) / 3 := by
  omega

private theorem mod_pow2_mod_two (d x : Nat) : x % 2 = (x % 2 ^ (d + 1)) % 2 := by
  have hdiv : 2 ∣ 2 ^ (d + 1) := by
    rw [Nat.pow_succ]
    exact ⟨2 ^ d, Nat.mul_comm _ _⟩
  exact (Nat.mod_mod_of_dvd x hdiv).symm

private theorem split_pow2_succ (d x : Nat) :
    x = 2 * (2 ^ d * (x / 2 ^ (d + 1))) + x % 2 ^ (d + 1) := by
  have hMod : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
  have hqx := (Nat.div_add_mod x (2 ^ (d + 1))).symm
  calc
    x = 2 ^ (d + 1) * (x / 2 ^ (d + 1)) + x % 2 ^ (d + 1) := hqx
    _ = 2 * (2 ^ d * (x / 2 ^ (d + 1))) + x % 2 ^ (d + 1) := by rw [hMod, Nat.mul_assoc]

private theorem T_mod_pow2 {d x y : Nat} (h : x % 2 ^ (d + 1) = y % 2 ^ (d + 1)) :
    T x % 2 ^ d = T y % 2 ^ d := by
  have h2x := mod_pow2_mod_two d x
  have h2y := mod_pow2_mod_two d y
  have hpar : x % 2 = y % 2 := by rw [h2x, h2y, h]
  unfold T
  by_cases hx : x % 2 = 0
  · have hy : y % 2 = 0 := by omega
    simp only [hx, ↓reduceIte, hy]
    have hxDiv : x / 2 = 2 ^ d * (x / 2 ^ (d + 1)) + (x % 2 ^ (d + 1)) / 2 := by
      have hMx := split_pow2_succ d x
      have hc := congrArg (· / 2) hMx
      rw [two_mul_add_div_two] at hc
      exact hc
    have hyDiv : y / 2 = 2 ^ d * (y / 2 ^ (d + 1)) + (y % 2 ^ (d + 1)) / 2 := by
      have hMy := split_pow2_succ d y
      have hc := congrArg (· / 2) hMy
      rw [two_mul_add_div_two] at hc
      exact hc
    rw [hxDiv, hyDiv, h, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add,
        Nat.add_mod, Nat.mul_mod_right, Nat.zero_add]
  · have hy : y % 2 ≠ 0 := by omega
    simp only [hx, ↓reduceIte, hy]
    have hxDiv : (3 * x + 1) / 2 =
        2 ^ d * (3 * (x / 2 ^ (d + 1))) + (3 * (x % 2 ^ (d + 1)) + 1) / 2 := by
      have hMx := split_pow2_succ d x
      have h3x1 : 3 * x + 1 =
          2 * (2 ^ d * (3 * (x / 2 ^ (d + 1)))) + (3 * (x % 2 ^ (d + 1)) + 1) := by
        have hm : 3 * (2 * (2 ^ d * (x / 2 ^ (d + 1)))) =
            2 * (2 ^ d * (3 * (x / 2 ^ (d + 1)))) := by
          rw [Nat.mul_left_comm 3 2, Nat.mul_left_comm 3 (2 ^ d)]
        omega
      have hc := congrArg (· / 2) h3x1
      rw [two_mul_add_div_two] at hc
      exact hc
    have hyDiv : (3 * y + 1) / 2 =
        2 ^ d * (3 * (y / 2 ^ (d + 1))) + (3 * (y % 2 ^ (d + 1)) + 1) / 2 := by
      have hMy := split_pow2_succ d y
      have h3y1 : 3 * y + 1 =
          2 * (2 ^ d * (3 * (y / 2 ^ (d + 1)))) + (3 * (y % 2 ^ (d + 1)) + 1) := by
        have hm : 3 * (2 * (2 ^ d * (y / 2 ^ (d + 1)))) =
            2 * (2 ^ d * (3 * (y / 2 ^ (d + 1)))) := by
          rw [Nat.mul_left_comm 3 2, Nat.mul_left_comm 3 (2 ^ d)]
        omega
      have hc := congrArg (· / 2) h3y1
      rw [two_mul_add_div_two] at hc
      exact hc
    rw [hxDiv, hyDiv, h, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add,
        Nat.add_mod, Nat.mul_mod_right, Nat.zero_add]

/-- Residue-class invariance of `T_iter j`: `x % 2^(j + d) = y % 2^(j + d)` implies
`T_iter j x % 2^d = T_iter j y % 2^d`. -/
theorem T_iter_mod_pow2 (j d x y : Nat) (h : x % 2 ^ (j + d) = y % 2 ^ (j + d)) :
    T_iter j x % 2 ^ d = T_iter j y % 2 ^ d := by
  induction j generalizing d with
  | zero => simpa using h
  | succ j ih =>
    simp only [T_iter_succ]
    apply T_mod_pow2
    have hSub : x % 2 ^ (j + (d + 1)) = y % 2 ^ (j + (d + 1)) := by
      have heq : j + (d + 1) = j + 1 + d := by omega
      simpa [heq] using h
    exact ih (d + 1) hSub

/-- Forward affine signature `(m, C)` depends only on `x % 2^j`. -/
theorem terrasForward_mod_pow2 (j x y : Nat) (h : x % 2 ^ j = y % 2 ^ j) :
    terrasForward j x = terrasForward j y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hSub : x % 2 ^ j = y % 2 ^ j := by
      have hMod : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
      have hxMod := Nat.mod_mod_of_dvd x ⟨2, hMod⟩
      have hyMod := Nat.mod_mod_of_dvd y ⟨2, hMod⟩
      rw [← hxMod, h, hyMod]
    have hIH := ih hSub
    have hStepMod : T_iter j x % 2 ^ 1 = T_iter j y % 2 ^ 1 := T_iter_mod_pow2 j 1 x y h
    have hPar : (T_iter j x % 2 = 0) ↔ (T_iter j y % 2 = 0) := by
      simp only [Nat.pow_one] at hStepMod
      omega
    simp only [terrasForward, hIH]
    by_cases hp : T_iter j x % 2 = 0
    · have hp' : T_iter j y % 2 = 0 := hPar.mp hp
      simp [hp, hp']
    · have hp' : T_iter j y % 2 ≠ 0 := fun hc => hp (hPar.mpr hc)
      simp [hp, hp']

private theorem dvd_mod_pow3_congr {a b x y : Nat} (hle : a ≤ b)
    (h : x % 3 ^ b = y % 3 ^ b) : x % 3 ^ a = y % 3 ^ a := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hDiv : 3 ^ a ∣ 3 ^ b := by rw [hd, Nat.pow_add]; exact ⟨3 ^ d, rfl⟩
  rw [← Nat.mod_mod_of_dvd x hDiv, h, Nat.mod_mod_of_dvd y hDiv]

private theorem split_pow3_succ (b x : Nat) :
    x = 3 * (3 ^ b * (x / 3 ^ (b + 1))) + x % 3 ^ (b + 1) := by
  have hMod : 3 ^ (b + 1) = 3 * 3 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
  have hqx := (Nat.div_add_mod x (3 ^ (b + 1))).symm
  calc
    x = 3 ^ (b + 1) * (x / 3 ^ (b + 1)) + x % 3 ^ (b + 1) := hqx
    _ = 3 * (3 ^ b * (x / 3 ^ (b + 1))) + x % 3 ^ (b + 1) := by rw [hMod, Nat.mul_assoc]

private theorem U1_congr_pow3 {b x y : Nat}
    (hmod : x % 3 ^ (b + 1) = y % 3 ^ (b + 1)) (hx : x % 3 = 2) :
    y % 3 = 2 ∧ U1 x % 3 ^ b = U1 y % 3 ^ b := by
  have h3x : x % 3 = (x % 3 ^ (b + 1)) % 3 := by
    have hdiv : 3 ∣ 3 ^ (b + 1) := by rw [Nat.pow_succ]; exact ⟨3 ^ b, Nat.mul_comm _ _⟩
    exact (Nat.mod_mod_of_dvd x hdiv).symm
  have h3y : y % 3 = (y % 3 ^ (b + 1)) % 3 := by
    have hdiv : 3 ∣ 3 ^ (b + 1) := by rw [Nat.pow_succ]; exact ⟨3 ^ b, Nat.mul_comm _ _⟩
    exact (Nat.mod_mod_of_dvd y hdiv).symm
  have hy : y % 3 = 2 := by omega
  refine ⟨hy, ?_⟩
  have hrx : 1 ≤ x % 3 ^ (b + 1) := by omega
  have hry : 1 ≤ y % 3 ^ (b + 1) := by omega
  have hxDiv : U1 x = 3 ^ b * (2 * (x / 3 ^ (b + 1))) + (2 * (x % 3 ^ (b + 1)) - 1) / 3 := by
    unfold U1
    have hc := congrArg (fun z => (2 * z - 1) / 3) (split_pow3_succ b x)
    rw [two_mul_add_sub_one_div_three hrx, Nat.mul_left_comm 2 (3 ^ b)] at hc
    exact hc
  have hyDiv : U1 y = 3 ^ b * (2 * (y / 3 ^ (b + 1))) + (2 * (y % 3 ^ (b + 1)) - 1) / 3 := by
    unfold U1
    have hc := congrArg (fun z => (2 * z - 1) / 3) (split_pow3_succ b y)
    rw [two_mul_add_sub_one_div_three hry, Nat.mul_left_comm 2 (3 ^ b)] at hc
    exact hc
  rw [hxDiv, hyDiv, hmod, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add,
      Nat.add_mod, Nat.mul_mod_right, Nat.zero_add]

/-- Ternary residue invariance of backward words (`ValidWord w y` depends only on `y mod 3^(wordB w)`). -/
theorem ValidWord_congr_pow3 (w : List InvStep) {y₁ y₂ : Nat}
    (h : y₁ % 3 ^ wordB w = y₂ % 3 ^ wordB w) :
    ValidWord w y₁ ↔ ValidWord w y₂ := by
  induction w generalizing y₁ y₂ with
  | nil => simp [ValidWord]
  | cons s rest ih =>
    cases s with
    | u0 =>
      simp only [wordB] at h
      simp only [ValidWord, ValidStep, applyStep, U0, true_and]
      have hNext : (2 * y₁) % 3 ^ wordB rest = (2 * y₂) % 3 ^ wordB rest := by
        rw [Nat.mul_mod, h, ← Nat.mul_mod]
      exact ih hNext
    | u1 =>
      simp only [wordB] at h
      simp only [ValidWord, ValidStep, applyStep]
      constructor
      · intro ⟨hy1, hRest⟩
        obtain ⟨hy2, hU1⟩ := U1_congr_pow3 h hy1
        exact ⟨hy2, (ih hU1).mp hRest⟩
      · intro ⟨hy2, hRest⟩
        obtain ⟨hy1, hU1⟩ := U1_congr_pow3 h.symm hy2
        exact ⟨hy1, (ih hU1.symm).mpr hRest⟩

private theorem int_bridge_of_nat_eq {q a c d n n' : Nat} (h : q * n' + d = a * n + c) :
    (q : Int) * (n' : Int) = (a : Int) * (n : Int) + ((c : Int) - (d : Int)) := by
  have h1 : ((q * n' + d : Nat) : Int) = ((a * n + c : Nat) : Int) := congrArg Int.ofNat h
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at h1
  omega

/-- End-to-end affine bridge + coalescence identity composing `T_iter_forward_affine`,
`applyWord_affine`, `applyWord_pos`, and `T_iter_applyWord` (`[PROVEN]`). -/
theorem backward_coalescence_step {j m C n : Nat} {w : List InvStep}
    (hn : 1 ≤ n)
    (hFwd : 2 ^ j * T_iter j n = 3 ^ m * n + C)
    (hValid : ValidWord w (T_iter j n)) :
    let y := T_iter j n
    let n' := applyWord w y
    let Q : Int := (2 ^ j * 3 ^ wordB w : Nat)
    let A : Int := (2 ^ w.length * 3 ^ m : Nat)
    let B : Int := ((2 ^ w.length * C : Nat) : Int) - ((2 ^ j * wordD w : Nat) : Int)
    1 ≤ n' ∧
    T_iter j n = T_iter w.length n' ∧
    Q * (n' : Int) = A * (n : Int) + B ∧
    Q ∣ A * (n : Int) + B ∧
    (n' : Int) = (A * (n : Int) + B) / Q := by
  intro y n' Q A B
  have hyPos : 1 ≤ y := T_iter_pos j hn
  have hn'Pos : 1 ≤ n' := applyWord_pos hyPos hValid
  have hCoal : T_iter j n = T_iter w.length n' := (T_iter_applyWord hValid).symm
  have hBwd : 3 ^ wordB w * n' + wordD w = 2 ^ w.length * y := applyWord_affine hValid
  have hEqNat : (2 ^ j * 3 ^ wordB w) * n' + 2 ^ j * wordD w =
                (2 ^ w.length * 3 ^ m) * n + 2 ^ w.length * C := by
    calc
      (2 ^ j * 3 ^ wordB w) * n' + 2 ^ j * wordD w
          = 2 ^ j * (3 ^ wordB w * n' + wordD w) := by
              rw [Nat.mul_add, Nat.mul_assoc]
      _ = 2 ^ j * (2 ^ w.length * y) := by rw [hBwd]
      _ = 2 ^ w.length * (2 ^ j * y) := Nat.mul_left_comm (2 ^ j) (2 ^ w.length) y
      _ = 2 ^ w.length * (3 ^ m * n + C) := by rw [hFwd]
      _ = (2 ^ w.length * 3 ^ m) * n + 2 ^ w.length * C := by
              rw [Nat.mul_add, Nat.mul_assoc]
  have hQpos : (0 : Int) < Q := by
    dsimp [Q]
    exact Int.natCast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have hBridge : Q * (n' : Int) = A * (n : Int) + B := int_bridge_of_nat_eq hEqNat
  have hDiv : Q ∣ A * (n : Int) + B := ⟨(n' : Int), hBridge.symm⟩
  have hQuot : (n' : Int) = (A * (n : Int) + B) / Q := by
    rw [← hBridge, Int.mul_ediv_cancel_left (n' : Int) (Int.ne_of_gt hQpos)]
  exact ⟨hn'Pos, hCoal, hBridge, hDiv, hQuot⟩

/-- Composed contraction certificate lemma (`A < Q`, `n > cutoff`) yielding `1 ≤ n' < n`
and `T_iter j n = T_iter w.length n'` ready for `strong_induction_sieve`. -/
theorem contraction_certificate_sound {j m C n : Nat} {w : List InvStep}
    (hn : 1 ≤ n)
    (hFwd : 2 ^ j * T_iter j n = 3 ^ m * n + C)
    (hValid : ValidWord w (T_iter j n))
    (hAQ : (2 ^ w.length * 3 ^ m : Nat) < 2 ^ j * 3 ^ wordB w)
    (hGt : (let B : Int := ((2 ^ w.length * C : Nat) : Int) - ((2 ^ j * wordD w : Nat) : Int)
            let Q : Int := (2 ^ j * 3 ^ wordB w : Nat)
            let A : Int := (2 ^ w.length * 3 ^ m : Nat)
            if B ≤ 0 then 0 else B / (Q - A)) < (n : Int)) :
    let n' := applyWord w (T_iter j n)
    1 ≤ n' ∧ n' < n ∧ T_iter j n = T_iter w.length n' := by
  rcases backward_coalescence_step hn hFwd hValid with ⟨hn'Pos, hCoal, _, hDiv, hQuot⟩
  have hA0 : (0 : Int) ≤ ((2 ^ w.length * 3 ^ m : Nat) : Int) := Int.natCast_nonneg _
  have hAQInt : ((2 ^ w.length * 3 ^ m : Nat) : Int) < ((2 ^ j * 3 ^ wordB w : Nat) : Int) :=
    Int.ofNat_lt.mpr hAQ
  have hLtInt := contraction_cutoff_lt _ _ _ (n : Int) hA0 hAQInt hDiv hGt
  rw [← hQuot] at hLtInt
  exact ⟨hn'Pos, Int.ofNat_lt.mp hLtInt, hCoal⟩

/-- Composed downward slope-1 certificate lemma (`A = Q`, `B < 0`) yielding `1 ≤ n' < n`
(positivity guaranteed by `applyWord_pos`, descent by `slope1_translation_lt`). -/
theorem slope1_certificate_sound {j m C n : Nat} {w : List InvStep}
    (hn : 1 ≤ n)
    (hFwd : 2 ^ j * T_iter j n = 3 ^ m * n + C)
    (hValid : ValidWord w (T_iter j n))
    (hEq : 2 ^ w.length * 3 ^ m = 2 ^ j * 3 ^ wordB w)
    (hBneg : ((2 ^ w.length * C : Nat) : Int) < ((2 ^ j * wordD w : Nat) : Int)) :
    let n' := applyWord w (T_iter j n)
    1 ≤ n' ∧ n' < n ∧ T_iter j n = T_iter w.length n' := by
  rcases backward_coalescence_step hn hFwd hValid with ⟨hn'Pos, hCoal, _, hDiv, hQuot⟩
  have hQpos : (0 : Int) < ((2 ^ j * 3 ^ wordB w : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have hAeqQ : ((2 ^ w.length * 3 ^ m : Nat) : Int) = ((2 ^ j * 3 ^ wordB w : Nat) : Int) := by
    exact congrArg Int.ofNat hEq
  rw [hAeqQ] at hDiv hQuot
  have hB : (((2 ^ w.length * C : Nat) : Int) - ((2 ^ j * wordD w : Nat) : Int)) < 0 := by omega
  have hLtInt := slope1_translation_lt _ _ (n : Int) hQpos hB hDiv
  rw [← hQuot] at hLtInt
  exact ⟨hn'Pos, Int.ofNat_lt.mp hLtInt, hCoal⟩

/-- Top-level end-to-end soundness of an `H003` modular sieve certificate table:
any table validating contraction or downward slope-1 rules above `thr` closes `ReachesOne n`
for every `n ≥ 1` (`[PROVEN]`). -/
theorem certificate_sieve_soundness (thr : Nat)
    (hBase : ∀ n, 1 ≤ n → n ≤ thr → ReachesOne n)
    (hRules : ∀ n, thr < n →
      ReachesOne n ∨
      ∃ j w, ValidWord w (T_iter j n) ∧
        let (m, C) := terrasForward j n
        (2 ^ w.length * 3 ^ m < 2 ^ j * 3 ^ wordB w ∧
          (let B : Int := ((2 ^ w.length * C : Nat) : Int) - ((2 ^ j * wordD w : Nat) : Int)
           let Q : Int := (2 ^ j * 3 ^ wordB w : Nat)
           let A : Int := (2 ^ w.length * 3 ^ m : Nat)
           (if B ≤ 0 then 0 else B / (Q - A)) < (n : Int))) ∨
        (2 ^ w.length * 3 ^ m = 2 ^ j * 3 ^ wordB w ∧
          ((2 ^ w.length * C : Nat) : Int) < ((2 ^ j * wordD w : Nat) : Int))) :
    ∀ n, 1 ≤ n → ReachesOne n := by
  apply strong_induction_sieve thr hBase
  intro n hgt
  rcases hRules n hgt with hDir | ⟨j, w, hValid, hCond⟩
  · exact Or.inl hDir
  · have hn : 1 ≤ n := by omega
    have hFwd : 2 ^ j * T_iter j n = 3 ^ (terrasForward j n).1 * n + (terrasForward j n).2 :=
      T_iter_forward_affine j n
    rcases hCond with ⟨hAQ, hGt⟩ | ⟨hEq, hBneg⟩
    · rcases contraction_certificate_sound hn hFwd hValid hAQ hGt with ⟨hn'1, hn'lt, hCoal⟩
      exact Or.inr ⟨applyWord w (T_iter j n), j, w.length, hn'1, hn'lt, hCoal⟩
    · rcases slope1_certificate_sound hn hFwd hValid hEq hBneg with ⟨hn'1, hn'lt, hCoal⟩
      exact Or.inr ⟨applyWord w (T_iter j n), j, w.length, hn'1, hn'lt, hCoal⟩

end CollatzLab
