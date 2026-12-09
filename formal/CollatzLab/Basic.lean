/-!
# CollatzLab.Basic

Pure Lean 4 (`Init` only, zero external dependencies) definitions of the accelerated
Terras map `T`, inverse steps `U0` and `U1`, backward inverse words, and the
short-orbit `{1, 2}` coalescence closure lemma.
-/

namespace CollatzLab

/-- Accelerated Terras map `T(n)`. -/
def T (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `k`-fold iteration of `T`. -/
def T_iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (T_iter k n)

@[simp]
theorem T_iter_zero (n : Nat) : T_iter 0 n = n := rfl

@[simp]
theorem T_iter_succ (k n : Nat) : T_iter (k + 1) n = T (T_iter k n) := rfl

theorem T_iter_one_step (n : Nat) : T_iter 1 n = T n := rfl

theorem T_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ T n := by
  unfold T
  split <;> omega

theorem T_iter_pos (k : Nat) {n : Nat} (hn : 1 ≤ n) : 1 ≤ T_iter k n := by
  induction k with
  | zero => exact hn
  | succ k ih => exact T_pos ih

theorem T_iter_add (a b n : Nat) : T_iter (a + b) n = T_iter a (T_iter b n) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, T_iter_succ, ih, T_iter_succ]

/-- Convergence predicate under Terras iteration. -/
def ReachesOne (n : Nat) : Prop :=
  ∃ s : Nat, T_iter s n = 1

@[simp]
theorem T_one : T 1 = 2 := by decide

@[simp]
theorem T_two : T 2 = 1 := by decide

theorem T_iter_one_mem (k : Nat) : T_iter k 1 = 1 ∨ T_iter k 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [T_iter_succ]
    rcases ih with h | h <;> simp [h]

/-- If `T^j(n) = T^L(m)` and `m` reaches `1`, then `n` also reaches `1`
(covering both `L ≤ s` and `s < L` via the closed `{1, 2}` orbit of `1`). -/
theorem reachesOne_of_coalescence {n m j L : Nat}
    (hEq : T_iter j n = T_iter L m) (hm : ReachesOne m) : ReachesOne n := by
  rcases hm with ⟨s, hs⟩
  by_cases hLs : L ≤ s
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hLs
    refine ⟨d + j, ?_⟩
    rw [T_iter_add, hEq, ← T_iter_add, Nat.add_comm d L, ← hd, hs]
  · have hsL : s ≤ L := Nat.le_of_not_ge hLs
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsL
    have hOrbit : T_iter L m = 1 ∨ T_iter L m = 2 := by
      rw [hd, Nat.add_comm, T_iter_add, hs]
      exact T_iter_one_mem d
    rcases hOrbit with h1 | h2
    · exact ⟨j, by rw [hEq, h1]⟩
    · refine ⟨1 + j, ?_⟩
      rw [T_iter_add, hEq, h2]
      simp [T_iter]

/-- Even inverse Terras step `U0(y) = 2 * y`. -/
def U0 (y : Nat) : Nat := 2 * y

/-- Odd inverse Terras step `U1(y) = (2 * y - 1) / 3` (valid iff `y % 3 = 2`). -/
def U1 (y : Nat) : Nat := (2 * y - 1) / 3

theorem T_U0 (y : Nat) : T (U0 y) = y := by
  unfold T U0
  split <;> omega

theorem U0_pos {y : Nat} (hy : 1 ≤ y) : 1 ≤ U0 y := by
  unfold U0
  omega

theorem T_U1 {y : Nat} (h : y % 3 = 2) : T (U1 y) = y := by
  unfold T U1
  split <;> omega

theorem U1_pos_lt {y : Nat} (h : y % 3 = 2) : 1 ≤ U1 y ∧ U1 y < y := by
  unfold U1
  omega

/-- Single inverse step symbol: `u0` (even) or `u1` (odd). -/
inductive InvStep : Type
  | u0 : InvStep
  | u1 : InvStep
  deriving DecidableEq, Repr

/-- Apply a single inverse step. -/
def applyStep : InvStep → Nat → Nat
  | .u0, y => U0 y
  | .u1, y => U1 y

/-- Validity guard for a single inverse step on `y`. -/
def ValidStep : InvStep → Nat → Prop
  | .u0, _ => True
  | .u1, y => y % 3 = 2

theorem T_applyStep {s : InvStep} {y : Nat} (hv : ValidStep s y) :
    T (applyStep s y) = y := by
  cases s with
  | u0 => exact T_U0 y
  | u1 => exact T_U1 hv

theorem applyStep_pos {s : InvStep} {y : Nat} (hy : 1 ≤ y) (hv : ValidStep s y) :
    1 ≤ applyStep s y := by
  cases s with
  | u0 => exact U0_pos hy
  | u1 => exact (U1_pos_lt hv).1

/-- Valid backward word starting from `y` (`head` applied first). -/
def ValidWord : List InvStep → Nat → Prop
  | [], _ => True
  | s :: rest, y => ValidStep s y ∧ ValidWord rest (applyStep s y)

/-- Evaluate backward word starting from `y` (`head` applied first). -/
def applyWord : List InvStep → Nat → Nat
  | [], y => y
  | s :: rest, y => applyWord rest (applyStep s y)

@[simp]
theorem ValidWord_nil (y : Nat) : ValidWord [] y := trivial

@[simp]
theorem applyWord_nil (y : Nat) : applyWord [] y = y := rfl

theorem ValidWord_append_singleton (p : List InvStep) (s : InvStep) (y : Nat) :
    ValidWord (p ++ [s]) y ↔ ValidWord p y ∧ ValidStep s (applyWord p y) := by
  induction p generalizing y with
  | nil => simp [ValidWord, applyWord]
  | cons a rest ih => simp [ValidWord, applyWord, ih, and_assoc]

theorem applyWord_append_singleton (p : List InvStep) (s : InvStep) (y : Nat) :
    applyWord (p ++ [s]) y = applyStep s (applyWord p y) := by
  induction p generalizing y with
  | nil => rfl
  | cons a rest ih => simp [applyWord, ih]

theorem T_iter_applyWord {w : List InvStep} {y : Nat} (hv : ValidWord w y) :
    T_iter w.length (applyWord w y) = y := by
  induction w generalizing y with
  | nil => rfl
  | cons s rest ih =>
    simp only [ValidWord, applyWord, List.length_cons] at hv ⊢
    rw [T_iter_succ]
    rw [ih hv.2]
    exact T_applyStep hv.1

theorem applyWord_pos {w : List InvStep} {y : Nat} (hy : 1 ≤ y) (hv : ValidWord w y) :
    1 ≤ applyWord w y := by
  induction w generalizing y with
  | nil => exact hy
  | cons s rest ih =>
    simp only [ValidWord, applyWord] at hv ⊢
    exact ih (applyStep_pos hy hv.1) hv.2

/-- Self-contained snoc induction principle for lists (pure `Init`, zero extra imports). -/
theorem list_reverseRecOn {α : Type} {motive : List α → Prop} (l : List α)
    (nil : motive [])
    (append_singleton : ∀ (p : List α) (a : α), motive p → motive (p ++ [a])) :
    motive l := by
  have hrev : ∀ (r : List α), motive r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons a rest ih =>
      simpa [List.reverse_cons] using append_singleton rest.reverse a ih
  simpa [List.reverse_reverse] using hrev l.reverse

end CollatzLab
