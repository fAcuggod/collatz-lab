import CollatzLab.H003Soundness

/-!
# CollatzLab.H003Plateau

Pure Lean 4 proof of the `pre(r)` Plateau Theorem:
- `aMaxPre r` equals the largest `a` with `2^(a + r) < 3^r`.
- `aMaxPre (r + 1)` advances by `0` or `1`.
- When `aMaxPre r = aMaxPre (r - 1)` (`2 ≤ r`), zero minimal contracting words of weight `r` exist.
- When `aMaxPre r = aMaxPre (r - 1) + 1`, every minimal contracting word of weight `r` pins `wordA w = aMaxPre r`.
- Concrete kernel-verified witnesses (`decide` / `rfl`, zero `native_decide`) for `pre(1)`, `pre(2)`,
  `B(6)`, `D(4, 4)` dead-leaf rescue (`1275 ↦ 1007`), and plateau checks up to `r = 20`.
-/

namespace CollatzLab

private theorem three_pow_lt_two_pow_two_mul {r : Nat} (hr : 1 ≤ r) : 3 ^ r < 2 ^ (2 * r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; decide
    · have ih' := ih (Nat.pos_of_ne_zero hr0)
      have hmul : 3 ^ r * 3 < 2 ^ (2 * r) * 4 := by omega
      have hL : 3 ^ (r + 1) = 3 ^ r * 3 := by rw [Nat.pow_succ]
      have hR : 2 ^ (2 * (r + 1)) = 2 ^ (2 * r) * 4 := by
        rw [Nat.mul_add, Nat.pow_add]
      omega

private theorem two_pow_lt_three_pow_bound {r a : Nat} (hr : 1 ≤ r) (h : 2 ^ (a + r) < 3 ^ r) :
    a < r := by
  have h4 : 3 ^ r < 2 ^ (2 * r) := three_pow_lt_two_pow_two_mul hr
  have hpow : 2 ^ (a + r) < 2 ^ (2 * r) := Nat.lt_trans h h4
  have hexp : a + r < 2 * r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-- Auxiliary search for `aMaxPre` up to fuel `f`. -/
def aMaxPreAux (r fuel a : Nat) : Nat :=
  match fuel with
  | 0 => a
  | f + 1 =>
    if 2 ^ (a + 1 + r) < 3 ^ r then aMaxPreAux r f (a + 1) else a

/-- Exact `a_max(r) = max { a >= 0 : 2^(a + r) < 3^r }` (returns 0 for r = 0). -/
def aMaxPre (r : Nat) : Nat :=
  if r = 0 then 0 else aMaxPreAux r r 0

private theorem aMaxPreAux_spec (r fuel a : Nat)
    (hbase : 2 ^ (a + r) < 3 ^ r) :
    a ≤ aMaxPreAux r fuel a ∧
    2 ^ (aMaxPreAux r fuel a + r) < 3 ^ r ∧
    (∀ k, k ≤ a + fuel → 2 ^ (k + r) < 3 ^ r → k ≤ aMaxPreAux r fuel a) := by
  induction fuel generalizing a with
  | zero =>
    refine ⟨Nat.le_refl a, hbase, fun k hk _ => hk⟩
  | succ f ih =>
    unfold aMaxPreAux
    split
    · next hnext =>
      rcases ih (a + 1) hnext with ⟨hge, hpow, hmax⟩
      refine ⟨Nat.le_trans (Nat.le_succ a) hge, hpow, ?_⟩
      intro k hk hkp
      exact hmax k (by omega) hkp
    · next hstop =>
      refine ⟨Nat.le_refl a, hbase, ?_⟩
      intro k hk hkp
      exact Decidable.byContradiction fun hnot => by
        have hge1 : a + 1 ≤ k := Nat.lt_of_not_ge hnot
        have hpow_le : 2 ^ (a + 1 + r) ≤ 2 ^ (k + r) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega

/-- Exact equivalence `2^(a + r) < 3^r ↔ a ≤ aMaxPre r` for `r ≥ 1`. -/
theorem aMaxPre_spec {r : Nat} (hr : 1 ≤ r) (a : Nat) :
    2 ^ (a + r) < 3 ^ r ↔ a ≤ aMaxPre r := by
  have hrne : r ≠ 0 := by omega
  have hbase : 2 ^ (0 + r) < 3 ^ r := by
    simpa using Nat.pow_lt_pow_left (by decide : 2 < 3) hrne
  rcases aMaxPreAux_spec r r 0 hbase with ⟨_, hpow_max, hmax⟩
  unfold aMaxPre
  simp only [hrne, ↓reduceIte]
  constructor
  · intro h
    have har : a < r := two_pow_lt_three_pow_bound hr h
    exact hmax a (by omega) h
  · intro hle
    have hpow_le : 2 ^ (a + r) ≤ 2 ^ (aMaxPreAux r r 0 + r) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact Nat.lt_of_le_of_lt hpow_le hpow_max

/-- Consecutive thresholds `aMaxPre (r + 1)` differ from `aMaxPre r` by `0` or `1`. -/
theorem aMaxPre_step {r : Nat} (hr : 1 ≤ r) :
    aMaxPre (r + 1) = aMaxPre r ∨ aMaxPre (r + 1) = aMaxPre r + 1 := by
  have hr1 : 1 ≤ r + 1 := by omega
  have ha : 2 ^ (aMaxPre r + r) < 3 ^ r := (aMaxPre_spec hr (aMaxPre r)).mpr (Nat.le_refl _)
  have ha_ge : aMaxPre r ≤ aMaxPre (r + 1) := by
    apply (aMaxPre_spec hr1 (aMaxPre r)).mp
    have hmul : 2 ^ (aMaxPre r + r) * 2 < 3 ^ r * 3 := by omega
    have hL : 2 ^ (aMaxPre r + (r + 1)) = 2 ^ (aMaxPre r + r) * 2 := by
      rw [← Nat.add_assoc, Nat.pow_succ]
    have hR : 3 ^ (r + 1) = 3 ^ r * 3 := Nat.pow_succ 3 r
    omega
  have hstop : ¬ (2 ^ (aMaxPre r + 1 + r) < 3 ^ r) := by
    intro h
    have hle := (aMaxPre_spec hr (aMaxPre r + 1)).mp h
    omega
  have ha_le : aMaxPre (r + 1) ≤ aMaxPre r + 1 :=
    Decidable.byContradiction fun hnot => by
      have hge2 : aMaxPre r + 2 ≤ aMaxPre (r + 1) := by omega
      have hlt2 : 2 ^ (aMaxPre r + 2 + (r + 1)) < 3 ^ (r + 1) := by
        have := (aMaxPre_spec hr1 (aMaxPre (r + 1))).mpr (Nat.le_refl _)
        have hmono : 2 ^ (aMaxPre r + 2 + (r + 1)) ≤ 2 ^ (aMaxPre (r + 1) + (r + 1)) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hL : 2 ^ (aMaxPre r + 2 + (r + 1)) = 2 ^ (aMaxPre r + 1 + r) * 4 := by
        have : aMaxPre r + 2 + (r + 1) = (aMaxPre r + 1 + r) + 2 := by omega
        rw [this, Nat.pow_add]
      have hR : 3 ^ (r + 1) = 3 ^ r * 3 := Nat.pow_succ 3 r
      omega
  omega

/-- Pure `j = 0` contraction condition for an inverse word `w`. -/
def ContractsPre (w : List InvStep) : Prop :=
  1 ≤ wordB w ∧ 2 ^ w.length < 3 ^ wordB w

/-- Prefix relation on lists (`p` is a prefix of `w`). -/
def IsPrefix (p w : List InvStep) : Prop :=
  ∃ suf, p ++ suf = w

/-- Minimal contracting `j = 0` inverse word (no proper prefix already contracts). -/
def MinimalContractPre (w : List InvStep) : Prop :=
  ContractsPre w ∧ ∀ p, IsPrefix p w → p.length < w.length → ¬ ContractsPre p

/-- Every minimal `j = 0` contracting word ends in `U1`. -/
theorem minimal_ends_in_u1 {w : List InvStep} (hm : MinimalContractPre w) :
    ∃ p, w = p ++ [.u1] := by
  rcases hm with ⟨⟨hb, hpow⟩, hmin⟩
  cases w using list_reverseRecOn with
  | nil => simp at hb
  | append_singleton p s =>
    cases s with
    | u0 =>
      exfalso
      apply hmin p ⟨[.u0], rfl⟩ (by simp)
      refine ⟨?_, ?_⟩
      · simpa [wordB_append_singleton] using hb
      · rw [List.length_append, List.length_singleton, Nat.pow_succ] at hpow
        have hbp : wordB (p ++ [.u0]) = wordB p := by simp [wordB_append_singleton]
        rw [hbp] at hpow
        omega
    | u1 => exact ⟨p, rfl⟩

private theorem minimal_prefix_bounds {r : Nat} (hr : 2 ≤ r) {w : List InvStep}
    (hb : wordB w = r) (hm : MinimalContractPre w) :
    aMaxPre (r - 1) < wordA w ∧ wordA w ≤ aMaxPre r := by
  obtain ⟨p, rfl⟩ := minimal_ends_in_u1 hm
  have hr_pos : 1 ≤ r := by omega
  have hr1_pos : 1 ≤ r - 1 := by omega
  have hbp : wordB p = r - 1 := by
    rw [wordB_append_singleton] at hb
    dsimp at hb
    omega
  have hap : wordA (p ++ [InvStep.u1]) = wordA p := by
    rw [wordA_append_singleton]
    rfl
  have hLenW : (p ++ [InvStep.u1]).length = wordA p + r := by
    rw [← wordA_add_wordB (p ++ [InvStep.u1]), hap, hb]
  have hLenP : p.length = wordA p + (r - 1) := by
    rw [← wordA_add_wordB p, hbp]
  rcases hm with ⟨⟨_, hpowW⟩, hmin⟩
  have hUpper : wordA (p ++ [InvStep.u1]) ≤ aMaxPre r := by
    rw [hap]
    apply (aMaxPre_spec hr_pos (wordA p)).mp
    rw [← hLenW, ← hb]
    exact hpowW
  have hNotP : ¬ ContractsPre p := hmin p ⟨[.u1], rfl⟩ (by simp)
  have hLower : aMaxPre (r - 1) < wordA (p ++ [.u1]) := by
    rw [hap]
    exact Decidable.byContradiction fun hnot => by
      have hle : wordA p ≤ aMaxPre (r - 1) := Nat.le_of_not_gt hnot
      have hltP : 2 ^ (wordA p + (r - 1)) < 3 ^ (r - 1) :=
        (aMaxPre_spec hr1_pos (wordA p)).mpr hle
      apply hNotP
      refine ⟨by omega, ?_⟩
      rwa [hLenP, hbp]
  exact ⟨hLower, hUpper⟩

/-- Plateau Theorem (`[PROVEN]`): when `aMaxPre r = aMaxPre (r - 1)`, zero minimal contracting words of weight `r` exist. -/
theorem plateau_no_minimal_word {r : Nat} (hr : 2 ≤ r)
    (hPlat : aMaxPre r = aMaxPre (r - 1)) (w : List InvStep) (hb : wordB w = r) :
    ¬ MinimalContractPre w := by
  intro hm
  rcases minimal_prefix_bounds hr hb hm with ⟨hLower, hUpper⟩
  omega

/-- Active Drop Theorem (`[PROVEN]`): when `aMaxPre r = aMaxPre (r - 1) + 1`, `wordA w` is uniquely pinned to `aMaxPre r`. -/
theorem active_drop_pins_a {r : Nat} (hr : 2 ≤ r)
    (hDrop : aMaxPre r = aMaxPre (r - 1) + 1) {w : List InvStep}
    (hb : wordB w = r) (hm : MinimalContractPre w) :
    wordA w = aMaxPre r := by
  rcases minimal_prefix_bounds hr hb hm with ⟨hLower, hUpper⟩
  omega

/-! ### `S_pre(r)` Residue-Set Plateau Theorem & Contraction Soundness (`[PROVEN]`) -/

theorem ValidWord_of_prefix {p w : List InvStep} {y : Nat}
    (hp : IsPrefix p w) (hv : ValidWord w y) : ValidWord p y := by
  rcases hp with ⟨suf, rfl⟩
  induction p generalizing y with
  | nil => simp [ValidWord]
  | cons s rest ih =>
    simp only [List.cons_append, ValidWord] at hv ⊢
    exact ⟨hv.1, ih hv.2⟩

theorem wordB_le_of_prefix {p w : List InvStep} (hp : IsPrefix p w) : wordB p ≤ wordB w := by
  rcases hp with ⟨suf, rfl⟩
  induction p with
  | nil => simp [wordB]
  | cons s rest ih => cases s <;> simp [wordB] <;> omega

theorem IsPrefix_trans {a b c : List InvStep} (hab : IsPrefix a b) (hbc : IsPrefix b c) :
    IsPrefix a c := by
  rcases hab with ⟨s1, rfl⟩
  rcases hbc with ⟨s2, rfl⟩
  exact ⟨s1 ++ s2, (List.append_assoc a s1 s2).symm⟩

/-- Every contracting inverse word admits a minimal contracting prefix preserving `ValidWord` and `≤ wordB`. -/
theorem exists_minimal_contract_prefix (w : List InvStep) :
    ContractsPre w →
    ∃ p, IsPrefix p w ∧ MinimalContractPre p ∧ wordB p ≤ wordB w := by
  suffices h : ∀ (n : Nat) (w : List InvStep), w.length = n → ContractsPre w →
      ∃ p, IsPrefix p w ∧ MinimalContractPre p ∧ wordB p ≤ wordB w from
    h w.length w rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hlen hc
    by_cases hm : MinimalContractPre w
    · exact ⟨w, ⟨[], List.append_nil w⟩, hm, Nat.le_refl _⟩
    · simp only [MinimalContractPre, hc, true_and] at hm
      have hex : ∃ p, IsPrefix p w ∧ p.length < w.length ∧ ContractsPre p := by
        exact Classical.byContradiction fun hno =>
          hm fun p hp hlt hcp => hno ⟨p, hp, hlt, hcp⟩
      rcases hex with ⟨p, hpw, hplt, hcp⟩
      have hplt' : p.length < n := by omega
      rcases ih p.length hplt' p rfl hcp with ⟨q, hqp, hmq, hbq⟩
      exact ⟨q, IsPrefix_trans hqp hpw, hmq, Nat.le_trans hbq (wordB_le_of_prefix hpw)⟩

/-- Residue-class coverage predicate `S_pre(r)`: `x` admits a valid contracting `j = 0` inverse word of weight `≤ r`. -/
def CoveredByPre (r x : Nat) : Prop :=
  ∃ w : List InvStep, ValidWord w x ∧ wordB w ≤ r ∧ ContractsPre w

/-- Soundness of `S_pre(r)`: every `x ≥ 1` covered by `CoveredByPre r x` strictly contracts below `x`. -/
theorem coveredByPre_contraction {r x : Nat} (hx : 1 ≤ x) (hcov : CoveredByPre r x) :
    ∃ n', 1 ≤ n' ∧ n' < x ∧ (ReachesOne n' → ReachesOne x) := by
  rcases hcov with ⟨w, hv, _, ⟨_, hpow⟩⟩
  refine ⟨applyWord w x, applyWord_pos hx hv, ?_, ?_⟩
  · have hAff : 3 ^ wordB w * applyWord w x + wordD w = 2 ^ w.length * x := applyWord_affine hv
    have hMulLt : 2 ^ w.length * x < 3 ^ wordB w * x :=
      Nat.mul_lt_mul_of_pos_right hpow hx
    have hQ : 3 ^ wordB w * applyWord w x < 3 ^ wordB w * x := by omega
    exact Nat.lt_of_mul_lt_mul_left hQ
  · intro hn'
    have hCoal : T_iter 0 x = T_iter w.length (applyWord w x) := by
      simp [T_iter_applyWord hv]
    exact reachesOne_of_coalescence hCoal hn'

/-- `CoveredByPre r x` is a pure residue-class property mod `3^r` (`[PROVEN]`). -/
theorem coveredByPre_mod_pow3 {r x y : Nat} (hmod : x % 3 ^ r = y % 3 ^ r) :
    CoveredByPre r x ↔ CoveredByPre r y := by
  constructor <;> rintro ⟨w, hv, hbr, hc⟩ <;> refine ⟨w, ?_, hbr, hc⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hbr
    have hDiv : 3 ^ wordB w ∣ 3 ^ r := by rw [hd, Nat.pow_add]; exact ⟨3 ^ d, rfl⟩
    have hm' : x % 3 ^ wordB w = y % 3 ^ wordB w := by
      rw [← Nat.mod_mod_of_dvd x hDiv, hmod, Nat.mod_mod_of_dvd y hDiv]
    exact (ValidWord_congr_pow3 w hm').mp hv
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hbr
    have hDiv : 3 ^ wordB w ∣ 3 ^ r := by rw [hd, Nat.pow_add]; exact ⟨3 ^ d, rfl⟩
    have hm' : x % 3 ^ wordB w = y % 3 ^ wordB w := by
      rw [← Nat.mod_mod_of_dvd x hDiv, hmod, Nat.mod_mod_of_dvd y hDiv]
    exact (ValidWord_congr_pow3 w hm').mpr hv

/-- Residue-set Plateau Theorem (`[PROVEN]`): whenever `aMaxPre r = aMaxPre (r - 1)` (`2 ≤ r`),
no new residue classes are gained: `S_pre(r) = S_pre(r - 1)` everywhere (`CoveredByPre r x ↔ CoveredByPre (r - 1) x`). -/
theorem plateau_residue_set_invariant {r : Nat} (hr : 2 ≤ r)
    (hPlat : aMaxPre r = aMaxPre (r - 1)) (x : Nat) :
    CoveredByPre r x ↔ CoveredByPre (r - 1) x := by
  constructor
  · rintro ⟨w, hv, hbr, hcw⟩
    obtain ⟨p, hpw, hmp, hbp⟩ := exists_minimal_contract_prefix w hcw
    have hvp : ValidWord p x := ValidWord_of_prefix hpw hv
    have hpr : wordB p ≤ r := Nat.le_trans hbp hbr
    have hne : wordB p ≠ r := by
      intro heq
      exact plateau_no_minimal_word hr hPlat p heq hmp
    exact ⟨p, hvp, by omega, hmp.1⟩
  · rintro ⟨w, hv, hbr, hcw⟩
    exact ⟨w, hv, Nat.le_trans hbr (Nat.sub_le r 1), hcw⟩

/-! ### Kernel-Verified Concrete Witnesses (`decide` / `rfl`, zero `native_decide`) -/

/-- `pre(1)` witness: `n = 5 ≡ 2 (mod 3)` merges into `3 < 5` (`T 3 = 5`). -/
theorem witness_pre1_5 : T 3 = 5 ∧ 3 < 5 := by decide

/-- `pre(2)` witness: `n = 13 ≡ 4 (mod 9)` merges into `11 < 13` (`T^3 11 = 13`). -/
theorem witness_pre2_13 : T_iter 3 11 = 13 ∧ 11 < 13 := by decide

/-- `B(6)` free coalescence witnesses (`15, 79 ≡ 15 mod 64`): `3 | 15`, `T^6 15 = T 13`, `T^6 79 = T 67`. -/
theorem witness_B6_15_79 :
    (15 % 3 = 0 ∧ 13 < 15 ∧ T_iter 6 15 = T_iter 1 13) ∧
    (67 < 79 ∧ T_iter 6 79 = T_iter 1 67) := by decide

/-- `D(4, 4)` dead-leaf rescue (`11 mod 16, 60 mod 81`): `3 | 1275`, `T^4 1275 = T^10 1007 = 2153`. -/
theorem witness_D44_dead_leaf_rescue :
    1275 % 3 = 0 ∧ 1007 < 1275 ∧ T_iter 4 1275 = 2153 ∧ T_iter 10 1007 = 2153 := by decide

/-- Kernel-checked `aMaxPre` plateau witnesses up to `r = 20`. -/
theorem witness_plateaus_up_to_20 :
    aMaxPre 3 = aMaxPre 2 ∧
    aMaxPre 5 = aMaxPre 4 ∧
    aMaxPre 8 = aMaxPre 7 ∧
    aMaxPre 10 = aMaxPre 9 ∧
    aMaxPre 13 = aMaxPre 12 ∧
    aMaxPre 15 = aMaxPre 14 ∧
    aMaxPre 17 = aMaxPre 16 ∧
    aMaxPre 20 = aMaxPre 19 := by decide

/-- Kernel-checked `aMaxPre` active-drop witnesses (`+1` increases) up to `r = 20`. -/
theorem witness_active_drops_up_to_20 :
    aMaxPre 2 = aMaxPre 1 + 1 ∧
    aMaxPre 4 = aMaxPre 3 + 1 ∧
    aMaxPre 6 = aMaxPre 5 + 1 ∧
    aMaxPre 7 = aMaxPre 6 + 1 ∧
    aMaxPre 9 = aMaxPre 8 + 1 ∧
    aMaxPre 11 = aMaxPre 10 + 1 ∧
    aMaxPre 12 = aMaxPre 11 + 1 ∧
    aMaxPre 14 = aMaxPre 13 + 1 ∧
    aMaxPre 16 = aMaxPre 15 + 1 ∧
    aMaxPre 18 = aMaxPre 17 + 1 ∧
    aMaxPre 19 = aMaxPre 18 + 1 ∧
    aMaxPre 19 = 11 := by decide

end CollatzLab
