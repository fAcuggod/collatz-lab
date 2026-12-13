import CollatzLab.H007Resonance

/-!
# CollatzLab.H008BallotBridge

Pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`,
zero `Classical.choice`) machine-checked formalization of the algebraic core of Hypothesis `H008`:

1. Loose denominator arithmetic (`loose_denom_bounds`):
   For `k ≥ 4`, `1 ≤ m`, `3 ^ m < 2 ^ (k - 1)`, and `d := 2 ^ k - 3 ^ m`:
   `d` is odd, not divisible by `3`, satisfies `2 ^ (k - 1) < d`, `3 ^ m < d`,
   and `(2 ^ k) % d = (3 ^ m) % d`.
2. Sink-free ballot diamond geometry & phase budget (`ballot_diamond_even_and_small`):
   Under `c ≤ m ≤ k`, `3 ^ m < 2 ^ (k - 1)`, `3 ^ (m + 1) ≤ 2 ^ k`, and `9 * k ≤ 2 * 2 ^ c`,
   every vertex `z = 2 ^ (k - c - t) * 3 ^ w` in the ballot diamond `B_0(k)` satisfies
   `1 ≤ z ≤ 2 ^ (k - c)`, `5 * z < d` (`inSmallNZ 3 d z`, `balLift d z = z`),
   is even with `6 * k * (z / 2) ≤ d` whenever `t < k - c`, and equals `v_* = 3 ^ (m - c)`
   uniquely when `t = k - c`.
3. Unique factorization, bridge disjointness & zero `0`-step shortcuts
   (`ballot_bridge_disjoint_and_no_shortcuts`):
   - Injectivity of `(u, w) ↦ (2 ^ u * 3 ^ w) % d` below `d`.
   - Every bridge vertex `b_j` (`(2 ^ j * b_j) % d = 3 ^ (m - c + j) % d`, `1 ≤ j ≤ c - 1`)
     is disjoint from every `2 ^ u * 3 ^ w < d` and pairwise distinct across `1 ≤ i < j ≤ c - 1`.
   - `step0 inv2 d b_j` (`0 ≤ j < c`, including `b_0 = v_* = 3 ^ (m - c)`) satisfies
     `(2 ^ (j + 1) * step0 inv2 d b_j) % d = 3 ^ (m - c + j) % d` (inversely scaled
     `b_{j+1}` via `(3 * step0 inv2 d b_j) % d = step1 inv2 3 d b_j`) and never lands in
     `B_0(k)` or `{b_0, b_1, ..., b_{c-1}}`.
4. Pure `Nat` Raney cyclic ballot lower bound (`raney_ballot_lower_bound`):
   Whenever `1 ≤ N` and `3 ^ M < 2 ^ N`, every length-`N` weight-`M` binary word has a
   cyclic rotation satisfying the prefix invariant `3 ^ w_pref ≤ 2 ^ len_pref`, yielding
   `natChoose N M ≤ N * ballotCount N M`.
5. Axiom-free `decide` witnesses (`witness_h008_d3367_loose`, `witness_h008_d45853_loose`).
-/

namespace CollatzLab.H008

open CollatzLab.H006 CollatzLab.H007

/-! ## Section 1 — Elementary `Nat` Pow & Mod-3 Helpers + `loose_denom_bounds` -/

private theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (pow_pos_of_pos ha n) ha

private theorem odd_pow3 : ∀ m : Nat, (3 ^ m) % 2 = 1
  | 0 => by decide
  | m + 1 => by
    have ih := odd_pow3 m
    rw [Nat.pow_succ]
    omega

private theorem pow2_mod3_ne_zero : ∀ k : Nat, (2 ^ k) % 3 ≠ 0
  | 0 => by decide
  | k + 1 => by
    have ih := pow2_mod3_ne_zero k
    rw [Nat.pow_succ]
    omega

private theorem pow2_lt_pow3 {j : Nat} (hj : 1 ≤ j) : 2 ^ j < 3 ^ j := by
  induction j with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; decide
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have h1 : 2 ^ n < 3 ^ n := ih hn1
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

private theorem pow_lt_pow_of_lt {a : Nat} (ha : 2 ≤ a) : ∀ {x y : Nat}, x < y → a ^ x < a ^ y := by
  intro x y hxy
  induction y with
  | zero => omega
  | succ n ih =>
    by_cases hxn : x = n
    · subst hxn
      have hpos : 0 < a ^ x := pow_pos_of_pos (by omega) x
      rw [Nat.pow_succ]
      have : a ^ x * 1 < a ^ x * a := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      simpa using this
    · have hxlt : x < n := by omega
      have h1 : a ^ x < a ^ n := ih hxlt
      have h2 : a ^ n < a ^ (n + 1) := by
        have hpos : 0 < a ^ n := pow_pos_of_pos (by omega) n
        rw [Nat.pow_succ]
        have : a ^ n * 1 < a ^ n * a := Nat.mul_lt_mul_of_pos_left (by omega) hpos
        simpa using this
      exact Nat.lt_trans h1 h2

private theorem pow_le_pow_of_le {a : Nat} (ha : 1 ≤ a) {x y : Nat} (hxy : x ≤ y) :
    a ^ x ≤ a ^ y := by
  by_cases ha1 : a = 1
  · subst ha1; simp
  · by_cases heq : x = y
    · subst heq; exact Nat.le_refl _
    · exact Nat.le_of_lt (pow_lt_pow_of_lt (by omega) (by omega))

private theorem pow2_between_impossible {x k : Nat} (h1 : 2 ^ (k - 1) < 2 ^ x) (h2 : 2 ^ x < 2 ^ k) :
    False := by
  have hx1 : k - 1 < x := by
    by_cases hle : x ≤ k - 1
    · have : 2 ^ x ≤ 2 ^ (k - 1) := pow_le_pow_of_le (by omega) hle
      omega
    · omega
  have hx2 : x < k := by
    by_cases hle : k ≤ x
    · have : 2 ^ k ≤ 2 ^ x := pow_le_pow_of_le (by omega) hle
      omega
    · omega
  omega

private theorem k_pos_of_pow_lt {k m : Nat} (hlt : 3 ^ m < 2 ^ (k - 1)) : 1 ≤ k := by
  have h3m_pos : 1 ≤ 3 ^ m := pow_pos_of_pos (by omega) m
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : 2 ^ (0 - 1) = 1 := rfl
    rw [h0] at hlt
    omega
  · omega

private theorem k_ge2_of_pow_lt {k m : Nat} (hlt : 3 ^ m < 2 ^ (k - 1)) : 2 ≤ k := by
  have h3m_pos : 1 ≤ 3 ^ m := pow_pos_of_pos (by omega) m
  by_cases hk1 : k ≤ 1
  · have hk0 : k - 1 = 0 := by omega
    rw [hk0] at hlt
    have h0 : 2 ^ 0 = 1 := rfl
    rw [h0] at hlt
    omega
  · omega

private theorem lt_of_mul_lt_mul_left_c {a b c : Nat} (h : c * a < c * b) : a < b := by
  have hc : 0 < c := by
    by_cases hc0 : c = 0
    · subst hc0
      rw [Nat.zero_mul, Nat.zero_mul] at h
      omega
    · omega
  by_cases hle : b ≤ a
  · have hmul : c * b ≤ c * a := Nat.mul_le_mul_left c hle
    omega
  · omega

private theorem lt_of_mul_lt_mul_right_c {a b c : Nat} (h : a * c < b * c) : a < b := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c] at h
  exact lt_of_mul_lt_mul_left_c h

private theorem pow2_succ_sub {k : Nat} (hk : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  calc
    2 ^ k = 2 ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
    _ = 2 ^ (k - 1) * 2 := Nat.pow_succ _ _
    _ = 2 * 2 ^ (k - 1) := Nat.mul_comm _ _

private theorem pow3_succ_sub {m : Nat} (hm : 1 ≤ m) : 3 ^ m = 3 * 3 ^ (m - 1) := by
  calc
    3 ^ m = 3 ^ ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm]
    _ = 3 ^ (m - 1) * 3 := Nat.pow_succ _ _
    _ = 3 * 3 ^ (m - 1) := Nat.mul_comm _ _

/-- Loose denominator arithmetic bounds for `d = 2 ^ k - 3 ^ m`. -/
theorem loose_denom_bounds {k m : Nat} (hk : 4 ≤ k) (hm : 1 ≤ m)
    (hlt : 3 ^ m < 2 ^ (k - 1)) :
    let d := 2 ^ k - 3 ^ m
    d % 2 = 1 ∧ d % 3 ≠ 0 ∧ 2 ^ (k - 1) < d ∧ 3 ^ m < d ∧ (2 ^ k) % d = (3 ^ m) % d := by
  intro d
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := pow2_succ_sub (by omega)
  have hd_gt_half : 2 ^ (k - 1) < d := by
    change 2 ^ (k - 1) < 2 ^ k - 3 ^ m
    omega
  have h3m_lt_d : 3 ^ m < d := Nat.lt_trans hlt hd_gt_half
  have h3m_lt_2k : 3 ^ m < 2 ^ k := by omega
  have hsum : d + 3 ^ m = 2 ^ k := by
    change (2 ^ k - 3 ^ m) + 3 ^ m = 2 ^ k
    omega
  have hodd3 : (3 ^ m) % 2 = 1 := odd_pow3 m
  have heven2 : (2 ^ k) % 2 = 0 := by
    rw [h2k]
    omega
  have hd_mod2 : d % 2 = 1 := by omega
  have h3m_div3 : (3 ^ m) % 3 = 0 := by
    rw [pow3_succ_sub hm]
    omega
  have h2k_mod3 : (2 ^ k) % 3 ≠ 0 := pow2_mod3_ne_zero k
  have hd_mod3 : d % 3 ≠ 0 := by omega
  have hmod_eq : (2 ^ k) % d = (3 ^ m) % d := by
    rw [← hsum, Nat.add_mod_left]
  exact ⟨hd_mod2, hd_mod3, hd_gt_half, h3m_lt_d, hmod_eq⟩

/-! ## Section 2 — Ballot Diamond Geometry & Phase Budget (`ballot_diamond_even_and_small`) -/

/-- Membership of `(t, w)` in the sink-free ballot diamond `B_0(k)`. -/
def InBallotDiamond (k m c t w : Nat) : Prop :=
  t ≤ k - c ∧ w ≤ m - c ∧ t - w ≤ k - m ∧ 3 ^ w ≤ 2 ^ t

/-- Every vertex `z = 2 ^ (k - c - t) * 3 ^ w` in `B_0(k)` lies in `S(1/5)`, satisfies the
strict `< π/(3k)` phase budget `6 * k * (z / 2) ≤ d` whenever `t < k - c`, and hits the
unique odd vertex `v_* = 3 ^ (m - c)` iff `t = k - c`. -/
theorem ballot_diamond_even_and_small {k m c t w : Nat}
    (hcm : c ≤ m) (hck : c ≤ k) (hmk : m ≤ k)
    (hlt : 3 ^ m < 2 ^ (k - 1))
    (hloose : 3 ^ (m + 1) ≤ 2 ^ k)
    (hcap : 9 * k ≤ 2 * 2 ^ c)
    (hdiam : InBallotDiamond k m c t w) :
    let d := 2 ^ k - 3 ^ m
    let z := 2 ^ (k - c - t) * 3 ^ w
    1 ≤ z ∧ z ≤ 2 ^ (k - c) ∧ 5 * z < d ∧ inSmallNZ 3 d z ∧ balLift d z = z ∧
    (t < k - c → z % 2 = 0 ∧ 6 * k * (z / 2) ≤ d) ∧
    (t = k - c → w = m - c ∧ z = 3 ^ (m - c)) := by
  intro d z
  rcases hdiam with ⟨ht_kc, hw_mc, htw, h3w_2t⟩
  have hk_ge2 : 2 ≤ k := k_ge2_of_pow_lt hlt
  have h2c_ge9 : 9 ≤ 2 ^ c := by omega
  have hc_ge4 : 4 ≤ c := by
    by_cases hc3 : c ≤ 3
    · have : 2 ^ c ≤ 2 ^ 3 := pow_le_pow_of_le (by omega) hc3
      omega
    · omega
  have h2c_ge16 : 16 ≤ 2 ^ c := by
    have : 2 ^ 4 ≤ 2 ^ c := pow_le_pow_of_le (by omega) hc_ge4
    omega
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := pow2_succ_sub (by omega)
  have hd_gt_half : 2 ^ (k - 1) < d := by
    change 2 ^ (k - 1) < 2 ^ k - 3 ^ m
    omega
  have h1_le_z : 1 ≤ z := by
    have h1 : 0 < 2 ^ (k - c - t) := pow_pos_of_pos (by omega) _
    have h2 : 0 < 3 ^ w := pow_pos_of_pos (by omega) _
    exact Nat.mul_pos h1 h2
  have hz_le : z ≤ 2 ^ (k - c) := by
    have hmul : 2 ^ (k - c - t) * 3 ^ w ≤ 2 ^ (k - c - t) * 2 ^ t :=
      Nat.mul_le_mul_left _ h3w_2t
    have hexp : 2 ^ (k - c - t) * 2 ^ t = 2 ^ (k - c) := by
      rw [← Nat.pow_add]
      have hsum : (k - c - t) + t = k - c := by omega
      rw [hsum]
    omega
  have h5z_le_half : 5 * z ≤ 2 ^ (k - 1) := by
    have h2c_pos : 0 < 2 ^ c := pow_pos_of_pos (by omega) c
    have h1 : 5 * z * 2 ^ c ≤ 5 * 2 ^ (k - c) * 2 ^ c :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hz_le)
    have h2 : 5 * 2 ^ (k - c) * 2 ^ c = 10 * 2 ^ (k - 1) := by
      rw [Nat.mul_assoc, ← Nat.pow_add]
      have hsum : (k - c) + c = k := by omega
      rw [hsum, h2k]
      omega
    have h3 : 10 * 2 ^ (k - 1) ≤ 2 ^ c * 2 ^ (k - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : 2 ^ c * (5 * z) ≤ 2 ^ c * 2 ^ (k - 1) := by
      have : 2 ^ c * (5 * z) = 5 * z * 2 ^ c := Nat.mul_comm _ _
      omega
    exact Nat.le_of_mul_le_mul_left h4 h2c_pos
  have h5z_lt_d : 5 * z < d := Nat.lt_of_le_of_lt h5z_le_half hd_gt_half
  have hbal : balLift d z = z := balLift_eq_self (by omega)
  have hsmall : inSmallNZ 3 d z := by
    rw [inSmallNZ, hbal]
    exact ⟨by omega, h5z_lt_d⟩
  have h_even_budget : t < k - c → z % 2 = 0 ∧ 6 * k * (z / 2) ≤ d := by
    intro ht_lt
    have hz_eq : z = 2 * (2 ^ (k - c - t - 1) * 3 ^ w) := by
      change 2 ^ (k - c - t) * 3 ^ w = _
      rw [pow2_succ_sub (by omega), Nat.mul_assoc]
    have hz_mod2 : z % 2 = 0 := by
      rw [hz_eq]
      exact Nat.mul_mod_right 2 _
    have h2_div : 2 * (z / 2) = z := by omega
    have h3d : 2 * 2 ^ k ≤ 3 * d := by
      have h3m_pow : 3 * 3 ^ m = 3 ^ (m + 1) := by
        rw [Nat.pow_succ]
        omega
      have h3m_le : 3 ^ m ≤ 2 ^ k := by omega
      change 2 * 2 ^ k ≤ 3 * (2 ^ k - 3 ^ m)
      omega
    have h2c_pos : 0 < 2 ^ c := pow_pos_of_pos (by omega) c
    have h3_2c_pos : 0 < 3 * 2 ^ c := by omega
    have hstep1 : 3 * 2 ^ c * (6 * k * (z / 2)) = (9 * k) * (2 ^ c * z) := by
      have h6 : 6 * k * (z / 2) = 3 * k * (2 * (z / 2)) := by
        have h32 : (6 : Nat) = 3 * 2 := rfl
        rw [h32]
        ac_rfl
      rw [h6, h2_div]
      have h33 : (3 : Nat) * 3 = 9 := rfl
      calc
        3 * 2 ^ c * (3 * k * z) = (3 * 3) * k * (2 ^ c * z) := by ac_rfl
        _ = (9 * k) * (2 ^ c * z) := by rw [h33]
    have hstep2 : 2 ^ c * z ≤ 2 ^ k := by
      have : 2 ^ c * z ≤ 2 ^ c * 2 ^ (k - c) := Nat.mul_le_mul_left _ hz_le
      rw [← Nat.pow_add] at this
      have hsum : c + (k - c) = k := by omega
      rw [hsum] at this
      exact this
    have hstep3 : (9 * k) * (2 ^ c * z) ≤ (2 * 2 ^ c) * 2 ^ k :=
      Nat.mul_le_mul hcap hstep2
    have hstep4 : (2 * 2 ^ c) * 2 ^ k = 2 ^ c * (2 * 2 ^ k) := by ac_rfl
    have hstep5 : 2 ^ c * (2 * 2 ^ k) ≤ 2 ^ c * (3 * d) :=
      Nat.mul_le_mul_left _ h3d
    have hstep6 : 2 ^ c * (3 * d) = 3 * 2 ^ c * d := by ac_rfl
    have hcomb : 3 * 2 ^ c * (6 * k * (z / 2)) ≤ 3 * 2 ^ c * d := by
      calc
        3 * 2 ^ c * (6 * k * (z / 2)) = (9 * k) * (2 ^ c * z) := hstep1
        _ ≤ (2 * 2 ^ c) * 2 ^ k := hstep3
        _ = 2 ^ c * (2 * 2 ^ k) := hstep4
        _ ≤ 2 ^ c * (3 * d) := hstep5
        _ = 3 * 2 ^ c * d := hstep6
    exact ⟨hz_mod2, Nat.le_of_mul_le_mul_left hcomb h3_2c_pos⟩
  have h_odd_top : t = k - c → w = m - c ∧ z = 3 ^ (m - c) := by
    intro ht_eq
    have hw_le_t : w ≤ t := by
      rw [ht_eq]
      exact Nat.le_trans hw_mc (Nat.sub_le_sub_right hmk c)
    have h1 : t = (t - w) + w := (Nat.sub_add_cancel hw_le_t).symm
    have h2 : k - c ≤ (k - m) + w := by
      rw [← ht_eq, h1]
      exact Nat.add_le_add_right htw w
    have hmc_le_w : m - c ≤ w := by
      have h3 : (k - m) + (m - c) = k - c := by
        have h1' : k - c = (k - m) + (m - c) := by
          have hk_ge_c : c ≤ k := hck
          have hm_ge_c : c ≤ m := hcm
          have hk_ge_m : m ≤ k := hmk
          have hsub1 : (k - m) + m = k := Nat.sub_add_cancel hk_ge_m
          have hsub2 : (m - c) + c = m := Nat.sub_add_cancel hm_ge_c
          have hsub3 : (k - c) + c = k := Nat.sub_add_cancel hk_ge_c
          have : (k - m) + (m - c) + c = (k - c) + c := by
            calc (k - m) + (m - c) + c = (k - m) + ((m - c) + c) := Nat.add_assoc _ _ _
              _ = (k - m) + m := by rw [hsub2]
              _ = k := hsub1
              _ = (k - c) + c := hsub3.symm
          exact (Nat.add_right_cancel this).symm
        exact h1'.symm
      rw [← h3] at h2
      exact Nat.le_of_add_le_add_left h2
    have hw_eq : w = m - c := Nat.le_antisymm hw_mc hmc_le_w
    have hz_eq : z = 3 ^ (m - c) := by
      change 2 ^ (k - c - t) * 3 ^ w = 3 ^ (m - c)
      rw [ht_eq, hw_eq]
      have h0 : k - c - (k - c) = 0 := Nat.sub_self (k - c)
      rw [h0, Nat.pow_zero, Nat.one_mul]
    exact ⟨hw_eq, hz_eq⟩
  exact ⟨h1_le_z, hz_le, h5z_lt_d, hsmall, hbal, h_even_budget, h_odd_top⟩

/-! ## Section 3 — Unique Factorization, Bridge Disjointness & Zero `0`-Step Shortcuts -/

/-- Unique factorization of `2 ^ u * 3 ^ w` below `d`. -/
theorem pow2_mul_pow3_inj {u1 u2 w1 w2 d : Nat}
    (h1 : 2 ^ u1 * 3 ^ w1 < d) (h2 : 2 ^ u2 * 3 ^ w2 < d)
    (heq : (2 ^ u1 * 3 ^ w1) % d = (2 ^ u2 * 3 ^ w2) % d) :
    u1 = u2 ∧ w1 = w2 := by
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
  have hu : u1 = u2 := by
    by_cases hlt1 : u1 < u2
    · have hdiv : 2 ^ u1 * 3 ^ w1 = 2 ^ u1 * (2 ^ (u2 - u1) * 3 ^ w2) := by
        calc
          2 ^ u1 * 3 ^ w1 = 2 ^ u2 * 3 ^ w2 := heq
          _ = 2 ^ (u1 + (u2 - u1)) * 3 ^ w2 := by rw [Nat.add_sub_cancel' (by omega)]
          _ = 2 ^ u1 * (2 ^ (u2 - u1) * 3 ^ w2) := by rw [Nat.pow_add, Nat.mul_assoc]
      have hpos : 0 < 2 ^ u1 := pow_pos_of_pos (by omega) u1
      have hcanc : 3 ^ w1 = 2 ^ (u2 - u1) * 3 ^ w2 := Nat.eq_of_mul_eq_mul_left hpos hdiv
      have hodd : (3 ^ w1) % 2 = 1 := odd_pow3 w1
      have heven : (2 ^ (u2 - u1) * 3 ^ w2) % 2 = 0 := by
        rw [pow2_succ_sub (by omega), Nat.mul_assoc]
        omega
      omega
    · by_cases hlt2 : u2 < u1
      · have hdiv : 2 ^ u2 * (2 ^ (u1 - u2) * 3 ^ w1) = 2 ^ u2 * 3 ^ w2 := by
          calc
            2 ^ u2 * (2 ^ (u1 - u2) * 3 ^ w1) = 2 ^ (u2 + (u1 - u2)) * 3 ^ w1 := by
              rw [← Nat.mul_assoc, ← Nat.pow_add]
            _ = 2 ^ u1 * 3 ^ w1 := by rw [Nat.add_sub_cancel' (by omega)]
            _ = 2 ^ u2 * 3 ^ w2 := heq
        have hpos : 0 < 2 ^ u2 := pow_pos_of_pos (by omega) u2
        have hcanc : 2 ^ (u1 - u2) * 3 ^ w1 = 3 ^ w2 := Nat.eq_of_mul_eq_mul_left hpos hdiv
        have hodd : (3 ^ w2) % 2 = 1 := odd_pow3 w2
        have heven : (2 ^ (u1 - u2) * 3 ^ w1) % 2 = 0 := by
          rw [pow2_succ_sub (by omega), Nat.mul_assoc]
          omega
        omega
      · omega
  subst hu
  have hpos : 0 < 2 ^ u1 := pow_pos_of_pos (by omega) u1
  have hw_eq : 3 ^ w1 = 3 ^ w2 := Nat.eq_of_mul_eq_mul_left hpos heq
  have hw : w1 = w2 := by
    by_cases hlt1 : w1 < w2
    · have : 3 ^ w1 < 3 ^ w2 := pow_lt_pow_of_lt (by omega) hlt1
      omega
    · by_cases hlt2 : w2 < w1
      · have : 3 ^ w2 < 3 ^ w1 := pow_lt_pow_of_lt (by omega) hlt2
        omega
      · omega
  exact ⟨rfl, hw⟩

private def factor3 : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    if (n + 1) % 3 = 0 then
      let p := factor3 ((n + 1) / 3)
      (p.1 + 1, p.2)
    else
      (0, n + 1)
termination_by n => n

private theorem factor3_spec : ∀ n : Nat, 0 < n →
    n = 3 ^ (factor3 n).1 * (factor3 n).2 ∧ (factor3 n).2 % 3 ≠ 0 ∧ 0 < (factor3 n).2
  | 0, h => by omega
  | n + 1, _ => by
    unfold factor3
    split
    · rename_i hdiv
      have hsub_pos : 0 < (n + 1) / 3 := by omega
      have ih := factor3_spec ((n + 1) / 3) hsub_pos
      rcases ih with ⟨heq, hmod, hpos⟩
      have hmul : 3 * ((n + 1) / 3) = n + 1 := by omega
      refine ⟨?_, hmod, hpos⟩
      calc
        n + 1 = 3 * ((n + 1) / 3) := hmul.symm
        _ = 3 * (3 ^ (factor3 ((n + 1) / 3)).1 * (factor3 ((n + 1) / 3)).2) := by rw [← heq]
        _ = 3 ^ ((factor3 ((n + 1) / 3)).1 + 1) * (factor3 ((n + 1) / 3)).2 := by
          rw [Nat.pow_succ]
          ac_rfl
    · rename_i hndiv
      exact ⟨by simp, hndiv, by omega⟩
termination_by n => n

private theorem mul_pow2_mod3_ne_zero {a k : Nat} (ha : a % 3 ≠ 0) : (a * 2 ^ k) % 3 ≠ 0 := by
  have hk : (2 ^ k) % 3 ≠ 0 := pow2_mod3_ne_zero k
  rw [Nat.mul_mod]
  have ha12 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hk12 : (2 ^ k) % 3 = 1 ∨ (2 ^ k) % 3 = 2 := by omega
  rcases ha12 with h | h <;> rcases hk12 with h2 | h2 <;> simp [h, h2]

private theorem pow3_dvd_of_mul_pow2_dvd {k : Nat} : ∀ r a : Nat,
    (a * 2 ^ k) % (3 ^ r) = 0 → a % (3 ^ r) = 0
  | 0, a, _ => Nat.mod_one a
  | r + 1, a, h => by
    have hpow : 3 ^ (r + 1) = 3 ^ r * 3 := Nat.pow_succ 3 r
    have h3r_pos : 0 < 3 ^ r := pow_pos_of_pos (by omega) r
    let q := (a * 2 ^ k) / (3 ^ (r + 1))
    have hdiv_r : (a * 2 ^ k) % (3 ^ r) = 0 := by
      have hadd : a * 2 ^ k = 3 ^ (r + 1) * q := by
        have := (Nat.div_add_mod (a * 2 ^ k) (3 ^ (r + 1))).symm
        rw [h, Nat.add_zero] at this
        exact this
      rw [hpow, Nat.mul_assoc] at hadd
      rw [hadd]
      exact Nat.mul_mod_right _ _
    have ha_r : a % (3 ^ r) = 0 := pow3_dvd_of_mul_pow2_dvd r a hdiv_r
    let a' := a / (3 ^ r)
    have ha_eq : a = 3 ^ r * a' := by
      have hadd := (Nat.div_add_mod a (3 ^ r)).symm
      rw [ha_r, Nat.add_zero] at hadd
      exact hadd
    have hdiv_3 : (a' * 2 ^ k) % 3 = 0 := by
      have hadd : a * 2 ^ k = 3 ^ (r + 1) * q := by
        have := (Nat.div_add_mod (a * 2 ^ k) (3 ^ (r + 1))).symm
        rw [h, Nat.add_zero] at this
        exact this
      rw [ha_eq, hpow] at hadd
      have hrearr : 3 ^ r * (a' * 2 ^ k) = 3 ^ r * (3 * q) := by
        calc
          3 ^ r * (a' * 2 ^ k) = 3 ^ r * a' * 2 ^ k := by ac_rfl
          _ = 3 ^ r * 3 * q := hadd
          _ = 3 ^ r * (3 * q) := by ac_rfl
      have hq' := Nat.eq_of_mul_eq_mul_left h3r_pos hrearr
      rw [hq']
      exact Nat.mul_mod_right _ _
    have ha'_3 : a' % 3 = 0 := by
      by_cases hnz : a' % 3 = 0
      · exact hnz
      · exact absurd hdiv_3 (mul_pow2_mod3_ne_zero hnz)
    have ha_full : a = 3 ^ (r + 1) * (a' / 3) := by
      calc
        a = 3 ^ r * a' := ha_eq
        _ = 3 ^ r * (3 * (a' / 3)) := by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha'_3)]
        _ = 3 ^ (r + 1) * (a' / 3) := by rw [hpow, Nat.mul_assoc]
    rw [ha_full]
    exact Nat.mul_mod_right _ _

/-- Every bridge vertex `b_j` (`1 ≤ j ≤ c - 1`) is disjoint from all `2 ^ u * 3 ^ w < d`. -/
theorem bridge_disjoint_pow2_pow3 {k m c j bj u w : Nat}
    (hcm : c ≤ m) (hlt : 3 ^ m < 2 ^ (k - 1))
    (hj1 : 1 ≤ j) (hjc : j ≤ c - 1)
    (hbj : (2 ^ j * bj) % (2 ^ k - 3 ^ m) = 3 ^ (m - c + j) % (2 ^ k - 3 ^ m))
    (huw : 2 ^ u * 3 ^ w < 2 ^ k - 3 ^ m) :
    bj % (2 ^ k - 3 ^ m) ≠ (2 ^ u * 3 ^ w) % (2 ^ k - 3 ^ m) := by
  intro heq
  let d := 2 ^ k - 3 ^ m
  change bj % d = (2 ^ u * 3 ^ w) % d at heq
  change (2 ^ j * bj) % d = 3 ^ (m - c + j) % d at hbj
  change 2 ^ u * 3 ^ w < d at huw
  have hk_pos : 1 ≤ k := k_pos_of_pow_lt hlt
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := pow2_succ_sub hk_pos
  have hd_gt_half : 2 ^ (k - 1) < d := by
    change 2 ^ (k - 1) < 2 ^ k - 3 ^ m
    omega
  have hc_ge2 : 2 ≤ c := by omega
  have hm_ge2 : 2 ≤ m := by omega
  have hmcj_lt_m : m - c + j < m := by omega
  have h3_mcj_lt_d : 3 ^ (m - c + j) < d :=
    Nat.lt_trans (pow_lt_pow_of_lt (by omega) hmcj_lt_m) (Nat.lt_trans hlt hd_gt_half)
  have h3m_lt_2k : 3 ^ m < 2 ^ k := by omega
  have hsum_d : d + 3 ^ m = 2 ^ k := by
    change (2 ^ k - 3 ^ m) + 3 ^ m = 2 ^ k
    omega
  have hmod_lhs : (2 ^ (u + j) * 3 ^ w) % d = 3 ^ (m - c + j) := by
    calc
      (2 ^ (u + j) * 3 ^ w) % d
          = (2 ^ j * (2 ^ u * 3 ^ w)) % d := by
              rw [Nat.pow_add]
              have : 2 ^ u * 2 ^ j * 3 ^ w = 2 ^ j * (2 ^ u * 3 ^ w) := by ac_rfl
              rw [this]
      _ = ((2 ^ j % d) * ((2 ^ u * 3 ^ w) % d)) % d := Nat.mul_mod _ _ d
      _ = ((2 ^ j % d) * (bj % d)) % d := by rw [heq]
      _ = (2 ^ j * bj) % d := (Nat.mul_mod _ _ d).symm
      _ = 3 ^ (m - c + j) % d := hbj
      _ = 3 ^ (m - c + j) := Nat.mod_eq_of_lt h3_mcj_lt_d
  let q := (2 ^ (u + j) * 3 ^ w) / d
  have hdiv_add : q * d + 3 ^ (m - c + j) = 2 ^ (u + j) * 3 ^ w := by
    have hda := Nat.div_add_mod (2 ^ (u + j) * 3 ^ w) d
    rw [hmod_lhs, Nat.mul_comm d q] at hda
    exact hda
  have hq_lt : q < 2 ^ j := by
    have hmul : q * d + 3 ^ (m - c + j) < 2 ^ j * d := by
      rw [hdiv_add, Nat.pow_add]
      have : 2 ^ u * 2 ^ j * 3 ^ w = 2 ^ j * (2 ^ u * 3 ^ w) := by ac_rfl
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left huw (pow_pos_of_pos (by omega) j)
    have hqd : q * d < 2 ^ j * d := by omega
    exact lt_of_mul_lt_mul_right_c hqd
  have hq_pos : 0 < q := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.zero_mul, Nat.zero_add] at hdiv_add
      have heven : (2 ^ (u + j) * 3 ^ w) % 2 = 0 := by
        rw [pow2_succ_sub (by omega), Nat.mul_assoc]
        omega
      have hodd : (3 ^ (m - c + j)) % 2 = 1 := odd_pow3 _
      rw [hdiv_add] at hodd
      omega
    · exact Nat.pos_of_ne_zero hq0
  let v := (factor3 q).1
  let q0 := (factor3 q).2
  have hf3 := factor3_spec q hq_pos
  have hq_eq : q = 3 ^ v * q0 := hf3.1
  have hq0_mod3 : q0 % 3 ≠ 0 := hf3.2.1
  have hq0_pos : 0 < q0 := hf3.2.2
  have h3v_le_q : 3 ^ v ≤ q := by
    have : 3 ^ v * 1 ≤ 3 ^ v * q0 := Nat.mul_le_mul_left _ hq0_pos
    omega
  have h3v_lt_mcj : 3 ^ v < 3 ^ (m - c + j) := by
    have h1 : 3 ^ v < 2 ^ j := Nat.lt_of_le_of_lt h3v_le_q hq_lt
    have h2 : 2 ^ j < 3 ^ j := pow2_lt_pow3 hj1
    have h3 : 3 ^ j ≤ 3 ^ (m - c + j) := pow_le_pow_of_le (by omega) (by omega)
    omega
  have hv_lt_mcj : v < m - c + j := by
    by_cases hle : m - c + j ≤ v
    · have : 3 ^ (m - c + j) ≤ 3 ^ v := pow_le_pow_of_le (by omega) hle
      omega
    · omega
  let r := m - c + j - v
  have hr_pos : 1 ≤ r := by omega
  have hr_lt_m : r < m := by omega
  have hvr : v + r = m - c + j := by omega
  have hmain : 2 ^ (u + j) * 3 ^ w + q0 * 3 ^ (v + m) = q0 * 3 ^ v * 2 ^ k + 3 ^ (v + r) := by
    have h1 : q * d + q * 3 ^ m = q * 2 ^ k := by
      rw [← Nat.mul_add, hsum_d]
    have h2 : 2 ^ (u + j) * 3 ^ w + q * 3 ^ m = q * 2 ^ k + 3 ^ (m - c + j) := by
      rw [← hdiv_add]
      omega
    rw [hq_eq, ← hvr] at h2
    have h3 : 3 ^ v * q0 * 3 ^ m = q0 * 3 ^ (v + m) := by
      rw [Nat.pow_add]
      ac_rfl
    have h4 : 3 ^ v * q0 * 2 ^ k = q0 * 3 ^ v * 2 ^ k := by ac_rfl
    rw [h3, h4] at h2
    exact h2
  have hw_eq_v : w = v := by
    by_cases hlt_wv : w < v
    · have hw1 : ∃ t, v = w + (t + 1) := ⟨v - w - 1, by omega⟩
      rcases hw1 with ⟨t, ht⟩
      have hdiv3 : 2 ^ (u + j) * 3 ^ w + q0 * (3 ^ w * 3 ^ (t + 1 + m)) =
          q0 * (3 ^ w * 3 ^ (t + 1)) * 2 ^ k + 3 ^ w * 3 ^ (t + 1 + r) := by
        have hv1 : v + m = w + (t + 1 + m) := by omega
        have hv2 : v + r = w + (t + 1 + r) := by omega
        have hmain' := hmain
        rw [hv1, hv2, ht] at hmain'
        simp only [Nat.pow_add] at hmain' ⊢
        calc
          2 ^ u * 2 ^ j * 3 ^ w + q0 * (3 ^ w * (3 ^ t * 3 ^ 1 * 3 ^ m))
              = q0 * (3 ^ w * (3 ^ t * 3 ^ 1)) * 2 ^ k + 3 ^ w * (3 ^ t * 3 ^ 1 * 3 ^ r) := hmain'
          _ = q0 * (3 ^ w * (3 ^ t * 3 ^ 1)) * 2 ^ k + 3 ^ w * (3 ^ t * 3 ^ 1 * 3 ^ r) := rfl
      have hfact : 3 ^ w * (2 ^ (u + j) + q0 * 3 ^ (t + 1 + m)) =
          3 ^ w * (q0 * 3 ^ (t + 1) * 2 ^ k + 3 ^ (t + 1 + r)) := by
        calc
          3 ^ w * (2 ^ (u + j) + q0 * 3 ^ (t + 1 + m))
              = 2 ^ (u + j) * 3 ^ w + q0 * (3 ^ w * 3 ^ (t + 1 + m)) := by
                rw [Nat.mul_add]; ac_rfl
          _ = q0 * (3 ^ w * 3 ^ (t + 1)) * 2 ^ k + 3 ^ w * 3 ^ (t + 1 + r) := hdiv3
          _ = 3 ^ w * (q0 * 3 ^ (t + 1) * 2 ^ k + 3 ^ (t + 1 + r)) := by
                rw [Nat.mul_add]; ac_rfl
      have hcanc := Nat.eq_of_mul_eq_mul_left (pow_pos_of_pos (by omega) w) hfact
      have hmod1 : (3 ^ (t + 1 + m)) % 3 = 0 := by rw [pow3_succ_sub (by omega)]; omega
      have hmod2 : (3 ^ (t + 1)) % 3 = 0 := by rw [Nat.pow_succ]; omega
      have hmod3 : (3 ^ (t + 1 + r)) % 3 = 0 := by rw [pow3_succ_sub (by omega)]; omega
      have h2_div3 : (2 ^ (u + j)) % 3 = 0 := by
        have h1 : (q0 * 3 ^ (t + 1 + m)) % 3 = 0 := by rw [Nat.mul_mod, hmod1]; simp
        have h2 : (q0 * 3 ^ (t + 1) * 2 ^ k) % 3 = 0 := by
          rw [Nat.mul_mod, Nat.mul_mod q0, hmod2]; simp
        omega
      exact absurd h2_div3 (pow2_mod3_ne_zero _)
    · by_cases hlt_vw : v < w
      · have hv1 : ∃ t, w = v + (t + 1) := ⟨w - v - 1, by omega⟩
        rcases hv1 with ⟨t, ht⟩
        rw [ht] at hmain
        have hfact : 3 ^ v * (2 ^ (u + j) * 3 ^ (t + 1) + q0 * 3 ^ m) =
            3 ^ v * (q0 * 2 ^ k + 3 ^ r) := by
          calc
            3 ^ v * (2 ^ (u + j) * 3 ^ (t + 1) + q0 * 3 ^ m)
                = 2 ^ (u + j) * 3 ^ (v + (t + 1)) + q0 * 3 ^ (v + m) := by
                  rw [Nat.mul_add]; simp only [Nat.pow_add]; ac_rfl
            _ = q0 * 3 ^ v * 2 ^ k + 3 ^ (v + r) := hmain
            _ = 3 ^ v * (q0 * 2 ^ k + 3 ^ r) := by
                  rw [Nat.mul_add, Nat.pow_add]; ac_rfl
        have hcanc := Nat.eq_of_mul_eq_mul_left (pow_pos_of_pos (by omega) v) hfact
        have hmod1 : (3 ^ (t + 1)) % 3 = 0 := by rw [Nat.pow_succ]; omega
        have hmod2 : (3 ^ m) % 3 = 0 := by
          have hm1 : m = (m - 1) + 1 := by omega
          rw [hm1, Nat.pow_succ]; omega
        have hmod3 : (3 ^ r) % 3 = 0 := by
          have hr1 : r = (r - 1) + 1 := by omega
          rw [hr1, Nat.pow_succ]; omega
        have hLHS_mod3 : (2 ^ (u + j) * 3 ^ (t + 1) + q0 * 3 ^ m) % 3 = 0 := by
          rw [Nat.add_mod, Nat.mul_mod, hmod1, Nat.mul_mod q0, hmod2]
          simp
        have hq02k_mod3 : (q0 * 2 ^ k) % 3 ≠ 0 := mul_pow2_mod3_ne_zero hq0_mod3
        have hRHS_mod3 : (q0 * 2 ^ k + 3 ^ r) % 3 ≠ 0 := by omega
        rw [hcanc] at hLHS_mod3
        exact absurd hLHS_mod3 hRHS_mod3
      · omega
  have hmain_w : 2 ^ (u + j) * 3 ^ w + q0 * 3 ^ (w + m) = q0 * 3 ^ w * 2 ^ k + 3 ^ (w + r) := by
    rw [← hw_eq_v] at hmain
    exact hmain
  have hcanc_v : 2 ^ (u + j) + q0 * 3 ^ m = q0 * 2 ^ k + 3 ^ r := by
    have hfact : 3 ^ w * (2 ^ (u + j) + q0 * 3 ^ m) = 3 ^ w * (q0 * 2 ^ k + 3 ^ r) := by
      have hmain_w' := hmain_w
      rw [Nat.pow_add 3 w m, Nat.pow_add 3 w r] at hmain_w'
      calc
        3 ^ w * (2 ^ (u + j) + q0 * 3 ^ m)
            = 2 ^ (u + j) * 3 ^ w + q0 * (3 ^ w * 3 ^ m) := by
              rw [Nat.mul_add]; ac_rfl
        _ = q0 * 3 ^ w * 2 ^ k + 3 ^ w * 3 ^ r := hmain_w'
        _ = 3 ^ w * (q0 * 2 ^ k + 3 ^ r) := by
              rw [Nat.mul_add]; ac_rfl
    exact Nat.eq_of_mul_eq_mul_left (pow_pos_of_pos (by omega) w) hfact
  have h2uj_eq : 2 ^ (u + j) = q0 * d + 3 ^ r := by
    have : q0 * d + q0 * 3 ^ m = q0 * 2 ^ k := by rw [← Nat.mul_add, hsum_d]
    omega
  have hk_le_uj : k ≤ u + j := by
    have hgt : 2 ^ (k - 1) < 2 ^ (u + j) := by
      have h1 : 1 * d ≤ q0 * d := Nat.mul_le_mul_right d hq0_pos
      have h3r_pos : 0 < 3 ^ r := pow_pos_of_pos (by omega) r
      omega
    by_cases hlt_uj : u + j < k
    · have : 2 ^ (u + j) ≤ 2 ^ (k - 1) := pow_le_pow_of_le (by omega) (by omega)
      omega
    · omega
  let s := u + j - k
  have huj_eq : u + j = s + k := by omega
  have h2s_le_q0 : 2 ^ s ≤ q0 := by
    have hd_lt_2k : d < 2 ^ k := by
      have h3m_pos : 0 < 3 ^ m := pow_pos_of_pos (by omega) m
      omega
    have h3r_lt_half : 3 ^ r < 2 ^ (k - 1) := by
      have : 3 ^ r ≤ 3 ^ m := pow_le_pow_of_le (by omega) (by omega)
      have hle : 3 ^ r ≤ 3 ^ (m - c + j) := pow_le_pow_of_le (by omega) (by omega)
      have hlt2 : 3 ^ (m - c + j) < 3 ^ m := pow_lt_pow_of_lt (by omega) hmcj_lt_m
      omega
    have hbound : 2 ^ s * 2 ^ k < q0 * 2 ^ k + 2 ^ (k - 1) := by
      rw [← Nat.pow_add, ← huj_eq, h2uj_eq]
      have : q0 * d < q0 * 2 ^ k := Nat.mul_lt_mul_of_pos_left hd_lt_2k hq0_pos
      omega
    rw [h2k] at hbound
    have hbound2 : (2 * 2 ^ s) * 2 ^ (k - 1) < (2 * q0 + 1) * 2 ^ (k - 1) := by
      have h1 : 2 ^ s * (2 * 2 ^ (k - 1)) = (2 * 2 ^ s) * 2 ^ (k - 1) := by ac_rfl
      have h2 : q0 * (2 * 2 ^ (k - 1)) + 2 ^ (k - 1) = (2 * q0 + 1) * 2 ^ (k - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
        ac_rfl
      omega
    have hlt_mul : 2 * 2 ^ s < 2 * q0 + 1 := lt_of_mul_lt_mul_right_c hbound2
    omega
  have hdiff_eq : (q0 - 2 ^ s) * 2 ^ k = 3 ^ r * (q0 * 3 ^ (m - r) - 1) := by
    have h1 : 2 ^ s * 2 ^ k + q0 * 3 ^ m = q0 * 2 ^ k + 3 ^ r := by
      rw [← Nat.pow_add, ← huj_eq]
      exact hcanc_v
    have h2 : (q0 - 2 ^ s) * 2 ^ k + 2 ^ s * 2 ^ k = q0 * 2 ^ k := by
      rw [← Nat.add_mul]
      have : q0 - 2 ^ s + 2 ^ s = q0 := by omega
      rw [this]
    have hm_r : m = r + (m - r) := by omega
    have h3 : q0 * 3 ^ m = 3 ^ r * (q0 * 3 ^ (m - r)) := by
      calc
        q0 * 3 ^ m = q0 * 3 ^ (r + (m - r)) := by rw [← hm_r]
        _ = q0 * (3 ^ r * 3 ^ (m - r)) := by rw [Nat.pow_add]
        _ = 3 ^ r * (q0 * 3 ^ (m - r)) := by ac_rfl
    have h3mr_ge3 : 3 ≤ 3 ^ (m - r) := by
      have : 3 ^ 1 ≤ 3 ^ (m - r) := pow_le_pow_of_le (by omega) (by omega)
      simpa using this
    have h4 : 3 ^ r * (q0 * 3 ^ (m - r) - 1) + 3 ^ r = 3 ^ r * (q0 * 3 ^ (m - r)) := by
      have hge1 : 1 ≤ q0 * 3 ^ (m - r) := by
        have : 1 * 3 ≤ q0 * 3 ^ (m - r) := Nat.mul_le_mul hq0_pos h3mr_ge3
        omega
      calc
        3 ^ r * (q0 * 3 ^ (m - r) - 1) + 3 ^ r
            = 3 ^ r * (q0 * 3 ^ (m - r) - 1) + 3 ^ r * 1 := by simp
        _ = 3 ^ r * ((q0 * 3 ^ (m - r) - 1) + 1) := (Nat.mul_add _ _ _).symm
        _ = 3 ^ r * (q0 * 3 ^ (m - r)) := by
              have hsum1 : (q0 * 3 ^ (m - r) - 1) + 1 = q0 * 3 ^ (m - r) := by omega
              rw [hsum1]
    omega
  have hq0_gt_2s : 0 < q0 - 2 ^ s := by
    have h3mr_ge3 : 3 ≤ 3 ^ (m - r) := by
      have : 3 ^ 1 ≤ 3 ^ (m - r) := pow_le_pow_of_le (by omega) (by omega)
      simpa using this
    have hge2 : 1 ≤ q0 * 3 ^ (m - r) - 1 := by
      have : 1 * 3 ≤ q0 * 3 ^ (m - r) := Nat.mul_le_mul hq0_pos h3mr_ge3
      omega
    have hrhs_pos : 0 < 3 ^ r * (q0 * 3 ^ (m - r) - 1) :=
      Nat.mul_pos (pow_pos_of_pos (by omega) r) hge2
    by_cases h0 : q0 - 2 ^ s = 0
    · rw [h0, Nat.zero_mul] at hdiff_eq
      omega
    · omega
  have hdvd : ((q0 - 2 ^ s) * 2 ^ k) % (3 ^ r) = 0 := by
    rw [hdiff_eq]
    exact Nat.mul_mod_right _ _
  have h3r_dvd : (q0 - 2 ^ s) % (3 ^ r) = 0 := pow3_dvd_of_mul_pow2_dvd r (q0 - 2 ^ s) hdvd
  have h3r_le : 3 ^ r ≤ q0 - 2 ^ s := by
    have hex : ∃ t, q0 - 2 ^ s = 3 ^ r * t := by
      refine ⟨(q0 - 2 ^ s) / (3 ^ r), ?_⟩
      have hadd := (Nat.div_add_mod (q0 - 2 ^ s) (3 ^ r)).symm
      rw [h3r_dvd, Nat.add_zero] at hadd
      exact hadd
    rcases hex with ⟨t, ht⟩
    have ht_pos : 1 ≤ t := by
      by_cases ht0 : t = 0
      · subst ht0; simp at ht; omega
      · omega
    calc
      3 ^ r = 3 ^ r * 1 := by simp
      _ ≤ 3 ^ r * t := Nat.mul_le_mul_left _ ht_pos
      _ = q0 - 2 ^ s := ht.symm
  have h2s_pos : 0 < 2 ^ s := pow_pos_of_pos (by omega) s
  have h3r_lt_q0 : 3 ^ r < q0 := by omega
  have hq0_lt_3r : q0 < 3 ^ r := by
    have h3w_pos : 0 < 3 ^ w := pow_pos_of_pos (by omega) w
    have h1 : q0 * 3 ^ w < 3 ^ r * 3 ^ w := by
      calc
        q0 * 3 ^ w = q0 * 3 ^ v := by rw [hw_eq_v]
        _ = q := by rw [hq_eq]; ac_rfl
        _ < 2 ^ j := hq_lt
        _ < 3 ^ j := pow2_lt_pow3 hj1
        _ ≤ 3 ^ (m - c + j) := pow_le_pow_of_le (by omega) (by omega)
        _ = 3 ^ r * 3 ^ v := by rw [← hvr, Nat.pow_add]; ac_rfl
        _ = 3 ^ r * 3 ^ w := by rw [hw_eq_v]
    exact lt_of_mul_lt_mul_right_c h1
  omega

/-- Bridge vertices `b_i` and `b_j` are pairwise distinct mod `d` for `1 ≤ i < j ≤ c - 1`. -/
theorem bridge_pairwise_disjoint {k m c i j bi bj : Nat}
    (hcm : c ≤ m) (hlt : 3 ^ m < 2 ^ (k - 1))
    (hi1 : 1 ≤ i) (hij : i < j) (hjc : j ≤ c - 1)
    (hbi : (2 ^ i * bi) % (2 ^ k - 3 ^ m) = 3 ^ (m - c + i) % (2 ^ k - 3 ^ m))
    (hbj : (2 ^ j * bj) % (2 ^ k - 3 ^ m) = 3 ^ (m - c + j) % (2 ^ k - 3 ^ m)) :
    bi % (2 ^ k - 3 ^ m) ≠ bj % (2 ^ k - 3 ^ m) := by
  intro heq
  let d := 2 ^ k - 3 ^ m
  change bi % d = bj % d at heq
  change (2 ^ i * bi) % d = 3 ^ (m - c + i) % d at hbi
  change (2 ^ j * bj) % d = 3 ^ (m - c + j) % d at hbj
  have hk_pos : 1 ≤ k := k_pos_of_pow_lt hlt
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := pow2_succ_sub hk_pos
  have hd_gt_half : 2 ^ (k - 1) < d := by
    change 2 ^ (k - 1) < 2 ^ k - 3 ^ m
    omega
  have hmcj_lt_m : m - c + j < m := by omega
  have h3mcj_lt_d : 3 ^ (m - c + j) < d :=
    Nat.lt_trans (pow_lt_pow_of_lt (by omega) hmcj_lt_m) (Nat.lt_trans hlt hd_gt_half)
  have hmul_lt : 2 ^ (j - i) * 3 ^ (m - c + i) < 3 ^ (m - c + j) := by
    have h23 : 2 ^ (j - i) < 3 ^ (j - i) := pow2_lt_pow3 (by omega)
    have hmul := Nat.mul_lt_mul_of_pos_right h23 (pow_pos_of_pos (a := 3) (by omega) (m - c + i))
    rw [← Nat.pow_add] at hmul
    have hsum : (j - i) + (m - c + i) = m - c + j := by omega
    rw [hsum] at hmul
    exact hmul
  have hlhs_lt_d : 2 ^ (j - i) * 3 ^ (m - c + i) < d := Nat.lt_trans hmul_lt h3mcj_lt_d
  have hmod_eq : (2 ^ (j - i) * 3 ^ (m - c + i)) % d = 3 ^ (m - c + j) % d := by
    calc
      (2 ^ (j - i) * 3 ^ (m - c + i)) % d
          = ((2 ^ (j - i) % d) * (3 ^ (m - c + i) % d)) % d := Nat.mul_mod _ _ d
      _ = ((2 ^ (j - i) % d) * ((2 ^ i * bi) % d)) % d := by rw [← hbi]
      _ = (2 ^ (j - i) * (2 ^ i * bi)) % d := (Nat.mul_mod _ _ d).symm
      _ = (2 ^ j * bi) % d := by
          rw [← Nat.mul_assoc, ← Nat.pow_add]
          have hsum : (j - i) + i = j := by omega
          rw [hsum]
      _ = ((2 ^ j % d) * (bi % d)) % d := Nat.mul_mod _ _ d
      _ = ((2 ^ j % d) * (bj % d)) % d := by rw [heq]
      _ = (2 ^ j * bj) % d := (Nat.mul_mod _ _ d).symm
      _ = 3 ^ (m - c + j) % d := hbj
  rw [Nat.mod_eq_of_lt hlhs_lt_d, Nat.mod_eq_of_lt h3mcj_lt_d] at hmod_eq
  have heven : (2 ^ (j - i) * 3 ^ (m - c + i)) % 2 = 0 := by
    rw [pow2_succ_sub (by omega), Nat.mul_assoc]
    omega
  have hodd : (3 ^ (m - c + j)) % 2 = 1 := odd_pow3 _
  omega

/-- `step0 inv2 d b_j` satisfies the inverse scaling identity relative to `b_{j+1}` and `step1`. -/
theorem step0_bridge_eq {inv2 d j bj e : Nat}
    (hinv : (inv2 * 2) % d = 1)
    (hbj : (2 ^ j * bj) % d = e % d) :
    (2 ^ (j + 1) * step0 inv2 d bj) % d = e % d ∧
    (3 * step0 inv2 d bj) % d = step1 inv2 3 d bj := by
  have h1 : (2 ^ (j + 1) * step0 inv2 d bj) % d = e % d := by
    calc
      (2 ^ (j + 1) * step0 inv2 d bj) % d
          = ((2 ^ (j + 1) % d) * ((inv2 * bj) % d % d)) % d := Nat.mul_mod _ _ d
      _ = ((2 ^ (j + 1) % d) * ((inv2 * bj) % d)) % d := by rw [Nat.mod_mod]
      _ = (2 ^ (j + 1) * (inv2 * bj)) % d := (Nat.mul_mod _ _ d).symm
      _ = ((inv2 * 2) * (2 ^ j * bj)) % d := by
          rw [Nat.pow_succ]
          have : (2 ^ j * 2) * (inv2 * bj) = (inv2 * 2) * (2 ^ j * bj) := by ac_rfl
          rw [this]
      _ = (((inv2 * 2) % d) * ((2 ^ j * bj) % d)) % d := Nat.mul_mod _ _ d
      _ = (1 * (e % d)) % d := by rw [hinv, hbj]
      _ = e % d := by simp
  have h2 : (3 * step0 inv2 d bj) % d = step1 inv2 3 d bj := by
    change (3 * ((inv2 * bj) % d)) % d = (inv2 * 3 * bj) % d
    calc
      (3 * ((inv2 * bj) % d)) % d
          = ((3 % d) * ((inv2 * bj) % d)) % d := by rw [Nat.mul_mod, Nat.mod_mod]
      _ = (3 * (inv2 * bj)) % d := (Nat.mul_mod _ _ d).symm
      _ = (inv2 * 3 * bj) % d := by
          have : 3 * (inv2 * bj) = inv2 * 3 * bj := by ac_rfl
          rw [this]
  exact ⟨h1, h2⟩

/-- No `0`-step shortcut from `b_j` (`0 ≤ j < c`, including `b_0 = v_* = 3 ^ (m - c)`) into
`B_0(k)` (any `2 ^ u * 3 ^ w ≤ 2 ^ (k - c)` with `w ≤ m - c`). -/
theorem step0_bridge_no_shortcut_B0 {k m c inv2 j bj u w : Nat}
    (hcm : c ≤ m) (hck : c ≤ k) (hlt : 3 ^ m < 2 ^ (k - 1))
    (hjc : j < c)
    (hinv : (inv2 * 2) % (2 ^ k - 3 ^ m) = 1)
    (hbj : (2 ^ j * bj) % (2 ^ k - 3 ^ m) = 3 ^ (m - c + j) % (2 ^ k - 3 ^ m))
    (hB0_sz : 2 ^ u * 3 ^ w ≤ 2 ^ (k - c)) (hB0_w : w ≤ m - c) :
    step0 inv2 (2 ^ k - 3 ^ m) bj ≠ (2 ^ u * 3 ^ w) % (2 ^ k - 3 ^ m) := by
  intro heq
  let d := 2 ^ k - 3 ^ m
  change step0 inv2 d bj = (2 ^ u * 3 ^ w) % d at heq
  have hstep := (step0_bridge_eq hinv hbj).1
  have hk_pos : 1 ≤ k := k_pos_of_pow_lt hlt
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := pow2_succ_sub hk_pos
  have hd_gt_half : 2 ^ (k - 1) < d := by
    change 2 ^ (k - 1) < 2 ^ k - 3 ^ m
    omega
  have hmcj_lt_m : m - c + j < m := by omega
  have h3mcj_lt_3m : 3 ^ (m - c + j) < 3 ^ m := pow_lt_pow_of_lt (by omega) hmcj_lt_m
  have h3mcj_lt_d : 3 ^ (m - c + j) < d := Nat.lt_trans h3mcj_lt_3m (Nat.lt_trans hlt hd_gt_half)
  have hmod_eq : (2 ^ (u + j + 1) * 3 ^ w) % d = 3 ^ (m - c + j) := by
    calc
      (2 ^ (u + j + 1) * 3 ^ w) % d
          = (2 ^ (j + 1) * (2 ^ u * 3 ^ w)) % d := by
              have hexp : u + j + 1 = (j + 1) + u := by omega
              rw [hexp, Nat.pow_add]
              have : 2 ^ (j + 1) * 2 ^ u * 3 ^ w = 2 ^ (j + 1) * (2 ^ u * 3 ^ w) := by ac_rfl
              rw [this]
      _ = ((2 ^ (j + 1) % d) * ((2 ^ u * 3 ^ w) % d)) % d := Nat.mul_mod _ _ d
      _ = ((2 ^ (j + 1) % d) * (step0 inv2 d bj % d)) % d := by
          have hlt_d : step0 inv2 d bj < d := Nat.mod_lt _ (by omega)
          rw [Nat.mod_eq_of_lt hlt_d, heq]
      _ = (2 ^ (j + 1) * step0 inv2 d bj) % d := (Nat.mul_mod _ _ d).symm
      _ = 3 ^ (m - c + j) % d := hstep
      _ = 3 ^ (m - c + j) := Nat.mod_eq_of_lt h3mcj_lt_d
  let x := 2 ^ (u + j + 1) * 3 ^ w
  have hx_le_2k : x ≤ 2 ^ k := by
    have h1 : 2 ^ (j + 1) ≤ 2 ^ c := pow_le_pow_of_le (by omega) (by omega)
    have h2 : 2 ^ (j + 1) * (2 ^ u * 3 ^ w) ≤ 2 ^ c * 2 ^ (k - c) := Nat.mul_le_mul h1 hB0_sz
    have h3 : 2 ^ c * 2 ^ (k - c) = 2 ^ k := by
      rw [← Nat.pow_add]
      have hsum : c + (k - c) = k := by omega
      rw [hsum]
    have hx_rew : x = 2 ^ (j + 1) * (2 ^ u * 3 ^ w) := by
      change 2 ^ (u + j + 1) * 3 ^ w = _
      have hexp : u + j + 1 = (j + 1) + u := by omega
      rw [hexp, Nat.pow_add]
      ac_rfl
    omega
  have hx_lt_2d : x < 2 * d := by omega
  by_cases hx_lt_d : x < d
  · rw [Nat.mod_eq_of_lt hx_lt_d] at hmod_eq
    have heven : x % 2 = 0 := by
      change (2 ^ (u + j + 1) * 3 ^ w) % 2 = 0
      rw [pow2_succ_sub (by omega), Nat.mul_assoc]
      omega
    have hodd : (3 ^ (m - c + j)) % 2 = 1 := odd_pow3 _
    omega
  · have hd_le_x : d ≤ x := by omega
    have hx_sub : x % d = x - d := by
      have hsub_lt : x - d < d := by omega
      have hadd : d + (x - d) = x := by omega
      calc
        x % d = (d + (x - d)) % d := by rw [hadd]
        _ = (x - d) % d := Nat.add_mod_left _ _
        _ = x - d := Nat.mod_eq_of_lt hsub_lt
    rw [hx_sub] at hmod_eq
    have hx_eq : x = d + 3 ^ (m - c + j) := by omega
    by_cases hw0 : w = 0
    · have hpow : x = 2 ^ (u + j + 1) := by
        change 2 ^ (u + j + 1) * 3 ^ w = _
        rw [hw0]
        simp
      have h1 : 2 ^ (k - 1) < 2 ^ (u + j + 1) := by
        have hpos : 0 < 3 ^ (m - c + j) := pow_pos_of_pos (by omega) _
        omega
      have h2 : 2 ^ (u + j + 1) < 2 ^ k := by
        have : d + 3 ^ (m - c + j) = 2 ^ k - 3 ^ m + 3 ^ (m - c + j) := rfl
        omega
      exact pow2_between_impossible h1 h2
    · have hw1 : 1 ≤ w := Nat.pos_of_ne_zero hw0
      have hx_div3 : x % 3 = 0 := by
        change (2 ^ (u + j + 1) * 3 ^ w) % 3 = 0
        rw [pow3_succ_sub hw1]
        have : 2 ^ (u + j + 1) * (3 * 3 ^ (w - 1)) = 3 * (2 ^ (u + j + 1) * 3 ^ (w - 1)) := by ac_rfl
        rw [this]
        omega
      have hm1 : 1 ≤ m := by omega
      have hmcj1 : 1 ≤ m - c + j := Nat.le_trans hw1 (Nat.le_trans hB0_w (Nat.le_add_right _ _))
      have h3m_div3 : (3 ^ m) % 3 = 0 := by rw [pow3_succ_sub hm1]; omega
      have h3mcj_div3 : (3 ^ (m - c + j)) % 3 = 0 := by rw [pow3_succ_sub hmcj1]; omega
      have h3m_lt_2k : 3 ^ m < 2 ^ k := by omega
      have hsum : x + 3 ^ m = 2 ^ k + 3 ^ (m - c + j) := by omega
      have h2k_mod3 : (2 ^ k) % 3 ≠ 0 := pow2_mod3_ne_zero k
      omega

/-- No `0`-step shortcut from `b_j` (`0 ≤ j < c`, including `b_0 = v_*`) into `{b_0, ..., b_{c-1}}`. -/
theorem step0_bridge_no_shortcut_bridge {k m c inv2 i j bi bj : Nat}
    (hcm : c ≤ m) (hlt : 3 ^ m < 2 ^ (k - 1))
    (hic : i < c) (hjc : j < c)
    (hinv : (inv2 * 2) % (2 ^ k - 3 ^ m) = 1)
    (hbi : (2 ^ i * bi) % (2 ^ k - 3 ^ m) = 3 ^ (m - c + i) % (2 ^ k - 3 ^ m))
    (hbj : (2 ^ j * bj) % (2 ^ k - 3 ^ m) = 3 ^ (m - c + j) % (2 ^ k - 3 ^ m)) :
    step0 inv2 (2 ^ k - 3 ^ m) bj ≠ bi % (2 ^ k - 3 ^ m) := by
  intro heq
  let d := 2 ^ k - 3 ^ m
  change step0 inv2 d bj = bi % d at heq
  have hstep := (step0_bridge_eq hinv hbj).1
  have hk_pos : 1 ≤ k := k_pos_of_pow_lt hlt
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := pow2_succ_sub hk_pos
  have hd_gt_half : 2 ^ (k - 1) < d := by
    change 2 ^ (k - 1) < 2 ^ k - 3 ^ m
    omega
  have h3m_lt_d : 3 ^ m < d := Nat.lt_trans hlt hd_gt_half
  have h3mcj_lt_d : 3 ^ (m - c + j) < d :=
    Nat.lt_trans (pow_lt_pow_of_lt (by omega) (by omega)) h3m_lt_d
  have h3mci_lt_d : 3 ^ (m - c + i) < d :=
    Nat.lt_trans (pow_lt_pow_of_lt (by omega) (by omega)) h3m_lt_d
  by_cases hij : i ≤ j
  · have hmod_eq : (2 ^ (j + 1 - i) * 3 ^ (m - c + i)) % d = 3 ^ (m - c + j) % d := by
      calc
        (2 ^ (j + 1 - i) * 3 ^ (m - c + i)) % d
            = ((2 ^ (j + 1 - i) % d) * (3 ^ (m - c + i) % d)) % d := Nat.mul_mod _ _ d
        _ = ((2 ^ (j + 1 - i) % d) * ((2 ^ i * bi) % d)) % d := by rw [← hbi]
        _ = (2 ^ (j + 1 - i) * (2 ^ i * bi)) % d := (Nat.mul_mod _ _ d).symm
        _ = (2 ^ (j + 1) * bi) % d := by
            rw [← Nat.mul_assoc, ← Nat.pow_add]
            have hsum : (j + 1 - i) + i = j + 1 := by omega
            rw [hsum]
        _ = ((2 ^ (j + 1) % d) * (bi % d)) % d := Nat.mul_mod _ _ d
        _ = ((2 ^ (j + 1) % d) * (step0 inv2 d bj % d)) % d := by
            have hlt_d : step0 inv2 d bj < d := Nat.mod_lt _ (by omega)
            rw [Nat.mod_eq_of_lt hlt_d, heq]
        _ = (2 ^ (j + 1) * step0 inv2 d bj) % d := (Nat.mul_mod _ _ d).symm
        _ = 3 ^ (m - c + j) % d := hstep
    have hlhs_lt : 2 ^ (j + 1 - i) * 3 ^ (m - c + i) < d := by
      have h23 : 2 ^ (j + 1 - i) < 3 ^ (j + 1 - i) := pow2_lt_pow3 (by omega)
      have hmul := Nat.mul_lt_mul_of_pos_right h23 (pow_pos_of_pos (a := 3) (by omega) (m - c + i))
      rw [← Nat.pow_add] at hmul
      have hsum : (j + 1 - i) + (m - c + i) = m - c + j + 1 := by omega
      rw [hsum] at hmul
      have hle : 3 ^ (m - c + j + 1) ≤ 3 ^ m := pow_le_pow_of_le (by omega) (by omega)
      omega
    rw [Nat.mod_eq_of_lt hlhs_lt, Nat.mod_eq_of_lt h3mcj_lt_d] at hmod_eq
    have heven : (2 ^ (j + 1 - i) * 3 ^ (m - c + i)) % 2 = 0 := by
      rw [pow2_succ_sub (by omega), Nat.mul_assoc]
      omega
    have hodd : (3 ^ (m - c + j)) % 2 = 1 := odd_pow3 _
    omega
  · by_cases hij1 : i = j + 1
    · have hmod_eq : 3 ^ (m - c + j) % d = 3 ^ (m - c + i) % d := by
        calc
          3 ^ (m - c + j) % d
              = (2 ^ (j + 1) * step0 inv2 d bj) % d := hstep.symm
          _ = ((2 ^ (j + 1) % d) * (step0 inv2 d bj % d)) % d := Nat.mul_mod _ _ d
          _ = ((2 ^ (j + 1) % d) * (bi % d)) % d := by
              have hlt_d : step0 inv2 d bj < d := Nat.mod_lt _ (by omega)
              rw [Nat.mod_eq_of_lt hlt_d, heq]
          _ = (2 ^ i * bi) % d := by
              rw [← Nat.mul_mod, ← hij1]
          _ = 3 ^ (m - c + i) % d := hbi
      rw [Nat.mod_eq_of_lt h3mcj_lt_d, Nat.mod_eq_of_lt h3mci_lt_d] at hmod_eq
      have hlt_pow : 3 ^ (m - c + j) < 3 ^ (m - c + i) :=
        pow_lt_pow_of_lt (by omega) (by omega)
      omega
    · have hji : j + 1 < i := by omega
      have hmod_eq : (2 ^ (i - (j + 1)) * 3 ^ (m - c + j)) % d = 3 ^ (m - c + i) % d := by
        calc
          (2 ^ (i - (j + 1)) * 3 ^ (m - c + j)) % d
              = ((2 ^ (i - (j + 1)) % d) * (3 ^ (m - c + j) % d)) % d := Nat.mul_mod _ _ d
          _ = ((2 ^ (i - (j + 1)) % d) * ((2 ^ (j + 1) * step0 inv2 d bj) % d)) % d := by
              rw [← hstep]
          _ = (2 ^ (i - (j + 1)) * (2 ^ (j + 1) * step0 inv2 d bj)) % d := (Nat.mul_mod _ _ d).symm
          _ = (2 ^ i * step0 inv2 d bj) % d := by
              rw [← Nat.mul_assoc, ← Nat.pow_add]
              have hsum : (i - (j + 1)) + (j + 1) = i := by omega
              rw [hsum]
          _ = ((2 ^ i % d) * (step0 inv2 d bj % d)) % d := Nat.mul_mod _ _ d
          _ = ((2 ^ i % d) * (bi % d)) % d := by
              have hlt_d : step0 inv2 d bj < d := Nat.mod_lt _ (by omega)
              rw [Nat.mod_eq_of_lt hlt_d, heq]
          _ = (2 ^ i * bi) % d := (Nat.mul_mod _ _ d).symm
          _ = 3 ^ (m - c + i) % d := hbi
      have hlhs_lt : 2 ^ (i - (j + 1)) * 3 ^ (m - c + j) < d := by
        have h23 : 2 ^ (i - (j + 1)) < 3 ^ (i - (j + 1)) := pow2_lt_pow3 (by omega)
        have hmul := Nat.mul_lt_mul_of_pos_right h23 (pow_pos_of_pos (a := 3) (by omega) (m - c + j))
        rw [← Nat.pow_add] at hmul
        have hsum : (i - (j + 1)) + (m - c + j) = m - c + i - 1 := by omega
        rw [hsum] at hmul
        have hle : 3 ^ (m - c + i - 1) ≤ 3 ^ m := pow_le_pow_of_le (by omega) (by omega)
        omega
      rw [Nat.mod_eq_of_lt hlhs_lt, Nat.mod_eq_of_lt h3mci_lt_d] at hmod_eq
      have heven : (2 ^ (i - (j + 1)) * 3 ^ (m - c + j)) % 2 = 0 := by
        rw [pow2_succ_sub (by omega), Nat.mul_assoc]
        omega
      have hodd : (3 ^ (m - c + i)) % 2 = 1 := odd_pow3 _
      omega

/-- Specialization at `j = 0` (`b_0 = v_* = 3 ^ (m - c)`): `step0 inv2 d (3 ^ (m - c))` never
lands back in `B_0(k)` or `{b_0, b_1, ..., b_{c-1}}`. -/
theorem step0_vstar_no_shortcut {k m c inv2 : Nat}
    (hc1 : 1 ≤ c) (hcm : c ≤ m) (hck : c ≤ k) (hlt : 3 ^ m < 2 ^ (k - 1))
    (hinv : (inv2 * 2) % (2 ^ k - 3 ^ m) = 1) :
    let d := 2 ^ k - 3 ^ m
    let vstar := 3 ^ (m - c)
    (2 * step0 inv2 d vstar) % d = vstar % d ∧
    (∀ u w, 2 ^ u * 3 ^ w ≤ 2 ^ (k - c) → w ≤ m - c →
      step0 inv2 d vstar ≠ (2 ^ u * 3 ^ w) % d) ∧
    (∀ i bi, i < c → (2 ^ i * bi) % d = 3 ^ (m - c + i) % d →
      step0 inv2 d vstar ≠ bi % d) := by
  intro d vstar
  have hb0 : (2 ^ 0 * vstar) % d = 3 ^ (m - c + 0) % d := by
    rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
  have hstep := (step0_bridge_eq hinv hb0).1
  rw [Nat.zero_add, Nat.pow_one] at hstep
  refine ⟨hstep, ?_, ?_⟩
  · intro u w hsz hw
    exact step0_bridge_no_shortcut_B0 hcm hck hlt hc1 hinv hb0 hsz hw
  · intro i bi hic hbi
    exact step0_bridge_no_shortcut_bridge hcm hlt hic hc1 hinv hbi hb0

/-- Unified bridge theorem combining unique factorization injectivity on `B_0(k)`,
disjointness between bridge vertices and `2 ^ u * 3 ^ w < d`, pairwise bridge disjointness,
inverse `step0` scaling, and zero `0`-step shortcuts from `b_j` (`0 ≤ j < c`, including
`b_0 = v_* = 3 ^ (m - c)`) into `B_0(k)` or `{b_0, b_1, ..., b_{c-1}}`. -/
theorem ballot_bridge_disjoint_and_no_shortcuts {k m c inv2 : Nat}
    (hcm : c ≤ m) (hck : c ≤ k) (hlt : 3 ^ m < 2 ^ (k - 1))
    (hinv : (inv2 * 2) % (2 ^ k - 3 ^ m) = 1) :
    let d := 2 ^ k - 3 ^ m
    (∀ u1 u2 w1 w2, 2 ^ u1 * 3 ^ w1 < d → 2 ^ u2 * 3 ^ w2 < d →
      (2 ^ u1 * 3 ^ w1) % d = (2 ^ u2 * 3 ^ w2) % d → u1 = u2 ∧ w1 = w2) ∧
    (∀ j bj u w, 1 ≤ j → j ≤ c - 1 → (2 ^ j * bj) % d = 3 ^ (m - c + j) % d →
      2 ^ u * 3 ^ w < d → bj % d ≠ (2 ^ u * 3 ^ w) % d) ∧
    (∀ i j bi bj, 1 ≤ i → i < j → j ≤ c - 1 →
      (2 ^ i * bi) % d = 3 ^ (m - c + i) % d → (2 ^ j * bj) % d = 3 ^ (m - c + j) % d →
      bi % d ≠ bj % d) ∧
    (∀ j bj, j < c → (2 ^ j * bj) % d = 3 ^ (m - c + j) % d →
      (2 ^ (j + 1) * step0 inv2 d bj) % d = 3 ^ (m - c + j) % d ∧
      (3 * step0 inv2 d bj) % d = step1 inv2 3 d bj ∧
      (∀ u w, 2 ^ u * 3 ^ w ≤ 2 ^ (k - c) → w ≤ m - c →
        step0 inv2 d bj ≠ (2 ^ u * 3 ^ w) % d) ∧
      (∀ i bi, i < c → (2 ^ i * bi) % d = 3 ^ (m - c + i) % d →
        step0 inv2 d bj ≠ bi % d)) := by
  intro d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u1 u2 w1 w2 h1 h2 heq
    exact pow2_mul_pow3_inj h1 h2 heq
  · intro j bj u w hj1 hjc hbj huw
    exact bridge_disjoint_pow2_pow3 hcm hlt hj1 hjc hbj huw
  · intro i j bi bj hi1 hij hjc hbi hbj
    exact bridge_pairwise_disjoint hcm hlt hi1 hij hjc hbi hbj
  · intro j bj hjc hbj
    have hstep := step0_bridge_eq hinv hbj
    refine ⟨hstep.1, hstep.2, ?_, ?_⟩
    · intro u w hsz hw
      exact step0_bridge_no_shortcut_B0 hcm hck hlt hjc hinv hbj hsz hw
    · intro i bi hic hbi
      exact step0_bridge_no_shortcut_bridge hcm hlt hic hjc hinv hbi hbj

/-! ## Section 4 — Pure `Nat` Raney Cyclic Theorem (`raney_ballot_lower_bound`) -/

/-- Binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- All binary words of length `n`. -/
def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

/-- Linear-time prefix invariant check: every prefix has `3 ^ ones_pref ≤ 2 ^ len_pref`. -/
def ballotFrom (len ones : Nat) : List Bool → Bool
  | [] => true
  | b :: rest =>
    let len' := len + 1
    let ones' := if b then ones + 1 else ones
    decide (3 ^ ones' ≤ 2 ^ len') && ballotFrom len' ones' rest

/-- `true` iff every prefix of `w` satisfies `3 ^ w_pref ≤ 2 ^ len_pref`. -/
def isBallotWord (w : List Bool) : Bool :=
  ballotFrom 0 0 w

/-- Number of length-`N` weight-`M` binary words satisfying the ballot prefix invariant. -/
def ballotCount (N M : Nat) : Nat :=
  ((allWords N).filter (fun w => countOnes w == M && isBallotWord w)).length

/-- Cyclic left rotation by `i` positions. -/
def rot (i : Nat) (w : List Bool) : List Bool :=
  w.drop i ++ w.take i

/-- Pure `Nat` multiplicative Raney score `F(i) = 2 ^ i * 3 ^ (M - w_pref(i))`. -/
def raneyScore (w : List Bool) (i : Nat) : Nat :=
  2 ^ i * 3 ^ (countOnes w - countOnes (w.take i))

private def argminScoreAux (w : List Bool) : Nat → Nat → Nat
  | 0, best => best
  | n + 1, best =>
    let best' := if raneyScore w n ≤ raneyScore w best then n else best
    argminScoreAux w n best'

private theorem argminScoreAux_spec (w : List Bool) (N : Nat) :
    ∀ n best : Nat, best < N → n ≤ N →
      let res := argminScoreAux w n best
      res < N ∧ raneyScore w res ≤ raneyScore w best ∧
      (∀ j, j < n → raneyScore w res ≤ raneyScore w j)
  | 0, best, hbest, _ => by
    refine ⟨hbest, Nat.le_refl _, ?_⟩
    intro j hj
    omega
  | n + 1, best, hbest, hn => by
    unfold argminScoreAux
    dsimp only
    by_cases hcmp : raneyScore w n ≤ raneyScore w best
    · simp only [hcmp, ↓reduceIte]
      have ih := argminScoreAux_spec w N n n (by omega) (by omega)
      rcases ih with ⟨hres_lt, hres_le, hres_all⟩
      refine ⟨hres_lt, Nat.le_trans hres_le hcmp, ?_⟩
      intro j hj
      by_cases hjn : j = n
      · subst hjn; exact hres_le
      · exact hres_all j (by omega)
    · simp only [hcmp, ↓reduceIte]
      have ih := argminScoreAux_spec w N n best hbest (by omega)
      rcases ih with ⟨hres_lt, hres_le, hres_all⟩
      refine ⟨hres_lt, hres_le, ?_⟩
      intro j hj
      by_cases hjn : j = n
      · subst hjn; exact Nat.le_trans hres_le (by omega)
      · exact hres_all j (by omega)

private theorem countOnes_append_list : ∀ u v : List Bool,
    countOnes (u ++ v) = countOnes u + countOnes v
  | [], v => by simp [countOnes]
  | b :: u, v => by
    simp [countOnes, countOnes_append_list u v]
    cases b <;> omega

private theorem countOnes_take_drop (w : List Bool) (i : Nat) :
    countOnes (w.take i) + countOnes (w.drop i) = countOnes w := by
  rw [← countOnes_append_list, List.take_append_drop]

private theorem countOnes_take_le (w : List Bool) (i : Nat) :
    countOnes (w.take i) ≤ countOnes w := by
  have := countOnes_take_drop w i
  omega

private theorem take_add_split : ∀ (w : List Bool) (i t : Nat),
    w.take (i + t) = w.take i ++ (w.drop i).take t
  | w, 0, t => by simp
  | [], i + 1, t => by simp
  | x :: xs, i + 1, t => by
    have ih := take_add_split xs i t
    have hsum : i + 1 + t = (i + t) + 1 := by omega
    rw [hsum, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, ih, List.cons_append]

private theorem countOnes_take_mono (w : List Bool) {i j : Nat} (hij : i ≤ j) :
    countOnes (w.take i) ≤ countOnes (w.take j) := by
  have hj : j = i + (j - i) := by omega
  rw [hj, take_add_split, countOnes_append_list]
  omega

private theorem take_append_of_le_length {α : Type} : ∀ (u v : List α) (t : Nat),
    t ≤ u.length → (u ++ v).take t = u.take t
  | [], _, 0, _ => by simp
  | [], _, t + 1, h => by simp at h
  | x :: xs, v, 0, _ => by simp
  | x :: xs, v, t + 1, h => by
    simp only [List.cons_append, List.take_succ_cons]
    have hlt : t ≤ xs.length := by simp at h; omega
    rw [take_append_of_le_length xs v t hlt]

private theorem take_append_of_length_le {α : Type} : ∀ (u v : List α) (t : Nat),
    u.length ≤ t → (u ++ v).take t = u ++ v.take (t - u.length)
  | [], v, t, _ => by simp
  | x :: xs, v, 0, h => by simp at h
  | x :: xs, v, t + 1, h => by
    simp only [List.cons_append, List.take_succ_cons, List.length_cons]
    have hle : xs.length ≤ t := by simp at h; omega
    have hsub : t + 1 - (xs.length + 1) = t - xs.length := by omega
    rw [hsub, take_append_of_length_le xs v t hle]

private theorem take_take_min {α : Type} : ∀ (w : List α) (a b : Nat),
    (w.take a).take b = w.take (min b a)
  | [], _, _ => by simp
  | _, 0, _ => by simp
  | _, _, 0 => by simp
  | x :: xs, a + 1, b + 1 => by
    have hmin : min (b + 1) (a + 1) = min b a + 1 := by omega
    rw [hmin, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, take_take_min xs a b]

private theorem ballotFrom_iff_prefixes_clean : ∀ (w : List Bool) (len ones : Nat),
    3 ^ ones ≤ 2 ^ len →
    (ballotFrom len ones w = true ↔
      ∀ t, t ≤ w.length → 3 ^ (ones + countOnes (w.take t)) ≤ 2 ^ (len + t))
  | [], len, ones, hbase => by
    constructor
    · intro _ t ht
      have ht0 : t = 0 := by simp at ht; omega
      subst ht0
      simpa [countOnes] using hbase
    · intro _; simp [ballotFrom]
  | b :: rest, len, ones, hbase => by
    simp only [ballotFrom, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hhead, htail⟩ t ht
      have ih := (ballotFrom_iff_prefixes_clean rest (len + 1) (if b then ones + 1 else ones) hhead).1 htail
      cases t with
      | zero =>
        simpa [countOnes] using hbase
      | succ t' =>
        have ht' : t' ≤ rest.length := by simp at ht; omega
        have hrec := ih t' ht'
        have htake : countOnes ((b :: rest).take (t' + 1)) =
            (if b then 1 else 0) + countOnes (rest.take t') := by
          cases b <;> simp [List.take_succ_cons, countOnes]
        rw [htake]
        have h1 : ones + ((if b then 1 else 0) + countOnes (rest.take t')) =
            (if b then ones + 1 else ones) + countOnes (rest.take t') := by
          cases b <;> simp <;> omega
        have h2 : len + (t' + 1) = len + 1 + t' := by omega
        rw [h1, h2]
        exact hrec
    · intro hall
      have hhead : 3 ^ (if b then ones + 1 else ones) ≤ 2 ^ (len + 1) := by
        have h1 := hall 1 (by simp)
        have htake : countOnes ((b :: rest).take 1) = if b then 1 else 0 := by
          cases b <;> simp [countOnes]
        rw [htake] at h1
        have h2 : ones + (if b then 1 else 0) = if b then ones + 1 else ones := by
          cases b <;> simp
        rw [h2] at h1
        exact h1
      refine ⟨hhead, ?_⟩
      rw [ballotFrom_iff_prefixes_clean rest (len + 1) (if b then ones + 1 else ones) hhead]
      intro t' ht'
      have h1 := hall (t' + 1) (by simp; omega)
      have htake : countOnes ((b :: rest).take (t' + 1)) =
          (if b then 1 else 0) + countOnes (rest.take t') := by
        cases b <;> simp [List.take_succ_cons, countOnes]
      rw [htake] at h1
      have h2 : (if b then ones + 1 else ones) + countOnes (rest.take t') =
          ones + ((if b then 1 else 0) + countOnes (rest.take t')) := by
        cases b <;> simp <;> omega
      have h3 : len + 1 + t' = len + (t' + 1) := by omega
      rw [h2, h3]
      exact h1

private theorem isBallotWord_iff (w : List Bool) :
    isBallotWord w = true ↔ ∀ t, t ≤ w.length → 3 ^ countOnes (w.take t) ≤ 2 ^ t := by
  simpa [isBallotWord] using ballotFrom_iff_prefixes_clean w 0 0 (by decide)

private theorem rot_length (i : Nat) (w : List Bool) : (rot i w).length = w.length := by
  simp only [rot, List.length_append, List.length_drop, List.length_take]
  omega

private theorem rot_countOnes (i : Nat) (w : List Bool) : countOnes (rot i w) = countOnes w := by
  rw [rot, countOnes_append_list]
  have h := countOnes_take_drop w i
  omega

private theorem rot_inv (w : List Bool) {i : Nat} (hi : i < w.length) :
    rot (w.length - i) (rot i w) = w := by
  rw [rot, rot]
  have hdrop_len : (w.drop i).length = w.length - i := List.length_drop
  have htake_len : (w.take i).length = i := by simp; omega
  have hdrop : (w.drop i ++ w.take i).drop (w.length - i) = w.take i := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  have htake : (w.drop i ++ w.take i).take (w.length - i) = w.drop i := by
    rw [take_append_of_le_length _ _ _ (by omega)]
    rw [List.take_of_length_le (by omega)]
  rw [hdrop, htake, List.take_append_drop]

/-- Raney's cyclic theorem: if `1 ≤ w.length` and `3 ^ countOnes w < 2 ^ w.length`,
there exists a cyclic rotation `i < w.length` satisfying `isBallotWord (rot i w) = true`. -/
theorem raney_cyclic_rotation (w : List Bool) (hlen : 1 ≤ w.length)
    (hlt : 3 ^ countOnes w < 2 ^ w.length) :
    ∃ i, i < w.length ∧ isBallotWord (rot i w) = true := by
  let N := w.length
  let M := countOnes w
  let i0 := argminScoreAux w (N - 1) (N - 1)
  have hspec := argminScoreAux_spec w N (N - 1) (N - 1) (by omega) (by omega)
  have hi0_lt : i0 < N := hspec.1
  have hi0_le_best : raneyScore w i0 ≤ raneyScore w (N - 1) := hspec.2.1
  have hi0_min : ∀ j, j < N → raneyScore w i0 ≤ raneyScore w j := by
    intro j hj
    by_cases hlast : j = N - 1
    · subst hlast; exact hi0_le_best
    · exact hspec.2.2 j (by omega)
  refine ⟨i0, hi0_lt, ?_⟩
  rw [isBallotWord_iff, rot_length]
  intro t ht
  by_cases hwrap : i0 + t ≤ N
  · have hdrop_len : t ≤ (w.drop i0).length := by simp [List.length_drop]; omega
    have htake_rot : (rot i0 w).take t = (w.drop i0).take t :=
      take_append_of_le_length (w.drop i0) (w.take i0) t hdrop_len
    have hwp_eq : countOnes ((rot i0 w).take t) =
        countOnes (w.take (i0 + t)) - countOnes (w.take i0) := by
      rw [htake_rot]
      have hsplit := take_add_split w i0 t
      have hcs := congrArg countOnes hsplit
      rw [countOnes_append_list] at hcs
      omega
    rw [hwp_eq]
    have hmono : countOnes (w.take i0) ≤ countOnes (w.take (i0 + t)) :=
      countOnes_take_mono w (by omega)
    have hle_M : countOnes (w.take (i0 + t)) ≤ M := countOnes_take_le w (i0 + t)
    have hle_score : raneyScore w i0 ≤ raneyScore w (i0 + t) := by
      by_cases hlt_N : i0 + t < N
      · exact hi0_min (i0 + t) hlt_N
      · have heq_N : i0 + t = N := by omega
        rw [heq_N]
        have hscore_0 : raneyScore w 0 = 3 ^ M := by
          change 2 ^ 0 * 3 ^ (countOnes w - countOnes (w.take 0)) = 3 ^ countOnes w
          simp [countOnes]
        have hscore_N : raneyScore w N = 2 ^ N := by
          have htakeN : w.take N = w := List.take_of_length_le (Nat.le_refl N)
          simp [raneyScore, htakeN]
        have h0_lt_N : 0 < N := by omega
        have hmin0 := hi0_min 0 h0_lt_N
        calc
          raneyScore w i0 ≤ raneyScore w 0 := hmin0
          _ = 3 ^ M := hscore_0
          _ ≤ 2 ^ N := Nat.le_of_lt hlt
          _ = raneyScore w N := hscore_N.symm
    change 2 ^ i0 * 3 ^ (M - countOnes (w.take i0)) ≤
        2 ^ (i0 + t) * 3 ^ (M - countOnes (w.take (i0 + t))) at hle_score
    have hexp : M - countOnes (w.take i0) =
        (countOnes (w.take (i0 + t)) - countOnes (w.take i0)) +
        (M - countOnes (w.take (i0 + t))) := by omega
    rw [hexp, Nat.pow_add, Nat.pow_add] at hle_score
    have hrearr :
        (2 ^ i0 * 3 ^ (M - countOnes (w.take (i0 + t)))) *
          3 ^ (countOnes (w.take (i0 + t)) - countOnes (w.take i0)) ≤
        (2 ^ i0 * 3 ^ (M - countOnes (w.take (i0 + t)))) * 2 ^ t := by
      have hL : (2 ^ i0 * 3 ^ (M - countOnes (w.take (i0 + t)))) *
            3 ^ (countOnes (w.take (i0 + t)) - countOnes (w.take i0)) =
          2 ^ i0 * (3 ^ (countOnes (w.take (i0 + t)) - countOnes (w.take i0)) *
            3 ^ (M - countOnes (w.take (i0 + t)))) := by ac_rfl
      have hR : (2 ^ i0 * 3 ^ (M - countOnes (w.take (i0 + t)))) * 2 ^ t =
          2 ^ i0 * 2 ^ t * 3 ^ (M - countOnes (w.take (i0 + t))) := by ac_rfl
      rw [hL, hR]
      exact hle_score
    have hpos : 0 < 2 ^ i0 * 3 ^ (M - countOnes (w.take (i0 + t))) :=
      Nat.mul_pos (pow_pos_of_pos (by omega) i0) (pow_pos_of_pos (by omega) _)
    exact Nat.le_of_mul_le_mul_left hrearr hpos
  · have hlt_N : N < i0 + t := by omega
    have hdrop_len : (w.drop i0).length ≤ t := by simp [List.length_drop]; omega
    let s := i0 + t - N
    have hs_lt_i0 : s ≤ i0 := by omega
    have hs_lt_N : s < N := by omega
    have hsub_len : t - (w.drop i0).length = s := by simp [List.length_drop]; omega
    have htake_rot : (rot i0 w).take t = w.drop i0 ++ w.take s := by
      rw [rot, take_append_of_length_le _ _ _ hdrop_len, hsub_len, take_take_min]
      have hmin : min s i0 = s := Nat.min_eq_left hs_lt_i0
      rw [hmin]
    have hwp_eq : countOnes ((rot i0 w).take t) =
        (M - countOnes (w.take i0)) + countOnes (w.take s) := by
      rw [htake_rot, countOnes_append_list]
      have htd := countOnes_take_drop w i0
      omega
    rw [hwp_eq]
    have hmin_s : raneyScore w i0 ≤ raneyScore w s := hi0_min s hs_lt_N
    change 2 ^ i0 * 3 ^ (M - countOnes (w.take i0)) ≤
        2 ^ s * 3 ^ (M - countOnes (w.take s)) at hmin_s
    have hws_le_M : countOnes (w.take s) ≤ M := countOnes_take_le w s
    have hmul_3ws := Nat.mul_le_mul_right (3 ^ countOnes (w.take s)) hmin_s
    have hL : 2 ^ i0 * 3 ^ (M - countOnes (w.take i0)) * 3 ^ countOnes (w.take s) =
        2 ^ i0 * 3 ^ ((M - countOnes (w.take i0)) + countOnes (w.take s)) := by
      rw [Nat.pow_add, Nat.mul_assoc]
    have hR : 2 ^ s * 3 ^ (M - countOnes (w.take s)) * 3 ^ countOnes (w.take s) =
        2 ^ s * 3 ^ M := by
      rw [Nat.mul_assoc, ← Nat.pow_add]
      have hsum : (M - countOnes (w.take s)) + countOnes (w.take s) = M := by omega
      rw [hsum]
    rw [hL, hR] at hmul_3ws
    have hstrict : 2 ^ s * 3 ^ M < 2 ^ s * 2 ^ N :=
      Nat.mul_lt_mul_of_pos_left hlt (pow_pos_of_pos (by omega) s)
    have h2sN : 2 ^ s * 2 ^ N = 2 ^ i0 * 2 ^ t := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      have hsum : s + N = i0 + t := by omega
      rw [hsum]
    have hlt_prod : 2 ^ i0 * 3 ^ ((M - countOnes (w.take i0)) + countOnes (w.take s)) <
        2 ^ i0 * 2 ^ t := by
      omega
    exact Nat.le_of_lt (lt_of_mul_lt_mul_left_c hlt_prod)

private inductive ListNodup {α : Type} : List α → Prop
  | nil : ListNodup []
  | cons {a : α} {l : List α} : a ∉ l → ListNodup l → ListNodup (a :: l)

private theorem listNodup_append {α : Type} {l1 l2 : List α}
    (h1 : ListNodup l1) (h2 : ListNodup l2) (hdisj : ∀ x, x ∈ l1 → x ∉ l2) :
    ListNodup (l1 ++ l2) := by
  induction h1 with
  | nil => exact h2
  | @cons a t ha ht ih =>
    have hnot : a ∉ t ++ l2 := by
      intro hmem
      rw [List.mem_append] at hmem
      rcases hmem with h | h
      · exact ha h
      · exact hdisj a (List.mem_cons_self) h
    have hdisj' : ∀ x, x ∈ t → x ∉ l2 := fun x hx => hdisj x (List.mem_cons_of_mem a hx)
    exact ListNodup.cons hnot (ih hdisj')

private theorem listNodup_map {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, ListNodup l → ListNodup (l.map f)
  | [], ListNodup.nil => ListNodup.nil
  | a :: t, ListNodup.cons ha ht => by
    have hnot : f a ∉ t.map f := by
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hfy⟩
      have heq := hinj y a hfy
      subst heq
      exact ha hy
    exact ListNodup.cons hnot (listNodup_map hinj ht)

private theorem listNodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, ListNodup l → ListNodup (l.filter p)
  | [], ListNodup.nil => ListNodup.nil
  | a :: t, ListNodup.cons ha ht => by
    simp only [List.filter_cons]
    cases hp : p a
    · exact listNodup_filter p ht
    · have hnot : a ∉ t.filter p := by
        intro hmem
        rw [List.mem_filter] at hmem
        exact ha hmem.1
      exact ListNodup.cons hnot (listNodup_filter p ht)

private def eraseOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseOne a xs

private theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ {l : List α}, x ∈ l → x ∈ eraseOne a l
  | [], h => by cases h
  | y :: ys, h => by
    by_cases hy : y = a
    · subst hy
      simp only [eraseOne, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hne
      · exact hmem
    · simp only [eraseOne, hy, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (mem_eraseOne_of_ne hne hmem)

private theorem length_eraseOne_of_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (eraseOne a l).length + 1 = l.length
  | [], h => by cases h
  | y :: ys, h => by
    by_cases hy : y = a
    · subst hy
      simp [eraseOne]
    · simp only [eraseOne, hy, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hy
      · have ih := length_eraseOne_of_mem hmem
        omega

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, ListNodup l1 → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length
  | [], l2, _, _ => Nat.zero_le _
  | a :: t, l2, ListNodup.cons ha ht, hsub => by
    have ha_in : a ∈ l2 := hsub a List.mem_cons_self
    have hsub_t : ∀ x, x ∈ t → x ∈ eraseOne a l2 := by
      intro x hx
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      have hx_in : x ∈ l2 := hsub x (List.mem_cons_of_mem a hx)
      exact mem_eraseOne_of_ne hne hx_in
    have ih := length_le_of_nodup_subset ht hsub_t
    have hlen : (eraseOne a l2).length + 1 = l2.length := length_eraseOne_of_mem ha_in
    simp only [List.length_cons]
    omega

private theorem allWords_length : ∀ (n : Nat) {w : List Bool}, w ∈ allWords n → w.length = n
  | 0, w, hw => by
    cases hw with
    | head => rfl
    | tail _ h => cases h
  | n + 1, w, hw => by
    rw [allWords, List.mem_append] at hw
    rcases hw with h | h <;> rw [List.mem_map] at h
    · rcases h with ⟨u, hu, rfl⟩
      rw [List.length_cons, allWords_length n hu]
    · rcases h with ⟨u, hu, rfl⟩
      rw [List.length_cons, allWords_length n hu]

private theorem mem_allWords_of_length : ∀ (n : Nat) (w : List Bool),
    w.length = n → w ∈ allWords n
  | 0, [], _ => List.mem_cons_self
  | 0, _ :: _, h => by cases h
  | n + 1, [], h => by cases h
  | n + 1, b :: u, h => by
    have hu : u.length = n := by cases h; rfl
    have hmem := mem_allWords_of_length n u hu
    rw [allWords, List.mem_append]
    cases b
    · left; exact List.mem_map.mpr ⟨u, hmem, rfl⟩
    · right; exact List.mem_map.mpr ⟨u, hmem, rfl⟩

private theorem allWords_nodup : ∀ n : Nat, ListNodup (allWords n)
  | 0 => ListNodup.cons (fun h => by cases h) ListNodup.nil
  | n + 1 => by
    have ih := allWords_nodup n
    have h0 : ListNodup ((allWords n).map (false :: ·)) :=
      listNodup_map (fun x y h => List.cons.inj h |>.2) ih
    have h1 : ListNodup ((allWords n).map (true :: ·)) :=
      listNodup_map (fun x y h => List.cons.inj h |>.2) ih
    have hdisj : ∀ x, x ∈ (allWords n).map (false :: ·) →
        x ∉ (allWords n).map (true :: ·) := by
      intro x hx1 hx2
      rw [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨u1, _, rfl⟩
      rcases hx2 with ⟨u2, _, heq⟩
      cases heq
    exact listNodup_append h0 h1 hdisj

private theorem nat_beq_iff (a b : Nat) : (a == b) = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

private theorem filter_true_countOnes_zero :
    ∀ l : List (List Bool), l.filter ((fun w => countOnes w == 0) ∘ fun x => true :: x) = []
  | [] => rfl
  | u :: us => by
    simp only [List.filter_cons, Function.comp_def, countOnes, ↓reduceIte]
    have h0 : (1 + countOnes u == 0) = false := by
      rw [Nat.add_comm 1 (countOnes u)]
      rfl
    rw [h0]
    exact filter_true_countOnes_zero us

private theorem filter_allWords_length : ∀ (n m : Nat),
    ((allWords n).filter (fun w => countOnes w == m)).length = natChoose n m
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, m => by
    rw [allWords, List.filter_append, List.length_append, List.filter_map, List.filter_map,
      List.length_map, List.length_map]
    have hlen0 : ((allWords n).filter ((fun w => countOnes w == m) ∘ fun x => false :: x)).length =
        ((allWords n).filter (fun u => countOnes u == m)).length := by
      congr 1
      apply List.filter_congr
      intro u _
      simp only [Function.comp_def, countOnes, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    cases m with
    | zero =>
      have hlen1 : ((allWords n).filter ((fun w => countOnes w == 0) ∘ fun x => true :: x)).length = 0 := by
        rw [filter_true_countOnes_zero]
        rfl
      have hnc0 : natChoose n 0 = 1 := by cases n <;> rfl
      have hnc1 : natChoose (n + 1) 0 = 1 := rfl
      rw [hlen0, hlen1, filter_allWords_length n 0, hnc0, hnc1]
    | succ m' =>
      have hlen1 : ((allWords n).filter ((fun w => countOnes w == m' + 1) ∘ fun x => true :: x)).length =
          ((allWords n).filter (fun u => countOnes u == m')).length := by
        congr 1
        apply List.filter_congr
        intro u _
        simp only [Function.comp_def, countOnes, ↓reduceIte]
        rw [Nat.add_comm 1 (countOnes u)]
        rfl
      have hnc : natChoose (n + 1) (m' + 1) = natChoose n m' + natChoose n (m' + 1) := rfl
      rw [hlen0, hlen1, filter_allWords_length n (m' + 1), filter_allWords_length n m',
        Nat.add_comm, hnc]

private theorem flatMap_const_length {α β : Type} (f : α → List β) (k : Nat)
    (hk : ∀ a, (f a).length = k) : ∀ l : List α, (l.flatMap f).length = l.length * k
  | [] => by simp
  | a :: t => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hk a,
      flatMap_const_length f k hk t, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Raney ballot lower bound: `natChoose N M ≤ N * ballotCount N M` whenever `1 ≤ N` and `3 ^ M < 2 ^ N`. -/
theorem raney_ballot_lower_bound {N M : Nat} (hN : 1 ≤ N) (hlt : 3 ^ M < 2 ^ N) :
    natChoose N M ≤ N * ballotCount N M := by
  let W := (allWords N).filter (fun w => countOnes w == M)
  let B := (allWords N).filter (fun w => countOnes w == M && isBallotWord w)
  let R := B.flatMap (fun b => (List.range N).map (fun i => rot (N - i) b))
  have hnodup_W : ListNodup W := listNodup_filter _ (allWords_nodup N)
  have hsub : ∀ w, w ∈ W → w ∈ R := by
    intro w hw
    rw [List.mem_filter] at hw
    rcases hw with ⟨hw_all, hw_ones⟩
    have hw_len : w.length = N := allWords_length N hw_all
    have hw_M : countOnes w = M := (nat_beq_iff (countOnes w) M).mp hw_ones
    have hlt_w : 3 ^ countOnes w < 2 ^ w.length := by rw [hw_len, hw_M]; exact hlt
    have hlen_w : 1 ≤ w.length := by rw [hw_len]; exact hN
    rcases raney_cyclic_rotation w hlen_w hlt_w with ⟨i, hi_lt, hi_bal⟩
    have hi_N : i < N := by rw [← hw_len]; exact hi_lt
    let b := rot i w
    have hb_len : b.length = N := by rw [rot_length, hw_len]
    have hb_in_B : b ∈ B := by
      rw [List.mem_filter]
      refine ⟨mem_allWords_of_length N b hb_len, ?_⟩
      simp only [Bool.and_eq_true, nat_beq_iff]
      exact ⟨by rw [rot_countOnes, hw_M], hi_bal⟩
    rw [List.mem_flatMap]
    refine ⟨b, hb_in_B, ?_⟩
    rw [List.mem_map]
    refine ⟨i, List.mem_range.mpr hi_N, ?_⟩
    have hinv := rot_inv w hi_lt
    rw [hw_len] at hinv
    exact hinv
  have hlen_le := length_le_of_nodup_subset hnodup_W hsub
  have hW_len : W.length = natChoose N M := filter_allWords_length N M
  have hR_len : R.length = B.length * N := by
    apply flatMap_const_length
    intro b
    simp [List.length_map, List.length_range]
  have hB_len : B.length = ballotCount N M := rfl
  rw [hW_len, hR_len, hB_len, Nat.mul_comm] at hlen_le
  exact hlen_le

/-! ## Section 5 — Kernel-Checked `decide` Witnesses -/

private def diamondVertices (k m c : Nat) : List (Nat × Nat) :=
  (List.range (k - c + 1)).flatMap fun t =>
    (List.range (m - c + 1)).filterMap fun w =>
      if t - w ≤ k - m && 3 ^ w ≤ 2 ^ t then some (t, w) else none

private def diamondResidues (k m c : Nat) : List Nat :=
  (diamondVertices k m c).map fun (t, w) => 2 ^ (k - c - t) * 3 ^ w

private def bridgeResidues (k m c inv2 : Nat) : List Nat :=
  let d := 2 ^ k - 3 ^ m
  (List.range (c - 1)).map fun idx =>
    let j := idx + 1
    (inv2 ^ j * 3 ^ (m - c + j)) % d

private def diamondBudgetOk (k m c : Nat) : Bool :=
  let d := 2 ^ k - 3 ^ m
  (diamondVertices k m c).all fun (t, w) =>
    let z := 2 ^ (k - c - t) * 3 ^ w
    decide (5 * z < d) &&
      (if t < k - c then decide (z % 2 = 0) && decide (6 * k * (z / 2) ≤ d)
       else decide (w = m - c))

private def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

private def disjointLists (xs ys : List Nat) : Bool :=
  xs.all fun x => !ys.contains x

/-- Kernel `decide` witness for `k = 12, m = 6, c = 6` (`d = 3367`, `inv2 = 1684`):
verifies parameter bounds, `B_0(k)` smallness & phase budget (`diamondBudgetOk`),
bridge disjointness, `j = 0..c-1` `step0` exclusion (including `b_0 = v_* = 3 ^ (m - c)`),
and Raney lower bound `natChoose 6 0 ≤ 6 * ballotCount 6 0`. -/
theorem witness_h008_d3367_loose :
    let k := 12
    let m := 6
    let c := 6
    let d := 2 ^ k - 3 ^ m
    let inv2 := 1684
    let b0 := diamondResidues k m c
    let br := bridgeResidues k m c inv2
    d = 3367 ∧
    (inv2 * 2) % d = 1 ∧
    3 ^ (m + 1) ≤ 2 ^ k ∧
    9 * k ≤ 2 * 2 ^ c ∧
    diamondBudgetOk k m c = true ∧
    allDistinct b0 = true ∧
    allDistinct br = true ∧
    disjointLists b0 br = true ∧
    ((3 ^ (m - c) :: br).all fun b =>
      !b0.contains (step0 inv2 d b) && !br.contains (step0 inv2 d b)) = true ∧
    natChoose (k - c) (m - c) ≤ (k - c) * ballotCount (k - c) (m - c) := by
  decide

/-- Kernel `decide` witness for `k = 16, m = 9, c = 7` (`d = 45853`, `inv2 = 22927`):
verifies parameter bounds, `B_0(k)` smallness & phase budget (`diamondBudgetOk`),
bridge disjointness, `j = 0..c-1` `step0` exclusion (including `b_0 = v_* = 3 ^ (m - c)`),
and Raney lower bound `natChoose 9 2 ≤ 9 * ballotCount 9 2`. -/
theorem witness_h008_d45853_loose :
    let k := 16
    let m := 9
    let c := 7
    let d := 2 ^ k - 3 ^ m
    let inv2 := 22927
    let b0 := diamondResidues k m c
    let br := bridgeResidues k m c inv2
    d = 45853 ∧
    (inv2 * 2) % d = 1 ∧
    3 ^ (m + 1) ≤ 2 ^ k ∧
    9 * k ≤ 2 * 2 ^ c ∧
    diamondBudgetOk k m c = true ∧
    allDistinct b0 = true ∧
    allDistinct br = true ∧
    disjointLists b0 br = true ∧
    ((3 ^ (m - c) :: br).all fun b =>
      !b0.contains (step0 inv2 d b) && !br.contains (step0 inv2 d b)) = true ∧
    natChoose (k - c) (m - c) ≤ (k - c) * ballotCount (k - c) (m - c) := by
  decide

end CollatzLab.H008
