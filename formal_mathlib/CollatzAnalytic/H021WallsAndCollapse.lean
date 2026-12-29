module

public import CollatzAnalytic.H020MultistepNoGoAndLpBridges

@[expose] public section

/-!
# H021 Part 1 — Wall 8 (AEP / Total-Sum Slice `L^∞` & `L^p` Blowup), Jensen Collapse of `SparseWordKernelLpQ`, `W7` Range Subspace No-Go, and `0-1` Dichotomy of `LowerCoreWitnessQ`

This module formalizes the four structural walls and collapses from the Ronda 2 blackboard
screen of `collatz-lab`:

1. **Wall 8 (`W8-L∞` and `W8-Lp` — Exponential Blowup of Exact-Sum and AEP-Typical Slices):**
   - Proves the exact Stirling-free binomial mode lower bound
     `((N + 1 : ℝ)⁻¹) ≤ Nat.choose N M * (M / N)^M * (1 - M / N)^(N - M)` (`0 < M < N`) and
     the elementary quadratic KL upper bound `D_KL(u ‖ ρ) ≤ (u - ρ)^2 / (ρ * (1 - ρ))`.
   - Splits length-`n` words `w = b ++ u` by their length-`k` prefix `b` (which determines the
     residue cylinder mod `q^k`) to prove the unconditional non-asymptotic floors on the exact
     total-sum slice `sumSliceWords n s`:
     - **`W8-L∞`**: `∃ y, (q * ρ)^k * C(s + n - k - 1, n - k - 1) * ρ^(n-k) * (1 - ρ)^s ≤ piRestrict q ρ n (sumSliceWords n s) y`.
     - **`W8-Lp`**: `q^((p-1)k) * C(b + k - 1, k - 1) * (ρ^k (1 - ρ)^b)^p * (C(s - b + n - k - 1, n - k - 1) ρ^(n-k) (1 - ρ)^(s-b))^p ≤ ringLpPow q n p (piRestrict q ρ n (sumSliceWords n s))`.
   - Deduces exponential blowup on every AEP-typical band `aepBandWords n ρ ε` whenever
     `1 < q * ρ` (`L^∞`, all odd `q ≥ 3` at `ρ_crit(q)`) or `1 < alphaP q ρ p` (`L^p`, in
     particular `q = 5, p = 2, ρ = rhoCrit 5`).
2. **Jensen Collapse of `SparseWordKernelLpQ` (`S3-Lp` Collapse):**
   - Proves the exact mean identity
     `ringMeanQ q m (familyKernelMassZMod q ρ s d m y) = familyDensityZMod q ρ s d (projZMod ... y)`
     and hence `familyDensityZMod q ρ s d y₀ ≤ ringLpNorm q m p (familyKernelMassZMod ... y)`
     for every `1 ≤ p` and every lift `y` of `y₀`.
   - Deduces that `SparseWordKernelLpQ` (`L^∞_y L^p_z`) for any `1 ≤ p` implies the full
     pointwise `L^∞` polynomial bound on `familyDensityZMod` over `selectedPrefixesQ`.
3. **`W7` Range Subspace Corollary:**
   - Proves `ringDensityQ` exponential blowup at the `0`-word spike (`(q * ρ)^k ≤ max ringDensityQ`),
     non-constancy of `ringDensityQ q ρ (m + 1)` on mod-`q^m` fibers whenever `1 < q * ρ`, strict
     monotonicity `‖π_m‖_{L^p} < ‖π_{m+1}‖_{L^p}` for `1 < p`, and the range no-go:
     for every `m ≥ 1`, `P_1` restricted to `P_m(V_{n-m})` has asymptotic `L^p` norm
     `≥ ‖π_{m+1}‖_{L^p} / ‖π_m‖_{L^p} > 1`.
4. **Exact `0-1` Dichotomy of `LowerCoreWitnessQ`:**
   - For every odd non-Wieferich prime `q ≥ 5` and `1 < lam`, proves the equivalence:
     `Nonempty (LowerCoreWitnessQ q _ lam)`
     `↔ ∃ δ > 0, ∀ k hk i, δ ≤ tiltedDensity_q q k k _ hk lam i`
     `↔ ∃ δ > 0, ∀ k hk, δ ≤ minTiltedDensity_q q k _ hk lam`.
-/

noncomputable section

open scoped BigOperators Topology Classical
open Finset Filter Topology Set

namespace CollatzAnalytic

open ZAdic

private lemma neZero_of_one_le_h21 {q : ℕ} (hq : 1 ≤ q) : NeZero q := ⟨by omega⟩
private lemma neZero_pow_of_one_le_h21 {q : ℕ} (hq : 1 ≤ q) (k : ℕ) : NeZero (q ^ k) :=
  ⟨pow_ne_zero k (by omega)⟩

private def finConsEquivH21 (m : ℕ) : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) where
  toFun := fun p => Fin.cons p.1 p.2
  invFun := fun w => (w 0, fun i => w i.succ)
  left_inv := fun ⟨a, w⟩ => by ext <;> simp
  right_inv := fun w => by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-! ## Section 1 — Elementary Stirling-Free Binomial Mode Bound & Quadratic KL Bound -/

/-- Exact binary KL divergence `D_KL(u ‖ ρ) = u log(u/ρ) + (1 - u) log((1-u)/(1-ρ))`. -/
def binKL (u ρ : ℝ) : ℝ :=
  u * Real.log (u / ρ) + (1 - u) * Real.log ((1 - u) / (1 - ρ))

/-- Elementary quadratic upper bound `D_KL(u ‖ ρ) ≤ (u - ρ)^2 / (ρ * (1 - ρ))` for `u, ρ ∈ (0, 1)`. -/
theorem binKL_le_sq_div {u ρ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    binKL u ρ ≤ (u - ρ) ^ 2 / (ρ * (1 - ρ)) := by
  unfold binKL
  have h1 : Real.log (u / ρ) ≤ u / ρ - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hρ0)
  have h2 : Real.log ((1 - u) / (1 - ρ)) ≤ (1 - u) / (1 - ρ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have hmul1 : u * Real.log (u / ρ) ≤ u * (u / ρ - 1) :=
    mul_le_mul_of_nonneg_left h1 hu0.le
  have hmul2 : (1 - u) * Real.log ((1 - u) / (1 - ρ)) ≤ (1 - u) * ((1 - u) / (1 - ρ) - 1) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have halg : u * (u / ρ - 1) + (1 - u) * ((1 - u) / (1 - ρ) - 1) =
      (u - ρ) ^ 2 / (ρ * (1 - ρ)) := by
    have hρne : ρ ≠ 0 := hρ0.ne'
    have h1ρne : 1 - ρ ≠ 0 := by linarith
    field_simp [hρne, h1ρne]
    ring
  linarith

/-- Stirling-free binomial mode lower bound: for `0 < M < N` with `r = M / N`,
`(N + 1)⁻¹ ≤ C(N, M) * r^M * (1 - r)^(N - M)`. -/
theorem inv_succ_le_choose_mul_mode_pow {N M : ℕ} (hM0 : 0 < M) (hMN : M < N) :
    ((N + 1 : ℕ) : ℝ)⁻¹ ≤
      (Nat.choose N M : ℝ) * ((M : ℝ) / (N : ℝ)) ^ M * (1 - (M : ℝ) / (N : ℝ)) ^ (N - M) := by
  have hN_nat : 0 < N := lt_trans hM0 hMN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_nat
  set r : ℝ := (M : ℝ) / (N : ℝ)
  have hr0 : 0 < r := div_pos (by exact_mod_cast hM0) hN0
  have hr1 : r < 1 := (div_lt_one hN0).mpr (by exact_mod_cast hMN)
  have hr_mul : r * ((N : ℝ) + 1) = (M : ℝ) + r := by
    dsimp only [r]
    rw [mul_add, mul_one, div_mul_cancel₀ _ hN0.ne']
  let t : ℕ → ℝ := fun j => (Nat.choose N j : ℝ) * r ^ j * (1 - r) ^ (N - j)
  have hstep_le : ∀ j : ℕ, j < M → t j ≤ t (j + 1) := by
    intro j hj
    have hcho : (Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N j
    have hpow_sub : (1 - r) ^ (N - j) = (1 - r) ^ (N - (j + 1)) * (1 - r) := by
      rw [← pow_succ, show N - (j + 1) + 1 = N - j by omega]
    have hratio : ((j + 1 : ℕ) : ℝ) * (1 - r) ≤ ((N - j : ℕ) : ℝ) * r := by
      have hsub : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
      have hjM : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
      rw [hsub]
      have hdiff : ((N : ℝ) - (j : ℝ)) * r - ((j + 1 : ℕ) : ℝ) * (1 - r) =
          r * ((N : ℝ) + 1) - ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hpos_j1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hlhs : t j * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose N j : ℝ) * r ^ j * (1 - r) ^ (N - (j + 1)) * (((j + 1 : ℕ) : ℝ) * (1 - r)) := by
      dsimp only [t]; rw [hpow_sub]; ring
    have hrhs : t (j + 1) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose N j : ℝ) * r ^ j * (1 - r) ^ (N - (j + 1)) * (((N - j : ℕ) : ℝ) * r) := by
      dsimp only [t]
      calc
        (Nat.choose N (j + 1) : ℝ) * r ^ (j + 1) * (1 - r) ^ (N - (j + 1)) * ((j + 1 : ℕ) : ℝ)
          = ((Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * r ^ (j + 1) * (1 - r) ^ (N - (j + 1)) := by ring
        _ = ((Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ)) * (r ^ j * r) * (1 - r) ^ (N - (j + 1)) := by
              rw [hcho, pow_succ]
        _ = _ := by ring
    have hmul : t j * ((j + 1 : ℕ) : ℝ) ≤ t (j + 1) * ((j + 1 : ℕ) : ℝ) := by
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_left hratio
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0.le _))
          (pow_nonneg (by linarith) _))
    exact le_of_mul_le_mul_right hmul hpos_j1
  have hstep_ge : ∀ j : ℕ, M ≤ j → j < N → t (j + 1) ≤ t j := by
    intro j hjM hjN
    have hcho : (Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N j
    have hpow_sub : (1 - r) ^ (N - j) = (1 - r) ^ (N - (j + 1)) * (1 - r) := by
      rw [← pow_succ, show N - (j + 1) + 1 = N - j by omega]
    have hratio : ((N - j : ℕ) : ℝ) * r ≤ ((j + 1 : ℕ) : ℝ) * (1 - r) := by
      have hsub : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
      have hMj : (M : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjM
      rw [hsub]
      have hdiff : ((j + 1 : ℕ) : ℝ) * (1 - r) - ((N : ℝ) - (j : ℝ)) * r =
          ((j : ℝ) + 1) - r * ((N : ℝ) + 1) := by push_cast; ring
      linarith
    have hpos_j1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hlhs : t j * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose N j : ℝ) * r ^ j * (1 - r) ^ (N - (j + 1)) * (((j + 1 : ℕ) : ℝ) * (1 - r)) := by
      dsimp only [t]; rw [hpow_sub]; ring
    have hrhs : t (j + 1) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose N j : ℝ) * r ^ j * (1 - r) ^ (N - (j + 1)) * (((N - j : ℕ) : ℝ) * r) := by
      dsimp only [t]
      calc
        (Nat.choose N (j + 1) : ℝ) * r ^ (j + 1) * (1 - r) ^ (N - (j + 1)) * ((j + 1 : ℕ) : ℝ)
          = ((Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * r ^ (j + 1) * (1 - r) ^ (N - (j + 1)) := by ring
        _ = ((Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ)) * (r ^ j * r) * (1 - r) ^ (N - (j + 1)) := by
              rw [hcho, pow_succ]
        _ = _ := by ring
    have hmul : t (j + 1) * ((j + 1 : ℕ) : ℝ) ≤ t j * ((j + 1 : ℕ) : ℝ) := by
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_left hratio
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0.le _))
          (pow_nonneg (by linarith) _))
    exact le_of_mul_le_mul_right hmul hpos_j1
  have hle_left : ∀ d : ℕ, d ≤ M → t (M - d) ≤ t M := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 : t (M - (d + 1)) ≤ t (M - (d + 1) + 1) := hstep_le (M - (d + 1)) (by omega)
      have h2 : M - (d + 1) + 1 = M - d := by omega
      rw [h2] at h1
      exact le_trans h1 (ih (by omega))
  have hle_right : ∀ d : ℕ, M + d ≤ N → t (M + d) ≤ t M := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 : t (M + d + 1) ≤ t (M + d) := hstep_ge (M + d) (by omega) (by omega)
      exact le_trans h1 (ih (by omega))
  have hmax : ∀ j ∈ Finset.range (N + 1), t j ≤ t M := by
    intro j hj
    have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hle : j ≤ M
    · have := hle_left (M - j) (Nat.sub_le M j)
      rwa [Nat.sub_sub_self hle] at this
    · have := hle_right (j - M) (by omega)
      rwa [Nat.add_sub_of_le (by omega)] at this
  have hsum_one : ∑ j ∈ Finset.range (N + 1), t j = 1 := by
    calc
      ∑ j ∈ Finset.range (N + 1), t j
        = ∑ j ∈ Finset.range (N + 1), r ^ j * (1 - r) ^ (N - j) * (Nat.choose N j : ℝ) :=
            Finset.sum_congr rfl fun j _ => by dsimp only [t]; ring
      _ = (r + (1 - r)) ^ N := (add_pow r (1 - r) N).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hle_sum : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * t M := by
    calc
      (1 : ℝ) = ∑ j ∈ Finset.range (N + 1), t j := hsum_one.symm
      _ ≤ ∑ _j ∈ Finset.range (N + 1), t M := Finset.sum_le_sum hmax
      _ = ((N + 1 : ℕ) : ℝ) * t M := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  exact (inv_le_iff_one_le_mul₀' hN1_pos).mpr hle_sum

/-- Negative-binomial probability lower bound via `binKL`:
for `2 ≤ m`, `1 ≤ s`, `ρ ∈ (0, 1)`, writing `N = s + m - 1` and `u = (m - 1) / N`,
`(ρ / (s + m)) * exp (-N * binKL u ρ) ≤ C(s + m - 1, m - 1) * ρ^m * (1 - ρ)^s`. -/
theorem negBinom_prob_ge_exp_binKL {m s : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let N : ℕ := s + m - 1
    let u : ℝ := ((m - 1 : ℕ) : ℝ) / (N : ℝ)
    (ρ / ((s + m : ℕ) : ℝ)) * Real.exp (-(N : ℝ) * binKL u ρ) ≤
      (Nat.choose N (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ s := by
  intro N u
  have hM0 : 0 < m - 1 := by omega
  have hMN : m - 1 < N := by omega
  have hN_sub : N - (m - 1) = s := by omega
  have hN_nat : 0 < N := lt_trans hM0 hMN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_nat
  have hu0 : 0 < u := div_pos (by exact_mod_cast hM0) hN_pos
  have hu1 : u < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hMN)
  have h1u : 1 - u = (s : ℝ) / (N : ℝ) := by
    dsimp only [u]
    have hcast : (N : ℝ) = (s : ℝ) + ((m - 1 : ℕ) : ℝ) := by
      have : N = s + (m - 1) := by omega
      exact_mod_cast this
    field_simp [hN_pos.ne']
    linarith
  have hmode := inv_succ_le_choose_mul_mode_pow hM0 hMN
  rw [hN_sub] at hmode
  have hexp_eq :
      Real.exp (-(N : ℝ) * binKL u ρ) =
        (ρ / u) ^ (m - 1) * ((1 - ρ) / (1 - u)) ^ s := by
    have hN_u : (N : ℝ) * u = ((m - 1 : ℕ) : ℝ) := by
      dsimp only [u]; field_simp [hN_pos.ne']
    have hN_1u : (N : ℝ) * (1 - u) = (s : ℝ) := by
      rw [h1u]; field_simp [hN_pos.ne']
    have hlog1 : Real.log (u / ρ) = -Real.log (ρ / u) := by
      rw [← Real.log_inv, inv_div]
    have hlog2 : Real.log ((1 - u) / (1 - ρ)) = -Real.log ((1 - ρ) / (1 - u)) := by
      rw [← Real.log_inv, inv_div]
    have harg : -(N : ℝ) * binKL u ρ =
        ((m - 1 : ℕ) : ℝ) * Real.log (ρ / u) + (s : ℝ) * Real.log ((1 - ρ) / (1 - u)) := by
      unfold binKL
      rw [hlog1, hlog2]
      calc
        -(N : ℝ) * (u * -Real.log (ρ / u) + (1 - u) * -Real.log ((1 - ρ) / (1 - u)))
          = ((N : ℝ) * u) * Real.log (ρ / u) + ((N : ℝ) * (1 - u)) * Real.log ((1 - ρ) / (1 - u)) := by ring
        _ = _ := by rw [hN_u, hN_1u]
    rw [harg, Real.exp_add,
      show ((m - 1 : ℕ) : ℝ) * Real.log (ρ / u) = Real.log ((ρ / u) ^ (m - 1)) by
        rw [Real.log_pow],
      show (s : ℝ) * Real.log ((1 - ρ) / (1 - u)) = Real.log (((1 - ρ) / (1 - u)) ^ s) by
        rw [Real.log_pow],
      Real.exp_log (pow_pos (div_pos hρ0 hu0) _),
      Real.exp_log (pow_pos (div_pos (by linarith) (by linarith)) _)]
  rw [hexp_eq]
  have hN1 : N + 1 = s + m := by omega
  have hpow_m : ρ ^ m = ρ * ρ ^ (m - 1) := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hrhs_eq :
      (Nat.choose N (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ s =
        ρ * ((Nat.choose N (m - 1) : ℝ) * u ^ (m - 1) * (1 - u) ^ s) *
          ((ρ / u) ^ (m - 1) * ((1 - ρ) / (1 - u)) ^ s) := by
    have hu_cancel : u ^ (m - 1) * (ρ / u) ^ (m - 1) = ρ ^ (m - 1) := by
      rw [← mul_pow, mul_div_cancel₀ _ hu0.ne']
    have h1u_cancel : (1 - u) ^ s * ((1 - ρ) / (1 - u)) ^ s = (1 - ρ) ^ s := by
      rw [← mul_pow, mul_div_cancel₀ _ (by linarith)]
    calc
      (Nat.choose N (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ s
        = (Nat.choose N (m - 1) : ℝ) * (ρ * ρ ^ (m - 1)) * (1 - ρ) ^ s := by rw [hpow_m]
      _ = (Nat.choose N (m - 1) : ℝ) * (ρ * (u ^ (m - 1) * (ρ / u) ^ (m - 1))) *
            ((1 - u) ^ s * ((1 - ρ) / (1 - u)) ^ s) := by rw [hu_cancel, h1u_cancel]
      _ = _ := by ring
  rw [hrhs_eq, div_eq_mul_inv, ← hN1]
  have hfac_nn : 0 ≤ (ρ / u) ^ (m - 1) * ((1 - ρ) / (1 - u)) ^ s :=
    mul_nonneg (pow_nonneg (div_nonneg hρ0.le hu0.le) _)
      (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)
  dsimp only [u]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmode hρ0.le) hfac_nn

/-! ## Section 2 — Wall 8 (`W8-L∞` and `W8-Lp`): Exact-Sum & AEP-Typical Slice Blowup -/

/-- Exact total-sum slice of length-`n` gap tuples `w : Fin n → ℕ` with `∑ i, w i = s`. -/
def sumSliceWords (n s : ℕ) : Set (Fin n → ℕ) :=
  {w : Fin n → ℕ | ∑ i : Fin n, w i = s}

/-- Finite `Finset` of length-`n` gap tuples with exact sum `s`. -/
def sumSliceFinset (n s : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (s + 1))).filter (fun w => ∑ i : Fin n, w i = s)

lemma mem_sumSliceFinset_iff {n s : ℕ} {w : Fin n → ℕ} :
    w ∈ sumSliceFinset n s ↔ ∑ i : Fin n, w i = s := by
  unfold sumSliceFinset
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun i => Finset.mem_range.mpr ?_, hsum⟩
    have hle : w i ≤ ∑ j : Fin n, w j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Exact stars-and-bars cardinality: `|sumSliceFinset k s| = C(s + k - 1, k - 1)` for `1 ≤ k`. -/
theorem card_sumSliceFinset : ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ),
    (sumSliceFinset k s).card = Nat.choose (s + k - 1) (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro s
    have hcard : (sumSliceFinset 1 s).card = 1 := by
      refine Finset.card_eq_one.mpr ⟨fun _ => s, ?_⟩
      ext w
      rw [mem_sumSliceFinset_iff, Finset.mem_singleton]
      constructor
      · intro hw
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simpa using hw
      · rintro rfl; simp
    simp [hcard]
  | succ k hk ih =>
    intro s
    have hpart : (sumSliceFinset (k + 1) s).card =
        ∑ a ∈ Finset.range (s + 1), (sumSliceFinset k (s - a)).card := by
      have hbi : (sumSliceFinset (k + 1) s).card =
          ((Finset.range (s + 1)).sigma (fun a => sumSliceFinset k (s - a))).card := by
        refine Finset.card_bij
          (fun (w : Fin (k + 1) → ℕ) _ => ⟨w 0, fun i : Fin k => w i.succ⟩)
          ?_ ?_ ?_
        · intro w hw
          rw [mem_sumSliceFinset_iff, Fin.sum_univ_succ] at hw
          rw [Finset.mem_sigma, Finset.mem_range, mem_sumSliceFinset_iff]
          dsimp only
          set rest : ℕ := ∑ i : Fin k, w i.succ
          exact ⟨by omega, by omega⟩
        · intro w₁ _ w₂ _ h
          have h0 : w₁ 0 = w₂ 0 := congrArg Sigma.fst h
          have htail : (fun i : Fin k => w₁ i.succ) = (fun i : Fin k => w₂ i.succ) :=
            eq_of_heq (Sigma.ext_iff.mp h).2
          funext i
          refine Fin.cases h0 (fun j => congrFun htail j) i
        · intro ⟨a, u⟩ hu
          rw [Finset.mem_sigma, Finset.mem_range, mem_sumSliceFinset_iff] at hu
          refine ⟨Fin.cons a u, ?_, ?_⟩
          · rw [mem_sumSliceFinset_iff, Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            set rest : ℕ := ∑ i : Fin k, u i
            have hrest : rest = s - a := hu.2
            have ha : a < s + 1 := hu.1
            omega
          · ext <;> simp
      rw [hbi, Finset.card_sigma]
    rw [hpart]
    have hsum_cho : ∑ a ∈ Finset.range (s + 1), (sumSliceFinset k (s - a)).card =
        ∑ t ∈ Finset.range (s + 1), Nat.choose (t + k - 1) (k - 1) := by
      have hrew : ∑ a ∈ Finset.range (s + 1), (sumSliceFinset k (s - a)).card =
          ∑ a ∈ Finset.range (s + 1), Nat.choose (s - a + k - 1) (k - 1) :=
        Finset.sum_congr rfl fun a _ => ih (s - a)
      rw [hrew]
      refine Finset.sum_bij (fun a _ => s - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_range] at ha₁ ha₂; omega
      · intro t ht; rw [Finset.mem_range] at ht; exact ⟨s - t, Finset.mem_range.mpr (by omega), by omega⟩
      · intro a _; rfl
    rw [hsum_cho]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    clear hpart hsum_cho ih hk
    induction s with
    | zero =>
      simp
    | succ s ihs =>
      rw [Finset.sum_range_succ, ihs]
      have h1 : s + (k'.succ + 1) - 1 = s + k' + 1 := by omega
      have h2 : s + 1 + k'.succ - 1 = s + k' + 1 := by omega
      have h3 : s + 1 + (k'.succ + 1) - 1 = (s + k' + 1) + 1 := by omega
      have h4 : k'.succ - 1 = k' := by omega
      have h5 : k'.succ + 1 - 1 = k' + 1 := by omega
      rw [h1, h2, h3, h4, h5, add_comm]
      exact (Nat.choose_succ_succ (s + k' + 1) k').symm

/-- AEP-typical total-sum band around the mean `((1 - ρ) / ρ) * n` with relative tolerance `ε`. -/
def aepBandWords (n : ℕ) (ρ ε : ℝ) : Set (Fin n → ℕ) :=
  {w : Fin n → ℕ | |((∑ i : Fin n, w i : ℕ) : ℝ) - ((1 - ρ) / ρ) * (n : ℝ)| ≤ ε * (n : ℝ)}

/-- Critical `L^p` diagonal moment factor `α_p(q, ρ) = q^(p-1) * ρ^p / (1 - (1 - ρ)^p)`. -/
def alphaP (q : ℕ) (ρ p : ℝ) : ℝ :=
  (q : ℝ) ^ (p - 1) * ρ ^ p / (1 - (1 - ρ) ^ p)

private lemma wordLenTransportZMod_one_nonneg {q n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (w : Fin n → ℕ) (y : ZMod (q ^ (0 + n))) :
    0 ≤ wordLenTransportZMod q ρ n 0 w (fun _ => 1) y := by
  unfold wordLenTransportZMod wordTransportZMod
  refine mul_nonneg (mul_nonneg (by positivity) (wordProbQ_nonneg hρ0 hρ1 _)) ?_
  cases wordStepZMod q (List.ofFn w) 0 _ with
  | none => simp
  | some _ => norm_num

/-- Monotonicity of `piRestrict` in the word set `S` for `ρ ∈ (0, 1)`. -/
lemma piRestrict_mono {q n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {S₁ S₂ : Set (Fin n → ℕ)} (hsub : S₁ ⊆ S₂) (y : ZMod (q ^ n)) :
    piRestrict q ρ n S₁ y ≤ piRestrict q ρ n S₂ y := by
  unfold piRestrict syracuseTransferRestrictZMod
  have hnn : ∀ w : Fin n → ℕ, 0 ≤ wordLenTransportZMod q ρ n 0 w (fun _ => 1)
      (castZModPow (Nat.zero_add n).symm y) := fun w =>
    wordLenTransportZMod_one_nonneg hρ0.le hρ1.le w _
  have hs1 : Summable (fun w : Fin n → ℕ => if w ∈ S₁ then
      wordLenTransportZMod q ρ n 0 w (fun _ => 1) (castZModPow (Nat.zero_add n).symm y) else 0) :=
    Summable.of_nonneg_of_le (fun w => by split_ifs <;> [exact hnn w; exact le_rfl])
      (fun w => by split_ifs <;> [exact le_rfl; exact hnn w])
      (summable_wordLenTransportZMod hρ0 hρ1 n 0 (fun _ => 1) _)
  have hs2 : Summable (fun w : Fin n → ℕ => if w ∈ S₂ then
      wordLenTransportZMod q ρ n 0 w (fun _ => 1) (castZModPow (Nat.zero_add n).symm y) else 0) :=
    Summable.of_nonneg_of_le (fun w => by split_ifs <;> [exact hnn w; exact le_rfl])
      (fun w => by split_ifs <;> [exact le_rfl; exact hnn w])
      (summable_wordLenTransportZMod hρ0 hρ1 n 0 (fun _ => 1) _)
  exact hs1.tsum_le_tsum (fun w => by
    by_cases h1 : w ∈ S₁
    · simp [h1, hsub h1]
    · by_cases h2 : w ∈ S₂
      · simp only [h1, h2, ↓reduceIte]; exact hnn w
      · simp [h1, h2]) hs2

/-- Exact finite-sum formula for `piRestrict` when `S` is the coercion of a `Finset`. -/
lemma piRestrict_finset {q n : ℕ} (ρ : ℝ) (F : Finset (Fin n → ℕ)) (y : ZMod (q ^ n)) :
    piRestrict q ρ n (F : Set (Fin n → ℕ)) y =
      ∑ w ∈ F, wordLenTransportZMod q ρ n 0 w (fun _ => 1) (castZModPow (Nat.zero_add n).symm y) := by
  unfold piRestrict syracuseTransferRestrictZMod
  rw [tsum_eq_sum (s := F) (fun w hw => by simp [hw])]
  refine Finset.sum_congr rfl fun w hw => by simp [hw]

/-- Helper: every length-`n` word `w` hits a unique residue in `ZMod (q^(m + |w|))`
mapping to `z : ZMod (q^m)` under `wordStepZMod`. -/
def invWordZMod (q : ℕ) : (w : List ℕ) → (m : ℕ) → ZMod (q ^ m) → ZMod (q ^ (m + w.length))
  | [], _, z => z
  | a :: w, m, z => invStepZMod q (m + w.length) a (invWordZMod q w m z)

lemma wordStepZMod_eq_some_invWord_iff {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    ∀ (w : List ℕ) (m : ℕ) (y : ZMod (q ^ (m + w.length))) (z : ZMod (q ^ m)),
      wordStepZMod q w m y = some z ↔ y = invWordZMod q w m z
  | [], m, y, z => by simp [wordStepZMod, invWordZMod]
  | a :: w, m, y, z => by
    simp only [wordStepZMod, invWordZMod]
    constructor
    · intro h
      cases hs : stepZMod q (m + w.length) a y with
      | none => simp [hs] at h
      | some y' =>
        simp [hs] at h
        have hy' := (wordStepZMod_eq_some_invWord_iff hq hq3 w m y' z).mp h
        subst hy'
        exact (stepZMod_eq_some_iff hq hq3 a y _).mp hs
    · rintro rfl
      have hs : stepZMod q (m + w.length) a (invStepZMod q (m + w.length) a (invWordZMod q w m z)) =
          some (invWordZMod q w m z) := (stepZMod_eq_some_iff hq hq3 a _ _).mpr rfl
      rw [hs, Option.bind_some]
      exact (wordStepZMod_eq_some_invWord_iff hq hq3 w m _ z).mpr rfl

/-- Exact prefix projection of `invWordZMod`: for `w = b ++ u`, `invWordZMod (b ++ u) 0 0 mod q^|b|`
equals `invWordZMod b 0 0` (independent of `u`). -/
lemma projZMod_invWordZMod_append {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (b u : List ℕ) :
    projZMod q (0 + (b ++ u).length) (0 + b.length) (by simp)
      (invWordZMod q (b ++ u) 0 0) = invWordZMod q b 0 0 := by
  have : Subsingleton (ZMod (q ^ 0)) := subsingleton_zmod_pow_zero q
  have hstep : wordStepZMod q (b ++ u) 0 (invWordZMod q (b ++ u) 0 0) = some 0 :=
    (wordStepZMod_eq_some_invWord_iff hq hq3 (b ++ u) 0 _ 0).mpr rfl
  rw [wordStepZMod_append] at hstep
  cases hb : wordStepZMod q b (0 + u.length)
      (castZModPow (by rw [List.length_append, Nat.add_assoc, Nat.add_comm b.length u.length,
        ← Nat.add_assoc]) (invWordZMod q (b ++ u) 0 0)) with
  | none => simp [hb] at hstep
  | some z =>
    have hproj := projZMod_wordStepZMod (q := q) hq3 b (n := 0 + u.length) (m := 0) (Nat.zero_le _)
      (castZModPow (by rw [List.length_append, Nat.add_assoc, Nat.add_comm b.length u.length,
        ← Nat.add_assoc]) (invWordZMod q (b ++ u) 0 0))
    rw [hb, Option.map_some, projZMod_castZModPow] at hproj
    have hz0 : projZMod q (0 + u.length) 0 (Nat.zero_le _) z = (0 : ZMod (q ^ 0)) :=
      Subsingleton.elim _ _
    rw [hz0] at hproj
    exact (wordStepZMod_eq_some_invWord_iff hq hq3 b 0 _ 0).mp hproj.symm

/-- Concatenating `b : Fin k → ℕ` and `u : Fin m → ℕ` into `Fin (k + m) → ℕ`. -/
def joinFinTuple {k m : ℕ} (b : Fin k → ℕ) (u : Fin m → ℕ) : Fin (k + m) → ℕ :=
  Fin.append b u

lemma list_ofFn_joinFinTuple {k m : ℕ} (b : Fin k → ℕ) (u : Fin m → ℕ) :
    List.ofFn (joinFinTuple b u) = List.ofFn b ++ List.ofFn u := by
  unfold joinFinTuple
  rw [List.ofFn_add]
  congr 1
  · ext i; simp
  · ext j; simp [Fin.append_right]

lemma sum_joinFinTuple {k m : ℕ} (b : Fin k → ℕ) (u : Fin m → ℕ) :
    ∑ i : Fin (k + m), joinFinTuple b u i = (∑ i : Fin k, b i) + ∑ j : Fin m, u j := by
  unfold joinFinTuple
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ => by simp [Fin.append_right]

lemma joinFinTuple_injective {k m : ℕ} :
    Function.Injective (fun p : (Fin k → ℕ) × (Fin m → ℕ) => joinFinTuple p.1 p.2) := by
  rintro ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ h
  ext i
  · have := congrFun h (Fin.castAdd m i)
    simpa [joinFinTuple, Fin.append_left] using this
  · have := congrFun h (Fin.natAdd k i)
    simpa [joinFinTuple, Fin.append_right] using this

private lemma card_projZMod_fiber_eq {q k m : ℕ} [NeZero q] (hq : 1 ≤ q) (c : ZMod (q ^ k)) :
    (Finset.univ.filter (fun y : ZMod (q ^ (k + m)) =>
      projZMod q (k + m) k (Nat.le_add_right k m) y = c)).card = q ^ m := by
  have : NeZero (q ^ (k + m)) := neZero_pow_of_one_le_h21 hq (k + m)
  have : NeZero (q ^ k) := neZero_pow_of_one_le_h21 hq k
  have : NeZero (q ^ m) := neZero_pow_of_one_le_h21 hq m
  have hbij : (Finset.univ.filter (fun y : ZMod (q ^ (k + m)) =>
      projZMod q (k + m) k (Nat.le_add_right k m) y = c)).card =
      (Finset.univ : Finset (ZMod (q ^ m))).card := by
    refine Finset.card_bij (fun y _ => ((y.val / q ^ k : ℕ) : ZMod (q ^ m))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ hy₁ y₂ hy₂ heq
      rw [Finset.mem_filter] at hy₁ hy₂
      have hmod1 : y₁.val % q ^ k = c.val := by
        rw [← val_projZMod hq (Nat.le_add_right k m) y₁, hy₁.2]
      have hmod2 : y₂.val % q ^ k = c.val := by
        rw [← val_projZMod hq (Nat.le_add_right k m) y₂, hy₂.2]
      have hlt1 : y₁.val / q ^ k < q ^ m := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), mul_comm, ← pow_add]
        exact y₁.val_lt
      have hlt2 : y₂.val / q ^ k < q ^ m := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), mul_comm, ← pow_add]
        exact y₂.val_lt
      have hdiv : y₁.val / q ^ k = y₂.val / q ^ k := by
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        exact hv
      apply ZMod.val_injective
      have hd1 := Nat.div_add_mod y₁.val (q ^ k)
      have hd2 := Nat.div_add_mod y₂.val (q ^ k)
      rw [hdiv, hmod1] at hd1
      rw [hmod2] at hd2
      linarith
    · intro t _
      let y : ZMod (q ^ (k + m)) := ((c.val + q ^ k * t.val : ℕ) : ZMod (q ^ (k + m)))
      have hylt : c.val + q ^ k * t.val < q ^ (k + m) := by
        have hc : c.val < q ^ k := c.val_lt
        have ht : t.val < q ^ m := t.val_lt
        have h1 : q ^ k * (t.val + 1) ≤ q ^ k * q ^ m := Nat.mul_le_mul_left _ ht
        rw [← pow_add] at h1
        nlinarith
      have hyval : y.val = c.val + q ^ k * t.val := by
        dsimp only [y]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hylt]
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · apply ZMod.val_injective
        rw [val_projZMod hq, hyval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.val_lt]
      · apply ZMod.val_injective
        have hdiv : y.val / q ^ k = t.val := by
          rw [hyval, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
            Nat.div_eq_of_lt c.val_lt, zero_add]
        rw [hdiv, ZMod.val_natCast, Nat.mod_eq_of_lt t.val_lt]
  rw [hbij, Finset.card_univ, ZMod.card]

/-- **Exact Cylinder Mass of Prefix-Restricted Slice Words:**
For fixed prefix `b : Fin k → ℕ` of sum `≤ s` and `n = k + m` (`1 ≤ m`), the words
`joinFinTuple b u` with `u ∈ sumSliceFinset m (s - ∑ b)` all land inside the mod-`q^k` cylinder
`projZMod ... y = castZModPow _ (invWordZMod q (List.ofFn b) 0 0)` and contribute total mass
`q^n * C(s - ∑ b + m - 1, m - 1) * ρ^n * (1 - ρ)^s`. -/
lemma sum_prefix_branch_mass {q k m s : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) (hm : 1 ≤ m)
    {ρ : ℝ} (b : Fin k → ℕ) (hb : ∑ i : Fin k, b i ≤ s) :
    let n : ℕ := k + m
    let c_b : ZMod (q ^ k) := castZModPow (by simp) (invWordZMod q (List.ofFn b) 0 0)
    let f_b : ZMod (q ^ n) → ℝ := fun y =>
      ∑ u ∈ sumSliceFinset m (s - ∑ i : Fin k, b i),
        wordLenTransportZMod q ρ n 0 (joinFinTuple b u) (fun _ => 1)
          (castZModPow (Nat.zero_add n).symm y)
    (∀ y : ZMod (q ^ n), projZMod q n k (Nat.le_add_right k m) y ≠ c_b → f_b y = 0) ∧
    (∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n k (Nat.le_add_right k m) y = c_b),
        f_b y) =
      (q : ℝ) ^ n * (Nat.choose (s - ∑ i : Fin k, b i + m - 1) (m - 1) : ℝ) *
        ρ ^ n * (1 - ρ) ^ s := by
  intro n c_b f_b
  have : NeZero (q ^ n) := neZero_pow_of_one_le_h21 (by omega) n
  have : NeZero (q ^ k) := neZero_pow_of_one_le_h21 (by omega) k
  have : Subsingleton (ZMod (q ^ 0)) := subsingleton_zmod_pow_zero q
  have hterm_supp : ∀ (u : Fin m → ℕ) (y : ZMod (q ^ n)),
      wordLenTransportZMod q ρ n 0 (joinFinTuple b u) (fun _ => 1)
          (castZModPow (Nat.zero_add n).symm y) ≠ 0 →
        projZMod q n k (Nat.le_add_right k m) y = c_b := by
    intro u y hne
    dsimp only [wordLenTransportZMod, wordTransportZMod] at hne
    have hsome : wordStepZMod q (List.ofFn (joinFinTuple b u)) 0
        (castZModPow (by simp [n]) (castZModPow (Nat.zero_add n).symm y)) = some 0 := by
      generalize hs : wordStepZMod q (List.ofFn (joinFinTuple b u)) 0
          (castZModPow (by simp [n]) (castZModPow (Nat.zero_add n).symm y)) = opt at hne ⊢
      cases opt with
      | none => simp at hne
      | some z =>
        have : z = 0 := Subsingleton.elim z 0
        rw [this]
    have hy_eq := (wordStepZMod_eq_some_invWord_iff hq hq3 (List.ofFn (joinFinTuple b u)) 0 _ 0).mp hsome
    have hbu := list_ofFn_joinFinTuple b u
    have hproj_inv := projZMod_invWordZMod_append hq hq3 (List.ofFn b) (List.ofFn u)
    have hcast_w : ∀ {w₁ w₂ : List ℕ} (_hw : w₁ = w₂),
        (invWordZMod q w₁ 0 0).val = (invWordZMod q w₂ 0 0).val := by
      rintro _ _ rfl; rfl
    have hy_val : y.val = (invWordZMod q (List.ofFn b ++ List.ofFn u) 0 0).val := by
      have hv1 := congrArg ZMod.val hy_eq
      rw [val_castZModPow, val_castZModPow] at hv1
      exact hv1.trans (hcast_w hbu)
    have hmod_eq : y.val % q ^ k = c_b.val := by
      have : NeZero (q ^ (0 + (List.ofFn b ++ List.ofFn u).length)) :=
        neZero_pow_of_one_le_h21 (by omega) _
      have : NeZero (q ^ (0 + (List.ofFn b).length)) := neZero_pow_of_one_le_h21 (by omega) _
      have h1 : (projZMod q (0 + (List.ofFn b ++ List.ofFn u).length) (0 + (List.ofFn b).length)
          (by simp) (invWordZMod q (List.ofFn b ++ List.ofFn u) 0 0)).val =
          (invWordZMod q (List.ofFn b) 0 0).val := congrArg ZMod.val hproj_inv
      rw [val_projZMod (by omega)] at h1
      simp only [List.length_ofFn, zero_add] at h1
      rw [hy_val, h1]
      dsimp only [c_b]
      rw [val_castZModPow]
    apply ZMod.val_injective
    rw [val_projZMod (by omega)]
    exact hmod_eq
  refine ⟨?_, ?_⟩
  · intro y hy
    dsimp only [f_b]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hne
    exact hy (hterm_supp u y hne)
  · have hsum_all :
        ∑ y ∈ Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n k (Nat.le_add_right k m) y = c_b),
            f_b y = ∑ y : ZMod (q ^ n), f_b y := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
      rw [Finset.mem_filter] at hy
      push Not at hy
      dsimp only [f_b]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_contra hne
      exact hy (Finset.mem_univ y) (hterm_supp u y hne)
    rw [hsum_all]
    dsimp only [f_b]
    rw [Finset.sum_comm]
    have hinner : ∀ u ∈ sumSliceFinset m (s - ∑ i : Fin k, b i),
        ∑ y : ZMod (q ^ n),
            wordLenTransportZMod q ρ n 0 (joinFinTuple b u) (fun _ => 1)
              (castZModPow (Nat.zero_add n).symm y) =
          (q : ℝ) ^ n * (ρ ^ n * (1 - ρ) ^ s) := by
      intro u hu
      rw [mem_sumSliceFinset_iff] at hu
      have hmean := ringMeanQ_wordTransportZMod (q := q) hq hq3 ρ
        (List.ofFn (joinFinTuple b u)) 0 (fun _ => 1)
      have hmean0 : ringMeanQ q 0 (fun _ : ZMod (q ^ 0) => (1 : ℝ)) = 1 := by
        unfold ringMeanQ
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, pow_zero, nsmul_eq_mul,
          Nat.cast_one, mul_one, div_one]
      rw [hmean0, mul_one] at hmean
      have hsum_cast :
          ∑ y : ZMod (q ^ n),
              wordLenTransportZMod q ρ n 0 (joinFinTuple b u) (fun _ => 1)
                (castZModPow (Nat.zero_add n).symm y) =
            ∑ y : ZMod (q ^ (0 + (List.ofFn (joinFinTuple b u)).length)),
              wordTransportZMod q ρ (List.ofFn (joinFinTuple b u)) 0 (fun _ => 1) y := by
        have hlen : n = 0 + (List.ofFn (joinFinTuple b u)).length := by simp [n]
        have : NeZero (q ^ (0 + (List.ofFn (joinFinTuple b u)).length)) :=
          neZero_pow_of_one_le_h21 (by omega) _
        refine Finset.sum_bij (fun y _ => castZModPow hlen y)
          (fun _ _ => Finset.mem_univ _)
          (fun y₁ _ y₂ _ h => by
            apply ZMod.val_injective
            have hv := congrArg ZMod.val h
            simpa [val_castZModPow] using hv)
          (fun z _ => ⟨castZModPow hlen.symm z, Finset.mem_univ _, by
            apply ZMod.val_injective; simp [val_castZModPow]⟩)
          (fun y _ => by
            unfold wordLenTransportZMod
            congr 1
            rw [castZModPow_comp])
      rw [hsum_cast]
      unfold ringMeanQ at hmean
      have hqpos : (0 : ℝ) < (q : ℝ) ^ (0 + (List.ofFn (joinFinTuple b u)).length) := by positivity
      have hsum_eq := (div_eq_iff hqpos.ne').mp hmean
      rw [hsum_eq]
      have hwp : wordProbQ ρ (List.ofFn (joinFinTuple b u)) = ρ ^ n * (1 - ρ) ^ s := by
        unfold wordProbQ
        rw [List.length_ofFn, List.sum_ofFn, sum_joinFinTuple, hu, Nat.add_sub_of_le hb]
      rw [hwp]
      simp only [List.length_ofFn, zero_add]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
      card_sumSliceFinset m hm (s - ∑ i : Fin k, b i)]
    ring

/-- **Wall 8 (`W8-L∞`, Non-Asymptotic Floor):**
For every odd `q ≥ 3`, `ρ ∈ (0, 1)`, `n = k + m` with `1 ≤ m`, and every total excess sum `s : ℕ`,
there exists a residue `y : ZMod (q^n)` whose exact-sum slice density satisfies
`(q * ρ)^k * C(s + m - 1, m - 1) * ρ^m * (1 - ρ)^s ≤ piRestrict q ρ n (sumSliceWords n s) y`. -/
theorem wall8_sumSlice_linf_floor {q k m s : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    (hm : 1 ≤ m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ y : ZMod (q ^ (k + m)),
      ((q : ℝ) * ρ) ^ k * (Nat.choose (s + m - 1) (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ s ≤
        piRestrict q ρ (k + m) (sumSliceWords (k + m) s) y := by
  set n : ℕ := k + m
  have : NeZero (q ^ n) := neZero_pow_of_one_le_h21 (by omega) n
  have : NeZero (q ^ k) := neZero_pow_of_one_le_h21 (by omega) k
  set b0 : Fin k → ℕ := fun _ => 0
  have hb0_sum : ∑ i : Fin k, b0 i = 0 := by simp [b0]
  have hbr := sum_prefix_branch_mass (q := q) (k := k) (m := m) (s := s) (ρ := ρ) hq hq3 hm b0
    (by simp [b0])
  set c0 : ZMod (q ^ k) := castZModPow (by simp) (invWordZMod q (List.ofFn b0) 0 0)
  set cyl : Finset (ZMod (q ^ n)) :=
    Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n k (Nat.le_add_right k m) y = c0)
  have hcyl_card : cyl.card = q ^ m := card_projZMod_fiber_eq (by omega) c0
  have hdom : ∀ y : ZMod (q ^ n),
      (∑ u ∈ sumSliceFinset m (s - ∑ i : Fin k, b0 i),
        wordLenTransportZMod q ρ n 0 (joinFinTuple b0 u) (fun _ => 1)
          (castZModPow (Nat.zero_add n).symm y)) ≤
      piRestrict q ρ n (sumSliceWords n s) y := by
    intro y
    have hset_eq : sumSliceWords n s = (sumSliceFinset n s : Set (Fin n → ℕ)) := by
      ext w; simp [sumSliceWords, mem_sumSliceFinset_iff]
    rw [hset_eq, piRestrict_finset]
    let img : Finset (Fin n → ℕ) :=
      (sumSliceFinset m (s - ∑ i : Fin k, b0 i)).image (fun u => joinFinTuple b0 u)
    have himg_sub : img ⊆ sumSliceFinset n s := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      rw [mem_sumSliceFinset_iff] at hu ⊢
      rw [sum_joinFinTuple, hb0_sum, zero_add]
      simpa [hb0_sum] using hu
    have hsum_img :
        ∑ u ∈ sumSliceFinset m (s - ∑ i : Fin k, b0 i),
            wordLenTransportZMod q ρ n 0 (joinFinTuple b0 u) (fun _ => 1)
              (castZModPow (Nat.zero_add n).symm y) =
          ∑ w ∈ img, wordLenTransportZMod q ρ n 0 w (fun _ => 1)
            (castZModPow (Nat.zero_add n).symm y) := by
      symm
      refine Finset.sum_image fun u₁ _ u₂ _ h => ?_
      have hp : (b0, u₁) = (b0, u₂) := joinFinTuple_injective h
      exact congrArg Prod.snd hp
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun w _ _ =>
      wordLenTransportZMod_one_nonneg hρ0 hρ1 w _
  have hcyl_ne : cyl.Nonempty := Finset.card_pos.mp (by rw [hcyl_card]; exact Nat.pow_pos (by omega))
  set B : ℝ := ((q : ℝ) * ρ) ^ k * (Nat.choose (s + m - 1) (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ s
  have hsum_ge : (cyl.card : ℝ) * B ≤ ∑ y ∈ cyl, piRestrict q ρ n (sumSliceWords n s) y := by
    have h1 : (cyl.card : ℝ) * B =
        (q : ℝ) ^ n * (Nat.choose (s - ∑ i : Fin k, b0 i + m - 1) (m - 1) : ℝ) *
          ρ ^ n * (1 - ρ) ^ s := by
      rw [hcyl_card, Nat.cast_pow, hb0_sum, Nat.sub_zero]
      dsimp only [B, n]
      rw [mul_pow, pow_add (q : ℝ) k m, pow_add ρ k m]
      ring
    rw [h1, ← hbr.2]
    exact Finset.sum_le_sum fun y _ => hdom y
  by_contra hall
  push Not at hall
  have hlt : ∑ y ∈ cyl, piRestrict q ρ n (sumSliceWords n s) y < (cyl.card : ℝ) * B := by
    calc
      ∑ y ∈ cyl, piRestrict q ρ n (sumSliceWords n s) y
        < ∑ _y ∈ cyl, B := Finset.sum_lt_sum_of_nonempty hcyl_ne fun y _ => hall y
      _ = (cyl.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Superadditivity of `x ↦ x ^ p` for `1 ≤ p` on nonnegative finite sums:
`∑ i ∈ s, (f i) ^ p ≤ (∑ i ∈ s, f i) ^ p`. -/
lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} {p : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hp : 1 ≤ p) :
    ∑ i ∈ s, (f i) ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  have hS_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  by_cases hS : ∑ i ∈ s, f i = 0
  · have hall : ∀ i ∈ s, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS
    have hlhs : ∑ i ∈ s, (f i) ^ p = 0 := Finset.sum_eq_zero fun i hi => by
      rw [hall i hi, Real.zero_rpow (by linarith)]
    rw [hlhs, hS, Real.zero_rpow (by linarith)]
  · have hS_pos : 0 < ∑ i ∈ s, f i := lt_of_le_of_ne hS_nn (Ne.symm hS)
    have hdiv : ∀ i ∈ s, (f i / ∑ j ∈ s, f j) ^ p ≤ f i / ∑ j ∈ s, f j := by
      intro i hi
      set x : ℝ := f i / ∑ j ∈ s, f j
      have hnn : 0 ≤ x := div_nonneg (hf i hi) hS_pos.le
      have hle1 : x ≤ 1 := (div_le_one hS_pos).mpr (Finset.single_le_sum hf hi)
      by_cases hx : x = 0
      · rw [hx, Real.zero_rpow (by linarith)]
      · calc
          x ^ p ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hnn (Ne.symm hx)) hle1 hp
          _ = x := Real.rpow_one x
    have hsum_le : ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ p ≤ 1 := by
      calc
        ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ p
          ≤ ∑ i ∈ s, f i / ∑ j ∈ s, f j := Finset.sum_le_sum hdiv
        _ = (∑ i ∈ s, f i) / ∑ j ∈ s, f j := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hS_pos.ne'
    have hrhs_pos : 0 < (∑ j ∈ s, f j) ^ p := Real.rpow_pos_of_pos hS_pos p
    have hrew : ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ p =
        (∑ i ∈ s, (f i) ^ p) / (∑ j ∈ s, f j) ^ p := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => Real.div_rpow (hf i hi) hS_pos.le p
    rw [hrew, div_le_one hrhs_pos] at hsum_le
    exact hsum_le

/-- **Wall 8 (`W8-Lp`, Non-Asymptotic Floor):**
For every odd `q ≥ 3`, `ρ ∈ (0, 1)`, `1 ≤ p`, `n = k + m` with `1 ≤ k`, `1 ≤ m`, and `b_sum ≤ s`:
`q^((p-1)k) * C(b_sum + k - 1, k - 1) * (ρ^k (1 - ρ)^b_sum)^p * (C(s - b_sum + m - 1, m - 1) ρ^m (1 - ρ)^(s - b_sum))^p ≤ ringLpPow q (k + m) p (piRestrict q ρ (k + m) (sumSliceWords (k + m) s))`. -/
theorem wall8_sumSlice_lp_floor {q k m s b_sum : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hb : b_sum ≤ s) {ρ p : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hp : 1 ≤ p) :
    (q : ℝ) ^ ((p - 1) * (k : ℝ)) *
      (Nat.choose (b_sum + k - 1) (k - 1) : ℝ) *
      (ρ ^ k * (1 - ρ) ^ b_sum) ^ p *
      ((Nat.choose (s - b_sum + m - 1) (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ (s - b_sum)) ^ p ≤
      ringLpPow q (k + m) p (piRestrict q ρ (k + m) (sumSliceWords (k + m) s)) := by
  set n : ℕ := k + m
  have : NeZero (q ^ n) := neZero_pow_of_one_le_h21 (by omega) n
  have : NeZero (q ^ k) := neZero_pow_of_one_le_h21 (by omega) k
  let f : (Fin k → ℕ) → ZMod (q ^ n) → ℝ := fun b y =>
    ∑ u ∈ sumSliceFinset m (s - b_sum),
      wordLenTransportZMod q ρ n 0 (joinFinTuple b u) (fun _ => 1)
        (castZModPow (Nat.zero_add n).symm y)
  have hf_nn : ∀ b y, 0 ≤ f b y := fun b y =>
    Finset.sum_nonneg fun u _ => wordLenTransportZMod_one_nonneg hρ0 hρ1 _ _
  have hpt_le : ∀ y : ZMod (q ^ n),
      ∑ b ∈ sumSliceFinset k b_sum, f b y ≤ piRestrict q ρ n (sumSliceWords n s) y := by
    intro y
    have hset_eq : sumSliceWords n s = (sumSliceFinset n s : Set (Fin n → ℕ)) := by
      ext w; simp [sumSliceWords, mem_sumSliceFinset_iff]
    rw [hset_eq, piRestrict_finset]
    let prodF : Finset ((Fin k → ℕ) × (Fin m → ℕ)) :=
      sumSliceFinset k b_sum ×ˢ sumSliceFinset m (s - b_sum)
    let img : Finset (Fin n → ℕ) := prodF.image (fun p => joinFinTuple p.1 p.2)
    have himg_sub : img ⊆ sumSliceFinset n s := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨b, u⟩, hbu, rfl⟩
      rw [Finset.mem_product, mem_sumSliceFinset_iff, mem_sumSliceFinset_iff] at hbu
      rw [mem_sumSliceFinset_iff, sum_joinFinTuple, hbu.1, hbu.2, Nat.add_sub_of_le hb]
    have hsum_eq : ∑ b ∈ sumSliceFinset k b_sum, f b y =
        ∑ w ∈ img, wordLenTransportZMod q ρ n 0 w (fun _ => 1)
          (castZModPow (Nat.zero_add n).symm y) := by
      symm
      rw [Finset.sum_image (fun p₁ _ p₂ _ h => joinFinTuple_injective h), Finset.sum_product]
    rw [hsum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun w _ _ =>
      wordLenTransportZMod_one_nonneg hρ0 hρ1 w _
  have hsuper :
      ∑ b ∈ sumSliceFinset k b_sum, ∑ y : ZMod (q ^ n), (f b y) ^ p ≤
        ∑ y : ZMod (q ^ n), |piRestrict q ρ n (sumSliceWords n s) y| ^ p := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 := sum_rpow_le_rpow_sum (sumSliceFinset k b_sum) (fun b _ => hf_nn b y) hp
    have h2 : (∑ b ∈ sumSliceFinset k b_sum, f b y) ^ p ≤
        |piRestrict q ρ n (sumSliceWords n s) y| ^ p := by
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun b _ => hf_nn b y) ?_ (by linarith)
      exact (hpt_le y).trans (le_abs_self _)
    exact h1.trans h2
  have hbranch_lp : ∀ b ∈ sumSliceFinset k b_sum,
      (q : ℝ) ^ n * (q : ℝ) ^ ((p - 1) * (k : ℝ)) *
        (ρ ^ k * (1 - ρ) ^ b_sum) ^ p *
        ((Nat.choose (s - b_sum + m - 1) (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ (s - b_sum)) ^ p ≤
        ∑ y : ZMod (q ^ n), (f b y) ^ p := by
    intro b hb_mem
    have hbsum : ∑ i : Fin k, b i = b_sum := mem_sumSliceFinset_iff.mp hb_mem
    have hbr := sum_prefix_branch_mass (q := q) (k := k) (m := m) (s := s) (ρ := ρ) hq hq3 hm b
      (by omega)
    set c_b : ZMod (q ^ k) := castZModPow (by simp) (invWordZMod q (List.ofFn b) 0 0)
    set cyl : Finset (ZMod (q ^ n)) :=
      Finset.univ.filter (fun y : ZMod (q ^ n) => projZMod q n k (Nat.le_add_right k m) y = c_b)
    have hcyl_card : cyl.card = q ^ m := card_projZMod_fiber_eq (by omega) c_b
    have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
    have hjen := sum_mul_rpow_le cyl (fun _ => ((q : ℝ) ^ m)⁻¹) (fun y => f b y)
      (fun _ _ => inv_nonneg.mpr hqm_pos.le) (fun y _ => hf_nn b y) hp
    have hsum_w : (∑ _y ∈ cyl, ((q : ℝ) ^ m)⁻¹) = 1 := by
      rw [Finset.sum_const, hcyl_card, nsmul_eq_mul, Nat.cast_pow, mul_inv_cancel₀ hqm_pos.ne']
    rw [hsum_w, Real.one_rpow, one_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hjen
    have hcyl_le_all : ∑ y ∈ cyl, (f b y) ^ p ≤ ∑ y : ZMod (q ^ n), (f b y) ^ p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
        Real.rpow_nonneg (hf_nn b y) p
    have hmul_jen : (q : ℝ) ^ m * (((q : ℝ) ^ m)⁻¹ * ∑ y ∈ cyl, f b y) ^ p ≤
        ∑ y ∈ cyl, (f b y) ^ p := by
      calc
        (q : ℝ) ^ m * (((q : ℝ) ^ m)⁻¹ * ∑ y ∈ cyl, f b y) ^ p
          ≤ (q : ℝ) ^ m * (((q : ℝ) ^ m)⁻¹ * ∑ y ∈ cyl, (f b y) ^ p) :=
            mul_le_mul_of_nonneg_left hjen hqm_pos.le
        _ = ∑ y ∈ cyl, (f b y) ^ p := by rw [← mul_assoc, mul_inv_cancel₀ hqm_pos.ne', one_mul]
    have hsum_cyl_eq : ∑ y ∈ cyl, f b y =
        (q : ℝ) ^ n * (Nat.choose (s - b_sum + m - 1) (m - 1) : ℝ) * ρ ^ n * (1 - ρ) ^ s := by
      have h2 := hbr.2
      simpa only [hbsum] using h2
    have hlhs_eq :
        (q : ℝ) ^ m * (((q : ℝ) ^ m)⁻¹ * ∑ y ∈ cyl, f b y) ^ p =
        (q : ℝ) ^ n * (q : ℝ) ^ ((p - 1) * (k : ℝ)) *
          (ρ ^ k * (1 - ρ) ^ b_sum) ^ p *
          ((Nat.choose (s - b_sum + m - 1) (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ (s - b_sum)) ^ p := by
      rw [hsum_cyl_eq]
      have hbase_eq :
          ((q : ℝ) ^ m)⁻¹ * ((q : ℝ) ^ n * (Nat.choose (s - b_sum + m - 1) (m - 1) : ℝ) *
            ρ ^ n * (1 - ρ) ^ s) =
          (q : ℝ) ^ k * ((ρ ^ k * (1 - ρ) ^ b_sum) *
            ((Nat.choose (s - b_sum + m - 1) (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ (s - b_sum))) := by
        have hqn : (q : ℝ) ^ n = (q : ℝ) ^ k * (q : ℝ) ^ m := pow_add (q : ℝ) k m
        have hρn : ρ ^ n = ρ ^ k * ρ ^ m := pow_add ρ k m
        have h1ρs : (1 - ρ) ^ s = (1 - ρ) ^ b_sum * (1 - ρ) ^ (s - b_sum) := by
          rw [← pow_add, Nat.add_sub_of_le hb]
        rw [hqn, hρn, h1ρs]
        field_simp [hqm_pos.ne']
      rw [hbase_eq,
        Real.mul_rpow (by positivity) (mul_nonneg (mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg (by linarith) _))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 _)) (pow_nonneg (by linarith) _))),
        Real.mul_rpow (mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg (by linarith) _))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 _)) (pow_nonneg (by linarith) _))]
      have hq_exp : (q : ℝ) ^ m * ((q : ℝ) ^ k) ^ p = (q : ℝ) ^ n * (q : ℝ) ^ ((p - 1) * (k : ℝ)) := by
        have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
        rw [show (q : ℝ) ^ n = (q : ℝ) ^ k * (q : ℝ) ^ m from pow_add (q : ℝ) k m,
          ← Real.rpow_natCast (q : ℝ) k, ← Real.rpow_mul hqpos.le,
          show (q : ℝ) ^ (k : ℝ) * (q : ℝ) ^ m * (q : ℝ) ^ ((p - 1) * (k : ℝ)) =
            (q : ℝ) ^ m * ((q : ℝ) ^ (k : ℝ) * (q : ℝ) ^ ((p - 1) * (k : ℝ))) by ring,
          ← Real.rpow_add hqpos]
        congr 2; ring
      calc
        (q : ℝ) ^ m * (((q : ℝ) ^ k) ^ p *
            ((ρ ^ k * (1 - ρ) ^ b_sum) ^ p *
              ((Nat.choose (s - b_sum + m - 1) (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ (s - b_sum)) ^ p))
          = ((q : ℝ) ^ m * ((q : ℝ) ^ k) ^ p) * (ρ ^ k * (1 - ρ) ^ b_sum) ^ p *
              ((Nat.choose (s - b_sum + m - 1) (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ (s - b_sum)) ^ p := by ring
        _ = _ := by rw [hq_exp]
    exact (hlhs_eq ▸ hmul_jen).trans hcyl_le_all
  have hsum_all := (Finset.sum_le_sum hbranch_lp).trans hsuper
  rw [Finset.sum_const, nsmul_eq_mul, card_sumSliceFinset k hk b_sum] at hsum_all
  unfold ringLpPow ringMeanQ
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ n)]
  calc
    (q : ℝ) ^ ((p - 1) * (k : ℝ)) * (Nat.choose (b_sum + k - 1) (k - 1) : ℝ) *
        (ρ ^ k * (1 - ρ) ^ b_sum) ^ p *
        ((Nat.choose (s - b_sum + m - 1) (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ (s - b_sum)) ^ p *
        (q : ℝ) ^ n
      = (Nat.choose (b_sum + k - 1) (k - 1) : ℝ) *
          ((q : ℝ) ^ n * (q : ℝ) ^ ((p - 1) * (k : ℝ)) *
            (ρ ^ k * (1 - ρ) ^ b_sum) ^ p *
            ((Nat.choose (s - b_sum + m - 1) (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ (s - b_sum)) ^ p) := by ring
    _ ≤ _ := hsum_all

private lemma piRestrict_sumSlice_cast {q a b : ℕ} (hab : a = b) (ρ : ℝ) (s : ℕ)
    (y : ZMod (q ^ a)) :
    piRestrict q ρ a (sumSliceWords a s) y =
      piRestrict q ρ b (sumSliceWords b s) (castZModPow hab y) := by
  subst hab; simp

private lemma ringLpPow_piRestrict_sumSlice_cast {q a b : ℕ} [NeZero q] (hab : a = b)
    (ρ p : ℝ) (s : ℕ) :
    ringLpPow q a p (piRestrict q ρ a (sumSliceWords a s)) =
      ringLpPow q b p (piRestrict q ρ b (sumSliceWords b s)) := by
  subst hab; rfl

/-- **Wall 8 (`W8-L∞`, Exponential Blowup on Every AEP-Typical Band):**
For every odd `q ≥ 3`, `ρ ∈ (0, 1)` with `1 < q * ρ`, and every `ε > 0`, there exist `η > 0`,
`C > 0`, and `N0 : ℕ` such that for all `n ≥ N0`,
`∃ y : ZMod (q^n), C * exp(η * n) ≤ piRestrict q ρ n (aepBandWords n ρ ε) y`. -/
theorem wall8_aep_linf_exponential_blowup {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hqρ : 1 < (q : ℝ) * ρ) (hε : 0 < ε) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      ∃ y : ZMod (q ^ n),
        C * Real.exp (η * (n : ℝ)) ≤ piRestrict q ρ n (aepBandWords n ρ ε) y := by
  set L : ℝ := Real.log ((q : ℝ) * ρ)
  have hL_pos : 0 < L := Real.log_pos hqρ
  set K_kl : ℝ := 16 / (ρ * ρ * (1 - ρ))
  have hK_pos : 0 < K_kl := by positivity
  set θ : ℝ := min (1 / 4) (L / (4 * K_kl))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_kl : K_kl * θ ≤ L / 4 := by
    have hle : θ ≤ L / (4 * K_kl) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hle hK_pos.le
    calc
      K_kl * θ ≤ K_kl * (L / (4 * K_kl)) := this
      _ = L / 4 := by field_simp [hK_pos.ne']
  set η : ℝ := L * θ / 4
  have hη_pos : 0 < η := by positivity
  have hpoly_tendsto : Filter.Tendsto
      (fun n : ℕ => ((1 / ρ + 2) * (n : ℝ)) / Real.exp (η * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcomp : Filter.Tendsto (fun n : ℕ => (η * (n : ℝ)) * Real.exp (-(η * (n : ℝ))))
        Filter.atTop (nhds 0) := by
      have h := h1.comp (Filter.Tendsto.const_mul_atTop hη_pos tendsto_natCast_atTop_atTop)
      exact h.congr fun n => by simp [Function.comp_apply, pow_one]
    have hscale := hcomp.const_mul ((1 / ρ + 2) / η)
    rw [mul_zero] at hscale
    refine hscale.congr fun n => ?_
    rw [Real.exp_neg]
    field_simp [hη_pos.ne']
  rcases Metric.tendsto_atTop.mp hpoly_tendsto ρ hρ0 with ⟨N1, hN1⟩
  set N0 : ℕ := max N1 (max (Nat.ceil (16 / θ) + 4) (max (Nat.ceil (4 / ε) + 4)
    (Nat.ceil (4 * ρ / (1 - ρ)) + 4)))
  refine ⟨η, Real.exp (-L), hη_pos, Real.exp_pos _, N0, fun n hn => ?_⟩
  have hn4_nat : 4 ≤ n := le_trans (by omega : 4 ≤ N0) hn
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hθn_ge : 16 ≤ θ * (n : ℝ) := by
    have hle : Nat.ceil (16 / θ) ≤ n := le_trans (by omega : Nat.ceil (16 / θ) ≤ N0) hn
    have h1 : 16 / θ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle)
    have h2 := (div_le_iff₀ hθ_pos).mp h1
    linarith
  set k : ℕ := Nat.floor (θ * (n : ℝ))
  have hk_le : (k : ℝ) ≤ θ * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_gt : θ * (n : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hk_lt_n : k + 2 ≤ n := by
    have h1 : (k : ℝ) ≤ (1 / 4) * (n : ℝ) := hk_le.trans (mul_le_mul_of_nonneg_right hθ_le hn_pos.le)
    have : (k : ℝ) + 2 ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  set m : ℕ := n - k
  have hkm : k + m = n := Nat.add_sub_of_le (by omega)
  have hm2 : 2 ≤ m := by omega
  set s : ℕ := Nat.floor (((1 - ρ) / ρ) * (n : ℝ))
  have hs_le : (s : ℝ) ≤ ((1 - ρ) / ρ) * (n : ℝ) := Nat.floor_le (by positivity)
  have hs_gt : ((1 - ρ) / ρ) * (n : ℝ) - 1 < (s : ℝ) := Nat.sub_one_lt_floor _
  have hs1 : 1 ≤ s := by
    have hle : Nat.ceil (4 * ρ / (1 - ρ)) ≤ n :=
      le_trans (by omega : Nat.ceil (4 * ρ / (1 - ρ)) ≤ N0) hn
    have h1 : 4 * ρ / (1 - ρ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle)
    have hpos : 0 < (1 - ρ) / ρ := div_pos (by linarith) hρ0
    have h2 : 4 ≤ ((1 - ρ) / ρ) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      calc
        (4 : ℝ) = ((1 - ρ) / ρ) * (4 * ρ / (1 - ρ)) := by
          field_simp [hρ0.ne', (show 1 - ρ ≠ 0 by linarith)]
        _ ≤ _ := this
    have : (1 : ℝ) < (s : ℝ) := by linarith
    exact_mod_cast this.le
  have hslice_sub : sumSliceWords n s ⊆ aepBandWords n ρ ε := by
    intro w hw
    change |((∑ i : Fin n, w i : ℕ) : ℝ) - ((1 - ρ) / ρ) * (n : ℝ)| ≤ ε * (n : ℝ)
    rw [hw]
    have habs : |(s : ℝ) - ((1 - ρ) / ρ) * (n : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have h1_le : 1 ≤ ε * (n : ℝ) := by
      have hle : Nat.ceil (4 / ε) ≤ n := le_trans (by omega : Nat.ceil (4 / ε) ≤ N0) hn
      have h4 : 4 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle)
      have := (div_le_iff₀ hε).mp h4
      linarith
    linarith
  rcases wall8_sumSlice_linf_floor (q := q) (k := k) (m := m) (s := s) hq hq3 (by omega)
    hρ0.le hρ1.le with ⟨y0, hy0⟩
  refine ⟨castZModPow hkm y0, ?_⟩
  rw [piRestrict_sumSlice_cast hkm ρ s y0] at hy0
  have hmono := piRestrict_mono (q := q) (n := n) hρ0 hρ1 hslice_sub (castZModPow hkm y0)
  have hnb := negBinom_prob_ge_exp_binKL hm2 hs1 hρ0 hρ1
  set N : ℕ := s + m - 1
  set u : ℝ := ((m - 1 : ℕ) : ℝ) / (N : ℝ)
  have hN_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_nat
  have hm1_nat : 0 < m - 1 := by omega
  have hu0 : 0 < u := div_pos (by exact_mod_cast hm1_nat) hN_pos
  have hu1 : u < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast (by omega : m - 1 < N))
  have hkl_le := binKL_le_sq_div hu0 hu1 hρ0 hρ1
  have hN_cast : (N : ℝ) = (s : ℝ) + (m : ℝ) - 1 := by
    have h1 : (N : ℝ) + 1 = (s : ℝ) + (m : ℝ) := by exact_mod_cast (show N + 1 = s + m by omega)
    linarith
  have hm_cast : (m : ℝ) = (n : ℝ) - (k : ℝ) := by
    have h1 : (k : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hkm
    linarith
  have hinv_rho : ((1 - ρ) / ρ) * (n : ℝ) + (n : ℝ) = (1 / ρ) * (n : ℝ) := by
    field_simp [hρ0.ne']; ring
  have hN_le : (N : ℝ) ≤ (1 / ρ) * (n : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hN_ge_half : (n : ℝ) / 2 ≤ (N : ℝ) := by
    have hk_le_qtr : (k : ℝ) ≤ (1 / 4) * (n : ℝ) :=
      hk_le.trans (mul_le_mul_of_nonneg_right hθ_le hn_pos.le)
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    linarith
  have hu_sub_ρ : |u - ρ| ≤ 4 * θ := by
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have h1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (show (m - 1) + 1 = m by omega)
      linarith
    have hnum_eq : u - ρ = (((m : ℝ) - 1) - ρ * (N : ℝ)) / (N : ℝ) := by
      dsimp only [u]; rw [hm1]; field_simp [hN_pos.ne']
    have hρs_le : ρ * (s : ℝ) ≤ (1 - ρ) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hs_le hρ0.le
      rwa [show ρ * (((1 - ρ) / ρ) * (n : ℝ)) = (1 - ρ) * (n : ℝ) by field_simp [hρ0.ne']] at this
    have hρs_gt : (1 - ρ) * (n : ℝ) - ρ < ρ * (s : ℝ) := by
      have := mul_lt_mul_of_pos_left hs_gt hρ0
      have hrew : ρ * (((1 - ρ) / ρ) * (n : ℝ) - 1) = (1 - ρ) * (n : ℝ) - ρ := by
        field_simp [hρ0.ne']
      linarith
    have hdiff_eq : ((m : ℝ) - 1) - ρ * (N : ℝ) =
        (1 - ρ) * ((n : ℝ) - (k : ℝ) - 1) - ρ * (s : ℝ) := by
      rw [hN_cast, hm_cast]; ring
    have h1ρ_k_le : (1 - ρ) * (k : ℝ) ≤ θ * (n : ℝ) := by
      calc
        (1 - ρ) * (k : ℝ) ≤ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        _ = (k : ℝ) := one_mul _
        _ ≤ θ * (n : ℝ) := hk_le
    have h1ρ_k_nn : 0 ≤ (1 - ρ) * (k : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hnum_abs : |((m : ℝ) - 1) - ρ * (N : ℝ)| ≤ 2 * θ * (n : ℝ) := by
      rw [hdiff_eq, abs_le]
      have hrew : (1 - ρ) * ((n : ℝ) - (k : ℝ) - 1) - ρ * (s : ℝ) =
          ((1 - ρ) * (n : ℝ) - ρ * (s : ℝ)) - (1 - ρ) * (k : ℝ) - (1 - ρ) := by ring
      rw [hrew]
      constructor <;> linarith
    rw [hnum_eq, abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    have h4θN : 2 * θ * (n : ℝ) ≤ 4 * θ * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hN_ge_half (show (0 : ℝ) ≤ 4 * θ by positivity)
      linarith
    exact hnum_abs.trans h4θN
  have hsq_le : (u - ρ) ^ 2 ≤ (4 * θ) ^ 2 := by
    have h1 : |u - ρ| ^ 2 ≤ (4 * θ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hu_sub_ρ 2
    simpa [sq_abs] using h1
  have hN_kl : (N : ℝ) * binKL u ρ ≤ (L * θ / 4) * (n : ℝ) := by
    have hbound : (N : ℝ) * binKL u ρ ≤ ((1 / ρ) * (n : ℝ)) * ((4 * θ) ^ 2 / (ρ * (1 - ρ))) := by
      by_cases hbn : 0 ≤ binKL u ρ
      · exact mul_le_mul hN_le (hkl_le.trans (div_le_div_of_nonneg_right hsq_le (by positivity)))
          hbn (by positivity)
      · push Not at hbn
        exact (mul_nonpos_of_nonneg_of_nonpos hN_pos.le hbn.le).trans (by positivity)
    calc
      (N : ℝ) * binKL u ρ ≤ ((1 / ρ) * (n : ℝ)) * ((4 * θ) ^ 2 / (ρ * (1 - ρ))) := hbound
      _ = (K_kl * θ) * (θ * (n : ℝ)) := by
            dsimp only [K_kl]; field_simp [hρ0.ne', (show 1 - ρ ≠ 0 by linarith)]; ring
      _ ≤ (L / 4) * (θ * (n : ℝ)) := mul_le_mul_of_nonneg_right hθ_kl (by positivity)
      _ = (L * θ / 4) * (n : ℝ) := by ring
  have hpref : Real.exp (-(η * (n : ℝ))) ≤ ρ / ((s + m : ℕ) : ℝ) := by
    have hsm_le : ((s + m : ℕ) : ℝ) ≤ (1 / ρ + 2) * (n : ℝ) := by
      have hcast : ((s + m : ℕ) : ℝ) = (s : ℝ) + (m : ℝ) := by push_cast; rfl
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hdist := hN1 n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by positivity) (Real.exp_pos _))] at hdist
    have hle1 : ((s + m : ℕ) : ℝ) / Real.exp (η * (n : ℝ)) ≤ ρ :=
      (div_le_div_of_nonneg_right hsm_le (Real.exp_pos _).le).trans hdist.le
    rw [Real.exp_neg, le_div_iff₀ (by positivity : (0 : ℝ) < ((s + m : ℕ) : ℝ))]
    have hmul := (div_le_iff₀ (Real.exp_pos (η * (n : ℝ)))).mp hle1
    rw [inv_mul_le_iff₀ (Real.exp_pos (η * (n : ℝ)))]
    linarith
  have hqρ_pow : Real.exp (L * θ * (n : ℝ) - L) ≤ ((q : ℝ) * ρ) ^ k := by
    rw [show ((q : ℝ) * ρ) ^ k = Real.exp ((k : ℝ) * L) by
      rw [← Real.log_pow, Real.exp_log (pow_pos (by positivity) _)]]
    exact Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_right hk_gt.le hL_pos.le
      linarith)
  have hchain :
      Real.exp (-L) * Real.exp (η * (n : ℝ)) ≤
        ((q : ℝ) * ρ) ^ k * ((ρ / ((s + m : ℕ) : ℝ)) * Real.exp (-(N : ℝ) * binKL u ρ)) := by
    have h1 : Real.exp (-L) * Real.exp (η * (n : ℝ)) ≤
        Real.exp (L * θ * (n : ℝ) - L) *
          (Real.exp (-(η * (n : ℝ))) * Real.exp (-(L * θ / 4) * (n : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [η]
      have : 0 ≤ L * θ * (n : ℝ) := by positivity
      linarith
    have h2 :
        Real.exp (L * θ * (n : ℝ) - L) *
          (Real.exp (-(η * (n : ℝ))) * Real.exp (-(L * θ / 4) * (n : ℝ))) ≤
        ((q : ℝ) * ρ) ^ k * ((ρ / ((s + m : ℕ) : ℝ)) * Real.exp (-(N : ℝ) * binKL u ρ)) := by
      refine mul_le_mul hqρ_pow ?_ (by positivity) (pow_nonneg (by positivity) _)
      have hneg_kl : -(L * θ / 4) * (n : ℝ) ≤ -(N : ℝ) * binKL u ρ := by
        have : -(N : ℝ) * binKL u ρ = -((N : ℝ) * binKL u ρ) := by ring
        linarith
      exact mul_le_mul hpref (Real.exp_le_exp.mpr hneg_kl) (Real.exp_pos _).le
        (div_nonneg hρ0.le (by positivity))
    exact h1.trans h2
  have hstep_mid :
      ((q : ℝ) * ρ) ^ k * ((ρ / ((s + m : ℕ) : ℝ)) * Real.exp (-(N : ℝ) * binKL u ρ)) ≤
        ((q : ℝ) * ρ) ^ k * (Nat.choose (s + m - 1) (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ s := by
    calc
      ((q : ℝ) * ρ) ^ k * ((ρ / ((s + m : ℕ) : ℝ)) * Real.exp (-(N : ℝ) * binKL u ρ))
        ≤ ((q : ℝ) * ρ) ^ k * ((Nat.choose N (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ s) :=
          mul_le_mul_of_nonneg_left hnb (pow_nonneg (by positivity) _)
      _ = _ := by ring
  exact hchain.trans (hstep_mid.trans (hy0.trans hmono))

private lemma wall8_lp_prefix_kl {ρ_b sStar L θ K_b : ℝ} {n k b_sum : ℕ}
    (hρb0 : 0 < ρ_b) (hρb1 : ρ_b < 1) (hsStar_def : sStar = (1 - ρ_b) / ρ_b)
    (hL_pos : 0 < L) (hθ_pos : 0 < θ) (hKb_def : K_b = (1 / ρ_b + 2) * 16 / (ρ_b * (1 - ρ_b)))
    (hk2 : 2 ≤ k) (hbs1 : 1 ≤ b_sum)
    (hbs_le : (b_sum : ℝ) ≤ sStar * (k : ℝ)) (hbs_gt : sStar * (k : ℝ) - 1 < (b_sum : ℝ))
    (hn_kb : 16 * K_b / (L * θ) ≤ (n : ℝ)) :
    let N_b : ℕ := b_sum + k - 1
    let u_b : ℝ := ((k - 1 : ℕ) : ℝ) / (N_b : ℝ)
    (N_b : ℝ) * binKL u_b ρ_b ≤ (L * θ / 8) * (n : ℝ) := by
  intro N_b u_b
  have hKb_pos : 0 < K_b := by rw [hKb_def]; positivity
  have hNb_nat : 0 < N_b := by omega
  have hNb_pos : (0 : ℝ) < (N_b : ℝ) := by exact_mod_cast hNb_nat
  have hk1_nat : 0 < k - 1 := by omega
  have hub0 : 0 < u_b := div_pos (by exact_mod_cast hk1_nat) hNb_pos
  have hub1 : u_b < 1 := (div_lt_one hNb_pos).mpr (by exact_mod_cast (by omega : k - 1 < N_b))
  have hkl_b_le := binKL_le_sq_div hub0 hub1 hρb0 hρb1
  have hNb_cast : (N_b : ℝ) = (b_sum : ℝ) + (k : ℝ) - 1 := by
    have h1 : (N_b : ℝ) + 1 = (b_sum : ℝ) + (k : ℝ) := by
      exact_mod_cast (show N_b + 1 = b_sum + k by omega)
    linarith
  have hNb_le : (N_b : ℝ) ≤ (1 / ρ_b) * (k : ℝ) := by
    have h1 : (sStar + 1) * (k : ℝ) = (1 / ρ_b) * (k : ℝ) := by
      rw [hsStar_def]; field_simp [hρb0.ne']; ring
    linarith
  have hNb_ge : (k : ℝ) ≤ (N_b : ℝ) := by exact_mod_cast (show k ≤ N_b by omega)
  have hub_sub : |u_b - ρ_b| ≤ 2 / (k : ℝ) := by
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have h1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (show (k - 1) + 1 = k by omega)
      linarith
    have hnum_eq : u_b - ρ_b = (((k : ℝ) - 1) - ρ_b * (N_b : ℝ)) / (N_b : ℝ) := by
      dsimp only [u_b]; rw [hk1]; field_simp [hNb_pos.ne']
    have hρb_bs_le : ρ_b * (b_sum : ℝ) ≤ (1 - ρ_b) * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hbs_le hρb0.le
      rwa [show ρ_b * (sStar * (k : ℝ)) = (1 - ρ_b) * (k : ℝ) by
        rw [hsStar_def]; field_simp [hρb0.ne']] at this
    have hρb_bs_gt : (1 - ρ_b) * (k : ℝ) - ρ_b < ρ_b * (b_sum : ℝ) := by
      have := mul_lt_mul_of_pos_left hbs_gt hρb0
      have hrew : ρ_b * (sStar * (k : ℝ) - 1) = (1 - ρ_b) * (k : ℝ) - ρ_b := by
        rw [hsStar_def]; field_simp [hρb0.ne']
      linarith
    have hnum_abs : |((k : ℝ) - 1) - ρ_b * (N_b : ℝ)| ≤ 2 := by
      have heq : ((k : ℝ) - 1) - ρ_b * (N_b : ℝ) =
          ((1 - ρ_b) * (k : ℝ) - ρ_b * (b_sum : ℝ)) - (1 - ρ_b) := by
        rw [hNb_cast]; ring
      rw [heq, abs_le]; constructor <;> linarith
    rw [hnum_eq, abs_div, abs_of_pos hNb_pos]
    calc
      |((k : ℝ) - 1) - ρ_b * (N_b : ℝ)| / (N_b : ℝ) ≤ 2 / (N_b : ℝ) :=
        div_le_div_of_nonneg_right hnum_abs hNb_pos.le
      _ ≤ 2 / (k : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hNb_ge
  have hsq_b : (u_b - ρ_b) ^ 2 ≤ (2 / (k : ℝ)) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hub_sub 2
  by_cases hbn : 0 ≤ binKL u_b ρ_b
  · have h1 : (N_b : ℝ) * binKL u_b ρ_b ≤ ((1 / ρ_b) * (k : ℝ)) * ((2 / (k : ℝ)) ^ 2 / (ρ_b * (1 - ρ_b))) :=
      mul_le_mul hNb_le (hkl_b_le.trans (div_le_div_of_nonneg_right hsq_b (by positivity)))
        hbn (by positivity)
    have h2 : ((1 / ρ_b) * (k : ℝ)) * ((2 / (k : ℝ)) ^ 2 / (ρ_b * (1 - ρ_b))) ≤ K_b / (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      rw [hKb_def]
      have heq1 : ((1 / ρ_b) * (k : ℝ)) * ((2 / (k : ℝ)) ^ 2 / (ρ_b * (1 - ρ_b))) =
          (4 / (ρ_b * (ρ_b * (1 - ρ_b)))) / (k : ℝ) := by
        field_simp [hk_pos.ne', hρb0.ne', (show 1 - ρ_b ≠ 0 by linarith)]; ring
      rw [heq1]
      refine div_le_div_of_nonneg_right ?_ hk_pos.le
      have h16 : 4 / ρ_b ≤ (1 / ρ_b + 2) * 16 := by
        have hpos_inv : (0 : ℝ) < 1 / ρ_b := by positivity
        have hrew : 4 / ρ_b = 4 * (1 / ρ_b) := by ring
        linarith
      have hden : 0 < ρ_b * (1 - ρ_b) := mul_pos hρb0 (by linarith)
      rw [show 4 / (ρ_b * (ρ_b * (1 - ρ_b))) = (4 / ρ_b) / (ρ_b * (1 - ρ_b)) by
        field_simp [hρb0.ne', (show 1 - ρ_b ≠ 0 by linarith)]]
      exact div_le_div_of_nonneg_right h16 hden.le
    have h3 : K_b / (k : ℝ) ≤ (L * θ / 8) * (n : ℝ) := by
      have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have hmul := (div_le_iff₀ (mul_pos hL_pos hθ_pos)).mp hn_kb
      have hk_div : K_b / (k : ℝ) ≤ K_b := div_le_self hKb_pos.le hk_ge1_r
      have hLθn_nn : 0 ≤ (L * θ) * (n : ℝ) := by positivity
      linarith
    exact h1.trans (h2.trans h3)
  · push Not at hbn
    have hLθn_nn : 0 ≤ (L * θ / 8) * (n : ℝ) := by positivity
    exact (mul_nonpos_of_nonneg_of_nonpos hNb_pos.le hbn.le).trans hLθn_nn

private lemma wall8_lp_rem_kl {ρ p sStar kStar L S_scale K_kl θ : ℝ} {n k m s b_sum : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp0 : 0 < p) (hsStar_pos : 0 < sStar)
    (hkStar_def : kStar = (1 - ρ) / ρ) (hS_def : S_scale = 2 * (1 + sStar))
    (hK_def : K_kl = p * (1 / ρ) * (4 * S_scale) ^ 2 / (ρ * (1 - ρ)))
    (hθ_pos : 0 < θ) (hθ_kl : K_kl * θ ≤ L / 4)
    (hkm : k + m = n) (hm2 : 2 ≤ m) (hb_lt_s : b_sum + 2 ≤ s)
    (hk_le : (k : ℝ) ≤ θ * (n : ℝ)) (hk_le_qtr : (k : ℝ) ≤ (1 / 4) * (n : ℝ))
    (hs_le : (s : ℝ) ≤ kStar * (n : ℝ)) (hs_gt : kStar * (n : ℝ) - 1 < (s : ℝ))
    (hbs_le : (b_sum : ℝ) ≤ sStar * (k : ℝ))
    (hθn_ge : 32 ≤ θ * (n : ℝ)) (hsθn_ge : 32 ≤ sStar * θ * (n : ℝ)) :
    let N_u : ℕ := (s - b_sum) + m - 1
    let u_u : ℝ := ((m - 1 : ℕ) : ℝ) / (N_u : ℝ)
    p * ((N_u : ℝ) * binKL u_u ρ) ≤ (L * θ / 4) * (n : ℝ) := by
  intro N_u u_u
  have hS_pos : 0 < S_scale := by rw [hS_def]; positivity
  have hNu_nat : 0 < N_u := by omega
  have hNu_pos : (0 : ℝ) < (N_u : ℝ) := by exact_mod_cast hNu_nat
  have hm1_nat : 0 < m - 1 := by omega
  have huu0 : 0 < u_u := div_pos (by exact_mod_cast hm1_nat) hNu_pos
  have huu1 : u_u < 1 := (div_lt_one hNu_pos).mpr (by exact_mod_cast (by omega : m - 1 < N_u))
  have hkl_u_le := binKL_le_sq_div huu0 huu1 hρ0 hρ1
  have hNu_cast : (N_u : ℝ) = (s : ℝ) - (b_sum : ℝ) + (m : ℝ) - 1 := by
    have h1 : (N_u : ℝ) + 1 + (b_sum : ℝ) = (s : ℝ) + (m : ℝ) := by
      exact_mod_cast (show N_u + 1 + b_sum = s + m by omega)
    linarith
  have hm_cast : (m : ℝ) = (n : ℝ) - (k : ℝ) := by
    have h1 : (k : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hkm
    linarith
  have hinv_rho : kStar * (n : ℝ) + (n : ℝ) = (1 / ρ) * (n : ℝ) := by
    rw [hkStar_def]; field_simp [hρ0.ne']; ring
  have hNu_le : (N_u : ℝ) ≤ (1 / ρ) * (n : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hbs_nn : (0 : ℝ) ≤ (b_sum : ℝ) := Nat.cast_nonneg b_sum
    linarith
  have hNu_ge_half : (n : ℝ) / 2 ≤ (N_u : ℝ) := by
    have hsb_ge : (b_sum : ℝ) + 2 ≤ (s : ℝ) := by exact_mod_cast hb_lt_s
    linarith
  have huu_sub : |u_u - ρ| ≤ 4 * S_scale * θ := by
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have h1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (show (m - 1) + 1 = m by omega)
      linarith
    have hnum_eq : u_u - ρ = (((m : ℝ) - 1) - ρ * (N_u : ℝ)) / (N_u : ℝ) := by
      dsimp only [u_u]; rw [hm1]; field_simp [hNu_pos.ne']
    have hρs_le : ρ * (s : ℝ) ≤ (1 - ρ) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hs_le hρ0.le
      rwa [show ρ * (kStar * (n : ℝ)) = (1 - ρ) * (n : ℝ) by rw [hkStar_def]; field_simp [hρ0.ne']] at this
    have hρs_gt : (1 - ρ) * (n : ℝ) - ρ < ρ * (s : ℝ) := by
      have := mul_lt_mul_of_pos_left hs_gt hρ0
      have hrew : ρ * (kStar * (n : ℝ) - 1) = (1 - ρ) * (n : ℝ) - ρ := by
        rw [hkStar_def]; field_simp [hρ0.ne']
      linarith
    have hdiff_eq : ((m : ℝ) - 1) - ρ * (N_u : ℝ) =
        ((1 - ρ) * (n : ℝ) - ρ * (s : ℝ)) - (1 - ρ) * (k : ℝ) + ρ * (b_sum : ℝ) - (1 - ρ) := by
      rw [hNu_cast, hm_cast]; ring
    have h1ρ_k_le : (1 - ρ) * (k : ℝ) ≤ θ * (n : ℝ) := by
      calc
        (1 - ρ) * (k : ℝ) ≤ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        _ = (k : ℝ) := one_mul _
        _ ≤ θ * (n : ℝ) := hk_le
    have h1ρ_k_nn : 0 ≤ (1 - ρ) * (k : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hρ_bs_le : ρ * (b_sum : ℝ) ≤ sStar * θ * (n : ℝ) := by
      have h1 : (b_sum : ℝ) ≤ sStar * (θ * (n : ℝ)) :=
        hbs_le.trans (mul_le_mul_of_nonneg_left hk_le hsStar_pos.le)
      calc
        ρ * (b_sum : ℝ) ≤ 1 * (b_sum : ℝ) := mul_le_mul_of_nonneg_right hρ1.le (Nat.cast_nonneg _)
        _ = (b_sum : ℝ) := one_mul _
        _ ≤ sStar * (θ * (n : ℝ)) := h1
        _ = sStar * θ * (n : ℝ) := by ring
    have hρ_bs_nn : 0 ≤ ρ * (b_sum : ℝ) := mul_nonneg hρ0.le (Nat.cast_nonneg _)
    have hnum_abs : |((m : ℝ) - 1) - ρ * (N_u : ℝ)| ≤ 2 * S_scale * θ * (n : ℝ) := by
      rw [hdiff_eq, abs_le]
      have hS_expand : 2 * S_scale * θ * (n : ℝ) = 4 * θ * (n : ℝ) + 4 * sStar * θ * (n : ℝ) := by
        rw [hS_def]; ring
      rw [hS_expand]
      constructor <;> linarith
    rw [hnum_eq, abs_div, abs_of_pos hNu_pos, div_le_iff₀ hNu_pos]
    have h4S : 2 * S_scale * θ * (n : ℝ) ≤ 4 * S_scale * θ * (N_u : ℝ) := by
      have := mul_le_mul_of_nonneg_left hNu_ge_half (show (0 : ℝ) ≤ 4 * S_scale * θ by positivity)
      linarith
    exact hnum_abs.trans h4S
  have hsq_u : (u_u - ρ) ^ 2 ≤ (4 * S_scale * θ) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) huu_sub 2
  by_cases hbn : 0 ≤ binKL u_u ρ
  · have h1 : (N_u : ℝ) * binKL u_u ρ ≤
        ((1 / ρ) * (n : ℝ)) * ((4 * S_scale * θ) ^ 2 / (ρ * (1 - ρ))) :=
      mul_le_mul hNu_le (hkl_u_le.trans (div_le_div_of_nonneg_right hsq_u (by positivity)))
        hbn (by positivity)
    calc
      p * ((N_u : ℝ) * binKL u_u ρ)
        ≤ p * (((1 / ρ) * (n : ℝ)) * ((4 * S_scale * θ) ^ 2 / (ρ * (1 - ρ)))) :=
          mul_le_mul_of_nonneg_left h1 hp0.le
      _ = (K_kl * θ) * (θ * (n : ℝ)) := by
            rw [hK_def]; field_simp [hρ0.ne', (show 1 - ρ ≠ 0 by linarith)]
      _ ≤ (L / 4) * (θ * (n : ℝ)) := mul_le_mul_of_nonneg_right hθ_kl (by positivity)
      _ = (L * θ / 4) * (n : ℝ) := by ring
  · push Not at hbn
    have hL_nn : 0 ≤ (L * θ / 4) * (n : ℝ) := by
      have hK_nn : 0 ≤ K_kl * θ := by rw [hK_def]; positivity
      have hL_nn' : 0 ≤ L := by linarith
      positivity
    exact (mul_nonpos_of_nonneg_of_nonpos hp0.le
      (mul_nonpos_of_nonneg_of_nonpos hNu_pos.le hbn.le)).trans hL_nn

/-- **Wall 8 (`W8-Lp`, Exponential Blowup on Every AEP-Typical Band):**
For every odd `q ≥ 3`, `ρ ∈ (0, 1)`, `1 < p` satisfying `1 < alphaP q ρ p`, and every `ε > 0`,
there exist `η > 0`, `C > 0`, and `N0 : ℕ` such that for all `n ≥ N0`,
`C * exp(η * n) ≤ ringLpNorm q n p (piRestrict q ρ n (aepBandWords n ρ ε))`. -/
theorem wall8_aep_lp_exponential_blowup {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ p ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp : 1 < p)
    (hα : 1 < alphaP q ρ p) (hε : 0 < ε) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      C * Real.exp (η * (n : ℝ)) ≤
        ringLpNorm q n p (piRestrict q ρ n (aepBandWords n ρ ε)) := by
  have hp0 : 0 < p := by linarith
  have h1ρp_pos : 0 < (1 - ρ) ^ p := Real.rpow_pos_of_pos (by linarith) p
  have h1ρp_lt1 : (1 - ρ) ^ p < 1 := Real.rpow_lt_one (by linarith) (by linarith) hp0
  set ρ_b : ℝ := 1 - (1 - ρ) ^ p
  have hρb0 : 0 < ρ_b := by linarith
  have hρb1 : ρ_b < 1 := by linarith
  set sStar : ℝ := (1 - ρ) ^ p / ρ_b
  have hsStar_pos : 0 < sStar := div_pos h1ρp_pos hρb0
  set kStar : ℝ := (1 - ρ) / ρ
  have hkStar_pos : 0 < kStar := div_pos (by linarith) hρ0
  set L : ℝ := Real.log (alphaP q ρ p)
  have hL_pos : 0 < L := Real.log_pos hα
  set S_scale : ℝ := 2 * (1 + sStar)
  have hS_pos : 0 < S_scale := by positivity
  set K_kl : ℝ := p * (1 / ρ) * (4 * S_scale) ^ 2 / (ρ * (1 - ρ))
  have hK_pos : 0 < K_kl := by positivity
  set θ : ℝ := min (min (1 / 4) (kStar / (4 * (sStar + 1)))) (L / (4 * K_kl))
  have hθ_pos : 0 < θ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hθ_le_qtr : θ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hθ_le_s : θ ≤ kStar / (4 * (sStar + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hsStar_θ_le : sStar * θ ≤ kStar / 4 := by
    have := mul_le_mul_of_nonneg_left hθ_le_s hsStar_pos.le
    have hfrac : sStar / (sStar + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc
      sStar * θ ≤ sStar * (kStar / (4 * (sStar + 1))) := this
      _ = (sStar / (sStar + 1)) * (kStar / 4) := by
            field_simp [(show sStar + 1 ≠ 0 by positivity)]
      _ ≤ 1 * (kStar / 4) := mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = kStar / 4 := one_mul _
  have hθ_kl : K_kl * θ ≤ L / 4 := by
    have hle : θ ≤ L / (4 * K_kl) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hle hK_pos.le
    calc K_kl * θ ≤ K_kl * (L / (4 * K_kl)) := this
      _ = L / 4 := by field_simp [hK_pos.ne']
  set η_pow : ℝ := L * θ / 4
  have hηpow_pos : 0 < η_pow := by positivity
  set d_poly : ℕ := Nat.ceil (p + 2)
  have hd_ge : p + 1 ≤ (d_poly : ℝ) := by
    have := Nat.le_ceil (p + 2); linarith
  have hpoly_tendsto : Filter.Tendsto
      (fun n : ℕ => ((1 / ρ + 2) * (n : ℝ)) ^ d_poly / Real.exp (η_pow * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d_poly
    have hcomp := h1.comp (Filter.Tendsto.const_mul_atTop hηpow_pos tendsto_natCast_atTop_atTop)
    have hscale := hcomp.const_mul (((1 / ρ + 2) / η_pow) ^ d_poly)
    rw [mul_zero] at hscale
    refine hscale.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [Real.exp_neg, ← mul_assoc, ← mul_pow,
      show (1 / ρ + 2) / η_pow * (η_pow * (n : ℝ)) = (1 / ρ + 2) * (n : ℝ) by
        field_simp [hηpow_pos.ne'],
      ← div_eq_mul_inv]
  set c_pref : ℝ := ρ_b * ρ ^ p
  have hcpref_pos : 0 < c_pref := mul_pos hρb0 (Real.rpow_pos_of_pos hρ0 p)
  rcases Metric.tendsto_atTop.mp hpoly_tendsto (c_pref / 2) (by positivity) with ⟨N1, hN1⟩
  set K_b : ℝ := (1 / ρ_b + 2) * 16 / (ρ_b * (1 - ρ_b))
  have hKb_pos : 0 < K_b := by positivity
  set N0 : ℕ := max N1 (max (Nat.ceil (32 / θ) + 8) (max (Nat.ceil (32 / (sStar * θ)) + 8)
    (max (Nat.ceil (4 / ε) + 8) (max (Nat.ceil (16 * K_b / (L * θ)) + 8)
      (Nat.ceil (16 / kStar) + 8)))))
  set C_pow : ℝ := Real.exp (-(L + 1 + p * |Real.log (1 - ρ)|))
  have hCpow_pos : 0 < C_pow := Real.exp_pos _
  refine ⟨η_pow / p, C_pow ^ p⁻¹, by positivity, Real.rpow_pos_of_pos hCpow_pos _, N0, fun n hn => ?_⟩
  have hn_ge8 : 8 ≤ n := le_trans (by omega : 8 ≤ N0) hn
  have hn8_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge8
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hθn_ge : 32 ≤ θ * (n : ℝ) := by
    have hle : Nat.ceil (32 / θ) ≤ n := le_trans (by omega : Nat.ceil (32 / θ) ≤ N0) hn
    have hle_r : ((Nat.ceil (32 / θ) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    have h1 := (div_le_iff₀ hθ_pos).mp ((Nat.le_ceil _).trans hle_r)
    linarith
  have hsθn_ge : 32 ≤ sStar * θ * (n : ℝ) := by
    have hle : Nat.ceil (32 / (sStar * θ)) ≤ n := le_trans (by omega : Nat.ceil (32 / (sStar * θ)) ≤ N0) hn
    have hle_r : ((Nat.ceil (32 / (sStar * θ)) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    have h1 := (div_le_iff₀ (mul_pos hsStar_pos hθ_pos)).mp ((Nat.le_ceil _).trans hle_r)
    linarith
  have hkn_ge : 16 ≤ kStar * (n : ℝ) := by
    have hle : Nat.ceil (16 / kStar) ≤ n := le_trans (by omega : Nat.ceil (16 / kStar) ≤ N0) hn
    have hle_r : ((Nat.ceil (16 / kStar) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    have h1 := (div_le_iff₀ hkStar_pos).mp ((Nat.le_ceil _).trans hle_r)
    linarith
  set k : ℕ := Nat.floor (θ * (n : ℝ))
  have hk_le : (k : ℝ) ≤ θ * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_gt : θ * (n : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this.le
  have hk_le_qtr : (k : ℝ) ≤ (1 / 4) * (n : ℝ) :=
    hk_le.trans (mul_le_mul_of_nonneg_right hθ_le_qtr hn_pos.le)
  have hk_lt_n : k + 4 ≤ n := by
    have : (k : ℝ) + 4 ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  set m : ℕ := n - k
  have hkm : k + m = n := Nat.add_sub_of_le (by omega)
  have hm2 : 2 ≤ m := by omega
  set s : ℕ := Nat.floor (kStar * (n : ℝ))
  have hs_le : (s : ℝ) ≤ kStar * (n : ℝ) := Nat.floor_le (by positivity)
  have hs_gt : kStar * (n : ℝ) - 1 < (s : ℝ) := Nat.sub_one_lt_floor _
  set b_sum : ℕ := Nat.floor (sStar * (k : ℝ))
  have hbs_le : (b_sum : ℝ) ≤ sStar * (k : ℝ) := Nat.floor_le (by positivity)
  have hbs_gt : sStar * (k : ℝ) - 1 < (b_sum : ℝ) := Nat.sub_one_lt_floor _
  have hbs1 : 1 ≤ b_sum := by
    have hk_half : θ * (n : ℝ) / 2 ≤ (k : ℝ) := by linarith
    have hsk_ge : 16 ≤ sStar * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk_half hsStar_pos.le
      linarith
    have : (1 : ℝ) < (b_sum : ℝ) := by linarith
    exact_mod_cast this.le
  have hbs_le_kStar : (b_sum : ℝ) ≤ (kStar / 4) * (n : ℝ) := by
    calc
      (b_sum : ℝ) ≤ sStar * (k : ℝ) := hbs_le
      _ ≤ sStar * (θ * (n : ℝ)) := mul_le_mul_of_nonneg_left hk_le hsStar_pos.le
      _ = (sStar * θ) * (n : ℝ) := by ring
      _ ≤ (kStar / 4) * (n : ℝ) := mul_le_mul_of_nonneg_right hsStar_θ_le hn_pos.le
  have hb_lt_s : b_sum + 2 ≤ s := by
    have : (b_sum : ℝ) + 2 ≤ (s : ℝ) := by linarith
    exact_mod_cast this
  have hsb1 : 1 ≤ s - b_sum := by omega
  have hslice_sub : sumSliceWords n s ⊆ aepBandWords n ρ ε := by
    intro w hw
    change |((∑ i : Fin n, w i : ℕ) : ℝ) - kStar * (n : ℝ)| ≤ ε * (n : ℝ)
    rw [hw]
    have habs : |(s : ℝ) - kStar * (n : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h1_le : 1 ≤ ε * (n : ℝ) := by
      have hle : Nat.ceil (4 / ε) ≤ n := le_trans (by omega : Nat.ceil (4 / ε) ≤ N0) hn
      have h4 : 4 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle)
      linarith [(div_le_iff₀ hε).mp h4]
    linarith
  have hfloor := wall8_sumSlice_lp_floor (q := q) (k := k) (m := m) (s := s) (b_sum := b_sum)
    hq hq3 (by omega) (by omega) (by omega) hρ0.le hρ1.le hp.le
  have hlp_mono : ringLpPow q (k + m) p (piRestrict q ρ (k + m) (sumSliceWords (k + m) s)) ≤
      ringLpPow q n p (piRestrict q ρ n (aepBandWords n ρ ε)) := by
    rw [ringLpPow_piRestrict_sumSlice_cast hkm ρ p s]
    unfold ringLpPow ringMeanQ
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
    rw [abs_of_nonneg (piRestrict_nonneg hρ0.le hρ1.le n _ y),
        abs_of_nonneg (piRestrict_nonneg hρ0.le hρ1.le n _ y)]
    exact piRestrict_mono hρ0 hρ1 hslice_sub y
  -- 1) Prefix & remainder KL bounds via extracted lemmas
  have hnb_b := negBinom_prob_ge_exp_binKL hk2 hbs1 hρb0 hρb1
  let N_b : ℕ := b_sum + k - 1
  let u_b : ℝ := ((k - 1 : ℕ) : ℝ) / (N_b : ℝ)
  have hNb_kl : (N_b : ℝ) * binKL u_b ρ_b ≤ (L * θ / 8) * (n : ℝ) := by
    have hle : Nat.ceil (16 * K_b / (L * θ)) ≤ n :=
      le_trans (by omega : Nat.ceil (16 * K_b / (L * θ)) ≤ N0) hn
    have hle_r : ((Nat.ceil (16 * K_b / (L * θ)) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    exact wall8_lp_prefix_kl hρb0 hρb1 (by dsimp only [sStar, ρ_b]; ring) hL_pos hθ_pos rfl
      hk2 hbs1 hbs_le hbs_gt ((Nat.le_ceil _).trans hle_r)
  have hnb_u := negBinom_prob_ge_exp_binKL hm2 hsb1 hρ0 hρ1
  let N_u : ℕ := (s - b_sum) + m - 1
  let u_u : ℝ := ((m - 1 : ℕ) : ℝ) / (N_u : ℝ)
  have hpNu_kl : p * ((N_u : ℝ) * binKL u_u ρ) ≤ (L * θ / 4) * (n : ℝ) :=
    wall8_lp_rem_kl hρ0 hρ1 hp0 hsStar_pos rfl rfl rfl hθ_pos hθ_kl hkm hm2 hb_lt_s
      hk_le hk_le_qtr hs_le hs_gt hbs_le hθn_ge hsθn_ge
  have hm_cast : (m : ℝ) = (n : ℝ) - (k : ℝ) := by
    have h1 : (k : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hkm
    linarith
  have hinv_rho : kStar * (n : ℝ) + (n : ℝ) = (1 / ρ) * (n : ℝ) := by
    dsimp only [kStar]; field_simp [hρ0.ne']; ring
  -- 3) Combine all factors
  have hpow_identity :
      (q : ℝ) ^ ((p - 1) * (k : ℝ)) * (Nat.choose (b_sum + k - 1) (k - 1) : ℝ) *
        (ρ ^ k * (1 - ρ) ^ b_sum) ^ p =
      (alphaP q ρ p) ^ k *
        ((Nat.choose N_b (k - 1) : ℝ) * ρ_b ^ k * (1 - ρ_b) ^ b_sum) := by
    have h1 : (ρ ^ k * (1 - ρ) ^ b_sum) ^ p = (ρ ^ p) ^ k * ((1 - ρ) ^ p) ^ b_sum := by
      rw [Real.mul_rpow (pow_nonneg hρ0.le _) (pow_nonneg (by linarith) _),
        ← Real.rpow_natCast ρ k, ← Real.rpow_natCast (1 - ρ) b_sum,
        ← Real.rpow_mul hρ0.le, ← Real.rpow_mul (by linarith : 0 ≤ 1 - ρ),
        mul_comm (k : ℝ) p, mul_comm (b_sum : ℝ) p,
        Real.rpow_mul hρ0.le, Real.rpow_mul (by linarith : 0 ≤ 1 - ρ),
        Real.rpow_natCast, Real.rpow_natCast]
    have h2 : (q : ℝ) ^ ((p - 1) * (k : ℝ)) = ((q : ℝ) ^ (p - 1)) ^ k := by
      rw [Real.rpow_mul (by positivity : (0 : ℝ) ≤ (q : ℝ)), Real.rpow_natCast]
    have h3 : (1 - ρ_b) = (1 - ρ) ^ p := by dsimp only [ρ_b]; ring
    rw [h1, h2, h3]
    unfold alphaP
    rw [div_pow, mul_pow]
    have hρb_ne : ρ_b ^ k ≠ 0 := (pow_pos hρb0 k).ne'
    dsimp only [N_b, ρ_b] at hρb_ne ⊢
    field_simp [hρb_ne]
  have hα_pow : Real.exp (L * θ * (n : ℝ) - L) ≤ (alphaP q ρ p) ^ k := by
    rw [show (alphaP q ρ p) ^ k = Real.exp ((k : ℝ) * L) by
      rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) _)]]
    exact Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_right hk_gt.le hL_pos.le
      linarith)
  have hpref_comb : Real.exp (-(η_pow * (n : ℝ))) ≤
      (ρ_b / ((b_sum + k : ℕ) : ℝ)) * (ρ / ((s - b_sum + m : ℕ) : ℝ)) ^ p := by
    have hbk_le : ((b_sum + k : ℕ) : ℝ) ≤ (1 / ρ + 2) * (n : ℝ) := by
      have hcast : ((b_sum + k : ℕ) : ℝ) = (b_sum : ℝ) + (k : ℝ) := by push_cast; rfl
      have hsb : (b_sum : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show b_sum ≤ s by omega)
      linarith only [hcast, hsb, hs_le, hk_le_qtr, hinv_rho, hn_pos]
    have hsm_le : ((s - b_sum + m : ℕ) : ℝ) ≤ (1 / ρ + 2) * (n : ℝ) := by
      have hcast : ((s - b_sum + m : ℕ) : ℝ) + (b_sum : ℝ) = (s : ℝ) + (m : ℝ) := by
        exact_mod_cast (show (s - b_sum + m) + b_sum = s + m by omega)
      have hbs_nn : (0 : ℝ) ≤ (b_sum : ℝ) := Nat.cast_nonneg b_sum
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith only [hcast, hs_le, hm_cast, hinv_rho, hbs_nn, hk_nn, hn_pos]
    let M_n : ℝ := (1 / ρ + 2) * (n : ℝ)
    have hMn_ge1 : 1 ≤ M_n := by
      have h1 : (0 : ℝ) < 1 / ρ := by positivity
      have h2 : (2 : ℝ) ≤ 1 / ρ + 2 := by linarith only [h1]
      have h3 : (2 : ℝ) * 8 ≤ (1 / ρ + 2) * (n : ℝ) := mul_le_mul h2 hn8_r (by norm_num) (by linarith only [h2])
      dsimp only [M_n]; linarith only [h3]
    have hMn_pos : 0 < M_n := by linarith only [hMn_ge1]
    have hbk_pos : (0 : ℝ) < ((b_sum + k : ℕ) : ℝ) := by positivity
    have hsm_pos : (0 : ℝ) < ((s - b_sum + m : ℕ) : ℝ) := by positivity
    have hden_le : ((b_sum + k : ℕ) : ℝ) * ((s - b_sum + m : ℕ) : ℝ) ^ p ≤ M_n ^ d_poly := by
      calc
        ((b_sum + k : ℕ) : ℝ) * ((s - b_sum + m : ℕ) : ℝ) ^ p
          ≤ M_n * M_n ^ p := mul_le_mul hbk_le
              (Real.rpow_le_rpow hsm_pos.le hsm_le hp0.le)
              (Real.rpow_nonneg hsm_pos.le p) hMn_pos.le
        _ = M_n ^ (1 + p) := by rw [Real.rpow_add hMn_pos, Real.rpow_one]
        _ ≤ M_n ^ (d_poly : ℝ) := Real.rpow_le_rpow_of_exponent_le hMn_ge1 (by linarith only [hd_ge])
        _ = M_n ^ d_poly := Real.rpow_natCast M_n d_poly
    have hdist := hN1 n (le_trans (le_max_left _ _) hn)
    have hdiv_pos : 0 < M_n ^ d_poly / Real.exp (η_pow * (n : ℝ)) :=
      div_pos (pow_pos hMn_pos d_poly) (Real.exp_pos _)
    rw [Real.dist_eq, sub_zero, abs_of_pos hdiv_pos] at hdist
    have hprod_le : M_n ^ d_poly ≤ c_pref * Real.exp (η_pow * (n : ℝ)) := by
      have h1 := (div_le_iff₀ (Real.exp_pos (η_pow * (n : ℝ)))).mp hdist.le
      have h2 : (0 : ℝ) ≤ c_pref * Real.exp (η_pow * (n : ℝ)) :=
        mul_nonneg hcpref_pos.le (Real.exp_pos _).le
      linarith only [h1, h2]
    have hden_pos : 0 < ((b_sum + k : ℕ) : ℝ) * ((s - b_sum + m : ℕ) : ℝ) ^ p :=
      mul_pos hbk_pos (Real.rpow_pos_of_pos hsm_pos p)
    rw [Real.div_rpow hρ0.le hsm_pos.le, div_mul_div_comm, Real.exp_neg,
      le_div_iff₀ hden_pos, inv_mul_le_iff₀ (Real.exp_pos _)]
    calc
      ((b_sum + k : ℕ) : ℝ) * ((s - b_sum + m : ℕ) : ℝ) ^ p
        ≤ M_n ^ d_poly := hden_le
      _ ≤ c_pref * Real.exp (η_pow * (n : ℝ)) := hprod_le
      _ = Real.exp (η_pow * (n : ℝ)) * (ρ_b * ρ ^ p) := by dsimp only [c_pref]; ring
  have hpow_ge : C_pow * Real.exp (η_pow * (n : ℝ)) ≤
      ringLpPow q n p (piRestrict q ρ n (aepBandWords n ρ ε)) := by
    have h1 : C_pow * Real.exp (η_pow * (n : ℝ)) ≤
        Real.exp (L * θ * (n : ℝ) - L) *
          (Real.exp (-(η_pow * (n : ℝ))) *
            Real.exp (-(L * θ / 8) * (n : ℝ)) *
            Real.exp (-(L * θ / 4) * (n : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [C_pow, η_pow]
      have hnonneg : 0 ≤ 1 + p * |Real.log (1 - ρ)| :=
        add_nonneg zero_le_one (mul_nonneg hp0.le (abs_nonneg _))
      have hLθn_nn : 0 ≤ L * θ * (n : ℝ) := mul_nonneg (mul_nonneg hL_pos.le hθ_pos.le) hn_pos.le
      linarith only [hnonneg, hLθn_nn]
    have h2 :
        Real.exp (L * θ * (n : ℝ) - L) *
          (Real.exp (-(η_pow * (n : ℝ))) *
            Real.exp (-(L * θ / 8) * (n : ℝ)) *
            Real.exp (-(L * θ / 4) * (n : ℝ))) ≤
        (alphaP q ρ p) ^ k *
          (((ρ_b / ((b_sum + k : ℕ) : ℝ)) * Real.exp (-(N_b : ℝ) * binKL u_b ρ_b)) *
            ((ρ / ((s - b_sum + m : ℕ) : ℝ)) * Real.exp (-(N_u : ℝ) * binKL u_u ρ)) ^ p) := by
      have hbk_pos : (0 : ℝ) < ((b_sum + k : ℕ) : ℝ) := by positivity
      have hsm_pos : (0 : ℝ) < ((s - b_sum + m : ℕ) : ℝ) := by positivity
      rw [Real.mul_rpow (div_nonneg hρ0.le hsm_pos.le) (Real.exp_pos _).le, ← Real.exp_mul]
      have hrhs_reorg :
          (alphaP q ρ p) ^ k *
            (((ρ_b / ((b_sum + k : ℕ) : ℝ)) * Real.exp (-(N_b : ℝ) * binKL u_b ρ_b)) *
              ((ρ / ((s - b_sum + m : ℕ) : ℝ)) ^ p * Real.exp (-(N_u : ℝ) * binKL u_u ρ * p))) =
          (alphaP q ρ p) ^ k *
            (((ρ_b / ((b_sum + k : ℕ) : ℝ)) * (ρ / ((s - b_sum + m : ℕ) : ℝ)) ^ p) *
              Real.exp (-(N_b : ℝ) * binKL u_b ρ_b) *
              Real.exp (-(p * ((N_u : ℝ) * binKL u_u ρ)))) := by
        have hexp_eq : -(N_u : ℝ) * binKL u_u ρ * p = -(p * ((N_u : ℝ) * binKL u_u ρ)) := by ring
        rw [hexp_eq]; ring
      rw [hrhs_reorg]
      have hα_nn : 0 ≤ (alphaP q ρ p) ^ k := pow_nonneg (by linarith only [hα]) k
      have hpref_nn : 0 ≤ (ρ_b / ((b_sum + k : ℕ) : ℝ)) * (ρ / ((s - b_sum + m : ℕ) : ℝ)) ^ p :=
        mul_nonneg (div_nonneg hρb0.le hbk_pos.le) (Real.rpow_nonneg (div_nonneg hρ0.le hsm_pos.le) p)
      have he1 : -(L * θ / 4) * (n : ℝ) ≤ -(p * ((N_u : ℝ) * binKL u_u ρ)) := by linarith only [hpNu_kl]
      have he2 : -(L * θ / 8) * (n : ℝ) ≤ -(N_b : ℝ) * binKL u_b ρ_b := by
        have : -(N_b : ℝ) * binKL u_b ρ_b = -((N_b : ℝ) * binKL u_b ρ_b) := by ring
        linarith only [hNb_kl, this]
      refine mul_le_mul hα_pow ?_
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le) hα_nn
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr he1) (Real.exp_pos _).le
        (mul_nonneg hpref_nn (Real.exp_pos _).le)
      exact mul_le_mul hpref_comb (Real.exp_le_exp.mpr he2) (Real.exp_pos _).le hpref_nn
    have h3 :
        (alphaP q ρ p) ^ k *
          (((ρ_b / ((b_sum + k : ℕ) : ℝ)) * Real.exp (-(N_b : ℝ) * binKL u_b ρ_b)) *
            ((ρ / ((s - b_sum + m : ℕ) : ℝ)) * Real.exp (-(N_u : ℝ) * binKL u_u ρ)) ^ p) ≤
        (alphaP q ρ p) ^ k *
          (((Nat.choose N_b (k - 1) : ℝ) * ρ_b ^ k * (1 - ρ_b) ^ b_sum) *
            ((Nat.choose N_u (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ (s - b_sum)) ^ p) := by
      have hα_nn : 0 ≤ (alphaP q ρ p) ^ k := pow_nonneg (by linarith only [hα]) k
      have hbk_pos : (0 : ℝ) < ((b_sum + k : ℕ) : ℝ) := by positivity
      have hsm_pos : (0 : ℝ) < ((s - b_sum + m : ℕ) : ℝ) := by positivity
      have hb_rhs_nn : 0 ≤ (Nat.choose N_b (k - 1) : ℝ) * ρ_b ^ k * (1 - ρ_b) ^ b_sum :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρb0.le k)) (pow_nonneg (by linarith only [hρb1]) b_sum)
      have hu_lhs_nn : 0 ≤ (ρ / ((s - b_sum + m : ℕ) : ℝ)) * Real.exp (-(N_u : ℝ) * binKL u_u ρ) :=
        mul_nonneg (div_nonneg hρ0.le hsm_pos.le) (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_left ?_ hα_nn
      refine mul_le_mul hnb_b (Real.rpow_le_rpow hu_lhs_nn hnb_u hp0.le)
        (Real.rpow_nonneg hu_lhs_nn p) hb_rhs_nn
    have h4 :
        (alphaP q ρ p) ^ k *
          (((Nat.choose N_b (k - 1) : ℝ) * ρ_b ^ k * (1 - ρ_b) ^ b_sum) *
            ((Nat.choose N_u (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ (s - b_sum)) ^ p) ≤
        ringLpPow q n p (piRestrict q ρ n (aepBandWords n ρ ε)) := by
      calc
        _ = ((alphaP q ρ p) ^ k * ((Nat.choose N_b (k - 1) : ℝ) * ρ_b ^ k * (1 - ρ_b) ^ b_sum)) *
              ((Nat.choose (s - b_sum + m - 1) (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ (s - b_sum)) ^ p := by
              dsimp only [N_u]; ring
        _ = (q : ℝ) ^ ((p - 1) * (k : ℝ)) * (Nat.choose (b_sum + k - 1) (k - 1) : ℝ) *
              (ρ ^ k * (1 - ρ) ^ b_sum) ^ p *
              ((Nat.choose (s - b_sum + m - 1) (m - 1) : ℝ) * ρ ^ m * (1 - ρ) ^ (s - b_sum)) ^ p := by
              rw [← hpow_identity]
        _ ≤ ringLpPow q (k + m) p (piRestrict q ρ (k + m) (sumSliceWords (k + m) s)) := hfloor
        _ ≤ ringLpPow q n p (piRestrict q ρ n (aepBandWords n ρ ε)) := hlp_mono
    exact h1.trans (h2.trans (h3.trans h4))
  unfold ringLpNorm
  calc
    C_pow ^ p⁻¹ * Real.exp (η_pow / p * (n : ℝ))
      = (C_pow * Real.exp (η_pow * (n : ℝ))) ^ p⁻¹ := by
          rw [Real.mul_rpow hCpow_pos.le (Real.exp_pos _).le,
            Real.rpow_def_of_pos (Real.exp_pos (η_pow * (n : ℝ))) p⁻¹, Real.log_exp]
          congr 2; ring
    _ ≤ (ringLpPow q n p (piRestrict q ρ n (aepBandWords n ρ ε))) ^ p⁻¹ :=
          Real.rpow_le_rpow (by positivity) hpow_ge (inv_nonneg.mpr hp0.le)

/-- **Concrete `q = 5`, `p = 2` Specialization:** at the critical tilt `ρ = rhoCrit 5`,
`1 < alphaP 5 (rhoCrit 5) 2`, so every AEP-typical band of `q = 5` blows up exponentially in `L^2`. -/
theorem one_lt_alphaP_five_two : 1 < alphaP 5 (rhoCrit 5) 2 := by
  have hq4 : (4 : ℝ) < (5 : ℝ) := by norm_num
  have hL_pos : 0 < lamCrit 5 := by linarith [(lamCrit_mem_Ioo hq4).1]
  have hρ_def : rhoCrit 5 = 1 - (lamCrit 5)⁻¹ := by
    unfold rhoCrit lamCrit
    rw [Real.rpow_neg (by norm_num)]
  have hρ_mem := rhoCrit_mem_Ioo hq4
  have hL_gt : (3 : ℝ) / 2 < lamCrit 5 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have h1 : (7 : ℝ) * Real.log 2 < 12 * Real.log (3 / 2 : ℝ) := by
      have : Real.log ((2 : ℝ) ^ (7 : ℕ)) < Real.log ((3 / 2 : ℝ) ^ (12 : ℕ)) :=
        Real.log_lt_log (by positivity) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at this
      norm_num at this; exact this
    have h2 : (12 : ℝ) * Real.log (5 / 2 : ℝ) < 7 * Real.log 5 := by
      have : Real.log ((5 / 2 : ℝ) ^ (12 : ℕ)) < Real.log ((5 : ℝ) ^ (7 : ℕ)) :=
        Real.log_lt_log (by positivity) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at this
      norm_num at this; exact this
    have hphi_lt : phiBalance 5 (3 / 2 : ℝ) < 1 := by
      unfold phiBalance
      rw [div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)]
      have hlog_lhs : Real.log (5 * ((3 / 2 : ℝ) - 1)) = Real.log (5 / 2 : ℝ) := by norm_num
      have hlog_rhs : Real.log ((3 / 2 : ℝ) ^ (Real.log 5 / Real.log 2)) =
          (Real.log 5 / Real.log 2) * Real.log (3 / 2 : ℝ) := by
        rw [Real.log_rpow (by norm_num)]
      have hlt_log : Real.log (5 * ((3 / 2 : ℝ) - 1)) <
          Real.log ((3 / 2 : ℝ) ^ (Real.log 5 / Real.log 2)) := by
        rw [hlog_lhs, hlog_rhs, div_mul_eq_mul_div, lt_div_iff₀ hlog2_pos]
        nlinarith
      exact (Real.log_lt_log_iff (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)).mp hlt_log
    by_contra hle
    push Not at hle
    have hα_lt : Real.log 5 / Real.log 2 < 7 / 3 := by
      rw [div_lt_iff₀ hlog2_pos]
      have h35 : (3 : ℝ) * Real.log 5 < 7 * Real.log 2 := by
        have : Real.log ((5 : ℝ) ^ (3 : ℕ)) < Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
          Real.log_lt_log (by positivity) (by norm_num)
        rw [Real.log_pow, Real.log_pow] at this
        norm_num at this; exact this
      linarith
    set α : ℝ := Real.log 5 / Real.log 2
    have hα_gt1 : 1 < α := by
      dsimp only [α]; rw [one_lt_div hlog2_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
    let g : ℝ → ℝ := fun x => x ^ α - 5 * (x - 1)
    have hg_deriv : ∀ x ∈ Set.Icc (1 : ℝ) (3 / 2), HasDerivAt g (α * x ^ (α - 1) - 5) x := by
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hd1 : HasDerivAt (fun t : ℝ => t ^ α) (α * x ^ (α - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
      have hd2 : HasDerivAt (fun t : ℝ => 5 * (t - 1)) 5 x := by
        simpa using ((hasDerivAt_id x).sub_const 1).const_mul (5 : ℝ)
      exact hd1.sub hd2
    have hg_anti : AntitoneOn g (Set.Icc (1 : ℝ) (3 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hg_deriv x hx').deriv]
        have hx_le : x ^ (α - 1) ≤ (3 / 2 : ℝ) ^ (4 / 3 : ℝ) := by
          have h1 : x ^ (α - 1) ≤ (3 / 2 : ℝ) ^ (α - 1) :=
            Real.rpow_le_rpow (by linarith [hx'.1]) hx'.2 (by linarith)
          have h2 : (3 / 2 : ℝ) ^ (α - 1) ≤ (3 / 2 : ℝ) ^ (4 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          exact h1.trans h2
        have h32_lt2 : (3 / 2 : ℝ) ^ (4 / 3 : ℝ) < 2 := by
          have hpow : ((3 / 2 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℝ) < (2 : ℝ) ^ (3 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]
            norm_num
          by_contra hge; push Not at hge
          exact hpow.not_ge (Real.rpow_le_rpow (by norm_num) hge (by norm_num))
        nlinarith
    have hmem_L : lamCrit 5 ∈ Set.Icc (1 : ℝ) (3 / 2) := ⟨(lamCrit_mem_Ioo hq4).1.le, hle⟩
    have hmem_32 : (3 / 2 : ℝ) ∈ Set.Icc (1 : ℝ) (3 / 2) := ⟨by norm_num, le_rfl⟩
    have hg_ge : g (3 / 2 : ℝ) ≤ g (lamCrit 5) := hg_anti hmem_L hmem_32 hle
    have hg_32_pos : 0 < g (3 / 2 : ℝ) := by
      dsimp only [g, α]
      unfold phiBalance at hphi_lt
      have hden : 0 < (3 / 2 : ℝ) ^ (Real.log 5 / Real.log 2) := Real.rpow_pos_of_pos (by norm_num) _
      have := (div_lt_one hden).mp hphi_lt
      linarith
    have hg_L_eq : g (lamCrit 5) = 0 := by
      have hphi1 : phiBalance 5 (lamCrit 5) = 1 := phiBalance_lamCrit hq4
      unfold phiBalance at hphi1
      have hden : 0 < (lamCrit 5) ^ (Real.log 5 / Real.log 2) := Real.rpow_pos_of_pos hL_pos _
      have heq := (div_eq_one_iff_eq hden.ne').mp hphi1
      dsimp only [g, α]; linarith
    linarith
  have hρ_gt : (1 : ℝ) / 3 < rhoCrit 5 := by
    rw [hρ_def]
    have hinv : (lamCrit 5)⁻¹ < 2 / 3 := by
      rw [show (2 : ℝ) / 3 = ((3 : ℝ) / 2)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) hL_gt
    linarith
  unfold alphaP
  have h2_1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h2_1, Real.rpow_one,
    show rhoCrit 5 ^ (2 : ℝ) = rhoCrit 5 ^ (2 : ℕ) by norm_cast,
    show (1 - rhoCrit 5) ^ (2 : ℝ) = (1 - rhoCrit 5) ^ (2 : ℕ) by norm_cast]
  have hden_pos : 0 < 1 - (1 - rhoCrit 5) ^ 2 := by nlinarith [hρ_mem.1, hρ_mem.2]
  rw [one_lt_div hden_pos]
  push_cast
  nlinarith [hρ_mem.1, hρ_mem.2, hρ_gt]

/-! ## Section 3 — Pillar 2: Jensen Collapse of `SparseWordKernelLpQ` (`S3-Lp` Collapse) -/

/-- Exact level-`d` family density `π_d^{(s)}(y₀) = q^d ∑_{w ∈ s, |w|=d, step(w,y₀)≠none} P_ρ(w)`. -/
def familyDensityZMod (q : ℕ) (ρ : ℝ) (s : Finset (List ℕ)) (d : ℕ) (y₀ : ZMod (q ^ d)) : ℝ :=
  (q : ℝ) ^ d *
    ∑ w ∈ s, if hw : w.length = d then
      if (wordStepZMod q w 0 (castZModPow (by omega) y₀)).isSome then wordProbQ ρ w else 0
    else 0

lemma familyDensityZMod_nonneg {q d : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (s : Finset (List ℕ)) (y₀ : ZMod (q ^ d)) :
    0 ≤ familyDensityZMod q ρ s d y₀ := by
  unfold familyDensityZMod
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
  split_ifs
  · exact wordProbQ_nonneg hρ0 hρ1 w
  · exact le_rfl
  · exact le_rfl

/-- Exact `z`-mean of `familyKernelMassZMod`:
`ringMeanQ q m (familyKernelMassZMod q ρ s d m y) = familyDensityZMod q ρ s d (projZMod ... y)`. -/
theorem ringMeanQ_familyKernelMassZMod {q : ℕ} [NeZero q] (hq3 : 3 ≤ q) (ρ : ℝ)
    (s : Finset (List ℕ)) (d m : ℕ) (y : ZMod (q ^ (m + d))) :
    ringMeanQ q m (familyKernelMassZMod q ρ s d m y) =
      familyDensityZMod q ρ s d (projZMod q (m + d) d (Nat.le_add_left d m) y) := by
  have : NeZero (q ^ m) := neZero_pow_of_one_le_h21 (by omega) m
  have : NeZero (q ^ d) := neZero_pow_of_one_le_h21 (by omega) d
  have hqpos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  unfold ringMeanQ familyKernelMassZMod familyDensityZMod
  rw [← Finset.mul_sum, Finset.sum_comm, pow_add, mul_assoc,
    mul_div_cancel_left₀ _ hqpos.ne']
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w.length = d
  · simp only [hw, ↓reduceDIte]
    have hproj_eq :
        Option.map (projZMod q m 0 (Nat.zero_le m))
          (wordStepZMod q w m (castZModPow (by rw [hw]) y)) =
        wordStepZMod q w 0
          (castZModPow (by omega) (projZMod q (m + d) d (Nat.le_add_left d m) y)) := by
      have hp := projZMod_wordStepZMod (q := q) hq3 w (n := m) (m := 0) (Nat.zero_le m)
        (castZModPow (by rw [hw]) y)
      rw [hp]
      congr 1
      apply ZMod.val_injective
      have : NeZero (q ^ (0 + w.length)) := neZero_pow_of_one_le_h21 (by omega) (0 + w.length)
      have : NeZero (q ^ (m + w.length)) := neZero_pow_of_one_le_h21 (by omega) (m + w.length)
      have : NeZero (q ^ (m + d)) := neZero_pow_of_one_le_h21 (by omega) (m + d)
      rw [val_projZMod (by omega), val_castZModPow, val_castZModPow, val_projZMod (by omega)]
      simp [hw]
    cases hs : wordStepZMod q w m (castZModPow (by rw [hw]) y) with
    | none =>
      rw [hs, Option.map_none] at hproj_eq
      rw [← hproj_eq]
      simp
    | some z0 =>
      rw [hs, Option.map_some] at hproj_eq
      rw [← hproj_eq]
      simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
      rw [Finset.sum_ite_eq, ite_eq_left_iff]
      intro h; exact absurd (Finset.mem_univ z0) h
  · simp [hw]

/-- **Jensen Lower Bound on `familyKernelMassZMod` (`L^p_z ≥ L^1_z = familyDensityZMod`):**
For every `1 ≤ p` and every `y : ZMod (q^(m + d))`,
`familyDensityZMod q ρ s d (projZMod ... y) ≤ ringLpNorm q m p (familyKernelMassZMod q ρ s d m y)`. -/
theorem familyDensityZMod_le_ringLpNorm_familyKernelMassZMod {q : ℕ} [NeZero q]
    (hq3 : 3 ≤ q) {ρ p : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hp : 1 ≤ p)
    (s : Finset (List ℕ)) (d m : ℕ) (y : ZMod (q ^ (m + d))) :
    familyDensityZMod q ρ s d (projZMod q (m + d) d (Nat.le_add_left d m) y) ≤
      ringLpNorm q m p (familyKernelMassZMod q ρ s d m y) := by
  have : NeZero (q ^ m) := neZero_pow_of_one_le_h21 (by omega) m
  have hp0 : 0 < p := by linarith
  have hnn : ∀ z : ZMod (q ^ m), 0 ≤ familyKernelMassZMod q ρ s d m y z := fun z => by
    unfold familyKernelMassZMod
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
    split_ifs
    · exact wordProbQ_nonneg hρ0 hρ1 w
    · exact le_rfl
    · exact le_rfl
  rw [← ringMeanQ_familyKernelMassZMod hq3 ρ s d m y]
  have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  have hjen := sum_mul_rpow_le (Finset.univ : Finset (ZMod (q ^ m)))
    (fun _ => ((q : ℝ) ^ m)⁻¹) (fun z => familyKernelMassZMod q ρ s d m y z)
    (fun _ _ => inv_nonneg.mpr hqm_pos.le) (fun z _ => hnn z) hp
  have hsum_w : (∑ _z : ZMod (q ^ m), ((q : ℝ) ^ m)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
      mul_inv_cancel₀ hqm_pos.ne']
  rw [hsum_w, Real.one_rpow, one_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hjen
  have hlhs : ringMeanQ q m (familyKernelMassZMod q ρ s d m y) =
      ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), familyKernelMassZMod q ρ s d m y z := by
    unfold ringMeanQ; rw [div_eq_inv_mul]
  have hrhs : ringLpPow q m p (familyKernelMassZMod q ρ s d m y) =
      ((q : ℝ) ^ m)⁻¹ * ∑ z : ZMod (q ^ m), (familyKernelMassZMod q ρ s d m y z) ^ p := by
    unfold ringLpPow ringMeanQ
    rw [div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun z _ => by dsimp only; rw [abs_of_nonneg (hnn z)]
  have hmean_nn : 0 ≤ ringMeanQ q m (familyKernelMassZMod q ρ s d m y) := by
    rw [hlhs]; exact mul_nonneg (inv_nonneg.mpr hqm_pos.le) (Finset.sum_nonneg fun z _ => hnn z)
  have hpow_le : (ringMeanQ q m (familyKernelMassZMod q ρ s d m y)) ^ p ≤
      ringLpPow q m p (familyKernelMassZMod q ρ s d m y) := by
    rw [hlhs, hrhs]; exact hjen
  calc
    ringMeanQ q m (familyKernelMassZMod q ρ s d m y)
      = ((ringMeanQ q m (familyKernelMassZMod q ρ s d m y)) ^ p) ^ p⁻¹ := by
          rw [← Real.rpow_mul hmean_nn, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
    _ ≤ (ringLpPow q m p (familyKernelMassZMod q ρ s d m y)) ^ p⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg hmean_nn p) hpow_le (inv_nonneg.mpr hp0.le)
    _ = ringLpNorm q m p (familyKernelMassZMod q ρ s d m y) := rfl

/-- **Jensen Collapse of `SparseWordKernelLpQ` (`S3-Lp` Collapse):**
Every `SparseWordKernelLpQ q lam S b₀ p` with `1 ≤ p` forces the full pointwise `L^∞` polynomial
upper bound on `familyDensityZMod` over `selectedPrefixesQ` (so `L^∞_y L^p_z` never escapes `L^∞_y`). -/
theorem sparseWordKernelLpQ_implies_familyDensity_linf_bound {q S b₀ : ℕ} [NeZero q]
    (hq3 : 3 ≤ q) {lam p : ℝ} (hlam : 1 < lam) (hp : 1 ≤ p)
    (hK : SparseWordKernelLpQ q lam S b₀ p) :
    ∀ (N : ℕ), hK.N0 ≤ N →
      ∀ (y₀ : ZMod (q ^ prefixDepthQ S b₀ N)),
        familyDensityZMod q (1 - lam⁻¹)
          (selectedPrefixesQ (1 - lam⁻¹) S b₀ N) (prefixDepthQ S b₀ N) y₀ ≤
          hK.C * ((prefixDepthQ S b₀ N : ℝ) + 1) ^ hK.κ := by
  intro N hN y₀
  let d : ℕ := prefixDepthQ S b₀ N
  let m : ℕ := terminalDepthQ S b₀ (N + 1) + blockLenQ S b₀ N
  have : NeZero (q ^ d) := neZero_pow_of_one_le_h21 (by omega) d
  have : NeZero (q ^ (m + d)) := neZero_pow_of_one_le_h21 (by omega) (m + d)
  let y : ZMod (q ^ (m + d)) := (y₀.val : ZMod (q ^ (m + d)))
  have hproj_y : projZMod q (m + d) d (Nat.le_add_left d m) y = y₀ := by
    apply ZMod.val_injective
    have hlt : y₀.val < q ^ (m + d) :=
      lt_of_lt_of_le y₀.val_lt (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d m))
    rw [val_projZMod (by omega), ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt y₀.val_lt]
  have hρ0 : 0 ≤ 1 - lam⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hlam.le)
  have hρ1 : 1 - lam⁻¹ ≤ 1 := by linarith [inv_pos.mpr (lt_trans zero_lt_one hlam)]
  have h1 : familyDensityZMod q (1 - lam⁻¹) (selectedPrefixesQ (1 - lam⁻¹) S b₀ N) d y₀ ≤
      ringLpNorm q m p (familyKernelMassZMod q (1 - lam⁻¹)
        (selectedPrefixesQ (1 - lam⁻¹) S b₀ N) d m y) := by
    rw [← hproj_y]
    exact familyDensityZMod_le_ringLpNorm_familyKernelMassZMod hq3 hρ0 hρ1 hp _ d m y
  exact h1.trans (hK.kernel_lp_le N hN y)

/-! ## Section 4 — Pillar 3: `W7` Range Subspace Corollary -/

/-- Exact `0`-word spike lower bound for `ringDensityQ`: for every odd `q ≥ 3`, `ρ ∈ (0, 1)`,
and `k : ℕ`, there exists `y : ZMod (q^k)` with `(q * ρ)^k ≤ ringDensityQ q ρ k y`. -/
theorem ringDensityQ_fixedSpike_ge {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∃ y : ZMod (q ^ k), ((q : ℝ) * ρ) ^ k ≤ ringDensityQ q ρ k y := by
  let w0 : Fin k → ℕ := fun _ => 0
  let y : ZMod (q ^ k) := castZModPow (by simp) (invWordZMod q (List.ofFn w0) 0 0)
  refine ⟨y, ?_⟩
  rw [← piRestrict_univ hq hq3 hρ0 hρ1 k y]
  have hsub : ({w0} : Set (Fin k → ℕ)) ⊆ Set.univ := Set.subset_univ _
  have hmono := piRestrict_mono (q := q) (n := k) hρ0 hρ1 hsub y
  have hsing : piRestrict q ρ k ({w0} : Set (Fin k → ℕ)) y =
      wordLenTransportZMod q ρ k 0 w0 (fun _ => 1) (castZModPow (Nat.zero_add k).symm y) := by
    have hfin : ({w0} : Set (Fin k → ℕ)) = (({w0} : Finset (Fin k → ℕ)) : Set (Fin k → ℕ)) := by simp
    rw [hfin, piRestrict_finset, Finset.sum_singleton]
  rw [hsing] at hmono
  have hval : wordLenTransportZMod q ρ k 0 w0 (fun _ => 1) (castZModPow (Nat.zero_add k).symm y) =
      ((q : ℝ) * ρ) ^ k := by
    unfold wordLenTransportZMod wordTransportZMod
    have hcast : castZModPow (by simp) (castZModPow (Nat.zero_add k).symm y) =
        invWordZMod q (List.ofFn w0) 0 0 := by
      dsimp only [y]
      rw [castZModPow_comp, castZModPow_comp, castZModPow_self]
    rw [hcast, (wordStepZMod_eq_some_invWord_iff hq hq3 (List.ofFn w0) 0 _ 0).mpr rfl]
    simp only [Option.elim'_some, mul_one, List.length_ofFn, wordProbQ, List.sum_ofFn, w0,
      Finset.sum_const_zero, pow_zero, mul_pow]
  rw [hval] at hmono
  exact hmono

private lemma wordStepZMod_fin1 {q n : ℕ} (w : Fin 1 → ℕ) (y : ZMod (q ^ (n + 1))) :
    wordStepZMod q (List.ofFn w) n (castZModPow (by simp) y) = stepZMod q n (w 0) y := by
  have hlist : List.ofFn w = [w 0] := by ext i; cases i <;> simp
  have hgen : ∀ (l : List ℕ) (hl : l = [w 0]) (y' : ZMod (q ^ (n + l.length))),
      wordStepZMod q l n y' = stepZMod q n (w 0) (castZModPow (by rw [hl]; rfl) y') := by
    rintro _ rfl y'; simp [wordStepZMod]
  rw [hgen (List.ofFn w) hlist, castZModPow_comp, castZModPow_self]

/-- Semigroup composition of `syracuseTransferZMod`: `P_1 (P_m g) = P_{m+1} g` (up to `castZModPow`). -/
theorem syracuseTransferZMod_comp_one {q m n : ℕ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (g : ZMod (q ^ n) → ℝ) (y : ZMod (q ^ ((n + m) + 1))) :
    syracuseTransferZMod q ρ 1 (n + m) (syracuseTransferZMod q ρ m n g) y =
      syracuseTransferZMod q ρ (m + 1) n g (castZModPow (Nat.add_assoc n m 1) y) := by
  let F : ℕ × (Fin m → ℕ) → ℝ := fun p =>
    wordLenTransportZMod q ρ (m + 1) n (Fin.cons p.1 p.2) g (castZModPow (Nat.add_assoc n m 1) y)
  have h1 : ∀ a : ℕ,
      wordLenTransportZMod q ρ 1 (n + m) (fun _ => a) (syracuseTransferZMod q ρ m n g) y =
        ∑' w : Fin m → ℕ, F (a, w) := by
    intro a
    unfold wordLenTransportZMod wordTransportZMod syracuseTransferZMod
    rw [wordStepZMod_fin1 (fun _ : Fin 1 => a) y]
    have hlist1 : List.ofFn (fun _ : Fin 1 => a) = [a] := by simp
    simp only [hlist1, List.length_singleton, pow_one, wordProbQ, List.sum_cons, List.sum_nil,
      add_zero]
    cases hs : stepZMod q (n + m) a y with
    | none =>
      simp only [Option.elim'_none, mul_zero]
      have hzero : ∀ w : Fin m → ℕ, F (a, w) = 0 := fun w => by
        dsimp only [F]
        unfold wordLenTransportZMod wordTransportZMod
        have hgen : ∀ (l : List ℕ) (hl : l = a :: List.ofFn w) (y' : ZMod (q ^ (n + l.length))),
            wordStepZMod q l n y' =
              (stepZMod q (n + (List.ofFn w).length) a (castZModPow (by rw [hl]; rfl) y')).bind
                (wordStepZMod q (List.ofFn w) n) := by
          rintro _ rfl y'; simp [wordStepZMod]
        have hcons : List.ofFn (Fin.cons a w) = a :: List.ofFn w := by
          rw [List.ofFn_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
        rw [hgen (List.ofFn (Fin.cons a w)) hcons, castZModPow_comp, castZModPow_comp]
        have hlen : n + m = n + (List.ofFn w).length := by simp
        have hsc := stepZMod_castZModPow (q := q) hlen a y
        rw [hs, Option.map_none] at hsc
        rw [← hsc]; simp
      simp [hzero]
    | some z =>
      simp only [Option.elim'_some]
      rw [← tsum_mul_left]
      congr 1
      funext w
      dsimp only [F]
      unfold wordLenTransportZMod wordTransportZMod
      have hgen : ∀ (l : List ℕ) (hl : l = a :: List.ofFn w) (y' : ZMod (q ^ (n + l.length))),
          wordStepZMod q l n y' =
            (stepZMod q (n + (List.ofFn w).length) a (castZModPow (by rw [hl]; rfl) y')).bind
              (wordStepZMod q (List.ofFn w) n) := by
        rintro _ rfl y'; simp [wordStepZMod]
      have hcons : List.ofFn (Fin.cons a w) = a :: List.ofFn w := by
        rw [List.ofFn_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      rw [hgen (List.ofFn (Fin.cons a w)) hcons, castZModPow_comp, castZModPow_comp]
      have hlen : n + m = n + (List.ofFn w).length := by simp
      have hsc := stepZMod_castZModPow (q := q) hlen a y
      rw [hs, Option.map_some] at hsc
      rw [← hsc, Option.bind_some, hcons, wordProbQ_cons, List.length_cons, pow_succ]
      ring
  have hF_summ : Summable F := by
    have hcomp : F = (fun w : Fin (m + 1) → ℕ =>
        wordLenTransportZMod q ρ (m + 1) n w g (castZModPow (Nat.add_assoc n m 1) y)) ∘
        (finConsEquivH21 m) := by
      funext ⟨a, w⟩; rfl
    rw [hcomp]
    exact ((finConsEquivH21 m).summable_iff).mpr
      (summable_wordLenTransportZMod hρ0 hρ1 (m + 1) n g _)
  have hlhs_eq : syracuseTransferZMod q ρ 1 (n + m) (syracuseTransferZMod q ρ m n g) y =
      ∑' a : ℕ, ∑' w : Fin m → ℕ, F (a, w) := by
    unfold syracuseTransferZMod
    rw [← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]
    congr 1; funext a
    exact h1 a
  rw [hlhs_eq, ← hF_summ.tsum_prod]
  unfold syracuseTransferZMod
  rw [← (finConsEquivH21 m).tsum_eq]
  rfl

/-- Strict convexity of `ringLpPow` along conditional expectation on a non-constant level-1 fiber:
if `f : ZMod (q^(m+1)) → ℝ` is nonneg, `1 < p`, and `f ≠ fun y => condExpZMod ... f y`, then
`ringLpPow q (m+1) p (condExpZMod q (m+1) m _ f) < ringLpPow q (m+1) p f`. -/
lemma ringLpPow_condExpZMod_lt_of_ne {q m : ℕ} [NeZero q] (hq : 2 ≤ q) {p : ℝ} (hp : 1 < p)
    {f : ZMod (q ^ (m + 1)) → ℝ} (hf_nn : ∀ y, 0 ≤ f y)
    (hne : ∃ y : ZMod (q ^ (m + 1)), f y ≠ condExpZMod q (m + 1) m (Nat.le_succ m) f y) :
    ringLpPow q (m + 1) p (condExpZMod q (m + 1) m (Nat.le_succ m) f) <
      ringLpPow q (m + 1) p f := by
  have : NeZero (q ^ (m + 1)) := neZero_pow_of_one_le_h21 (by omega) (m + 1)
  have : NeZero (q ^ m) := neZero_pow_of_one_le_h21 (by omega) m
  have : NeZero (q ^ (m + 1 - m)) := neZero_pow_of_one_le_h21 (by omega) (m + 1 - m)
  have hsc : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) :=
    strictConvexOn_rpow hp
  have hpt_le : ∀ a : ZMod (q ^ m),
      ∑ k : ZMod (q ^ (m + 1 - m)),
          |condExpZMod q (m + 1) m (Nat.le_succ m) f (fiberLift q (m + 1) m a k)| ^ p ≤
        ∑ k : ZMod (q ^ (m + 1 - m)), |f (fiberLift q (m + 1) m a k)| ^ p := by
    intro a
    have hconst : ∀ k : ZMod (q ^ (m + 1 - m)),
        condExpZMod q (m + 1) m (Nat.le_succ m) f (fiberLift q (m + 1) m a k) =
          ((q : ℝ) ^ (m + 1 - m))⁻¹ *
            ∑ j : ZMod (q ^ (m + 1 - m)), f (fiberLift q (m + 1) m a j) := by
      intro k
      rw [condExpZMod_eq (by omega) (Nat.le_succ m)]
      have hproj : projZMod q (m + 1) m (Nat.le_succ m) (fiberLift q (m + 1) m a k) = a := by
        unfold fiberLift
        simp only [map_add, map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val]
        have hzero : (q : ZMod (q ^ m)) ^ m = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
        rw [hzero, zero_mul, add_zero]
      rw [hproj, sum_projZMod_fiber (by omega) (Nat.le_succ m) a f]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
    have hnn_avg : 0 ≤ ((q : ℝ) ^ (m + 1 - m))⁻¹ *
        ∑ j : ZMod (q ^ (m + 1 - m)), f (fiberLift q (m + 1) m a j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hf_nn _)
    rw [abs_of_nonneg hnn_avg]
    have hjen := hsc.convexOn.map_sum_le (t := Finset.univ)
      (w := fun _ : ZMod (q ^ (m + 1 - m)) => ((q : ℝ) ^ (m + 1 - m))⁻¹)
      (p := fun j => f (fiberLift q (m + 1) m a j))
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
            mul_inv_cancel₀ (by positivity)])
      (fun j _ => hf_nn _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
    calc
      (q : ℝ) ^ (m + 1 - m) *
          (((q : ℝ) ^ (m + 1 - m))⁻¹ * ∑ j : ZMod (q ^ (m + 1 - m)), f (fiberLift q (m + 1) m a j)) ^ p
        ≤ (q : ℝ) ^ (m + 1 - m) *
            (((q : ℝ) ^ (m + 1 - m))⁻¹ * ∑ j : ZMod (q ^ (m + 1 - m)), (f (fiberLift q (m + 1) m a j)) ^ p) :=
          mul_le_mul_of_nonneg_left hjen (by positivity)
      _ = ∑ j : ZMod (q ^ (m + 1 - m)), |f (fiberLift q (m + 1) m a j)| ^ p := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (hf_nn _)]
  rcases hne with ⟨y0, hy0⟩
  set a0 : ZMod (q ^ m) := projZMod q (m + 1) m (Nat.le_succ m) y0
  have hpt_lt :
      ∑ k : ZMod (q ^ (m + 1 - m)),
          |condExpZMod q (m + 1) m (Nat.le_succ m) f (fiberLift q (m + 1) m a0 k)| ^ p <
        ∑ k : ZMod (q ^ (m + 1 - m)), |f (fiberLift q (m + 1) m a0 k)| ^ p := by
    have hconst : ∀ k : ZMod (q ^ (m + 1 - m)),
        condExpZMod q (m + 1) m (Nat.le_succ m) f (fiberLift q (m + 1) m a0 k) =
          ((q : ℝ) ^ (m + 1 - m))⁻¹ *
            ∑ j : ZMod (q ^ (m + 1 - m)), f (fiberLift q (m + 1) m a0 j) := by
      intro k
      rw [condExpZMod_eq (by omega) (Nat.le_succ m)]
      have hproj : projZMod q (m + 1) m (Nat.le_succ m) (fiberLift q (m + 1) m a0 k) = a0 := by
        unfold fiberLift
        simp only [map_add, map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val]
        have hzero : (q : ZMod (q ^ m)) ^ m = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
        rw [hzero, zero_mul, add_zero]
      rw [hproj, sum_projZMod_fiber (by omega) (Nat.le_succ m) a0 f]
    have hnotconst : ∃ k₁ ∈ (Finset.univ : Finset (ZMod (q ^ (m + 1 - m)))),
        ∃ k₂ ∈ (Finset.univ : Finset (ZMod (q ^ (m + 1 - m)))),
          f (fiberLift q (m + 1) m a0 k₁) ≠ f (fiberLift q (m + 1) m a0 k₂) := by
      by_contra hall
      push Not at hall
      let k0 : ZMod (q ^ (m + 1 - m)) := (y0.val / q ^ m : ZMod (q ^ (m + 1 - m)))
      have hy0_eq : fiberLift q (m + 1) m a0 k0 = y0 := by
        apply ZMod.val_injective
        unfold fiberLift
        have ha0 : a0.val = y0.val % q ^ m := val_projZMod (by omega) (Nat.le_succ m) y0
        have hk0_lt : y0.val / q ^ m < q ^ (m + 1 - m) := by
          have := y0.val_lt
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
          rwa [← pow_add, Nat.sub_add_cancel (Nat.le_succ m)]
        have hk0_val : k0.val = y0.val / q ^ m := by
          dsimp only [k0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk0_lt]
        have hsum_eq : a0.val + q ^ m * k0.val = y0.val := by
          rw [ha0, hk0_val, add_comm]; exact Nat.div_add_mod y0.val (q ^ m)
        have hcast : ((a0.val : ZMod (q ^ (m + 1))) + (q : ZMod (q ^ (m + 1))) ^ m * (k0.val : ZMod (q ^ (m + 1)))) =
            ((a0.val + q ^ m * k0.val : ℕ) : ZMod (q ^ (m + 1))) := by push_cast; rfl
        rw [hcast, hsum_eq, ZMod.natCast_zmod_val]
      have hce : condExpZMod q (m + 1) m (Nat.le_succ m) f y0 = f y0 := by
        rw [← hy0_eq, hconst k0]
        have hsum : ∑ j : ZMod (q ^ (m + 1 - m)), f (fiberLift q (m + 1) m a0 j) =
            (q : ℝ) ^ (m + 1 - m) * f (fiberLift q (m + 1) m a0 k0) := by
          calc
            ∑ j : ZMod (q ^ (m + 1 - m)), f (fiberLift q (m + 1) m a0 j)
              = ∑ _j : ZMod (q ^ (m + 1 - m)), f (fiberLift q (m + 1) m a0 k0) :=
                Finset.sum_congr rfl fun j _ => hall j (Finset.mem_univ _) k0 (Finset.mem_univ _)
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
        rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      exact hy0 hce.symm
    rcases hnotconst with ⟨k₁, hk₁, k₂, hk₂, hne12⟩
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
    have hnn_avg : 0 ≤ ((q : ℝ) ^ (m + 1 - m))⁻¹ *
        ∑ j : ZMod (q ^ (m + 1 - m)), f (fiberLift q (m + 1) m a0 j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hf_nn _)
    rw [abs_of_nonneg hnn_avg]
    have hjen_lt := hsc.map_sum_lt (t := Finset.univ)
      (w := fun _ : ZMod (q ^ (m + 1 - m)) => ((q : ℝ) ^ (m + 1 - m))⁻¹)
      (p := fun j => f (fiberLift q (m + 1) m a0 j))
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
            mul_inv_cancel₀ (by positivity)])
      (fun j _ => hf_nn _)
      ⟨k₁, hk₁, k₂, hk₂, hne12⟩
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjen_lt
    calc
      (q : ℝ) ^ (m + 1 - m) *
          (((q : ℝ) ^ (m + 1 - m))⁻¹ * ∑ j : ZMod (q ^ (m + 1 - m)), f (fiberLift q (m + 1) m a0 j)) ^ p
        < (q : ℝ) ^ (m + 1 - m) *
            (((q : ℝ) ^ (m + 1 - m))⁻¹ * ∑ j : ZMod (q ^ (m + 1 - m)), (f (fiberLift q (m + 1) m a0 j)) ^ p) :=
          mul_lt_mul_of_pos_left hjen_lt (by positivity)
      _ = ∑ j : ZMod (q ^ (m + 1 - m)), |f (fiberLift q (m + 1) m a0 j)| ^ p := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (hf_nn _)]
  have hfib_sum : ∀ F : ZMod (q ^ (m + 1)) → ℝ,
      ∑ y : ZMod (q ^ (m + 1)), F y =
        ∑ a : ZMod (q ^ m), ∑ k : ZMod (q ^ (m + 1 - m)), F (fiberLift q (m + 1) m a k) := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun y : ZMod (q ^ (m + 1)) => projZMod q (m + 1) m (Nat.le_succ m) y)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => sum_projZMod_fiber (by omega) (Nat.le_succ m) a F
  unfold ringLpPow ringMeanQ
  refine div_lt_div_of_pos_right ?_ (by positivity)
  rw [hfib_sum, hfib_sum]
  exact Finset.sum_lt_sum (fun a _ => hpt_le a) ⟨a0, Finset.mem_univ a0, hpt_lt⟩

/-- **Fiber Non-Constancy Under `1 < q * ρ` (`W3` Consequence):**
When `1 < q * ρ`, `ringDensityQ q ρ (m + 1)` cannot be constant on mod-`q^m` fibers for any `m : ℕ`. -/
theorem ringDensityQ_not_fiber_const {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hqρ : 1 < (q : ℝ) * ρ) (m : ℕ) :
    ∃ y : ZMod (q ^ (m + 1)),
      ringDensityQ q ρ (m + 1) y ≠
        condExpZMod q (m + 1) m (Nat.le_succ m) (ringDensityQ q ρ (m + 1)) y := by
  by_contra hall
  push Not at hall
  have hlift1 : ∀ y : ZMod (q ^ (m + 1)),
      ringDensityQ q ρ (m + 1) y = ringDensityQ q ρ m (projZMod q (m + 1) m (Nat.le_succ m) y) := by
    intro y
    rw [hall y, condExpZMod_ringDensityQ (by omega) hρ0 hρ1 (Nat.le_succ m) y]
  have hind : ∀ d : ℕ, ∀ y : ZMod (q ^ (m + d)),
      ringDensityQ q ρ (m + d) y = ringDensityQ q ρ m (projZMod q (m + d) m (Nat.le_add_right m d) y) := by
    intro d
    induction d with
    | zero =>
      intro y
      have hproj_id : projZMod q (m + 0) m (Nat.le_add_right m 0) y = y := by
        apply ZMod.val_injective
        have : NeZero (q ^ m) := neZero_pow_of_one_le_h21 (by omega) m
        rw [val_projZMod (by omega)]
        exact Nat.mod_eq_of_lt y.val_lt
      rw [hproj_id]; rfl
    | succ d ih =>
      intro y
      have htrans := syracuseTransferZMod_ringDensityQ (q := q) hq hq3 hρ0 hρ1 1 (m + d) y
      have hstep_lift : ∀ z : ZMod (q ^ ((m + d) + 1)),
          syracuseTransferZMod q ρ 1 (m + d) (ringDensityQ q ρ (m + d)) z =
            syracuseTransferZMod q ρ 1 m (ringDensityQ q ρ m)
              (projZMod q ((m + d) + 1) (m + 1) (by omega) z) := by
        intro z
        unfold syracuseTransferZMod
        congr 1; funext w
        unfold wordLenTransportZMod wordTransportZMod
        rw [wordStepZMod_fin1 w z, wordStepZMod_fin1 w (projZMod q ((m + d) + 1) (m + 1) (by omega) z)]
        have hproj := projZMod_stepZMod (q := q) hq3 (n := m + d) (m := m) (Nat.le_add_right m d)
          (w 0) z
        cases hs : stepZMod q (m + d) (w 0) z with
        | none =>
          rw [hs, Option.map_none] at hproj
          rw [← hproj]; simp
        | some z' =>
          rw [hs, Option.map_some] at hproj
          rw [← hproj, Option.elim'_some, Option.elim'_some, ih z']
      change ringDensityQ q ρ ((m + d) + 1) y =
        ringDensityQ q ρ m (projZMod q ((m + d) + 1) m (Nat.le_add_right m (d + 1)) y)
      rw [← htrans, hstep_lift y, syracuseTransferZMod_ringDensityQ hq hq3 hρ0 hρ1 1 m _,
        hlift1 _]
      congr 1
      apply ZMod.val_injective
      have : NeZero (q ^ m) := neZero_pow_of_one_le_h21 (by omega) m
      have : NeZero (q ^ (m + 1)) := neZero_pow_of_one_le_h21 (by omega) (m + 1)
      have : NeZero (q ^ ((m + d) + 1)) := neZero_pow_of_one_le_h21 (by omega) ((m + d) + 1)
      rw [val_projZMod (by omega), val_projZMod (by omega), val_projZMod (by omega),
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow q (Nat.le_succ m))]
  have : NeZero (q ^ m) := neZero_pow_of_one_le_h21 (by omega) m
  set M : ℝ := (Finset.univ : Finset (ZMod (q ^ m))).sup'
    (Finset.univ_nonempty_iff.mpr ⟨0⟩) (ringDensityQ q ρ m)
  have hadd_m : Filter.Tendsto (fun d : ℕ => m + d) Filter.atTop Filter.atTop := by
    simpa only [Nat.add_comm] using Filter.tendsto_add_atTop_nat m
  have htend : Filter.Tendsto (fun d : ℕ => ((q : ℝ) * ρ) ^ (m + d)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hqρ).comp hadd_m
  rcases Filter.eventually_atTop.mp (htend.eventually_gt_atTop M) with ⟨d, hd⟩
  have hgt := hd d le_rfl
  rcases ringDensityQ_fixedSpike_ge hq hq3 hρ0 hρ1 (m + d) with ⟨y, hy⟩
  have hle_M : ringDensityQ q ρ (m + d) y ≤ M := by
    rw [hind d y]
    exact Finset.le_sup' (ringDensityQ q ρ m) (Finset.mem_univ _)
  linarith

/-- **Strict Monotonicity of Stationary `L^p` Norms Under `1 < q * ρ`:**
For every odd `q ≥ 3`, `ρ ∈ (0, 1)` with `1 < q * ρ`, `1 < p`, and `m : ℕ`,
`‖π_m‖_{L^p} < ‖π_{m+1}‖_{L^p}`. -/
theorem ringLpNorm_ringDensityQ_strict_mono {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ p : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hqρ : 1 < (q : ℝ) * ρ) (hp : 1 < p) (m : ℕ) :
    ringLpNorm q m p (ringDensityQ q ρ m) < ringLpNorm q (m + 1) p (ringDensityQ q ρ (m + 1)) := by
  have hcomp : ringLpPow q m p (ringDensityQ q ρ m) =
      ringLpPow q (m + 1) p (condExpZMod q (m + 1) m (Nat.le_succ m) (ringDensityQ q ρ (m + 1))) := by
    have hfun : condExpZMod q (m + 1) m (Nat.le_succ m) (ringDensityQ q ρ (m + 1)) =
        fun y => ringDensityQ q ρ m (projZMod q (m + 1) m (Nat.le_succ m) y) := by
      funext y; exact condExpZMod_ringDensityQ (by omega) hρ0 hρ1 (Nat.le_succ m) y
    rw [hfun]
    unfold ringLpPow
    exact (ringMeanQ_comp_proj (by omega) (Nat.le_succ m) (fun z => |ringDensityQ q ρ m z| ^ p)).symm
  have hf_nn : ∀ y : ZMod (q ^ (m + 1)), 0 ≤ ringDensityQ q ρ (m + 1) y := fun y => by
    rw [← piRestrict_univ hq hq3 hρ0 hρ1 (m + 1) y]
    exact piRestrict_nonneg hρ0.le hρ1.le (m + 1) Set.univ y
  have hpow_lt : ringLpPow q m p (ringDensityQ q ρ m) <
      ringLpPow q (m + 1) p (ringDensityQ q ρ (m + 1)) := by
    rw [hcomp]
    exact ringLpPow_condExpZMod_lt_of_ne (by omega) hp hf_nn
      (ringDensityQ_not_fiber_const hq hq3 hρ0 hρ1 hqρ m)
  unfold ringLpNorm
  exact Real.rpow_lt_rpow (ringLpPow_nonneg p _) hpow_lt (inv_pos.mpr (by linarith))

/-- **Wall 7 Range Subspace Corollary (`wall7_range_subspace_nogo`):**
Restricting `P_1` to the `m`-step range subspace `P_m(V_{n-m}) ⊆ V_n` still fails to contract
whenever `1 < q * ρ` and `1 < p`: its asymptotic `L^p` operator norm is bounded below by
`‖π_{m+1}‖_{L^p} / ‖π_m‖_{L^p} > 1`. -/
theorem wall7_range_subspace_nogo {q m : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ p : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hqρ : 1 < (q : ℝ) * ρ) (hp : 1 < p) :
    1 < ringLpNorm q (m + 1) p (ringDensityQ q ρ (m + 1)) /
        ringLpNorm q m p (ringDensityQ q ρ m) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∃ hN0 : m + 1 ≤ N0, ∀ (n : ℕ) (hn : N0 ≤ n),
      ∃ (g : ZMod (q ^ (n - m)) → ℝ),
        IsIntraShell q (n - m) (by omega) g ∧
        let h : ZMod (q ^ ((n - m) + m)) → ℝ := syracuseTransferZMod q ρ m (n - m) g
        0 < ringLpNorm q ((n - m) + m) p h ∧
        (ringLpNorm q (m + 1) p (ringDensityQ q ρ (m + 1)) /
          ringLpNorm q m p (ringDensityQ q ρ m) - ε) *
            ringLpNorm q ((n - m) + m) p h ≤
          ringLpNorm q (((n - m) + m) + 1) p (syracuseTransferZMod q ρ 1 ((n - m) + m) h) := by
  have hpi_m_pos : 0 < ringLpNorm q m p (ringDensityQ q ρ m) := by
    have h1 : 0 < ((q : ℝ) * ρ) ^ m := by positivity
    rcases ringDensityQ_fixedSpike_ge hq hq3 hρ0 hρ1 m with ⟨y0, hy0⟩
    exact ringLpNorm_pos_of_exists_ne_zero (by omega) (by linarith) ⟨y0, by linarith⟩
  have hstrict := ringLpNorm_ringDensityQ_strict_mono hq hq3 hρ0 hρ1 hqρ hp m
  refine ⟨(one_lt_div hpi_m_pos).mpr hstrict, fun ε hε => ?_⟩
  set δ : ℝ := min (ε * ringLpNorm q m p (ringDensityQ q ρ m))
    (ringLpNorm q (m + 1) p (ringDensityQ q ρ (m + 1)) / 2)
  have hδ_pos : 0 < δ := lt_min (mul_pos hε hpi_m_pos) (by linarith)
  rcases exists_intraShell_syracuseTransferZMod_ge (q := q) (m := m + 1) hq hq3 hρ0 hρ1 hp.le hδ_pos with
    ⟨R0, hR0, hR⟩
  refine ⟨R0 + m, by omega, fun n hn => ?_⟩
  have hr_ge : R0 ≤ n - m := by omega
  rcases hR (n - m) hr_ge with ⟨g, hg_shell, hg_pos, hg_ge⟩
  refine ⟨g, hg_shell, ?_⟩
  dsimp only
  set h : ZMod (q ^ ((n - m) + m)) → ℝ := syracuseTransferZMod q ρ m (n - m) g
  have hcomp_norm :
      ringLpNorm q (((n - m) + m) + 1) p (syracuseTransferZMod q ρ 1 ((n - m) + m) h) =
        ringLpNorm q ((n - m) + (m + 1)) p (syracuseTransferZMod q ρ (m + 1) (n - m) g) := by
    unfold ringLpNorm ringLpPow
    congr 1
    have hfun : syracuseTransferZMod q ρ 1 ((n - m) + m) h =
        fun y => syracuseTransferZMod q ρ (m + 1) (n - m) g
          (castZModPow (Nat.add_assoc (n - m) m 1) y) := by
      funext y; exact syracuseTransferZMod_comp_one hρ0 hρ1 g y
    rw [hfun]
    unfold ringMeanQ
    have heq : (n - m) + m + 1 = (n - m) + (m + 1) := Nat.add_assoc (n - m) m 1
    have hsum :
        ∑ y : ZMod (q ^ ((n - m) + m + 1)),
            |syracuseTransferZMod q ρ (m + 1) (n - m) g (castZModPow heq y)| ^ p =
          ∑ z : ZMod (q ^ ((n - m) + (m + 1))),
            |syracuseTransferZMod q ρ (m + 1) (n - m) g z| ^ p := by
      refine Finset.sum_bij (fun y _ => castZModPow heq y)
        (fun _ _ => Finset.mem_univ _)
        (fun y₁ _ y₂ _ h12 => by
          apply ZMod.val_injective
          have hv := congrArg ZMod.val h12
          simpa [val_castZModPow] using hv)
        (fun z _ => ⟨castZModPow heq.symm z, Finset.mem_univ _, by
          apply ZMod.val_injective; simp⟩)
        (fun _ _ => rfl)
    rw [hsum, heq]
  have hh_le : ringLpNorm q ((n - m) + m) p h ≤
      ringLpNorm q m p (ringDensityQ q ρ m) * ringLpNorm q (n - m) p g :=
    ringLpNorm_syracuseTransferZMod_le hq hq3 hρ0 hρ1 m (n - m) hp.le g
  have hP1h_pos : 0 < ringLpNorm q (((n - m) + m) + 1) p (syracuseTransferZMod q ρ 1 ((n - m) + m) h) := by
    rw [hcomp_norm]
    have hδ_le : δ ≤ ringLpNorm q (m + 1) p (ringDensityQ q ρ (m + 1)) / 2 := min_le_right _ _
    have hpos_lhs : 0 < (ringLpNorm q (m + 1) p (ringDensityQ q ρ (m + 1)) - δ) *
        ringLpNorm q (n - m) p g := mul_pos (by linarith) hg_pos
    exact lt_of_lt_of_le hpos_lhs hg_ge
  have hh_pos : 0 < ringLpNorm q ((n - m) + m) p h := by
    have hup := ringLpNorm_syracuseTransferZMod_le hq hq3 hρ0 hρ1 1 ((n - m) + m) hp.le h
    by_contra hle0
    push Not at hle0
    have hh0 : ringLpNorm q ((n - m) + m) p h = 0 := le_antisymm hle0 (ringLpNorm_nonneg p h)
    rw [hh0, mul_zero] at hup
    linarith
  refine ⟨hh_pos, ?_⟩
  rw [hcomp_norm]
  have hδ_le_ε : δ ≤ ε * ringLpNorm q m p (ringDensityQ q ρ m) := min_le_left _ _
  have hcoef_le :
      (ringLpNorm q (m + 1) p (ringDensityQ q ρ (m + 1)) /
          ringLpNorm q m p (ringDensityQ q ρ m) - ε) *
        ringLpNorm q m p (ringDensityQ q ρ m) ≤
      ringLpNorm q (m + 1) p (ringDensityQ q ρ (m + 1)) - δ := by
    rw [sub_mul, div_mul_cancel₀ _ hpi_m_pos.ne']
    linarith
  by_cases hneg : ringLpNorm q (m + 1) p (ringDensityQ q ρ (m + 1)) /
      ringLpNorm q m p (ringDensityQ q ρ m) - ε ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg hh_pos.le).trans (ringLpNorm_nonneg p _)
  · push Not at hneg
    calc
      (ringLpNorm q (m + 1) p (ringDensityQ q ρ (m + 1)) /
          ringLpNorm q m p (ringDensityQ q ρ m) - ε) * ringLpNorm q ((n - m) + m) p h
        ≤ (ringLpNorm q (m + 1) p (ringDensityQ q ρ (m + 1)) /
            ringLpNorm q m p (ringDensityQ q ρ m) - ε) *
            (ringLpNorm q m p (ringDensityQ q ρ m) * ringLpNorm q (n - m) p g) :=
          mul_le_mul_of_nonneg_left hh_le hneg.le
      _ = ((ringLpNorm q (m + 1) p (ringDensityQ q ρ (m + 1)) /
            ringLpNorm q m p (ringDensityQ q ρ m) - ε) *
            ringLpNorm q m p (ringDensityQ q ρ m)) * ringLpNorm q (n - m) p g := by ring
      _ ≤ (ringLpNorm q (m + 1) p (ringDensityQ q ρ (m + 1)) - δ) * ringLpNorm q (n - m) p g :=
          mul_le_mul_of_nonneg_right hcoef_le hg_pos.le
      _ ≤ ringLpNorm q ((n - m) + (m + 1)) p (syracuseTransferZMod q ρ (m + 1) (n - m) g) := hg_ge

/-! ## Section 5 — Pillar 4: Exact `0-1` Dichotomy of `LowerCoreWitnessQ` -/

/-- **Exact `0-1` Dichotomy of `LowerCoreWitnessQ`:**
For every odd non-Wieferich prime `q ≥ 5` and every `1 < lam`, the existence of a one-sided
`LowerCoreWitnessQ` is equivalent to the existence of a persistent positive cylinder
`IsPersistentCylinder`, and equivalent to a global uniform strictly positive floor
`δ ≤ tiltedDensity_q q k k _ lam i` across all scales `k ≥ 1` and all base-coset residues `i`. -/
theorem lowerCoreWitnessQ_iff_uniform_density_floor {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    Nonempty (LowerCoreWitnessQ q (by omega) lam) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (hk : 1 ≤ k) (i : Fin (q ^ (k - 1))),
        δ ≤ tiltedDensity_q q k k (by omega) hk lam i := by
  constructor
  · rintro ⟨W⟩
    rcases persistent_cylinder_of_lowerCoreWitnessQ hq hq5 hW hlam W with ⟨N0, u0, hpers⟩
    refine ⟨betaSpread q lam (W.depth N0) (W.mark / 2), ?_, ?_⟩
    · unfold betaSpread
      have hlam_pos : 0 < lam := by linarith
      have h1 : 0 < (lam ^ (dq q * (q ^ (W.depth N0) - 1)))⁻¹ := inv_pos.mpr (pow_pos hlam_pos _)
      have h2 : 0 < 1 - lam⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hlam]
      have h3 : 0 < W.mark / 2 := by linarith [W.mark_pos]
      positivity
    · exact spine_spreading_persistent hq hq5 hW hlam (W.depth_pos N0) u0 hpers
  · rintro ⟨δ, hδ_pos, hfloor⟩
    refine ⟨{
      depth := fun N => N + 1
      depth_pos := fun _ => Nat.succ_pos _
      depth_mono := fun _ _ h => Nat.add_le_add_right h 1
      depth_tendsto := Filter.tendsto_add_atTop_nat 1
      approx := fun _ _ => δ
      approx_le_density := fun N i => hfloor (N + 1) (Nat.succ_pos N) i
      mark := δ
      mark_pos := hδ_pos
      mean_ge_mark := fun N => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      stepBound := fun _ => 0
      stepBound_nonneg := fun _ => le_rfl
      stepBound_summable := summable_zero
      step_lower := fun _ _ => by ring_nf; exact le_rfl
    }⟩

/-- Equivalent formulation in terms of `minTiltedDensity_q` (`inf_k min_i D_k(i) > 0`). -/
theorem lowerCoreWitnessQ_iff_inf_minTiltedDensity_pos {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q)
    (hW : ¬ q ^ 2 ∣ (2 ^ orderOf (2 : ZMod q) - 1)) {lam : ℝ} (hlam : 1 < lam) :
    Nonempty (LowerCoreWitnessQ q (by omega) lam) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (hk : 1 ≤ k),
        δ ≤ minTiltedDensity_q q k (by omega) hk lam := by
  rw [lowerCoreWitnessQ_iff_uniform_density_floor hq hq5 hW hlam]
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun k hk => le_minTiltedDensity_q (by omega) hk (h k hk)⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun k hk i => (h k hk).trans (minTiltedDensity_q_le (by omega) hk lam i)⟩

end CollatzAnalytic
