import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Non-Circular Parameter Closure (Section 7, Steps 1–6)

This file formalizes the strictly non-circular parameter selection and final contradiction
inequality of Section 7 (Steps 1–6) of *Irrationality Exponents of Real Elliptic Logarithms*:

- **Step 1 (`step1_simplex_params`)**: For any `e : ℕ` (in particular `e = 1` or `e = 2`) and any
  `ν : ℝ` with `(e : ℝ) + 1 < ν`, there exist rational `θ ∈ (0, 1)`, rational `A ∈ (θ, 1)`, and
  real `η ∈ (0, 1)` such that
  `θ + (1 - θ) / ν < A < θ ^ (e / (e + 1))` and `γ := ν * ((1 - η) * A - θ) - (1 - θ) > 0`.
- **Steps 2–6 (`parameter_closure`)**: Given any `C_cheb > 0`, `C_tot > 0`, `r_E' > 0`,
  `C_ε : ℕ → ℝ` (positive), and `R_2 : ℕ → ℝ` (`≥ 1`), there exist valid non-circular parameters
  `θ, A, η, κ_0, ρ_0, v_0, C_w, m, L, K, w_0` satisfying the volume condition
  `K * (w_0 / v_0) * θ ^ m ≤ 1 / 2 < 1`, together with thresholds `W_min ≥ 1` and `δ_W > 0`,
  such that for every `w_1 ≥ W_min` and every `W_H` within `δ_W` of `m / (m + 2) * θ`, the
  arithmetic lower bound strictly exceeds the analytic upper bound:
  `E_err + max (-ν * ((1 - η) * A - W_H)) (-η^2 * log 2 / (4 * (m + 1)) * (K / v_0) * (θ / A)^m)`
  `< -(1 - W_H) - κ_0 * C_cheb - (1 + C_cheb) / w_1`.
-/

namespace EllipticLog

/-! ### Elementary inequalities -/

private lemma bernoulli_sub_le {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1mx : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1mx
    have hsq : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma quad_le_one_add_pow {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    1 + (m : ℝ) * δ + (m : ℝ) * ((m : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 + δ) k, Nat.cast_add, Nat.cast_one]
    have h1d : 0 ≤ 1 + δ := by linarith
    have hmul : (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) ≤
        (1 + δ) ^ k * (1 + δ) := mul_le_mul_of_nonneg_right ih h1d
    have hcub : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by
      rcases k with _ | k'
      · simp
      · have hk1 : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) - 1 := by
          simp only [Nat.cast_add, Nat.cast_one]
          linarith
        have hpos : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by positivity
        have hd3 : 0 ≤ δ ^ 3 := by positivity
        positivity
    have hexpand : (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) =
        1 + ((k : ℝ) + 1) * δ + ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 * δ ^ 2 +
          (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by ring
    linarith

private lemma exists_nat_pow_div_gt {r c : ℝ} (hr : 1 < r) (hc : 0 < c) (B : ℝ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → B < c * r ^ m / ((m : ℝ) + 1) := by
  set δ : ℝ := r - 1 with hδ_def
  have hδ : 0 < δ := by linarith
  have hr_eq : r = 1 + δ := by linarith
  let M : ℕ := Nat.ceil (4 * max B 0 / (c * δ ^ 2)) + 3
  refine ⟨M, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := by omega
  have hm_ge : 4 * max B 0 / (c * δ ^ 2) + 2 < (m : ℝ) := by
    have h1 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : 4 * max B 0 / (c * δ ^ 2) ≤ (Nat.ceil (4 * max B 0 / (c * δ ^ 2)) : ℝ) :=
      Nat.le_ceil _
    have hM : (M : ℝ) = (Nat.ceil (4 * max B 0 / (c * δ ^ 2)) : ℝ) + 3 := by
      simp [M]
    linarith
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hquad : (m : ℝ) * ((m : ℝ) - 1) / 2 * δ ^ 2 ≤ r ^ m := by
    rw [hr_eq]
    have hq := quad_le_one_add_pow (le_of_lt hδ) m
    have hpos : 0 ≤ 1 + (m : ℝ) * δ := by positivity
    linarith
  have hfrac : ((m : ℝ) - 1) / 4 ≤ (m : ℝ) * ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) := by
    have hm1_pos : 0 < (m : ℝ) + 1 := by linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hstep : c * δ ^ 2 * ((m : ℝ) - 1) / 4 ≤ c * r ^ m / ((m : ℝ) + 1) := by
    have hm1_pos : 0 < (m : ℝ) + 1 := by linarith
    have h1 : c * ((m : ℝ) * ((m : ℝ) - 1) / 2 * δ ^ 2) / ((m : ℝ) + 1) ≤
        c * r ^ m / ((m : ℝ) + 1) := by gcongr
    have h2 : c * ((m : ℝ) * ((m : ℝ) - 1) / 2 * δ ^ 2) / ((m : ℝ) + 1) =
        c * δ ^ 2 * ((m : ℝ) * ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1))) := by
      field_simp
    have h3 : c * δ ^ 2 * (((m : ℝ) - 1) / 4) ≤
        c * δ ^ 2 * ((m : ℝ) * ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    linarith
  have hB : B < c * δ ^ 2 * ((m : ℝ) - 1) / 4 := by
    have hcd : 0 < c * δ ^ 2 := by positivity
    have h4 : 4 * max B 0 / (c * δ ^ 2) < (m : ℝ) - 1 := by linarith
    rw [div_lt_iff₀ hcd] at h4
    have hBmax : B ≤ max B 0 := le_max_left B 0
    linarith
  linarith

private lemma exists_nat_inv_pow_gt {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (B : ℝ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → B < θ ^ (-(m : ℤ)) := by
  have hr : 1 < θ⁻¹ := one_lt_inv_iff₀.mpr ⟨hθ0, hθ1⟩
  set δ : ℝ := θ⁻¹ - 1 with hδ_def
  have hδ : 0 < δ := by linarith
  let M : ℕ := Nat.ceil (max B 0 / δ) + 1
  refine ⟨M, fun m hm => ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  have hq := quad_le_one_add_pow (le_of_lt hδ) m
  have h1d : 1 + δ = θ⁻¹ := by linarith
  rw [h1d] at hq
  have hquad_nn : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 * δ ^ 2 := by
    rcases m with _ | m'
    · simp
    · have : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) - 1 := by simp
      positivity
  have hlin : 1 + (m : ℝ) * δ ≤ (θ⁻¹) ^ m := by linarith
  have hm_gt : max B 0 / δ < (m : ℝ) := by
    have h1 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : max B 0 / δ ≤ (Nat.ceil (max B 0 / δ) : ℝ) := Nat.le_ceil _
    have hM : (M : ℝ) = (Nat.ceil (max B 0 / δ) : ℝ) + 1 := by simp [M]
    linarith
  rw [div_lt_iff₀ hδ] at hm_gt
  have hBmax : B ≤ max B 0 := le_max_left B 0
  linarith

private lemma step6_contradiction_ineq
    {ν θ A η γ κ₀ C_cheb w₁ W_H E_err case2 : ℝ} {m : ℕ}
    (hν : 1 < ν) (hθ0 : 0 < θ) (hγ_def : γ = ν * ((1 - η) * A - θ) - (1 - θ))
    (hγ_pos : 0 < γ) (hκ₀_bound : κ₀ * C_cheb < γ / 10)
    (hcheb_w₁ : (1 + C_cheb) / w₁ < γ / 10)
    (hE_err : E_err < 3 * γ / 10)
    (hcase2 : 2 + γ < case2)
    (hWH_pos : 0 < W_H)
    (hWH_diff : |W_H - (m : ℝ) / ((m : ℝ) + 2) * θ| < γ / (4 * ν)) :
    E_err + max (-ν * ((1 - η) * A - W_H)) (-case2) <
      -(1 - W_H) - κ₀ * C_cheb - (1 + C_cheb) / w₁ := by
  have hν_pos : 0 < ν := by linarith
  rw [add_max, max_lt_iff]
  constructor
  · have hWH_upper : W_H - (m : ℝ) / ((m : ℝ) + 2) * θ ≤ γ / (4 * ν) :=
      le_of_lt (abs_lt.mp hWH_diff).2
    have hν_err : (ν - 1) * (W_H - (m : ℝ) / ((m : ℝ) + 2) * θ) ≤ γ / 4 := by
      by_cases hsign : 0 ≤ W_H - (m : ℝ) / ((m : ℝ) + 2) * θ
      · have h1 : (ν - 1) * (W_H - (m : ℝ) / ((m : ℝ) + 2) * θ) ≤ ν * (γ / (4 * ν)) := by
          calc (ν - 1) * (W_H - (m : ℝ) / ((m : ℝ) + 2) * θ)
              ≤ ν * (W_H - (m : ℝ) / ((m : ℝ) + 2) * θ) := by nlinarith
            _ ≤ ν * (γ / (4 * ν)) := mul_le_mul_of_nonneg_left hWH_upper (le_of_lt hν_pos)
        have h2 : ν * (γ / (4 * ν)) = γ / 4 := by field_simp
        linarith
      · push Not at hsign
        have hneg : (ν - 1) * (W_H - (m : ℝ) / ((m : ℝ) + 2) * θ) ≤ 0 := by nlinarith
        linarith
    have hθ_gap : 0 < (ν - 1) * (θ - (m : ℝ) / ((m : ℝ) + 2) * θ) := by
      have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hfrac_eq : θ - (m : ℝ) / ((m : ℝ) + 2) * θ = 2 * θ / ((m : ℝ) + 2) := by
        field_simp
        ring
      rw [hfrac_eq]
      exact mul_pos (by linarith) (by positivity)
    have hident :
        (-(1 - W_H) - κ₀ * C_cheb - (1 + C_cheb) / w₁) -
          (E_err + -ν * ((1 - η) * A - W_H)) =
        γ + (ν - 1) * (θ - (m : ℝ) / ((m : ℝ) + 2) * θ) -
          (ν - 1) * (W_H - (m : ℝ) / ((m : ℝ) + 2) * θ) -
          E_err - κ₀ * C_cheb - (1 + C_cheb) / w₁ := by
      rw [hγ_def]; ring
    linarith
  · linarith

/-! ### Step 1: Simplex parameters `(θ, A, η, γ)` -/

/-- **Section 7, Step 1:** For any `e : ℕ` (in particular `e = 1` or `e = 2`) and any `ν > e + 1`,
there exist rational `θ ∈ (0, 1)`, rational `A ∈ (θ, 1)`, and `η ∈ (0, 1)` such that
`θ + (1 - θ) / ν < A < θ ^ (e / (e + 1))` and `γ := ν * ((1 - η) * A - θ) - (1 - θ) > 0`. -/
theorem step1_simplex_params (e : ℕ) {ν : ℝ} (hν : (e : ℝ) + 1 < ν) :
    ∃ (θ A : ℚ) (η : ℝ),
      0 < (θ : ℝ) ∧ (θ : ℝ) < 1 ∧
      (θ : ℝ) < (A : ℝ) ∧ (A : ℝ) < 1 ∧
      0 < η ∧ η < 1 ∧
      (θ : ℝ) + (1 - (θ : ℝ)) / ν < (A : ℝ) ∧
      (A : ℝ) < (θ : ℝ) ^ ((e : ℝ) / ((e : ℝ) + 1)) ∧
      0 < ν * ((1 - η) * (A : ℝ) - (θ : ℝ)) - (1 - (θ : ℝ)) := by
  have he1_pos : (0 : ℝ) < (e : ℝ) + 1 := by positivity
  have hν_pos : 0 < ν := by linarith
  set gap : ℝ := 1 - ((e : ℝ) + 1) / ν with hgap_def
  have hgap_pos : 0 < gap := by
    rw [hgap_def, sub_pos, div_lt_one hν_pos]
    exact hν
  have hgap_lt1 : gap < 1 := by
    rw [hgap_def]
    have : 0 < ((e : ℝ) + 1) / ν := div_pos he1_pos hν_pos
    linarith
  have hlow_lt1 : 1 - gap / ((e : ℝ) + 1) < 1 := by
    have : 0 < gap / ((e : ℝ) + 1) := div_pos hgap_pos he1_pos
    linarith
  obtain ⟨t, ht_lo, ht_hi⟩ := exists_rat_btwn hlow_lt1
  have ht_pos : 0 < (t : ℝ) := by
    have hge1 : (1 : ℝ) ≤ (e : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) e]
    have hdiv_lt1 : gap / ((e : ℝ) + 1) < 1 := by
      rw [div_lt_one he1_pos]
      linarith
    linarith
  let θ : ℚ := t ^ (e + 1)
  have hθ_cast : (θ : ℝ) = (t : ℝ) ^ (e + 1) := by simp [θ]
  have hθ_pos : 0 < (θ : ℝ) := by rw [hθ_cast]; positivity
  have hθ_lt1 : (θ : ℝ) < 1 := by
    rw [hθ_cast]
    exact pow_lt_one₀ (le_of_lt ht_pos) ht_hi (Nat.succ_ne_zero e)
  have hθ_rpow : (θ : ℝ) ^ ((e : ℝ) / ((e : ℝ) + 1)) = (t : ℝ) ^ e := by
    rw [hθ_cast, ← Real.rpow_natCast (t : ℝ) (e + 1), ← Real.rpow_mul (le_of_lt ht_pos)]
    have hexp : ((e + 1 : ℕ) : ℝ) * ((e : ℝ) / ((e : ℝ) + 1)) = (e : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp
    rw [hexp, Real.rpow_natCast]
  have hgap_ineq : (θ : ℝ) + (1 - (θ : ℝ)) / ν < (θ : ℝ) ^ ((e : ℝ) / ((e : ℝ) + 1)) := by
    rw [hθ_rpow, hθ_cast]
    have h1mt_pos : 0 < 1 - (t : ℝ) := by linarith
    have h1mt_le1 : 1 - (t : ℝ) ≤ 1 := by linarith
    have hte_ge : ((e : ℝ) + 1) / ν < (t : ℝ) ^ e := by
      have hb := bernoulli_sub_le h1mt_le1 e
      have h1sub : 1 - (1 - (t : ℝ)) = (t : ℝ) := by ring
      rw [h1sub] at hb
      have h1mt_lt : 1 - (t : ℝ) < gap / ((e : ℝ) + 1) := by linarith
      have he_le : (e : ℝ) * (1 - (t : ℝ)) < gap := by
        have h1 : (e : ℝ) * (1 - (t : ℝ)) ≤ (e : ℝ) * (gap / ((e : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (le_of_lt h1mt_lt) (Nat.cast_nonneg e)
        have h2 : (e : ℝ) * (gap / ((e : ℝ) + 1)) < ((e : ℝ) + 1) * (gap / ((e : ℝ) + 1)) := by
          have : 0 < gap / ((e : ℝ) + 1) := div_pos hgap_pos he1_pos
          nlinarith
        have h3 : ((e : ℝ) + 1) * (gap / ((e : ℝ) + 1)) = gap := by field_simp
        linarith
      rw [hgap_def] at he_le
      linarith
    have hνte : (e : ℝ) + 1 < ν * (t : ℝ) ^ e := by
      rwa [div_lt_iff₀ hν_pos, mul_comm] at hte_ge
    have hnum_le : 1 - (t : ℝ) ^ (e + 1) ≤ ((e : ℝ) + 1) * (1 - (t : ℝ)) := by
      have hb := bernoulli_sub_le h1mt_le1 (e + 1)
      have h1sub : 1 - (1 - (t : ℝ)) = (t : ℝ) := by ring
      rw [h1sub, Nat.cast_add, Nat.cast_one] at hb
      linarith
    have hmain : 1 - (t : ℝ) ^ (e + 1) < ν * ((t : ℝ) ^ e - (t : ℝ) ^ (e + 1)) := by
      have hrhs : ν * ((t : ℝ) ^ e - (t : ℝ) ^ (e + 1)) = ν * (t : ℝ) ^ e * (1 - (t : ℝ)) := by
        rw [pow_succ]; ring
      rw [hrhs]
      have hstrict : ((e : ℝ) + 1) * (1 - (t : ℝ)) < ν * (t : ℝ) ^ e * (1 - (t : ℝ)) :=
        mul_lt_mul_of_pos_right hνte h1mt_pos
      linarith
    have hdiv : (1 - (t : ℝ) ^ (e + 1)) / ν < (t : ℝ) ^ e - (t : ℝ) ^ (e + 1) := by
      rwa [div_lt_iff₀ hν_pos, mul_comm]
    linarith
  obtain ⟨A, hA_lo, hA_hi⟩ := exists_rat_btwn hgap_ineq
  have hθ_lt_A : (θ : ℝ) < (A : ℝ) := by
    have : 0 < (1 - (θ : ℝ)) / ν := div_pos (by linarith) hν_pos
    linarith
  have hA_lt1 : (A : ℝ) < 1 := by
    have hpow_le1 : (θ : ℝ) ^ ((e : ℝ) / ((e : ℝ) + 1)) ≤ 1 := by
      rw [hθ_rpow]
      exact pow_le_one₀ (le_of_lt ht_pos) (le_of_lt ht_hi)
    linarith
  have hA_pos : 0 < (A : ℝ) := lt_trans hθ_pos hθ_lt_A
  set γ₀ : ℝ := ν * ((A : ℝ) - (θ : ℝ)) - (1 - (θ : ℝ)) with hγ₀_def
  have hγ₀_pos : 0 < γ₀ := by
    have h1 : (1 - (θ : ℝ)) / ν < (A : ℝ) - (θ : ℝ) := by linarith
    rw [div_lt_iff₀ hν_pos] at h1
    rw [hγ₀_def]
    linarith
  set η : ℝ := min (1 / 2) (γ₀ / (2 * ν * (A : ℝ))) with hη_def
  have hη_pos : 0 < η := by
    rw [hη_def, lt_min_iff]
    exact ⟨by norm_num, div_pos hγ₀_pos (by positivity)⟩
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hγ_pos : 0 < ν * ((1 - η) * (A : ℝ) - (θ : ℝ)) - (1 - (θ : ℝ)) := by
    have hη_le : η ≤ γ₀ / (2 * ν * (A : ℝ)) := min_le_right _ _
    have hνA_pos : 0 < 2 * ν * (A : ℝ) := by positivity
    have hmul : η * (2 * ν * (A : ℝ)) ≤ γ₀ := (le_div_iff₀ hνA_pos).mp hη_le
    have hident : ν * ((1 - η) * (A : ℝ) - (θ : ℝ)) - (1 - (θ : ℝ)) =
        γ₀ - ν * η * (A : ℝ) := by
      rw [hγ₀_def]; ring
    rw [hident]
    linarith
  exact ⟨θ, A, η, hθ_pos, hθ_lt1, hθ_lt_A, hA_lt1, hη_pos, hη_lt1, hA_lo, hA_hi, hγ_pos⟩

/-! ### Step 4: Grid parameters and volume condition -/

/-- Step 4 grid side length `L` as a function of `(e, v₀, C_w, θ, m)`. -/
noncomputable def gridL (e v₀ C_w : ℕ) (θ : ℝ) (m : ℕ) : ℕ :=
  if e = 1 then
    Nat.floor (((v₀ : ℝ) / (2 * (C_w : ℝ)) * θ ^ (-(m : ℤ))) ^ ((1 : ℝ) / 4))
  else
    Nat.floor (((v₀ : ℝ) / (2 * (C_w : ℝ)) * θ ^ (-(m : ℤ))) ^ ((1 : ℝ) / 3))

/-- Step 4 grid size `K`: `L²` when `e = 1` and `L` when `e = 2`. -/
noncomputable def gridK (e v₀ C_w : ℕ) (θ : ℝ) (m : ℕ) : ℕ :=
  if e = 1 then (gridL e v₀ C_w θ m) ^ 2 else gridL e v₀ C_w θ m

/-- Step 4 source weight `w₀ := C_w * K ^ e`. -/
noncomputable def gridW0 (e v₀ C_w : ℕ) (θ : ℝ) (m : ℕ) : ℕ :=
  C_w * (gridK e v₀ C_w θ m) ^ e

/-- The Step 4 volume condition `K * (w₀ / v₀) * θ ^ m ≤ 1 / 2` holds automatically for every
`m : ℕ` when `e = 1` or `e = 2`. -/
theorem grid_volume_le_half {e v₀ C_w : ℕ} (he : e = 1 ∨ e = 2)
    (hv₀ : 1 ≤ v₀) (hCw : 1 ≤ C_w) {θ : ℝ} (hθ0 : 0 < θ) (m : ℕ) :
    (gridK e v₀ C_w θ m : ℝ) * ((gridW0 e v₀ C_w θ m : ℝ) / (v₀ : ℝ)) * θ ^ m ≤ 1 / 2 := by
  have hv₀_pos : (0 : ℝ) < (v₀ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hv₀)
  have hCw_pos : (0 : ℝ) < (C_w : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hCw)
  have hθm_pos : 0 < θ ^ m := pow_pos hθ0 m
  set X : ℝ := (v₀ : ℝ) / (2 * (C_w : ℝ)) * θ ^ (-(m : ℤ)) with hX_def
  have hX_pos : 0 < X := by
    rw [hX_def, zpow_neg, zpow_natCast]
    positivity
  rcases he with rfl | rfl
  · simp only [gridK, gridW0, gridL, ↓reduceIte, pow_one, Nat.cast_mul, Nat.cast_pow]
    set L : ℕ := Nat.floor (X ^ ((1 : ℝ) / 4))
    have hL_le : (L : ℝ) ≤ X ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
    have hL4 : (L : ℝ) ^ 4 ≤ X := by
      have h1 : (L : ℝ) ^ 4 ≤ (X ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 4
      rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (le_of_lt hX_pos)] at h1
      norm_num at h1
      exact h1
    have hstep : (L : ℝ) ^ 2 * ((C_w : ℝ) * (L : ℝ) ^ 2 / (v₀ : ℝ)) * θ ^ m =
        (C_w : ℝ) / (v₀ : ℝ) * θ ^ m * (L : ℝ) ^ 4 := by ring
    rw [hstep]
    have hmul : (C_w : ℝ) / (v₀ : ℝ) * θ ^ m * (L : ℝ) ^ 4 ≤
        (C_w : ℝ) / (v₀ : ℝ) * θ ^ m * X :=
      mul_le_mul_of_nonneg_left hL4 (by positivity)
    have hXsimp : (C_w : ℝ) / (v₀ : ℝ) * θ ^ m * X = 1 / 2 := by
      rw [hX_def, zpow_neg, zpow_natCast]
      field_simp
    linarith
  · simp only [gridK, gridW0, gridL, OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
    set L : ℕ := Nat.floor (X ^ ((1 : ℝ) / 3))
    have hL_le : (L : ℝ) ≤ X ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
    have hL3 : (L : ℝ) ^ 3 ≤ X := by
      have h1 : (L : ℝ) ^ 3 ≤ (X ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 3
      rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (le_of_lt hX_pos)] at h1
      norm_num at h1
      exact h1
    have hstep : (L : ℝ) * ((C_w : ℝ) * (L : ℝ) ^ 2 / (v₀ : ℝ)) * θ ^ m =
        (C_w : ℝ) / (v₀ : ℝ) * θ ^ m * (L : ℝ) ^ 3 := by ring
    rw [hstep]
    have hmul : (C_w : ℝ) / (v₀ : ℝ) * θ ^ m * (L : ℝ) ^ 3 ≤
        (C_w : ℝ) / (v₀ : ℝ) * θ ^ m * X :=
      mul_le_mul_of_nonneg_left hL3 (by positivity)
    have hXsimp : (C_w : ℝ) / (v₀ : ℝ) * θ ^ m * X = 1 / 2 := by
      rw [hX_def, zpow_neg, zpow_natCast]
      field_simp
    linarith

/-! ### Steps 2–6: Complete non-circular parameter closure -/

/-- **Section 7, Steps 1–6 (Complete Non-Circular Parameter Closure):**
For `e ∈ {1, 2}`, any `ν > e + 1`, and arbitrary positive constants `C_cheb, C_tot, r_E'` and
functions `C_ε : ℕ → ℝ` (positive) and `R_2 : ℕ → ℝ` (`≥ 1`), there exist non-circular parameters
`θ, A, η, κ₀, ρ₀, v₀, C_w, m, L, K, w₀` satisfying the volume condition
`K * (w₀ / v₀) * θ ^ m ≤ 1 / 2 < 1`, together with thresholds `W_min ≥ 1` and `δ_W > 0`, such
that for every `w₁ ≥ W_min` and every `W_H` with `|W_H - m / (m + 2) * θ| < δ_W`, the arithmetic
lower bound strictly exceeds the analytic upper bound. -/
theorem parameter_closure
    (e : ℕ) (he : e = 1 ∨ e = 2) {ν : ℝ} (hν : (e : ℝ) + 1 < ν)
    {C_cheb C_tot r_E' : ℝ}
    (hC_cheb : 0 < C_cheb) (_hC_tot : 0 < C_tot) (hr_E' : 0 < r_E')
    (C_ε R_2 : ℕ → ℝ) (_hC_ε : ∀ k, 0 < C_ε k) (_hR_2 : ∀ k, 1 ≤ R_2 k) :
    ∃ (θ A : ℚ) (η : ℝ) (κ₀ : ℚ) (ρ₀ : ℝ) (v₀ C_w m L K w₀ : ℕ) (W_min δ_W : ℝ),
      -- Parameter domains and definitions
      (0 < (θ : ℝ) ∧ (θ : ℝ) < 1) ∧
      ((θ : ℝ) < (A : ℝ) ∧ (A : ℝ) < 1) ∧
      (0 < η ∧ η < 1) ∧
      (0 < (κ₀ : ℝ)) ∧
      (0 < ρ₀ ∧ ρ₀ ≤ 1 / 2 ∧ ρ₀ ≤ r_E' ∧ ρ₀ ≤ min (r_E' / 4) ((r_E' / 2) * Real.exp (-ν / (κ₀ : ℝ)))) ∧
      (1 ≤ v₀ ∧ 1 / (θ : ℝ) < (v₀ : ℝ) * (κ₀ : ℝ)) ∧
      (1 ≤ C_w) ∧
      (1 ≤ m ∧ 4 ≤ K ∧ L = gridL e v₀ C_w θ m ∧ K = gridK e v₀ C_w θ m ∧ w₀ = C_w * K ^ e) ∧
      -- Volume condition
      ((K : ℝ) * ((w₀ : ℝ) / (v₀ : ℝ)) * (θ : ℝ) ^ m ≤ 1 / 2) ∧
      -- Thresholds
      (1 ≤ W_min ∧ 0 < δ_W) ∧
      -- Final Step 6 contradiction inequality
      (∀ w₁ W_H : ℝ, W_min ≤ w₁ →
        |W_H - (m : ℝ) / ((m : ℝ) + 2) * (θ : ℝ)| < δ_W →
        let E_err : ℝ := C_tot / (C_w : ℝ) + 2 * Real.log (1 / ρ₀) / (v₀ : ℝ) +
            Real.log (4 * C_ε K * R_2 K) / w₁
        E_err + max (-ν * ((1 - η) * (A : ℝ) - W_H))
          (-η ^ 2 * Real.log 2 / (4 * ((m : ℝ) + 1)) * ((K : ℝ) / (v₀ : ℝ)) *
            ((θ : ℝ) / (A : ℝ)) ^ m)
          < -(1 - W_H) - (κ₀ : ℝ) * C_cheb - (1 + C_cheb) / w₁) := by
  -- Step 1: Simplex parameters (θ, A, η, γ)
  obtain ⟨θ, A, η, hθ0, hθ1, hθA, hA1, hη0, hη1, hA_lo, hA_hi, hγ_pos⟩ :=
    step1_simplex_params e hν
  set γ : ℝ := ν * ((1 - η) * (A : ℝ) - (θ : ℝ)) - (1 - (θ : ℝ)) with hγ_def
  have hν_gt1 : 1 < ν := by
    have : (1 : ℝ) ≤ (e : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) e]
    linarith
  have hν_pos : 0 < ν := by linarith
  -- Step 2: κ₀, ρ₀, v₀
  obtain ⟨κ₀, hκ₀_pos, hκ₀_hi⟩ := exists_rat_btwn (div_pos hγ_pos (by positivity : 0 < 10 * C_cheb))
  have hκ₀_bound : (κ₀ : ℝ) * C_cheb < γ / 10 := by
    have h1 : (κ₀ : ℝ) < γ / (10 * C_cheb) := hκ₀_hi
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  set ρ₀ : ℝ := min (1 / 2) (min (r_E' / 4) ((r_E' / 2) * Real.exp (-ν / (κ₀ : ℝ)))) with hρ₀_def
  have hρ₀_pos : 0 < ρ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ₀_le_half : ρ₀ ≤ 1 / 2 := min_le_left _ _
  have hρ₀_tau : ρ₀ ≤ min (r_E' / 4) ((r_E' / 2) * Real.exp (-ν / (κ₀ : ℝ))) := min_le_right _ _
  have hρ₀_le_rE : ρ₀ ≤ r_E' := le_trans hρ₀_tau (le_trans (min_le_left _ _) (by linarith))
  have hlog_ρ₀_pos : 0 < Real.log (1 / ρ₀) := by
    apply Real.log_pos
    rw [one_lt_div hρ₀_pos]
    linarith
  let v₀ : ℕ := max 1 (max (Nat.ceil (1 / ((θ : ℝ) * (κ₀ : ℝ))) + 1)
      (Nat.ceil (20 * Real.log (1 / ρ₀) / γ) + 1))
  have hv₀_ge1 : 1 ≤ v₀ := le_max_left _ _
  have hv₀_pos : (0 : ℝ) < (v₀ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hv₀_ge1)
  have hv₀_κ₀ : 1 / (θ : ℝ) < (v₀ : ℝ) * (κ₀ : ℝ) := by
    have h1 : Nat.ceil (1 / ((θ : ℝ) * (κ₀ : ℝ))) + 1 ≤ v₀ :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : 1 / ((θ : ℝ) * (κ₀ : ℝ)) < (v₀ : ℝ) := by
      have hc : 1 / ((θ : ℝ) * (κ₀ : ℝ)) ≤ (Nat.ceil (1 / ((θ : ℝ) * (κ₀ : ℝ))) : ℝ) :=
        Nat.le_ceil _
      have hcast : ((Nat.ceil (1 / ((θ : ℝ) * (κ₀ : ℝ))) : ℝ) + 1) ≤ (v₀ : ℝ) := by
        exact_mod_cast h1
      linarith
    rw [div_lt_iff₀ (mul_pos hθ0 hκ₀_pos)] at h2
    rw [div_lt_iff₀ hθ0]
    linarith
  have hv₀_log : 2 * Real.log (1 / ρ₀) / (v₀ : ℝ) < γ / 10 := by
    have h1 : Nat.ceil (20 * Real.log (1 / ρ₀) / γ) + 1 ≤ v₀ :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : 20 * Real.log (1 / ρ₀) / γ < (v₀ : ℝ) := by
      have hc : 20 * Real.log (1 / ρ₀) / γ ≤ (Nat.ceil (20 * Real.log (1 / ρ₀) / γ) : ℝ) :=
        Nat.le_ceil _
      have hcast : ((Nat.ceil (20 * Real.log (1 / ρ₀) / γ) : ℝ) + 1) ≤ (v₀ : ℝ) := by
        exact_mod_cast h1
      linarith
    rw [div_lt_iff₀ hγ_pos] at h2
    rw [div_lt_iff₀ hv₀_pos]
    linarith
  -- Step 3: C_w
  let C_w : ℕ := max 1 (Nat.ceil (10 * C_tot / γ) + 1)
  have hCw_ge1 : 1 ≤ C_w := le_max_left _ _
  have hCw_pos : (0 : ℝ) < (C_w : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hCw_ge1)
  have hCw_bound : C_tot / (C_w : ℝ) < γ / 10 := by
    have h1 : Nat.ceil (10 * C_tot / γ) + 1 ≤ C_w := le_max_right _ _
    have h2 : 10 * C_tot / γ < (C_w : ℝ) := by
      have hc : 10 * C_tot / γ ≤ (Nat.ceil (10 * C_tot / γ) : ℝ) := Nat.le_ceil _
      have hcast : ((Nat.ceil (10 * C_tot / γ) : ℝ) + 1) ≤ (C_w : ℝ) := by exact_mod_cast h1
      linarith
    rw [div_lt_iff₀ hγ_pos] at h2
    rw [div_lt_iff₀ hCw_pos]
    linarith
  -- Step 4: Choose m large enough so that K ≥ 4 and the Case 2 decay exceeds 2 + γ
  have hA_pos : 0 < (A : ℝ) := lt_trans hθ0 hθA
  set r : ℝ := (θ : ℝ) ^ ((e : ℝ) / ((e : ℝ) + 1)) / (A : ℝ) with hr_def
  have hr_gt1 : 1 < r := (one_lt_div hA_pos).mpr hA_hi
  set base : ℝ := (v₀ : ℝ) / (2 * (C_w : ℝ)) with hbase_def
  have hbase_pos : 0 < base := by positivity
  obtain ⟨M₁, hM₁⟩ := exists_nat_inv_pow_gt hθ0 hθ1 (256 / base)
  set cK : ℝ := (1 / 4) * base ^ ((1 : ℝ) / ((e : ℝ) + 1)) with hcK_def
  have hcK_pos : 0 < cK := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c_star : ℝ := (η ^ 2 * Real.log 2 / 4) * (cK / (v₀ : ℝ)) with hc_star_def
  have hc_star_pos : 0 < c_star := by positivity
  obtain ⟨M₂, hM₂⟩ := exists_nat_pow_div_gt hr_gt1 hc_star_pos (2 + γ)
  let m : ℕ := max 1 (max M₁ M₂)
  have hm_ge1 : 1 ≤ m := le_max_left _ _
  have hm_M₁ : M₁ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_M₂ : M₂ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  let L : ℕ := gridL e v₀ C_w θ m
  let K : ℕ := gridK e v₀ C_w θ m
  let w₀ : ℕ := C_w * K ^ e
  have hX_ge256 : 256 ≤ base * (θ : ℝ) ^ (-(m : ℤ)) := by
    have h := hM₁ m hm_M₁
    rw [div_lt_iff₀ hbase_pos] at h
    linarith
  have hK_bounds : 4 ≤ K ∧ cK * (θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1)) ≤ (K : ℝ) := by
    set X : ℝ := base * (θ : ℝ) ^ (-(m : ℤ)) with hX_def
    have hX_pos : 0 < X := by linarith
    have hX_rpow : X ^ ((1 : ℝ) / ((e : ℝ) + 1)) =
        base ^ ((1 : ℝ) / ((e : ℝ) + 1)) * (θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1)) := by
      rw [hX_def, Real.mul_rpow (le_of_lt hbase_pos) (by positivity)]
      congr 1
      rw [← Real.rpow_intCast (θ : ℝ) (-(m : ℤ)), ← Real.rpow_mul (le_of_lt hθ0)]
      simp only [Int.cast_neg, Int.cast_natCast]
      ring_nf
    rcases he with rfl | rfl
    · have hK_eq : K = L ^ 2 := by simp [K, L, gridK]
      have hL_eq : L = Nat.floor (X ^ ((1 : ℝ) / 4)) := by simp [L, gridL, hX_def, hbase_def]
      have hX14_ge4 : 4 ≤ X ^ ((1 : ℝ) / 4) := by
        have h256 : (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := by
          have : (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num
        calc (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := h256
          _ ≤ X ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hX_ge256 (by norm_num)
      have hL_ge4 : 4 ≤ L := by
        rw [hL_eq]
        exact Nat.le_floor hX14_ge4
      have hK_ge4 : 4 ≤ K := by rw [hK_eq]; nlinarith
      have hL_ge_half : X ^ ((1 : ℝ) / 4) / 2 ≤ (L : ℝ) := by
        have hfl : X ^ ((1 : ℝ) / 4) - 1 < (L : ℝ) := by
          rw [hL_eq]; exact Nat.sub_one_lt_floor _
        linarith
      have hK_ge : (1 / 4) * X ^ ((1 : ℝ) / 2) ≤ (K : ℝ) := by
        rw [hK_eq, Nat.cast_pow]
        have hsq : (X ^ ((1 : ℝ) / 4) / 2) ^ 2 ≤ (L : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hL_ge_half 2
        have hpow : (X ^ ((1 : ℝ) / 4) / 2) ^ 2 = (1 / 4) * X ^ ((1 : ℝ) / 2) := by
          rw [div_pow, ← Real.rpow_natCast (X ^ ((1 : ℝ) / 4)) 2,
            ← Real.rpow_mul (le_of_lt hX_pos)]
          norm_num
          ring
        linarith
      refine ⟨hK_ge4, ?_⟩
      simp only [Nat.cast_one] at hX_rpow hcK_def ⊢
      norm_num at hX_rpow hcK_def ⊢
      rw [hcK_def]
      linarith
    · have hK_eq : K = L := by simp [K, L, gridK]
      have hL_eq : L = Nat.floor (X ^ ((1 : ℝ) / 3)) := by simp [L, gridL, hX_def, hbase_def]
      have hX13_ge4 : 4 ≤ X ^ ((1 : ℝ) / 3) := by
        have h64 : (4 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 3) := by
          have : (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num
        calc (4 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 3) := h64
          _ ≤ X ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      have hL_ge4 : 4 ≤ L := by
        rw [hL_eq]
        exact Nat.le_floor hX13_ge4
      have hK_ge4 : 4 ≤ K := by rw [hK_eq]; exact hL_ge4
      have hL_ge_half : X ^ ((1 : ℝ) / 3) / 2 ≤ (L : ℝ) := by
        have hfl : X ^ ((1 : ℝ) / 3) - 1 < (L : ℝ) := by
          rw [hL_eq]; exact Nat.sub_one_lt_floor _
        linarith
      have hK_ge : (1 / 4) * X ^ ((1 : ℝ) / 3) ≤ (K : ℝ) := by
        rw [hK_eq]
        have : 0 ≤ X ^ ((1 : ℝ) / 3) := by positivity
        linarith
      refine ⟨hK_ge4, ?_⟩
      simp only [Nat.cast_ofNat] at hX_rpow hcK_def ⊢
      norm_num at hX_rpow hcK_def ⊢
      rw [hcK_def]
      linarith
  have hcase2_gt : 2 + γ <
      η ^ 2 * Real.log 2 / (4 * ((m : ℝ) + 1)) * ((K : ℝ) / (v₀ : ℝ)) *
        ((θ : ℝ) / (A : ℝ)) ^ m := by
    have hM2_lt := hM₂ m hm_M₂
    have hr_pow : (θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1)) * ((θ : ℝ) / (A : ℝ)) ^ m = r ^ m := by
      rw [hr_def, div_pow, div_pow]
      rw [← Real.rpow_natCast (θ : ℝ) m,
        ← Real.rpow_natCast ((θ : ℝ) ^ ((e : ℝ) / ((e : ℝ) + 1))) m,
        ← Real.rpow_mul (le_of_lt hθ0)]
      have hmul : (θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1)) * ((θ : ℝ) ^ (m : ℝ) / (A : ℝ) ^ m) =
          ((θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1)) * (θ : ℝ) ^ (m : ℝ)) / (A : ℝ) ^ m := by ring
      rw [hmul, ← Real.rpow_add hθ0]
      have he1_ne : (e : ℝ) + 1 ≠ 0 := by positivity
      have hexp : -(m : ℝ) / ((e : ℝ) + 1) + (m : ℝ) = (e : ℝ) / ((e : ℝ) + 1) * (m : ℝ) := by
        field_simp
        ring
      rw [hexp]
    have hlow : c_star * r ^ m / ((m : ℝ) + 1) ≤
        η ^ 2 * Real.log 2 / (4 * ((m : ℝ) + 1)) * ((K : ℝ) / (v₀ : ℝ)) *
          ((θ : ℝ) / (A : ℝ)) ^ m := by
      rw [hc_star_def, ← hr_pow]
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have hrearr : (η ^ 2 * Real.log 2 / 4 * (cK / (v₀ : ℝ)) *
            ((θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1)) * ((θ : ℝ) / (A : ℝ)) ^ m)) / ((m : ℝ) + 1) =
          η ^ 2 * Real.log 2 / (4 * ((m : ℝ) + 1)) *
            ((cK * (θ : ℝ) ^ (-(m : ℝ) / ((e : ℝ) + 1))) / (v₀ : ℝ)) *
            ((θ : ℝ) / (A : ℝ)) ^ m := by
        field_simp
      rw [hrearr]
      gcongr
      exact hK_bounds.2
    linarith
  have hvol : (K : ℝ) * ((w₀ : ℝ) / (v₀ : ℝ)) * (θ : ℝ) ^ m ≤ 1 / 2 := by
    have := grid_volume_le_half he hv₀_ge1 hCw_ge1 hθ0 m
    simpa [K, w₀, gridW0] using this
  -- Step 5: Threshold W_min for w₁ and δ_W for W_H
  set B_log : ℝ := max 0 (Real.log (4 * C_ε K * R_2 K)) with hB_log_def
  set W_min : ℝ := max 1 (10 * (1 + C_cheb + B_log) / γ + 1) with hW_min_def
  have hW_min_ge1 : 1 ≤ W_min := le_max_left _ _
  set δ_W : ℝ := min ((m : ℝ) / ((m : ℝ) + 2) * (θ : ℝ)) (γ / (4 * ν)) with hδ_W_def
  have hδ_W_pos : 0 < δ_W := by
    rw [hδ_W_def, lt_min_iff]
    refine ⟨?_, div_pos hγ_pos (by positivity)⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm_ge1)
    positivity
  -- Assemble witness
  refine ⟨θ, A, η, κ₀, ρ₀, v₀, C_w, m, L, K, w₀, W_min, δ_W,
    ⟨hθ0, hθ1⟩, ⟨hθA, hA1⟩, ⟨hη0, hη1⟩, hκ₀_pos, ⟨hρ₀_pos, hρ₀_le_half, hρ₀_le_rE, hρ₀_tau⟩,
    ⟨hv₀_ge1, hv₀_κ₀⟩, hCw_ge1, ⟨hm_ge1, hK_bounds.1, rfl, rfl, rfl⟩,
    hvol, ⟨hW_min_ge1, hδ_W_pos⟩, ?_⟩
  -- Step 6: Verify the strict contradiction inequality
  intro w₁ W_H hw₁ hWH E_err
  have hw₁_pos : 0 < w₁ := lt_of_lt_of_le (by norm_num) (le_trans hW_min_ge1 hw₁)
  have hw₁_gt : 10 * (1 + C_cheb + B_log) / γ < w₁ := by
    have h1 : 10 * (1 + C_cheb + B_log) / γ + 1 ≤ W_min := le_max_right _ _
    linarith
  have hsum_w₁ : (1 + C_cheb + B_log) / w₁ < γ / 10 := by
    rw [div_lt_iff₀ hγ_pos] at hw₁_gt
    rw [div_lt_iff₀ hw₁_pos]
    linarith
  have hB_log_nn : 0 ≤ B_log := le_max_left _ _
  have hlog_le_Blog : Real.log (4 * C_ε K * R_2 K) ≤ B_log := le_max_right _ _
  have hcheb_w₁ : (1 + C_cheb) / w₁ < γ / 10 := by
    have h1 : (1 + C_cheb) / w₁ ≤ (1 + C_cheb + B_log) / w₁ :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hw₁_pos)
    linarith
  have hlog_w₁ : Real.log (4 * C_ε K * R_2 K) / w₁ < γ / 10 := by
    have h1 : Real.log (4 * C_ε K * R_2 K) / w₁ ≤ (1 + C_cheb + B_log) / w₁ :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hw₁_pos)
    linarith
  have hE_err_lt : E_err < 3 * γ / 10 := by
    dsimp only [E_err]
    linarith
  have hWH_pos : 0 < W_H := by
    have h1 : |W_H - (m : ℝ) / ((m : ℝ) + 2) * (θ : ℝ)| <
        (m : ℝ) / ((m : ℝ) + 2) * (θ : ℝ) :=
      lt_of_lt_of_le hWH (min_le_left _ _)
    have := (abs_lt.mp h1).1
    linarith
  have hWH_diff : |W_H - (m : ℝ) / ((m : ℝ) + 2) * (θ : ℝ)| < γ / (4 * ν) :=
    lt_of_lt_of_le hWH (min_le_right _ _)
  have hneg_eq :
      -η ^ 2 * Real.log 2 / (4 * ((m : ℝ) + 1)) * ((K : ℝ) / (v₀ : ℝ)) *
        ((θ : ℝ) / (A : ℝ)) ^ m =
      -(η ^ 2 * Real.log 2 / (4 * ((m : ℝ) + 1)) * ((K : ℝ) / (v₀ : ℝ)) *
        ((θ : ℝ) / (A : ℝ)) ^ m) := by ring
  rw [hneg_eq]
  exact step6_contradiction_ineq hν_gt1 hθ0 hγ_def hγ_pos hκ₀_bound hcheb_w₁ hE_err_lt
    hcase2_gt hWH_pos hWH_diff

end EllipticLog
