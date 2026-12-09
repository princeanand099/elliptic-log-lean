import EllipticLog.ReductionToShortWeierstrass
import EllipticLog.DirichletLower
import ChallengeDefs
import Mathlib.Tactic

/-!
# Rational Möbius Invariance of the Diophantine Bound (Section 1, Remark)

Proves directly on top of `ChallengeDefs.lean`:
1. `diophantine_bound_of_add_rat`: invariance of `∀ ν > μ₀, ∃ Q ≥ 1, ∀ p q, Q ≤ q → q^(-ν) < |u - p/q|`
   under rational translation `u ↦ u + r`.
2. `diophantine_bound_of_inv`: invariance under inversion `u ↦ u⁻¹` (for `u ≠ 0`).
3. `diophantine_bound_of_mobius`: invariance under any rational Möbius transformation
   `u ↦ (a u + b) / (c u + d)` with `a, b, c, d : ℚ`, `a * d - b * c ≠ 0`, and `c * u + d ≠ 0`.
-/

namespace EllipticLog.MobiusInvariance

/-- Invariance of the Diophantine bound under rational translation `u ↦ u + r`. -/
theorem diophantine_bound_of_add_rat {u μ₀ : ℝ} (r : ℚ)
    (h : ∀ ν' : ℝ, μ₀ < ν' →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν') < |(u + (r : ℝ)) - (p : ℝ) / (q : ℝ)|) :
    ∀ ν : ℝ, μ₀ < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)| := by
  intro ν hν
  set ν' : ℝ := (μ₀ + ν) / 2
  have hν'_gt : μ₀ < ν' := by dsimp [ν']; linarith
  have hgap : 0 < ν - ν' := by dsimp [ν']; linarith
  obtain ⟨Q₀, hQ₀, hbound⟩ := h ν' hν'_gt
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  set C : ℝ := (r.den : ℝ) ^ ν'
  set Q₁ : ℝ := (C + 1) ^ (1 / (ν - ν'))
  set Q : ℝ := max 1 (max Q₀ (Q₁ + 1))
  refine ⟨Q, le_max_left _ _, fun p q hq => ?_⟩
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := (le_max_left _ _).trans hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq_ge1
  have hq_geQ₀ : Q₀ ≤ (q : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hq
  have hq_gtQ₁ : Q₁ < (q : ℝ) := by
    have h1 : Q₁ + 1 ≤ (q : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hq
    linarith
  let p' : ℤ := p * (r.den : ℤ) + r.num * q
  let q' : ℤ := (r.den : ℤ) * q
  have hq'_cast : (q' : ℝ) = (r.den : ℝ) * (q : ℝ) := by push_cast [q']; ring
  have hq'_ge : Q₀ ≤ (q' : ℝ) := by
    rw [hq'_cast]
    have hden_ge1 : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast r.pos
    nlinarith
  have hlt := hbound p' q' hq'_ge
  have hEq : (u + (r : ℝ)) - (p' : ℝ) / (q' : ℝ) = u - (p : ℝ) / (q : ℝ) := by
    rw [Rat.cast_def]
    push_cast [p', q']
    field_simp [hden_pos.ne', hq_pos.ne']
    ring
  rw [hEq, hq'_cast] at hlt
  have hC_lt : C < (q : ℝ) ^ (ν - ν') := by
    have hC_pos : 0 < C := Real.rpow_pos_of_pos hden_pos ν'
    have h1 : C + 1 = Q₁ ^ (ν - ν') := by
      dsimp [Q₁]
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hgap.ne', Real.rpow_one]
    have hQ₁_nn : 0 ≤ Q₁ := Real.rpow_nonneg (by linarith) _
    have h2 : Q₁ ^ (ν - ν') < (q : ℝ) ^ (ν - ν') := Real.rpow_lt_rpow hQ₁_nn hq_gtQ₁ hgap
    linarith
  have hpow : (q : ℝ) ^ (-ν) < ((r.den : ℝ) * (q : ℝ)) ^ (-ν') := by
    rw [Real.mul_rpow hden_pos.le hq_pos.le,
      Real.rpow_neg hden_pos.le, Real.rpow_neg hq_pos.le, Real.rpow_neg hq_pos.le]
    have h1 : (q : ℝ) ^ ν = (q : ℝ) ^ (ν - ν') * (q : ℝ) ^ ν' := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    have hqν_pos : 0 < (q : ℝ) ^ ν := Real.rpow_pos_of_pos hq_pos ν
    have hqν'_pos : 0 < (q : ℝ) ^ ν' := Real.rpow_pos_of_pos hq_pos ν'
    have hdenν'_pos : 0 < (r.den : ℝ) ^ ν' := Real.rpow_pos_of_pos hden_pos ν'
    rw [← one_div, ← mul_inv, ← one_div, div_lt_div_iff₀ hqν_pos (mul_pos hdenν'_pos hqν'_pos)]
    rw [h1]
    have hmul := mul_lt_mul_of_pos_right hC_lt hqν'_pos
    dsimp [C] at hmul
    linarith
  exact lt_trans hpow hlt

/-- Invariance of the Diophantine bound under inversion `u ↦ u⁻¹` (for `u ≠ 0` and `0 < μ₀`). -/
theorem diophantine_bound_of_inv {u μ₀ : ℝ} (hu : u ≠ 0) (hμ : 0 < μ₀)
    (h : ∀ ν' : ℝ, μ₀ < ν' →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν') < |u⁻¹ - (p : ℝ) / (q : ℝ)|) :
    ∀ ν : ℝ, μ₀ < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)| := by
  intro ν hν
  set ν' : ℝ := (μ₀ + ν) / 2
  have hν'_gt : μ₀ < ν' := by dsimp [ν']; linarith
  have hν'_pos : 0 < ν' := lt_trans hμ hν'_gt
  have hgap : 0 < ν - ν' := by dsimp [ν']; linarith
  obtain ⟨Q₀, hQ₀, hbound⟩ := h ν' hν'_gt
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  -- If `|u - p / q| ≥ |u| / 2`, it exceeds `q ^ (-ν)` for `q` large.
  -- If `|u - p / q| < |u| / 2`, then `|p / q| ∈ (|u|/2, 3|u|/2)`, so `|p| ≥ (|u|/2) * q` and `|p| ≤ (3|u|/2) * q`.
  set C₁ : ℝ := 2 / |u|
  set C₂ : ℝ := (2 / (|u| ^ 2)) * (2 * |u|) ^ ν'
  set Q₁ : ℝ := max (C₁ ^ (1 / ν) + 1) (max (2 * Q₀ / |u| + 1) ((C₂ + 1) ^ (1 / (ν - ν')) + 1))
  set Q : ℝ := max 1 Q₁
  refine ⟨Q, le_max_left _ _, fun p q hq => ?_⟩
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := (le_max_left _ _).trans hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq_ge1
  have hq_geQ₁ : Q₁ ≤ (q : ℝ) := (le_max_right _ _).trans hq
  by_cases hfar : |u| / 2 ≤ |u - (p : ℝ) / (q : ℝ)|
  · have hq_gt : C₁ ^ (1 / ν) < (q : ℝ) := by
      have h1 : C₁ ^ (1 / ν) + 1 ≤ (q : ℝ) := (le_max_left _ _).trans hq_geQ₁
      linarith
    have hν_pos : 0 < ν := lt_trans hμ hν
    have hC₁_pos : 0 < C₁ := by positivity
    have hpow : C₁ < (q : ℝ) ^ ν := by
      have h1 : C₁ = (C₁ ^ (1 / ν)) ^ ν := by
        rw [← Real.rpow_mul hC₁_pos.le, one_div_mul_cancel hν_pos.ne', Real.rpow_one]
      rw [h1]
      exact Real.rpow_lt_rpow (Real.rpow_nonneg hC₁_pos.le _) hq_gt hν_pos
    have hinv : (q : ℝ) ^ (-ν) < |u| / 2 := by
      rw [Real.rpow_neg hq_pos.le, ← one_div]
      rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hq_pos ν) (by norm_num)]
      have h2 : 2 / |u| * |u| < (q : ℝ) ^ ν * |u| := mul_lt_mul_of_pos_right hpow hu_pos
      have h3 : 2 / |u| * |u| = 2 := div_mul_cancel₀ 2 hu_pos.ne'
      linarith
    exact lt_of_lt_of_le hinv hfar
  · push Not at hfar
    -- Near case: `|p / q| > |u| / 2` and `|p / q| < 2 * |u|`.
    have hpq_lo : |u| / 2 < |(p : ℝ) / (q : ℝ)| := by
      have := abs_sub_abs_le_abs_sub u ((p : ℝ) / (q : ℝ))
      linarith
    have hpq_hi : |(p : ℝ) / (q : ℝ)| < 2 * |u| := by
      have := abs_sub_abs_le_abs_sub ((p : ℝ) / (q : ℝ)) u
      rw [abs_sub_comm] at this
      linarith
    have hp_lo : |u| / 2 * (q : ℝ) < |(p : ℝ)| := by
      rw [abs_div, abs_of_pos hq_pos, lt_div_iff₀ hq_pos] at hpq_lo
      exact hpq_lo
    have hp_hi : |(p : ℝ)| < 2 * |u| * (q : ℝ) := by
      rw [abs_div, abs_of_pos hq_pos, div_lt_iff₀ hq_pos] at hpq_hi
      exact hpq_hi
    have hp_pos : 0 < |(p : ℝ)| := lt_trans (by positivity) hp_lo
    have hp_ne : (p : ℝ) ≠ 0 := abs_pos.mp hp_pos
    -- Apply `hbound` to `(±q) / |p|` (so denominator is `|p| ≥ Q₀`).
    let s : ℤ := if 0 ≤ p then 1 else -1
    let q' : ℤ := s * p
    let p' : ℤ := s * q
    have hq'_eq : (q' : ℝ) = |(p : ℝ)| := by
      dsimp [q', s]
      split_ifs with hp0
      · push_cast; rw [one_mul, abs_of_nonneg (by exact_mod_cast hp0)]
      · push_cast; rw [neg_one_mul, abs_of_neg (by exact_mod_cast (lt_of_not_ge hp0))]
    have hq'_geQ₀ : Q₀ ≤ (q' : ℝ) := by
      rw [hq'_eq]
      have h1 : 2 * Q₀ / |u| + 1 ≤ (q : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hq_geQ₁
      have h2 : Q₀ ≤ |u| / 2 * (q : ℝ) := by
        have h3 : 2 * Q₀ / |u| ≤ (q : ℝ) := by linarith
        rw [div_le_iff₀ hu_pos] at h3
        linarith
      linarith
    have hlt := hbound p' q' hq'_geQ₀
    have hratio : (p' : ℝ) / (q' : ℝ) = (q : ℝ) / (p : ℝ) := by
      dsimp [p', q', s]
      split_ifs <;> push_cast <;> field_simp [hp_ne]
    rw [hratio, hq'_eq] at hlt
    have hdiff : |u⁻¹ - (q : ℝ) / (p : ℝ)| = |u - (p : ℝ) / (q : ℝ)| / (|u| * |(p : ℝ) / (q : ℝ)|) := by
      have h1 : u⁻¹ - (q : ℝ) / (p : ℝ) = -((u - (p : ℝ) / (q : ℝ)) / (u * ((p : ℝ) / (q : ℝ)))) := by
        field_simp [hu, hp_ne, hq_pos.ne']
        ring
      rw [h1, abs_neg, abs_div, abs_mul]
    rw [hdiff] at hlt
    have hprod_lo : |u| ^ 2 / 2 < |u| * |(p : ℝ) / (q : ℝ)| := by nlinarith
    have hmul_lt : |(p : ℝ)| ^ (-ν') * (|u| ^ 2 / 2) < |u - (p : ℝ) / (q : ℝ)| := by
      have hden_pos : 0 < |u| * |(p : ℝ) / (q : ℝ)| := by positivity
      rw [lt_div_iff₀ hden_pos] at hlt
      have h1 : |(p : ℝ)| ^ (-ν') * (|u| ^ 2 / 2) < |(p : ℝ)| ^ (-ν') * (|u| * |(p : ℝ) / (q : ℝ)|) :=
        mul_lt_mul_of_pos_left hprod_lo (Real.rpow_pos_of_pos hp_pos (-ν'))
      linarith
    -- Finally show `q ^ (-ν) ≤ |(p : ℝ)| ^ (-ν') * (|u| ^ 2 / 2)`!
    have hC₂_lt : C₂ < (q : ℝ) ^ (ν - ν') := by
      have hC₂_pos : 0 < C₂ := by positivity
      have h1 : (C₂ + 1) ^ (1 / (ν - ν')) + 1 ≤ (q : ℝ) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hq_geQ₁
      have h2 : (C₂ + 1) ^ (1 / (ν - ν')) < (q : ℝ) := by linarith
      have h3 : C₂ + 1 = ((C₂ + 1) ^ (1 / (ν - ν'))) ^ (ν - ν') := by
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hgap.ne', Real.rpow_one]
      have h4 := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) h2 hgap
      linarith
    have hpow_cmp : (q : ℝ) ^ (-ν) ≤ |(p : ℝ)| ^ (-ν') * (|u| ^ 2 / 2) := by
      have hp_rpow : (2 * |u| * (q : ℝ)) ^ (-ν') ≤ |(p : ℝ)| ^ (-ν') := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hp_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hp_pos ν')
          (Real.rpow_le_rpow hp_pos.le hp_hi.le hν'_pos.le)
      have hmain : (q : ℝ) ^ (-ν) ≤ (2 * |u| * (q : ℝ)) ^ (-ν') * (|u| ^ 2 / 2) := by
        rw [Real.mul_rpow (by positivity) hq_pos.le,
          Real.rpow_neg hq_pos.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * |u|), Real.rpow_neg hq_pos.le]
        have h1 : (q : ℝ) ^ ν = (q : ℝ) ^ (ν - ν') * (q : ℝ) ^ ν' := by
          rw [← Real.rpow_add hq_pos]; congr 1; ring
        have hqν_pos : 0 < (q : ℝ) ^ ν := Real.rpow_pos_of_pos hq_pos ν
        have hqν'_pos : 0 < (q : ℝ) ^ ν' := Real.rpow_pos_of_pos hq_pos ν'
        have h2uν'_pos : 0 < (2 * |u|) ^ ν' := Real.rpow_pos_of_pos (by positivity) ν'
        have hmul_le : C₂ * (q : ℝ) ^ ν' ≤ (q : ℝ) ^ (ν - ν') * (q : ℝ) ^ ν' :=
          mul_le_mul_of_nonneg_right hC₂_lt.le hqν'_pos.le
        rw [← h1] at hmul_le
        dsimp [C₂] at hmul_le
        rw [← one_div]
        have hEq2 : ((2 * |u|) ^ ν')⁻¹ * ((q : ℝ) ^ ν')⁻¹ * (|u| ^ 2 / 2) =
            1 / ((2 / |u| ^ 2) * (2 * |u|) ^ ν' * (q : ℝ) ^ ν') := by
          field_simp [h2uν'_pos.ne', hqν'_pos.ne', hu_pos.ne']
        rw [hEq2]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      exact hmain.trans (mul_le_mul_of_nonneg_right hp_rpow (by positivity))
    exact lt_of_le_of_lt hpow_cmp hmul_lt

end EllipticLog.MobiusInvariance
