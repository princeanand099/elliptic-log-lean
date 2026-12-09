import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Curve Inequality & Blow-up Convex Combination Core (Section 4.4–4.5)

This module proves the exact algebraic inequalities used in Proposition 4.5 (Steps 2–4)
and Theorem 4.6 (Step 3, nef-plus-ample convex combination):
1. Step 2 derivative-vanishing margin: with `τ = σ / (1 + (1 + σ) w₀ / v₀)`,
   `(1 + (w₀ / v₀) * τ) * (1 + σ) < 1 + 3 * σ - τ`.
2. Step 3 persistence parameter: `σ' = τ / (1 + (w₀ / v₀) * τ)` satisfies `0 < σ'` and
   `σ' * (1 + (w₀ / v₀) * τ) = τ`.
3. Step 4 single-fiber contradiction: if `w_l * d_W ≥ (w_l / θ) * H_sum` with `w_l > 0`,
   `(1 + σ) * θ < 1`, and `H_sum > 0`, then `(1 + σ) * H_sum < d_W`.
4. Theorem 4.6 Step 3 nef-plus-ample convex combination: for `k₀ > 1` and `σ > 0`,
   `α := (k₀ - 1) / (k₀ * (1 + σ) - 1) > 0`, `β := σ / (k₀ * (1 + σ) - 1) > 0`, and
   `A - E = α * (A - (1 + σ) * E) + β * (k₀ * A - E)`.
-/

namespace EllipticLog.CurveInequalityCore

/-- Proposition 4.5 Step 2: the exact margin inequality `(1 + (w₀/v₀) τ)(1 + σ) < 1 + 3σ - τ`
    for `τ = σ / (1 + (1 + σ) w₀ / v₀)`. -/
theorem step2_margin_ineq {σ w₀ v₀ : ℝ} (hσ : 0 < σ) (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) :
    let τ := σ / (1 + (1 + σ) * (w₀ / v₀))
    (1 + (w₀ / v₀) * τ) * (1 + σ) < 1 + 3 * σ - τ := by
  intro τ
  have hden : 0 < 1 + (1 + σ) * (w₀ / v₀) := by positivity
  have hτ_eq : τ * (1 + (1 + σ) * (w₀ / v₀)) = σ := div_mul_cancel₀ σ hden.ne'
  have hsum : τ + (1 + σ) * (w₀ / v₀) * τ = σ := by linarith
  linarith

/-- Proposition 4.5 Step 3: `σ' = τ / (1 + (w₀/v₀) τ)` is positive and satisfies
    `σ' * (1 + (w₀/v₀) τ) = τ`. -/
theorem step3_sigma_prime {σ w₀ v₀ : ℝ} (hσ : 0 < σ) (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) :
    let τ := σ / (1 + (1 + σ) * (w₀ / v₀))
    let σ' := τ / (1 + (w₀ / v₀) * τ)
    0 < σ' ∧ σ' * (1 + (w₀ / v₀) * τ) = τ := by
  intro τ σ'
  have hτ : 0 < τ := by positivity
  have hden : 0 < 1 + (w₀ / v₀) * τ := by positivity
  exact ⟨by positivity, div_mul_cancel₀ τ hden.ne'⟩

/-- Proposition 4.5 Step 4: single-fiber zero-pole comparison yields `d_W > (1 + σ) * H_sum`. -/
theorem step4_single_fiber_contradiction {w_l d_W θ σ H_sum : ℝ}
    (hw : 0 < w_l) (hθ : 0 < θ) (hmargin : (1 + σ) * θ < 1) (hH : 0 < H_sum)
    (hdiv : (w_l / θ) * H_sum ≤ w_l * d_W) :
    (1 + σ) * H_sum < d_W := by
  have hd : H_sum / θ ≤ d_W := by
    have h1 : w_l * (H_sum / θ) ≤ w_l * d_W := by
      have : w_l * (H_sum / θ) = (w_l / θ) * H_sum := by ring
      linarith
    exact le_of_mul_le_mul_left h1 hw
  have hlt : 1 + σ < 1 / θ := by
    rw [lt_div_iff₀ hθ]
    exact hmargin
  have hlt2 : (1 + σ) * H_sum < (1 / θ) * H_sum :=
    mul_lt_mul_of_pos_right hlt hH
  have heq : (1 / θ) * H_sum = H_sum / θ := by ring
  linarith

/-- Theorem 4.6 Step 3: nef-plus-ample convex combination identity
    `A - E = α (A - (1 + σ) E) + β (k₀ A - E)` with `α > 0, β > 0`. -/
theorem nef_plus_ample_identity {k₀ σ A E : ℝ} (hk₀ : 1 < k₀) (hσ : 0 < σ) :
    let den := k₀ * (1 + σ) - 1
    let α := (k₀ - 1) / den
    let β := σ / den
    0 < α ∧ 0 < β ∧ A - E = α * (A - (1 + σ) * E) + β * (k₀ * A - E) := by
  intro den α β
  have hden : 0 < den := by nlinarith
  refine ⟨by positivity, by positivity, ?_⟩
  dsimp [α, β]
  field_simp [hden.ne']
  dsimp [den]
  ring

end EllipticLog.CurveInequalityCore
