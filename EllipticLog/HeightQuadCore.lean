import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.Tactic

/-!
# Quadratic Naïve Height Growth on Elliptic Curves (Section 3, Lemma 3.1(b))

Directly from Mathlib's `WeierstrassCurve.Affine.Point.approx_parallelogram_law`, we prove
the exact quadratic upper bound on the naïve height of multiples `n • P` for any rational
(or number-field) point `P : W.Point`:
  `(n • P).naiveHeight ≤ (n : ℝ)^2 * P.naiveHeight + (n : ℝ) * ((n : ℝ) - 1) / 2 * C`
and hence `(n • P).naiveHeight ≤ (n : ℝ)^2 * (P.naiveHeight + C / 2)` for a constant `C ≥ 0`
depending only on the elliptic curve `W`.
-/

namespace EllipticLog.HeightQuadCore

open WeierstrassCurve.Affine

/-- First-difference linear bound from the approximate parallelogram law:
    `h ((k + 1) • P) - h (k • P) ≤ (2 k + 1) * h P + k * C`. -/
lemma diff_le_of_approx_parallelogram {G : Type*} [AddCommGroup G]
    (h : G → ℝ) (C : ℝ) (h0 : h 0 = 0)
    (hpar : ∀ x y : G, |h (x + y) + h (x - y) - 2 * (h x + h y)| ≤ C)
    (P : G) :
    ∀ k : ℕ, h ((k + 1) • P) - h (k • P) ≤ (2 * (k : ℝ) + 1) * h P + (k : ℝ) * C := by
  intro k
  induction k with
  | zero =>
    simp [h0]
  | succ k ih =>
    have hstep := hpar ((k + 1) • P) P
    have hle : h ((k + 1) • P + P) + h ((k + 1) • P - P) ≤
        2 * (h ((k + 1) • P) + h P) + C := by
      linarith [(abs_le.mp hstep).2]
    have hadd : (k + 1) • P + P = (k + 2) • P := by
      rw [add_nsmul, add_nsmul, one_nsmul, two_nsmul, add_assoc]
    have hsub : (k + 1) • P - P = k • P := by
      rw [add_nsmul, one_nsmul, add_sub_cancel_right]
    rw [hadd, hsub] at hle
    push_cast
    linarith

/-- Exact quadratic upper bound from an approximate parallelogram law:
    `h (n • P) ≤ n² * h P + n * (n - 1) / 2 * C`. -/
theorem quad_growth_of_approx_parallelogram {G : Type*} [AddCommGroup G]
    (h : G → ℝ) (C : ℝ) (h0 : h 0 = 0)
    (hpar : ∀ x y : G, |h (x + y) + h (x - y) - 2 * (h x + h y)| ≤ C)
    (P : G) :
    ∀ n : ℕ, h (n • P) ≤ (n : ℝ) ^ 2 * h P + (n : ℝ) * ((n : ℝ) - 1) / 2 * C := by
  intro n
  induction n with
  | zero =>
    simp [h0]
  | succ k ih =>
    have hdiff := diff_le_of_approx_parallelogram h C h0 hpar P k
    push_cast
    linarith

/-- Direct specialization to Mathlib's `WeierstrassCurve.Affine.Point.naiveHeight` over any
    field `F` with `AdmissibleAbsValues F` (e.g., `F = ℚ` or any number field):
    there exists a curve-dependent constant `C ≥ 0` such that
    `(n • P).naiveHeight ≤ n² * (P.naiveHeight + C / 2)` for all `P : W.Point` and `n : ℕ`. -/
theorem naiveHeight_nsmul_le {F : Type*} [Field F] [DecidableEq F]
    [Height.AdmissibleAbsValues F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : W.Point) (n : ℕ),
      (n • P).naiveHeight ≤ (n : ℝ) ^ 2 * (P.naiveHeight + C / 2) := by
  obtain ⟨C₀, hC₀⟩ := approx_parallelogram_law W
  refine ⟨max C₀ 0, le_max_right _ _, fun P n => ?_⟩
  have hpar : ∀ x y : W.Point,
      |(x + y).naiveHeight + (x - y).naiveHeight - 2 * (x.naiveHeight + y.naiveHeight)| ≤
        max C₀ 0 :=
    fun x y => (hC₀ x y).trans (le_max_left _ _)
  have h0 : (0 : W.Point).naiveHeight = 0 := by
    rw [Point.naiveHeight_eq_logHeight₁]
    simp [Point.xRep]
  have hq := quad_growth_of_approx_parallelogram Point.naiveHeight (max C₀ 0) h0 hpar P n
  have hnn : 0 ≤ max C₀ 0 := le_max_right _ _
  have hle : (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ (n : ℝ) ^ 2 / 2 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hmul : (n : ℝ) * ((n : ℝ) - 1) / 2 * max C₀ 0 ≤ (n : ℝ) ^ 2 / 2 * max C₀ 0 :=
    mul_le_mul_of_nonneg_right hle hnn
  linarith

end EllipticLog.HeightQuadCore
