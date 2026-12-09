import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# Bosma–Lenstra Projective Addition Law (Section 2.3)

This module formalizes the Bosma–Lenstra bidegree-(2,2) projective addition polynomials
`(F₀, F₁, F₂)` for a short Weierstrass elliptic curve `Y² Z = X³ + A X Z² + B Z³` over an
arbitrary commutative ring `R`, proving:
- Symmetry `Fᵢ(Q, R) = Fᵢ(R, Q)` and bidegree-(2,2) homogeneity.
- Exact evaluation at `R(0) = (0, -1, 0)`: `(F₀, F₁, F₂)(Q, R(0)) = Y₁ • (X₁, Y₁, Z₁)`.
- Exact agreement with the chord-and-tangent affine addition formulas for both `F₀/F₂` and `F₁/F₂`.
- Exact doubling formula `F₂((x, y, 1), (x, y, 1)) = 8 y³`.
- Power-series integrality and constant-term evaluation `constantCoeff (Fᵢ(Q, R(z))) = Y₁ • (X₁, Y₁, Z₁)`.
-/

namespace EllipticLog.BosmaLenstra

section Polynomials

variable {R : Type*} [CommRing R]

/-- The first Bosma–Lenstra bidegree-(2,2) addition polynomial `F₀`. -/
def F0 (A B X₁ Y₁ Z₁ X₂ Y₂ Z₂ : R) : R :=
  (X₁ * Y₂ + X₂ * Y₁) * (Y₁ * Y₂ - A * (X₁ * Z₂ + X₂ * Z₁) - 3 * B * Z₁ * Z₂) -
    (Y₁ * Z₂ + Y₂ * Z₁) * (A * X₁ * X₂ + 3 * B * (X₁ * Z₂ + X₂ * Z₁) - A ^ 2 * Z₁ * Z₂)

/-- The second Bosma–Lenstra bidegree-(2,2) addition polynomial `F₁`. -/
def F1 (A B X₁ Y₁ Z₁ X₂ Y₂ Z₂ : R) : R :=
  (3 * X₁ * X₂ + A * Z₁ * Z₂) * (A * X₁ * X₂ + 3 * B * (X₁ * Z₂ + X₂ * Z₁) - A ^ 2 * Z₁ * Z₂) +
    (Y₁ * Y₂ + A * (X₁ * Z₂ + X₂ * Z₁) + 3 * B * Z₁ * Z₂) *
      (Y₁ * Y₂ - A * (X₁ * Z₂ + X₂ * Z₁) - 3 * B * Z₁ * Z₂)

/-- The third Bosma–Lenstra bidegree-(2,2) addition polynomial `F₂`. -/
def F2 (A B X₁ Y₁ Z₁ X₂ Y₂ Z₂ : R) : R :=
  (Y₁ * Z₂ + Y₂ * Z₁) * (Y₁ * Y₂ + A * (X₁ * Z₂ + X₂ * Z₁) + 3 * B * Z₁ * Z₂) +
    (X₁ * Y₂ + X₂ * Y₁) * (3 * X₁ * X₂ + A * Z₁ * Z₂)

/-- Symmetry of `F₀`. -/
theorem F0_comm (A B X₁ Y₁ Z₁ X₂ Y₂ Z₂ : R) :
    F0 A B X₁ Y₁ Z₁ X₂ Y₂ Z₂ = F0 A B X₂ Y₂ Z₂ X₁ Y₁ Z₁ := by
  unfold F0; ring

/-- Symmetry of `F₁`. -/
theorem F1_comm (A B X₁ Y₁ Z₁ X₂ Y₂ Z₂ : R) :
    F1 A B X₁ Y₁ Z₁ X₂ Y₂ Z₂ = F1 A B X₂ Y₂ Z₂ X₁ Y₁ Z₁ := by
  unfold F1; ring

/-- Symmetry of `F₂`. -/
theorem F2_comm (A B X₁ Y₁ Z₁ X₂ Y₂ Z₂ : R) :
    F2 A B X₁ Y₁ Z₁ X₂ Y₂ Z₂ = F2 A B X₂ Y₂ Z₂ X₁ Y₁ Z₁ := by
  unfold F2; ring

/-- Bidegree-(2,2) homogeneity of `F₀`. -/
theorem F0_homog (A B l m X₁ Y₁ Z₁ X₂ Y₂ Z₂ : R) :
    F0 A B (l * X₁) (l * Y₁) (l * Z₁) (m * X₂) (m * Y₂) (m * Z₂) =
      l ^ 2 * m ^ 2 * F0 A B X₁ Y₁ Z₁ X₂ Y₂ Z₂ := by
  unfold F0; ring

/-- Bidegree-(2,2) homogeneity of `F₁`. -/
theorem F1_homog (A B l m X₁ Y₁ Z₁ X₂ Y₂ Z₂ : R) :
    F1 A B (l * X₁) (l * Y₁) (l * Z₁) (m * X₂) (m * Y₂) (m * Z₂) =
      l ^ 2 * m ^ 2 * F1 A B X₁ Y₁ Z₁ X₂ Y₂ Z₂ := by
  unfold F1; ring

/-- Bidegree-(2,2) homogeneity of `F₂`. -/
theorem F2_homog (A B l m X₁ Y₁ Z₁ X₂ Y₂ Z₂ : R) :
    F2 A B (l * X₁) (l * Y₁) (l * Z₁) (m * X₂) (m * Y₂) (m * Z₂) =
      l ^ 2 * m ^ 2 * F2 A B X₁ Y₁ Z₁ X₂ Y₂ Z₂ := by
  unfold F2; ring

/-- Evaluation of `F₀` at `R(0) = (0, -1, 0)`. -/
theorem F0_at_zero (A B X₁ Y₁ Z₁ : R) :
    F0 A B X₁ Y₁ Z₁ 0 (-1) 0 = Y₁ * X₁ := by
  unfold F0; ring

/-- Evaluation of `F₁` at `R(0) = (0, -1, 0)`. -/
theorem F1_at_zero (A B X₁ Y₁ Z₁ : R) :
    F1 A B X₁ Y₁ Z₁ 0 (-1) 0 = Y₁ * Y₁ := by
  unfold F1; ring

/-- Evaluation of `F₂` at `R(0) = (0, -1, 0)`. -/
theorem F2_at_zero (A B X₁ Y₁ Z₁ : R) :
    F2 A B X₁ Y₁ Z₁ 0 (-1) 0 = Y₁ * Z₁ := by
  unfold F2; ring

/-- Evaluation of `F₂` at a doubled affine point `(x, y, 1)` on `y² = x³ + A x + B`. -/
theorem F2_double_affine (A B x y : R) (h : y ^ 2 = x ^ 3 + A * x + B) :
    F2 A B x y 1 x y 1 = 8 * y ^ 3 := by
  unfold F2
  linear_combination -6 * y * h

/-- Exact algebraic identity: `F₀` agrees with affine addition for distinct `x₁, x₂`. -/
theorem F0_eq_affine_add_mul_F2 (A B x₁ y₁ x₂ y₂ : R)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (h₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B) :
    (x₂ - x₁) ^ 2 * F0 A B x₁ y₁ 1 x₂ y₂ 1 =
      ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2) * F2 A B x₁ y₁ 1 x₂ y₂ 1 := by
  unfold F0 F2
  linear_combination
    (-A * x₁ * y₁ - A * x₁ * y₂ - 2 * A * x₂ * y₁ + 3 * A * x₂ * y₂ - 3 * B * y₁ + 2 * B * y₂
      - 3 * x₁ ^ 2 * x₂ * y₂ - 3 * x₁ * x₂ ^ 2 * y₁ + 3 * x₁ * x₂ ^ 2 * y₂ + 2 * x₂ ^ 3 * y₂
      - y₁ ^ 2 * y₂ + y₁ * y₂ ^ 2 + y₂ ^ 3) * h₁
    + (4 * A * x₁ * y₁ - A * x₁ * y₂ - A * x₂ * y₁ - A * x₂ * y₂ + 3 * B * y₁ - 2 * B * y₂
      + 3 * x₁ ^ 3 * y₁ + x₁ ^ 3 * y₂ + 3 * x₁ ^ 2 * x₂ * y₁ - 3 * x₁ ^ 2 * x₂ * y₂
      - 3 * x₁ * x₂ ^ 2 * y₁ - y₁ * y₂ ^ 2) * h₂

/-- Exact algebraic identity: `F₁` agrees with affine addition for distinct `x₁, x₂`. -/
theorem F1_eq_affine_add_mul_F2 (A B x₁ y₁ x₂ y₂ : R)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (h₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B) :
    (x₂ - x₁) ^ 3 * F1 A B x₁ y₁ 1 x₂ y₂ 1 =
      ((y₂ - y₁) * (x₁ * (x₂ - x₁) ^ 2 - ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2))
        - y₁ * (x₂ - x₁) ^ 3) * F2 A B x₁ y₁ 1 x₂ y₂ 1 := by
  unfold F1 F2
  linear_combination
    (-A ^ 2 * x₁ ^ 2 - 2 * A ^ 2 * x₁ * x₂ - 4 * A * B * x₁ - 2 * A * B * x₂
      - 6 * A * x₁ ^ 2 * x₂ ^ 2 - 4 * A * x₁ * x₂ ^ 3 - A * x₁ * y₁ ^ 2 + 5 * A * x₁ * y₂ ^ 2
      + 4 * A * x₂ ^ 4 - 2 * A * x₂ * y₁ ^ 2 + 5 * A * x₂ * y₁ * y₂ - 3 * A * x₂ * y₂ ^ 2
      - 3 * B ^ 2 - 12 * B * x₁ * x₂ ^ 2 + 6 * B * x₂ ^ 3 - 3 * B * y₁ ^ 2 + 5 * B * y₁ * y₂
      + 2 * B * y₂ ^ 2 - 9 * x₁ ^ 2 * x₂ ^ 4 - 3 * x₁ ^ 2 * x₂ * y₁ * y₂
      + 15 * x₁ ^ 2 * x₂ * y₂ ^ 2 + 6 * x₁ * x₂ ^ 5 - 3 * x₁ * x₂ ^ 2 * y₁ ^ 2
      + 6 * x₁ * x₂ ^ 2 * y₁ * y₂ - 15 * x₁ * x₂ ^ 2 * y₂ ^ 2 + 2 * x₂ ^ 3 * y₁ * y₂
      + 2 * x₂ ^ 3 * y₂ ^ 2 - y₁ ^ 3 * y₂ + 2 * y₁ ^ 2 * y₂ ^ 2 - 2 * y₂ ^ 4) * h₁
    + (5 * A ^ 2 * x₁ ^ 2 - 3 * A ^ 2 * x₁ * x₂ + A ^ 2 * x₂ ^ 2 + 7 * A * B * x₁ - A * B * x₂
      + A * x₁ ^ 4 + 14 * A * x₁ ^ 3 * x₂ - 9 * A * x₁ ^ 2 * x₂ ^ 2 - 5 * A * x₁ * y₁ * y₂
      + A * x₂ * y₂ ^ 2 + 3 * B ^ 2 - 6 * B * x₁ ^ 3 + 27 * B * x₁ ^ 2 * x₂
      - 15 * B * x₁ * x₂ ^ 2 - 5 * B * y₁ * y₂ + B * y₂ ^ 2 + 9 * x₁ ^ 5 * x₂
      - 6 * x₁ ^ 4 * x₂ ^ 2 - 2 * x₁ ^ 3 * y₁ * y₂ - 2 * x₁ ^ 3 * y₂ ^ 2
      - 6 * x₁ ^ 2 * x₂ * y₁ * y₂ + 3 * x₁ ^ 2 * x₂ * y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 * y₁ * y₂
      + y₁ * y₂ ^ 3) * h₂

end Polynomials

section FieldIdentities

variable {K : Type*} [Field K]

/-- On a short Weierstrass curve over a field, `F₀/F₂` matches the chord addition x-coordinate. -/
theorem F0_div_F2_eq_affine_add (A B x₁ y₁ x₂ y₂ : K)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (h₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B)
    (hx : x₁ ≠ x₂) (hF2 : F2 A B x₁ y₁ 1 x₂ y₂ 1 ≠ 0) :
    let lam := (y₂ - y₁) / (x₂ - x₁)
    F0 A B x₁ y₁ 1 x₂ y₂ 1 / F2 A B x₁ y₁ 1 x₂ y₂ 1 = lam ^ 2 - x₁ - x₂ := by
  intro lam
  have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  rw [div_eq_iff hF2]
  have hmul := F0_eq_affine_add_mul_F2 A B x₁ y₁ x₂ y₂ h₁ h₂
  have hsq : (x₂ - x₁) ^ 2 ≠ 0 := pow_ne_zero 2 hsub
  apply mul_left_cancel₀ hsq
  calc
    (x₂ - x₁) ^ 2 * F0 A B x₁ y₁ 1 x₂ y₂ 1
      = ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2) * F2 A B x₁ y₁ 1 x₂ y₂ 1 := hmul
    _ = (x₂ - x₁) ^ 2 * (lam ^ 2 - x₁ - x₂) * F2 A B x₁ y₁ 1 x₂ y₂ 1 := by
      dsimp [lam]; field_simp; ring
    _ = (x₂ - x₁) ^ 2 * ((lam ^ 2 - x₁ - x₂) * F2 A B x₁ y₁ 1 x₂ y₂ 1) := by ring

/-- On a short Weierstrass curve over a field, `F₁/F₂` matches the chord addition y-coordinate. -/
theorem F1_div_F2_eq_affine_add (A B x₁ y₁ x₂ y₂ : K)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (h₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B)
    (hx : x₁ ≠ x₂) (hF2 : F2 A B x₁ y₁ 1 x₂ y₂ 1 ≠ 0) :
    let lam := (y₂ - y₁) / (x₂ - x₁)
    let x₃ := lam ^ 2 - x₁ - x₂
    F1 A B x₁ y₁ 1 x₂ y₂ 1 / F2 A B x₁ y₁ 1 x₂ y₂ 1 = lam * (x₁ - x₃) - y₁ := by
  intro lam x₃
  have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  rw [div_eq_iff hF2]
  have hmul := F1_eq_affine_add_mul_F2 A B x₁ y₁ x₂ y₂ h₁ h₂
  have hcube : (x₂ - x₁) ^ 3 ≠ 0 := pow_ne_zero 3 hsub
  apply mul_left_cancel₀ hcube
  calc
    (x₂ - x₁) ^ 3 * F1 A B x₁ y₁ 1 x₂ y₂ 1
      = ((y₂ - y₁) * (x₁ * (x₂ - x₁) ^ 2 - ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2))
          - y₁ * (x₂ - x₁) ^ 3) * F2 A B x₁ y₁ 1 x₂ y₂ 1 := hmul
    _ = (x₂ - x₁) ^ 3 * (lam * (x₁ - x₃) - y₁) * F2 A B x₁ y₁ 1 x₂ y₂ 1 := by
      dsimp [lam, x₃]; field_simp; ring
    _ = (x₂ - x₁) ^ 3 * ((lam * (x₁ - x₃) - y₁) * F2 A B x₁ y₁ 1 x₂ y₂ 1) := by ring

end FieldIdentities

section PowerSeries

variable {R : Type*} [CommRing R]

/-- Constant term of `F₀(Q, R(z))` when `R(z) = (z, -1, w(z))` with `w(0) = 0`. -/
theorem coeff_zero_F0_formal (A B X₁ Y₁ Z₁ : R) (w : PowerSeries R) (hw : PowerSeries.constantCoeff w = 0) :
    PowerSeries.constantCoeff
      (F0 (PowerSeries.C A) (PowerSeries.C B)
        (PowerSeries.C X₁) (PowerSeries.C Y₁) (PowerSeries.C Z₁)
        PowerSeries.X (-1) w) = Y₁ * X₁ := by
  unfold F0
  simp [map_sub, map_add, map_mul, map_neg, map_pow, hw]
  ring

/-- Constant term of `F₁(Q, R(z))` when `R(z) = (z, -1, w(z))` with `w(0) = 0`. -/
theorem coeff_zero_F1_formal (A B X₁ Y₁ Z₁ : R) (w : PowerSeries R) (hw : PowerSeries.constantCoeff w = 0) :
    PowerSeries.constantCoeff
      (F1 (PowerSeries.C A) (PowerSeries.C B)
        (PowerSeries.C X₁) (PowerSeries.C Y₁) (PowerSeries.C Z₁)
        PowerSeries.X (-1) w) = Y₁ * Y₁ := by
  unfold F1
  simp [map_sub, map_add, map_mul, map_neg, map_pow, hw]

/-- Constant term of `F₂(Q, R(z))` when `R(z) = (z, -1, w(z))` with `w(0) = 0`. -/
theorem coeff_zero_F2_formal (A B X₁ Y₁ Z₁ : R) (w : PowerSeries R) (hw : PowerSeries.constantCoeff w = 0) :
    PowerSeries.constantCoeff
      (F2 (PowerSeries.C A) (PowerSeries.C B)
        (PowerSeries.C X₁) (PowerSeries.C Y₁) (PowerSeries.C Z₁)
        PowerSeries.X (-1) w) = Y₁ * Z₁ := by
  unfold F2
  simp [map_add, map_mul, map_neg, hw]
  ring

end PowerSeries

end EllipticLog.BosmaLenstra
