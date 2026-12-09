import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Real.Irrational

/-!
# Public Definitions for Irrationality Exponents of Real Elliptic Logarithms

Public definitions ONLY (corresponding to Section 1 and Section 2.1 of
*Irrationality Exponents of Real Elliptic Logarithms*):
- `approxExponents` and `irrationalityExponent` (`μ(ξ) ∈ [0, ∞]` in `ENNReal`);
- `RationalInvariantDifferential` (nonzero `ℚ`-rational invariant differentials on a
  Weierstrass curve over `ℚ`);
- `IsPeriodLattice`, `ExpEq`, `IsEllipticLog`, and `pointToComplex` (the complex uniformization
  `exp_{E, ω_E} : ℂ / Λ → E(ℂ)` normalized so that `exp_{E, ω_E}^*(ω_E) = dw`);
- `IsImaginaryQuadraticField` and `HasCMBy` (complex multiplication by an order in an
  imaginary quadratic field `F ⊆ ℂ`).
-/

namespace EllipticLog

/-- The set of positive real approximation exponents `ν` such that
`0 < |ξ - p / q| < q ^ (-ν)` holds for infinitely many pairs `(p, q) ∈ ℤ × ℤ_{≥ 1}`. -/
def approxExponents (ξ : ℝ) : Set ℝ :=
  {ν : ℝ | 0 < ν ∧
    Set.Infinite {pq : ℤ × ℕ | 1 ≤ pq.2 ∧
      0 < |ξ - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |ξ - (pq.1 : ℝ) / (pq.2 : ℝ)| < ((pq.2 : ℝ)) ^ (-ν)}}

/-- The irrationality exponent (irrationality measure) `μ(ξ) ∈ [0, ∞]` of a real number `ξ`,
valued in `ENNReal` so that Liouville numbers have `μ(ξ) = ⊤` without real `sSup` junk values. -/
noncomputable def irrationalityExponent (ξ : ℝ) : ENNReal :=
  sSup (ENNReal.ofReal '' approxExponents ξ)

/-- A nonzero `ℚ`-rational invariant differential `ω_E = scale · dx / (2y + a₁x + a₃)` on a
nonsingular Weierstrass curve `E` over `ℚ`, parameterized by its nonzero rational multiple
`scale ∈ ℚˣ` of the canonical invariant differential `dx / (2y + a₁x + a₃)`. -/
structure RationalInvariantDifferential where
  scale : ℚˣ

/-- `L` is a period lattice of `E / ℚ` with respect to the canonical invariant differential
`dx / (2y + a₁x + a₃)`, i.e. its Weierstrass invariants satisfy `g₂(L) = c₄(E) / 12` and
`g₃(L) = c₆(E) / 216`. -/
def IsPeriodLattice (E : WeierstrassCurve ℚ) (L : PeriodPair) : Prop :=
  L.g₂ = (E.c₄ : ℂ) / 12 ∧ L.g₃ = (E.c₆ : ℂ) / 216

/-- Converts a nonsingular affine point `P ∈ W(K)` (with respect to a field embedding
`ι : K →+* ℂ`) into its complex affine coordinates `Option (ℂ × ℂ)`: `none` for the identity
point `O` and `some (ι x, ι y)` for an affine point `(x, y)`. -/
def pointToComplex {K : Type*} [Field K] {W : WeierstrassCurve K}
    (ι : K →+* ℂ) (P : W.toAffine.Point) : Option (ℂ × ℂ) :=
  match P with
  | .zero => none
  | .some x y _ => some (ι x, ι y)

/-- The complex exponential relation `exp_{E, ω_E}(w) = P` for a fixed period lattice `L` of `E`,
normalized so that `exp_{E, ω_E}^*(ω_E) = dw`. Setting `z = (ω.scale)⁻¹ * w`, lattice points map
to `none` (`O`), and non-lattice points map to `some (x, y)` where
`x = ℘_L(z) - b₂(E)/12` and `y = (℘'_L(z) - a₁(E) x - a₃(E))/2`. -/
def ExpEq (E : WeierstrassCurve ℚ) (ω : RationalInvariantDifferential) (L : PeriodPair)
    (w : ℂ) (P : Option (ℂ × ℂ)) : Prop :=
  let z : ℂ := ((ω.scale : ℚ) : ℂ)⁻¹ * w
  match P with
  | none => z ∈ L.lattice
  | some (x, y) =>
      z ∉ L.lattice ∧
      x = L.weierstrassP z - (E.b₂ : ℂ) / 12 ∧
      y = (L.derivWeierstrassP z - (E.a₁ : ℂ) * x - (E.a₃ : ℂ)) / 2

/-- `w ∈ ℂ` is an elliptic logarithm of `P` with respect to `(E, ω_E)`, i.e. `exp_{E, ω_E}(w) = P`
for some period lattice `L` of `E`. -/
def IsEllipticLog (E : WeierstrassCurve ℚ) (ω : RationalInvariantDifferential)
    (w : ℂ) (P : Option (ℂ × ℂ)) : Prop :=
  ∃ L : PeriodPair, IsPeriodLattice E L ∧ ExpEq E ω L w P

/-- A subfield `F ⊆ ℂ` is an imaginary quadratic field if `[F : ℚ] = 2` and `F ⊄ ℝ`. -/
def IsImaginaryQuadraticField (F : Subfield ℂ) : Prop :=
  Module.finrank ℚ F = 2 ∧ ∃ α : ℂ, α ∈ F ∧ α.im ≠ 0

/-- The elliptic curve `E / ℚ` has complex multiplication by an order in the imaginary quadratic
field `F ⊆ ℂ`: `F` is an imaginary quadratic field, and for every period lattice `L` of `E`,
there exists a non-real element `α ∈ F` preserving `L.lattice`. -/
def HasCMBy (E : WeierstrassCurve ℚ) (F : Subfield ℂ) : Prop :=
  IsImaginaryQuadraticField F ∧
  ∀ L : PeriodPair, IsPeriodLattice E L →
    ∃ α : ℂ, α ∈ F ∧ α.im ≠ 0 ∧ ∀ z ∈ L.lattice, α * z ∈ L.lattice

end EllipticLog
