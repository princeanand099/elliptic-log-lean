import ChallengeDefs

/-!
# Main Theorems for Irrationality Exponents of Real Elliptic Logarithms

Locked formal statements of ONLY the two main theorems (Theorem 1.1 and Theorem 1.2) from
*Irrationality Exponents of Real Elliptic Logarithms*, strictly on top of Mathlib with zero
extra hypotheses and zero external axioms.
-/

namespace EllipticLog

/-- **Theorem 1.1 (`thm:cm`).** Let `E` be a nonsingular elliptic curve defined over `ℚ` with
complex multiplication by an order in an imaginary quadratic field `F`, let `ω_E` be a nonzero
`ℚ`-rational invariant differential on `E`, and let `P ∈ E(F)` be an `F`-rational point. Let
`u ∈ ℝ \ {0}` satisfy `exp_{E, ω_E}(u) = P`. Then for every real `ν > 2` there exists a constant
`Q ≥ 1` such that `|u - p / q| > q ^ (-ν)` for all integers `p, q` with `q ≥ Q`. In particular,
`u` is irrational and `μ(u) = 2`. -/
theorem thm_cm
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (F : Subfield ℂ) (hCM : HasCMBy E F)
    (ω : RationalInvariantDifferential)
    (P : (E.baseChange F).toAffine.Point)
    (u : ℝ) (hu : u ≠ 0)
    (hlog : IsEllipticLog E ω (u : ℂ) (pointToComplex F.subtype P)) :
    (∀ ν : ℝ, 2 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    irrationalityExponent u = 2 := by
  sorry

/-- **Theorem 1.2 (`thm:general`).** Let `E` be a nonsingular elliptic curve defined over `ℚ`,
let `ω_E` be a nonzero `ℚ`-rational invariant differential on `E`, and let `P ∈ E(ℚ)` be a
rational point. Let `u ∈ ℝ \ {0}` satisfy `exp_{E, ω_E}(u) = P`. Then for every real `ν > 3`
there exists a constant `Q ≥ 1` such that `|u - p / q| > q ^ (-ν)` for all integers `p, q` with
`q ≥ Q`. In particular, `u` is irrational and `2 ≤ μ(u) ≤ 3`. -/
theorem thm_general
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (ω : RationalInvariantDifferential)
    (P : E.toAffine.Point)
    (u : ℝ) (hu : u ≠ 0)
    (hlog : IsEllipticLog E ω (u : ℂ) (pointToComplex (Rat.castHom ℂ) P)) :
    (∀ ν : ℝ, 3 < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) ∧
    Irrational u ∧
    2 ≤ irrationalityExponent u ∧ irrationalityExponent u ≤ 3 := by
  sorry

end EllipticLog
