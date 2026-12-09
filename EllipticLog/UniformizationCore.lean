import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import ChallengeDefs
import Mathlib.Tactic

/-!
# Complex Uniformization on Short and General Weierstrass Curves (Section 2.1 & 4.2(a))

Connects Mathlib's `PeriodPair.derivWeierstrassP_sq` (`℘'(z)² = 4 ℘(z)³ - g₂ ℘(z) - g₃`)
directly to our `IsPeriodLattice` and `ExpEq` definitions in `ChallengeDefs.lean`:
1. On any Weierstrass curve `E / ℚ` with period lattice `L` (`g₂ = c₄/12`, `g₃ = c₆/216`),
   for every `z ∉ L.lattice`, the image `(x(z), y(z))` of `ExpEq` satisfies the exact
   Weierstrass equation `y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆`.
2. In particular, for a short Weierstrass curve `y² = x³ + A x + B` (`g₂ = -4 A`, `g₃ = -4 B`),
   `(℘'(z) / 2)² = ℘(z)³ + A ℘(z) + B`.
-/

namespace EllipticLog.UniformizationCore

/-- Short Weierstrass specialization of Mathlib's `PeriodPair.derivWeierstrassP_sq`:
    if `L.g₂ = -4 * A` and `L.g₃ = -4 * B`, then `(℘'(z)/2)² = ℘(z)³ + A ℘(z) + B`
    for all `z ∉ L.lattice`. -/
theorem short_weierstrass_eq_of_weierstrassP (L : PeriodPair) (A B : ℂ)
    (hg₂ : L.g₂ = -4 * A) (hg₃ : L.g₃ = -4 * B)
    (z : ℂ) (hz : z ∉ L.lattice) :
    (L.derivWeierstrassP z / 2) ^ 2 =
      (L.weierstrassP z) ^ 3 + A * L.weierstrassP z + B := by
  have hsq := L.derivWeierstrassP_sq z hz
  rw [hg₂, hg₃] at hsq
  linear_combination hsq / 4

/-- General Weierstrass curve equation from `IsPeriodLattice E L`:
    for any `E : WeierstrassCurve ℚ` and `L : PeriodPair` with `L.g₂ = c₄/12`, `L.g₃ = c₆/216`,
    and any `z ∉ L.lattice`, setting `x = ℘(z) - b₂/12` and `y = (℘'(z) - a₁ x - a₃)/2`
    satisfies `y² + a₁ x y + a₃ y = x³ + a₂ x² + a₄ x + a₆`. -/
theorem general_weierstrass_eq_of_isPeriodLattice (E : WeierstrassCurve ℚ) (L : PeriodPair)
    (hL : IsPeriodLattice E L) (z : ℂ) (hz : z ∉ L.lattice) :
    let x : ℂ := L.weierstrassP z - (E.b₂ : ℂ) / 12
    let y : ℂ := (L.derivWeierstrassP z - (E.a₁ : ℂ) * x - (E.a₃ : ℂ)) / 2
    y ^ 2 + (E.a₁ : ℂ) * x * y + (E.a₃ : ℂ) * y =
      x ^ 3 + (E.a₂ : ℂ) * x ^ 2 + (E.a₄ : ℂ) * x + (E.a₆ : ℂ) := by
  intro x y
  have hsq := L.derivWeierstrassP_sq z hz
  rcases hL with ⟨hg₂, hg₃⟩
  rw [hg₂, hg₃] at hsq
  have hb₂ : (E.b₂ : ℂ) = (E.a₁ : ℂ) ^ 2 + 4 * (E.a₂ : ℂ) := by
    exact_mod_cast (rfl : E.b₂ = E.a₁ ^ 2 + 4 * E.a₂)
  have hb₄ : (E.b₄ : ℂ) = 2 * (E.a₄ : ℂ) + (E.a₁ : ℂ) * (E.a₃ : ℂ) := by
    exact_mod_cast (rfl : E.b₄ = 2 * E.a₄ + E.a₁ * E.a₃)
  have hb₆ : (E.b₆ : ℂ) = (E.a₃ : ℂ) ^ 2 + 4 * (E.a₆ : ℂ) := by
    exact_mod_cast (rfl : E.b₆ = E.a₃ ^ 2 + 4 * E.a₆)
  have hc₄ : (E.c₄ : ℂ) = (E.b₂ : ℂ) ^ 2 - 24 * (E.b₄ : ℂ) := by
    exact_mod_cast (rfl : E.c₄ = E.b₂ ^ 2 - 24 * E.b₄)
  have hc₆ : (E.c₆ : ℂ) = -((E.b₂ : ℂ) ^ 3) + 36 * (E.b₂ : ℂ) * (E.b₄ : ℂ) - 216 * (E.b₆ : ℂ) := by
    exact_mod_cast (rfl : E.c₆ = -E.b₂ ^ 3 + 36 * E.b₂ * E.b₄ - 216 * E.b₆)
  dsimp only [y, x]
  rw [hc₄, hc₆, hb₄, hb₆] at hsq
  rw [hb₂] at hsq ⊢
  linear_combination hsq / 4

end EllipticLog.UniformizationCore
