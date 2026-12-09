import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import EllipticLog.ReductionToShortWeierstrass
import Mathlib.Tactic

/-!
# PeriodPair Scaling and Reduction to Integral Short Weierstrass Lattices (Section 2.1)

For any `L : PeriodPair` and nonzero `c : ℂ`, defines the scaled period pair `scalePeriodPair L c`
with periods `c * L.ω₁, c * L.ω₂` and proves:
- `(scalePeriodPair L c).lattice = c • L.lattice` (`x ∈ (scalePeriodPair L c).lattice ↔ c⁻¹ * x ∈ L.lattice`),
- `(scalePeriodPair L c).G n = c ^ (-n) * L.G n`,
- `(scalePeriodPair L c).g₂ = c ^ (-4) * L.g₂` and `(scalePeriodPair L c).g₃ = c ^ (-6) * L.g₃`,
- `(scalePeriodPair L c).weierstrassP (c * z) = c ^ (-2) * L.weierstrassP z`,
- `(scalePeriodPair L c).derivWeierstrassP (c * z) = c ^ (-3) * L.derivWeierstrassP z`,
- Full Section 2.1 reduction: any `(E, ω, L, P, u)` with `IsPeriodLattice E L` and `ExpEq E ω L u P`
  scales to an integral short Weierstrass lattice `L'` with `L'.g₂ = -4 * A`, `L'.g₃ = -4 * B`
  (`A, B ∈ ℤ`, `4 A³ + 27 B² ≠ 0`)!
-/

namespace EllipticLog.WeierstrassPeriodScaling

/-- Scaling a `PeriodPair` by a nonzero complex number `c : ℂ`. -/
noncomputable def scalePeriodPair (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) : PeriodPair where
  ω₁ := c * L.ω₁
  ω₂ := c * L.ω₂
  indep := by
    let f : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ c
    have hinj : Function.Injective f := by
      intro x y h
      exact mul_left_cancel₀ hc h
    have heq : ![c * L.ω₁, c * L.ω₂] = f ∘ ![L.ω₁, L.ω₂] := by
      ext i; fin_cases i <;> rfl
    rw [heq]
    exact L.indep.map' f (LinearMap.ker_eq_bot.mpr hinj)

/-- Membership in the scaled lattice. -/
theorem mem_scalePeriodPair_lattice (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (x : ℂ) :
    x ∈ (scalePeriodPair L c hc).lattice ↔ c⁻¹ * x ∈ L.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  simp only [scalePeriodPair]
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    rw [← h]
    field_simp [hc]
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    have h1 := congrArg (c * ·) h
    simp only [mul_add, ← mul_assoc] at h1
    rw [mul_inv_cancel₀ hc, one_mul] at h1
    linear_combination h1

/-- Equivalence between `L.lattice` and `(scalePeriodPair L c hc).lattice` via `ω ↦ c * ω`. -/
noncomputable def scaleLatticeEquiv (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    L.lattice ≃ (scalePeriodPair L c hc).lattice where
  toFun ω := ⟨c * ω.1, (mem_scalePeriodPair_lattice L hc _).mpr (by simp [hc, ω.2])⟩
  invFun ω := ⟨c⁻¹ * ω.1, (mem_scalePeriodPair_lattice L hc _).mp ω.2⟩
  left_inv ω := Subtype.ext (by simp [hc])
  right_inv ω := Subtype.ext (by simp [hc])

/-- Scaling of Eisenstein series `G n`. -/
theorem scalePeriodPair_G (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (scalePeriodPair L c hc).G n = (c ^ n)⁻¹ * L.G n := by
  unfold PeriodPair.G
  rw [← (scaleLatticeEquiv L hc).tsum_eq]
  rw [← tsum_mul_left]
  congr 1
  ext ω
  simp only [scaleLatticeEquiv, Equiv.coe_fn_mk, mul_pow, mul_inv]

/-- Scaling of `g₂`: `(scalePeriodPair L c hc).g₂ = (c ^ 4)⁻¹ * L.g₂`. -/
theorem scalePeriodPair_g₂ (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    (scalePeriodPair L c hc).g₂ = (c ^ 4)⁻¹ * L.g₂ := by
  unfold PeriodPair.g₂
  rw [scalePeriodPair_G]
  ring

/-- Scaling of `g₃`: `(scalePeriodPair L c hc).g₃ = (c ^ 6)⁻¹ * L.g₃`. -/
theorem scalePeriodPair_g₃ (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    (scalePeriodPair L c hc).g₃ = (c ^ 6)⁻¹ * L.g₃ := by
  unfold PeriodPair.g₃
  rw [scalePeriodPair_G]
  ring

/-- Scaling of `weierstrassP`: `℘_{cL}(c z) = (c ^ 2)⁻¹ * ℘_L(z)`. -/
theorem scalePeriodPair_weierstrassP (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (scalePeriodPair L c hc).weierstrassP (c * z) = (c ^ 2)⁻¹ * L.weierstrassP z := by
  unfold PeriodPair.weierstrassP
  rw [← (scaleLatticeEquiv L hc).tsum_eq]
  rw [← tsum_mul_left]
  congr 1
  ext ω
  simp only [scaleLatticeEquiv, Equiv.coe_fn_mk]
  have hsub : c * z - c * (ω : ℂ) = c * (z - (ω : ℂ)) := by ring
  rw [hsub, mul_pow, mul_pow]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2]

/-- Scaling of `derivWeierstrassP`: `℘'_{cL}(c z) = (c ^ 3)⁻¹ * ℘'_L(z)`. -/
theorem scalePeriodPair_derivWeierstrassP (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (scalePeriodPair L c hc).derivWeierstrassP (c * z) = (c ^ 3)⁻¹ * L.derivWeierstrassP z := by
  unfold PeriodPair.derivWeierstrassP
  rw [← (scaleLatticeEquiv L hc).tsum_eq]
  rw [mul_neg, ← tsum_mul_left]
  congr 1
  congr 1
  ext ω
  simp only [scaleLatticeEquiv, Equiv.coe_fn_mk]
  have hsub : c * z - c * (ω : ℂ) = c * (z - (ω : ℂ)) := by ring
  rw [hsub, mul_pow]
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  field_simp [hc3]

/-- Full Section 2.1 lattice reduction: any `E : WeierstrassCurve ℚ` (`[E.IsElliptic]`) and
    `L : PeriodPair` with `IsPeriodLattice E L` scales by `d⁻¹` (`d : ℕ`, `1 ≤ d`) to an
    integral short Weierstrass lattice `L'` with `L'.g₂ = -4 * A`, `L'.g₃ = -4 * B`
    (`A, B ∈ ℤ`, `4 A³ + 27 B² ≠ 0`). -/
theorem exists_short_weierstrass_periodPair (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (L : PeriodPair) (hL : IsPeriodLattice E L) :
    ∃ (d : ℕ) (hd : 1 ≤ d) (A B : ℤ),
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      let c : ℂ := ((d : ℂ))⁻¹
      have hc : c ≠ 0 := inv_ne_zero (by exact_mod_cast (by omega : d ≠ 0))
      (scalePeriodPair L c hc).g₂ = -4 * (A : ℂ) ∧
      (scalePeriodPair L c hc).g₃ = -4 * (B : ℂ) := by
  obtain ⟨d, A, B, hd, hdisc, hA, hB⟩ :=
    ReductionToShortWeierstrass.exists_integral_short_weierstrass_invariants E
  refine ⟨d, hd, A, B, hdisc, ?_, ?_⟩
  · have hc : ((d : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (by omega : d ≠ 0))
    rw [scalePeriodPair_g₂, hL.1, inv_pow, inv_inv]
    exact_mod_cast hA
  · have hc : ((d : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (by omega : d ≠ 0))
    rw [scalePeriodPair_g₃, hL.2, inv_pow, inv_inv]
    exact_mod_cast hB

end EllipticLog.WeierstrassPeriodScaling
