import ChallengeDefs
import EllipticLog.ReductionToShortWeierstrass
import EllipticLog.WeierstrassPeriodScaling
import EllipticLog.PeriodReduction
import EllipticLog.GridDataAssembly

/-!
# Short Weierstrass Reduction to `EllipticGridPackage` (Section 2.1)

Bridges the public hypotheses of `ChallengeDefs` (`IsEllipticLog`, `HasCMBy`, `pointToComplex`,
`RationalInvariantDifferential`) directly to `GridDataAssembly.EllipticGridPackage` for both
the CM (`e = 1`) and general (`e = 2`) regimes, with zero extra hypotheses:
1. `gridPackage_of_thm_cm_hypotheses`
2. `gridPackage_of_thm_general_hypotheses`
-/

namespace EllipticLog.ShortWeierstrassReduction

/-- Scaling a `PeriodPair` by a nonzero complex number preserves any complex multiplier `α`
    that maps `L.lattice` into itself. -/
private lemma scalePeriodPair_preserves_mul (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) {α : ℂ}
    (hαL : ∀ z ∈ L.lattice, α * z ∈ L.lattice) :
    ∀ z ∈ (WeierstrassPeriodScaling.scalePeriodPair L c hc).lattice,
      α * z ∈ (WeierstrassPeriodScaling.scalePeriodPair L c hc).lattice := by
  intro z hz
  rw [WeierstrassPeriodScaling.mem_scalePeriodPair_lattice] at hz ⊢
  have heq : c⁻¹ * (α * z) = α * (c⁻¹ * z) := by ring
  rw [heq]
  exact hαL (c⁻¹ * z) hz

/-- **CM Reduction (`e = 1`):** From the public hypotheses of the CM theorem
    (`E / ℚ` elliptic, `HasCMBy E F`, `ω`, `P ∈ E(F)`, `u ∈ ℝ \ {0}`, `IsEllipticLog E ω u P`),
    produces an integral short Weierstrass model `(A, B, L)` and nonzero `c : ℚ` carrying
    an `EllipticGridPackage A B L (c * u) 1`. -/
theorem gridPackage_of_thm_cm_hypotheses
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (F : Subfield ℂ) (hCM : HasCMBy E F)
    (ω : RationalInvariantDifferential)
    (P : (E.baseChange F).toAffine.Point)
    (u : ℝ) (hu : u ≠ 0)
    (hlog : IsEllipticLog E ω (u : ℂ) (pointToComplex F.subtype P)) :
    ∃ (A B : ℤ) (L : PeriodPair) (c : ℚ),
      c ≠ 0 ∧ Nonempty (GridDataAssembly.EllipticGridPackage A B L ((c : ℝ) * u) 1) := by
  obtain ⟨L₀, hL₀, hexp⟩ := hlog
  obtain ⟨hF, hα_ex⟩ := hCM
  obtain ⟨α, hαF, hαim, hαL₀⟩ := hα_ex L₀ hL₀
  obtain ⟨d, hd, A, B, _hdisc, hg₂, hg₃⟩ :=
    WeierstrassPeriodScaling.exists_short_weierstrass_periodPair E L₀ hL₀
  have hd_ne_nat : d ≠ 0 := by omega
  have hd_ne_q : (d : ℚ) ≠ 0 := by exact_mod_cast hd_ne_nat
  have hd_ne_c : (d : ℂ) ≠ 0 := by exact_mod_cast hd_ne_nat
  let dc : ℂ := ((d : ℂ))⁻¹
  have hdc : dc ≠ 0 := inv_ne_zero hd_ne_c
  let L : PeriodPair := WeierstrassPeriodScaling.scalePeriodPair L₀ dc hdc
  have hαL : ∀ z ∈ L.lattice, α * z ∈ L.lattice :=
    scalePeriodPair_preserves_mul L₀ hdc hαL₀
  let c₀ : ℚ := (d : ℚ)⁻¹ * ((ω.scale : ℚ))⁻¹
  have hc₀ : c₀ ≠ 0 := mul_ne_zero (inv_ne_zero hd_ne_q) (inv_ne_zero ω.scale.ne_zero)
  let u' : ℝ := (c₀ : ℝ) * u
  let z₀ : ℂ := ((ω.scale : ℚ) : ℂ)⁻¹ * (u : ℂ)
  have hu'_eq : (u' : ℂ) = dc * z₀ := by
    dsimp [u', c₀, dc, z₀]
    push_cast
    ring
  rcases PeriodReduction.torsion_or_non_torsion L u' with ⟨N, hN, hNu'⟩ | hnontors
  · -- Period / torsion branch
    have hN_ne_q : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    let c : ℚ := (N : ℚ) * c₀
    have hc : c ≠ 0 := mul_ne_zero hN_ne_q hc₀
    have hcu_ne : (c : ℝ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hc) hu
    have hcu_eq : (((c : ℝ) * u : ℝ) : ℂ) = (N : ℂ) * (u' : ℂ) := by
      dsimp [c, u']
      push_cast
      ring
    have hcu_lat : (((c : ℝ) * u : ℝ) : ℂ) ∈ L.lattice := by
      rw [hcu_eq]
      exact hNu'
    obtain ⟨pkg, _⟩ :=
      GridDataAssembly.gridPackage_CM_period A B L hg₂ hg₃ F hF α hαF hαim hαL
        ((c : ℝ) * u) hcu_ne hcu_lat
    exact ⟨A, B, L, c, hc, ⟨pkg⟩⟩
  · -- Non-torsion branch
    have hu'_not : (u' : ℂ) ∉ L.lattice := by
      simpa using hnontors 1 one_ne_zero
    have hz₀_not : z₀ ∉ L₀.lattice := by
      intro hz₀_mem
      apply hu'_not
      rw [WeierstrassPeriodScaling.mem_scalePeriodPair_lattice, hu'_eq]
      simpa [hdc] using hz₀_mem
    cases P with
    | zero =>
      dsimp [pointToComplex, ExpEq] at hexp
      exact False.elim (hz₀_not hexp)
    | some x y hns =>
      dsimp [pointToComplex, ExpEq] at hexp
      rcases hexp with ⟨_, hx, hy⟩
      have hP_z₀ : L₀.weierstrassP z₀ = (x : ℂ) + (E.b₂ : ℂ) / 12 := by
        change (x : ℂ) = L₀.weierstrassP z₀ - (E.b₂ : ℂ) / 12 at hx
        linear_combination -hx
      have hP'_z₀ : L₀.derivWeierstrassP z₀ / 2 =
          (y : ℂ) + ((E.a₁ : ℂ) * (x : ℂ) + (E.a₃ : ℂ)) / 2 := by
        change (y : ℂ) = (L₀.derivWeierstrassP z₀ - (E.a₁ : ℂ) * (x : ℂ) - (E.a₃ : ℂ)) / 2 at hy
        linear_combination -hy
      let x_P : F := (d : F) ^ 2 * (x + (E.b₂ : F) / ((12 : ℚ) : F))
      let y_P : F := (d : F) ^ 3 * (y + ((E.a₁ : F) * x + (E.a₃ : F)) / ((2 : ℚ) : F))
      have hx_P : (x_P : ℂ) = L.weierstrassP (u' : ℂ) := by
        rw [hu'_eq, WeierstrassPeriodScaling.scalePeriodPair_weierstrassP L₀ hdc z₀, hP_z₀]
        dsimp [x_P, dc]
        push_cast
        rw [inv_pow, inv_inv]
      have hy_P : (y_P : ℂ) = L.derivWeierstrassP (u' : ℂ) / 2 := by
        rw [hu'_eq, WeierstrassPeriodScaling.scalePeriodPair_derivWeierstrassP L₀ hdc z₀]
        rw [mul_div_assoc, hP'_z₀]
        dsimp [y_P, dc]
        push_cast
        rw [inv_pow, inv_inv]
      obtain ⟨pkg, _⟩ :=
        GridDataAssembly.gridPackage_CM_nontors A B L hg₂ hg₃ F hF α hαF hαim hαL
          u' hnontors x_P y_P hx_P hy_P
      exact ⟨A, B, L, c₀, hc₀, ⟨pkg⟩⟩

/-- **General Reduction (`e = 2`):** From the public hypotheses of the general theorem
    (`E / ℚ` elliptic, `ω`, `P ∈ E(ℚ)`, `u ∈ ℝ \ {0}`, `IsEllipticLog E ω u P`),
    produces an integral short Weierstrass model `(A, B, L)` and nonzero `c : ℚ` carrying
    an `EllipticGridPackage A B L (c * u) 2`. -/
theorem gridPackage_of_thm_general_hypotheses
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (ω : RationalInvariantDifferential)
    (P : E.toAffine.Point)
    (u : ℝ) (hu : u ≠ 0)
    (hlog : IsEllipticLog E ω (u : ℂ) (pointToComplex (Rat.castHom ℂ) P)) :
    ∃ (A B : ℤ) (L : PeriodPair) (c : ℚ),
      c ≠ 0 ∧ Nonempty (GridDataAssembly.EllipticGridPackage A B L ((c : ℝ) * u) 2) := by
  obtain ⟨L₀, hL₀, hexp⟩ := hlog
  obtain ⟨d, hd, A, B, _hdisc, hg₂, hg₃⟩ :=
    WeierstrassPeriodScaling.exists_short_weierstrass_periodPair E L₀ hL₀
  have hd_ne_nat : d ≠ 0 := by omega
  have hd_ne_q : (d : ℚ) ≠ 0 := by exact_mod_cast hd_ne_nat
  have hd_ne_c : (d : ℂ) ≠ 0 := by exact_mod_cast hd_ne_nat
  let dc : ℂ := ((d : ℂ))⁻¹
  have hdc : dc ≠ 0 := inv_ne_zero hd_ne_c
  let L : PeriodPair := WeierstrassPeriodScaling.scalePeriodPair L₀ dc hdc
  let c₀ : ℚ := (d : ℚ)⁻¹ * ((ω.scale : ℚ))⁻¹
  have hc₀ : c₀ ≠ 0 := mul_ne_zero (inv_ne_zero hd_ne_q) (inv_ne_zero ω.scale.ne_zero)
  let u' : ℝ := (c₀ : ℝ) * u
  let z₀ : ℂ := ((ω.scale : ℚ) : ℂ)⁻¹ * (u : ℂ)
  have hu'_eq : (u' : ℂ) = dc * z₀ := by
    dsimp [u', c₀, dc, z₀]
    push_cast
    ring
  rcases PeriodReduction.torsion_or_non_torsion L u' with ⟨N, hN, hNu'⟩ | hnontors
  · -- Period / torsion branch
    have hN_ne_q : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    let c : ℚ := (N : ℚ) * c₀
    have hc : c ≠ 0 := mul_ne_zero hN_ne_q hc₀
    have hcu_ne : (c : ℝ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hc) hu
    have hcu_eq : (((c : ℝ) * u : ℝ) : ℂ) = (N : ℂ) * (u' : ℂ) := by
      dsimp [c, u']
      push_cast
      ring
    have hcu_lat : (((c : ℝ) * u : ℝ) : ℂ) ∈ L.lattice := by
      rw [hcu_eq]
      exact hNu'
    obtain ⟨pkg, _⟩ :=
      GridDataAssembly.gridPackage_nonCM_period A B L hg₂ hg₃ ((c : ℝ) * u) hcu_ne hcu_lat
    exact ⟨A, B, L, c, hc, ⟨pkg⟩⟩
  · -- Non-torsion branch
    have hu'_not : (u' : ℂ) ∉ L.lattice := by
      simpa using hnontors 1 one_ne_zero
    have hz₀_not : z₀ ∉ L₀.lattice := by
      intro hz₀_mem
      apply hu'_not
      rw [WeierstrassPeriodScaling.mem_scalePeriodPair_lattice, hu'_eq]
      simpa [hdc] using hz₀_mem
    cases P with
    | zero =>
      dsimp [pointToComplex, ExpEq] at hexp
      exact False.elim (hz₀_not hexp)
    | some x y hns =>
      dsimp [pointToComplex, ExpEq] at hexp
      rcases hexp with ⟨_, hx, hy⟩
      have hP_z₀ : L₀.weierstrassP z₀ = (x : ℂ) + (E.b₂ : ℂ) / 12 := by
        change (x : ℂ) = L₀.weierstrassP z₀ - (E.b₂ : ℂ) / 12 at hx
        linear_combination -hx
      have hP'_z₀ : L₀.derivWeierstrassP z₀ / 2 =
          (y : ℂ) + ((E.a₁ : ℂ) * (x : ℂ) + (E.a₃ : ℂ)) / 2 := by
        change (y : ℂ) = (L₀.derivWeierstrassP z₀ - (E.a₁ : ℂ) * (x : ℂ) - (E.a₃ : ℂ)) / 2 at hy
        linear_combination -hy
      let x_P : ℚ := (d : ℚ) ^ 2 * (x + E.b₂ / 12)
      let y_P : ℚ := (d : ℚ) ^ 3 * (y + (E.a₁ * x + E.a₃) / 2)
      have hx_P : (x_P : ℂ) = L.weierstrassP (u' : ℂ) := by
        rw [hu'_eq, WeierstrassPeriodScaling.scalePeriodPair_weierstrassP L₀ hdc z₀, hP_z₀]
        dsimp [x_P, dc]
        push_cast
        rw [inv_pow, inv_inv]
      have hy_P : (y_P : ℂ) = L.derivWeierstrassP (u' : ℂ) / 2 := by
        rw [hu'_eq, WeierstrassPeriodScaling.scalePeriodPair_derivWeierstrassP L₀ hdc z₀]
        rw [mul_div_assoc, hP'_z₀]
        dsimp [y_P, dc]
        push_cast
        rw [inv_pow, inv_inv]
      obtain ⟨pkg, _⟩ :=
        GridDataAssembly.gridPackage_nonCM_nontors A B L hg₂ hg₃ u' hnontors x_P y_P hx_P hy_P
      exact ⟨A, B, L, c₀, hc₀, ⟨pkg⟩⟩

end EllipticLog.ShortWeierstrassReduction
