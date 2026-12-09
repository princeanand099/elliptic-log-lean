import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import EllipticLog.WeierstrassSigma
import Mathlib.Tactic

/-!
# Period / Torsion Base-Case Geometry Core (Section 7)

When `P ∈ E(F)_tors` has order `N ≥ 1`, `ω = N * u` is a nonzero real period (`ω ∈ L.lattice`).
This module proves:
1. `exists_non_two_torsion_basepoint`: for EVERY `A, B : ℤ`, there exists `x₀ ∈ {0, 1, 2, 3}`
   such that `x₀³ + A x₀ + B ≠ 0`, yielding a fixed non-2-torsion basepoint `Q₀ = (x₀, y₀)`
   with `y₀² = x₀³ + A x₀ + B ≠ 0` and `|x₀| ≤ 3`.
2. `weierstrassP_period_shift`: for every `λ : ℂ` preserving `L.lattice` and every period
   `ω ∈ L.lattice`, `λ * ω ∈ L.lattice`, hence `℘(z₀ + λ ω) = ℘(z₀)` and
   `℘'(z₀ + λ ω) = ℘'(z₀)` (constant basepoint `Q₀`, zero height growth in `Q_λ`!).
3. `sigma_lower_bound_period_shift`: `|σ(z₀ + λ ω)| ≥ c₃ exp(-C₄ K^e)` directly from
   `WeierstrassSigma.sigma_lower_bound`.
-/

namespace EllipticLog.PeriodCaseCore

/-- For ANY integers `A, B : ℤ`, at least one `x₀ ∈ {0, 1, 2, 3}` satisfies `x₀³ + A x₀ + B ≠ 0`. -/
theorem exists_non_two_torsion_basepoint (A B : ℤ) :
    ∃ x₀ : ℤ, 0 ≤ x₀ ∧ x₀ ≤ 3 ∧ x₀ ^ 3 + A * x₀ + B ≠ 0 := by
  by_contra h
  push Not at h
  have h0 := h 0 (by omega) (by omega)
  have h1 := h 1 (by omega) (by omega)
  have h2 := h 2 (by omega) (by omega)
  omega

/-- Period shift invariance: if `ω ∈ L.lattice` and `λ` preserves `L.lattice`, then
    `℘(z₀ + λ ω) = ℘(z₀)` and `℘'(z₀ + λ ω) = ℘'(z₀)`. -/
theorem weierstrassP_period_shift (L : PeriodPair) (z₀ ω lam : ℂ)
    (hω : ω ∈ L.lattice) (hlam : ∀ z ∈ L.lattice, lam * z ∈ L.lattice) :
    L.weierstrassP (z₀ + lam * ω) = L.weierstrassP z₀ ∧
    L.derivWeierstrassP (z₀ + lam * ω) = L.derivWeierstrassP z₀ := by
  have hmem : lam * ω ∈ L.lattice := hlam ω hω
  exact ⟨L.weierstrassP_add_coe z₀ ⟨lam * ω, hmem⟩,
    L.derivWeierstrassP_add_coe z₀ ⟨lam * ω, hmem⟩⟩

/-- Integer-multiple period shift invariance (non-CM case `e = 2`). -/
theorem weierstrassP_int_period_shift (L : PeriodPair) (z₀ ω : ℂ) (n : ℤ)
    (hω : ω ∈ L.lattice) :
    L.weierstrassP (z₀ + (n : ℂ) * ω) = L.weierstrassP z₀ ∧
    L.derivWeierstrassP (z₀ + (n : ℂ) * ω) = L.derivWeierstrassP z₀ := by
  have hmem : (n : ℂ) * ω ∈ L.lattice := by
    simpa [zsmul_eq_mul] using L.lattice.smul_mem n hω
  exact ⟨L.weierstrassP_add_coe z₀ ⟨(n : ℂ) * ω, hmem⟩,
    L.derivWeierstrassP_add_coe z₀ ⟨(n : ℂ) * ω, hmem⟩⟩

/-- Lower bound on `‖σ(z₀ + lam * ω)‖` for period shifts directly from
    `WeierstrassSigma.sigma_lower_bound`. -/
theorem sigma_lower_bound_period_shift (L : PeriodPair) (z₀ : ℂ) (hz₀ : z₀ ∉ L.lattice)
    (C₀ : ℝ) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (e : ℕ) (K : ℝ), 1 ≤ K →
        ∀ (ω lam : ℂ), ω ∈ L.lattice → (∀ z ∈ L.lattice, lam * z ∈ L.lattice) →
          ‖z₀ + lam * ω‖ ≤ C₀ * K ^ ((e : ℝ) / 2) →
          c₃ * Real.exp (-(C₄ * K ^ e)) ≤ ‖WeierstrassSigma.sigma L (z₀ + lam * ω)‖ := by
  set C₁ : ℝ := max 1 ‖L.weierstrassP z₀‖
  obtain ⟨c₃, hc₃, C₄, hC₄, hbound⟩ := WeierstrassSigma.sigma_lower_bound L C₀ C₁ 1
  refine ⟨c₃, hc₃, C₄, hC₄, fun e K hK ω lam hω hlam hnorm => ?_⟩
  have hmem : lam * ω ∈ L.lattice := hlam ω hω
  have hz_not : z₀ + lam * ω ∉ L.lattice := by
    intro h
    have hsub : (z₀ + lam * ω) - lam * ω ∈ L.lattice := L.lattice.sub_mem h hmem
    simp at hsub
    exact hz₀ hsub
  have hP_eq : L.weierstrassP (z₀ + lam * ω) = L.weierstrassP z₀ :=
    (weierstrassP_period_shift L z₀ ω lam hω hlam).1
  have hP_le : ‖L.weierstrassP (z₀ + lam * ω)‖ ≤ C₁ * Real.exp (1 * K ^ e) := by
    rw [hP_eq]
    have h1 : ‖L.weierstrassP z₀‖ ≤ C₁ := le_max_right 1 _
    have hexp : 1 ≤ Real.exp (1 * K ^ e) := Real.one_le_exp (by positivity)
    have hC1_nn : 0 ≤ C₁ := le_trans zero_le_one (le_max_left 1 _)
    nlinarith
  exact hbound (z₀ + lam * ω) K e hK hz_not hP_le hnorm

end EllipticLog.PeriodCaseCore
