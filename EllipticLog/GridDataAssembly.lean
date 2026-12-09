import EllipticLog.WeierstrassSigma
import EllipticLog.FormalGroupAnalytic
import EllipticLog.PointGridCore
import EllipticLog.HeightQuadCore
import EllipticLog.CMArithmeticCore
import EllipticLog.CMRationality
import EllipticLog.PeriodReduction
import EllipticLog.PeriodCaseCore
import EllipticLog.PeriodInterpolationBridge
import Mathlib.Tactic

/-!
# Unified Point Grid, Multiplier, and Analytic Constants Assembly (Section 3 & Section 7)

Assembles the unified `EllipticGridPackage` bundling all verified curve, point, sigma, theta,
multiplier, formal-group, and Step-3 total-exponent constants together with the finite
multiplier grids `Λ_grid` and integral projective representatives `Q_λ = (X_λ, Y_λ, Z_λ)`
across ALL FOUR cases (`e ∈ {1, 2}` × `{non-torsion, period}`):

1. `EllipticGridPackage (A B : ℤ) (L : PeriodPair) (u : ℝ) (e : ℕ)`:
   Unified structure containing:
   - Ground field `F : Subfield ℂ` (`⊥` for `e = 2`, CM imaginary quadratic field for `e = 1`),
   - Positive / lower-bounded constants `C_0, C_1, C_2, c_3, C_4, C_Φ, c_Φ, C_Θ, c_Θ, C_tot, r_E', c_τ`
     and functions `C_ε, R_2 : ℕ → ℝ`,
   - Global Weierstrass theta growth bound (`htheta`), formal-group radius bound (`hr_E'_le`),
     and Step 3 of Section 7 (`hstep3`: `c_Φ K^e + log C_Φ + log C_Θ + c_Θ (R_2 K)^2 ≤ C_tot K^e`
     for all `K ≥ 4`),
   - For every `L_grid ≥ 2` (`K = L_grid^2` if `e = 1`, `K = L_grid` if `e = 2`), a finite
     index set `Λ_grid : Finset ℂ` of cardinality `K` satisfying all integrality, field
     membership, norm, centre, sigma lower, projective coordinate, and multiplier bounds.

2. Existence theorems for all four cases:
   - `gridPackage_nonCM_period` (`e = 2`, `u ∈ L.lattice \ {0}`)
   - `gridPackage_CM_period` (`e = 1`, `u ∈ L.lattice \ {0}` with CM `α ∈ F \ ℝ`)
   - `gridPackage_nonCM_nontors` (`e = 2`, `P ∈ E(ℚ)` of infinite order)
   - `gridPackage_CM_nontors` (`e = 1`, `P ∈ E(F)` of infinite order)
-/

namespace EllipticLog.GridDataAssembly

open Filter Topology
open scoped Classical

noncomputable section

/-! ## Section 1: Weierstrass `℘` / `σ` Identities, Surjectivity, and Group Law -/

/-- `L.weierstrassP z = L.weierstrassPExcept 0 z + 1 / z ^ 2` for all `z`. -/
private lemma weierstrassP_eq_except_zero_add (L : PeriodPair) (z : ℂ) :
    L.weierstrassP z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  have h := L.weierstrassPExcept_add 0 z
  simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero] at h
  exact h.symm

/-- If `f : ℂ → ℂ` is analytic at `0`, then `dslope f 0` is analytic at `0`. -/
private lemma analyticAt_dslope_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  have hdiff : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ f z :=
    hf.eventually_analyticAt.mono fun _ h => h.differentiableAt
  obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_ball.mem_iff.mp hdiff
  have hdiffOn : DifferentiableOn ℂ f (Metric.ball 0 r) :=
    fun z hz => (hr hz).differentiableWithinAt
  have hd : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 r) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))).mpr hdiffOn
  exact hd.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))

/-- Helper: `((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) / 2` is not in `L.lattice` if `a` or `b` is odd. -/
private lemma half_period_notMem_lattice (L : PeriodPair) (a b : ℤ)
    (hodd : ¬ (2 ∣ a ∧ 2 ∣ b)) :
    ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) / 2 ∉ L.lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  have h0 : ((2 * m - a : ℤ) : ℂ) * L.ω₁ + ((2 * n - b : ℤ) : ℂ) * L.ω₂ = 0 := by
    push_cast
    linear_combination 2 * hmn
  have hcomb : (2 * m - a : ℝ) • L.basis 0 + (2 * n - b : ℝ) • L.basis 1 = 0 := by
    simpa [PeriodPair.basis_zero, PeriodPair.basis_one, Complex.real_smul] using h0
  have hzero := (Fintype.linearIndependent_iff.mp L.basis.linearIndependent)
    ![(2 * m - a : ℝ), (2 * n - b : ℝ)] (by simpa [Fin.sum_univ_two] using hcomb)
  have h0' : (2 * m - a : ℤ) = 0 := by
    have hz0 := hzero 0
    simp only [Matrix.cons_val_zero] at hz0
    exact_mod_cast hz0
  have h1' : (2 * n - b : ℤ) = 0 := by
    have hz1 := hzero 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hz1
    exact_mod_cast hz1
  apply hodd
  exact ⟨⟨m, by omega⟩, ⟨n, by omega⟩⟩

/-- `L.weierstrassP` is surjective onto `ℂ` from `ℂ \ L.lattice`. -/
theorem exists_weierstrassP_eq (L : PeriodPair) (x₀ : ℂ) :
    ∃ z₀ : ℂ, z₀ ∉ L.lattice ∧ L.weierstrassP z₀ = x₀ := by
  by_contra h
  push Not at h
  let f : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (L.weierstrassP z - x₀)⁻¹
  have hf_per : ∀ (ω : L.lattice) (z : ℂ), f (z + ω) = f z := by
    intro ω z
    have hiff : z + (ω : ℂ) ∈ L.lattice ↔ z ∈ L.lattice := by
      constructor
      · intro hmem; simpa using L.lattice.sub_mem hmem ω.2
      · intro hmem; exact L.lattice.add_mem hmem ω.2
    by_cases hz : z ∈ L.lattice
    · simp [f, hz, hiff.mpr hz]
    · have hz' : z + (ω : ℂ) ∉ L.lattice := mt hiff.mp hz
      simp [f, hz, hz', L.weierstrassP_add_coe z ω]
  have hf_diff : Differentiable ℂ f := by
    intro z₀
    by_cases hz₀ : z₀ ∈ L.lattice
    · let g : ℂ → ℂ := fun z =>
        (z - z₀) ^ 2 / (1 + (z - z₀) ^ 2 * (L.weierstrassPExcept 0 (z - z₀) - x₀))
      have hg_diff : DifferentiableAt ℂ g z₀ := by
        have hP0 : DifferentiableAt ℂ (fun z => L.weierstrassPExcept 0 (z - z₀)) z₀ := by
          have ha : DifferentiableAt ℂ (L.weierstrassPExcept 0) (z₀ - z₀) := by
            simpa using (L.analyticAt_weierstrassPExcept 0).differentiableAt
          have hsub : DifferentiableAt ℂ (fun z : ℂ => z - z₀) z₀ :=
            differentiableAt_id.sub (differentiableAt_const z₀)
          exact DifferentiableAt.comp (f := fun z : ℂ => z - z₀) z₀ ha hsub
        have hden_ne : (1 : ℂ) + (z₀ - z₀) ^ 2 * (L.weierstrassPExcept 0 (z₀ - z₀) - x₀) ≠ 0 := by
          simp
        exact ((differentiableAt_id.sub (differentiableAt_const z₀)).pow 2).div
          ((differentiableAt_const (1 : ℂ)).add
            (((differentiableAt_id.sub (differentiableAt_const z₀)).pow 2).mul
              (hP0.sub (differentiableAt_const x₀)))) hden_ne
      have hfg : f =ᶠ[𝓝 z₀] g := by
        have hnhds : ((L.lattice : Set ℂ) \ {z₀})ᶜ ∈ 𝓝 z₀ :=
          L.compl_lattice_sdiff_singleton_mem_nhds z₀
        filter_upwards [hnhds] with z hz
        by_cases hzz : z = z₀
        · subst hzz; simp [f, g, hz₀]
        · have hz_not : z ∉ L.lattice := fun hm => hz ⟨hm, hzz⟩
          have hw_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hzz
          have hP_shift : L.weierstrassP z = L.weierstrassP (z - z₀) := by
            have := L.weierstrassP_add_coe (z - z₀) ⟨z₀, hz₀⟩
            simpa using this
          have hP_eq : L.weierstrassP z = L.weierstrassPExcept 0 (z - z₀) + 1 / (z - z₀) ^ 2 := by
            rw [hP_shift, weierstrassP_eq_except_zero_add]
          have hsub_ne : L.weierstrassP z - x₀ ≠ 0 := sub_ne_zero.mpr (h z hz_not)
          have hden_eq : (z - z₀) ^ 2 * (L.weierstrassP z - x₀) =
              1 + (z - z₀) ^ 2 * (L.weierstrassPExcept 0 (z - z₀) - x₀) := by
            rw [hP_eq]; field_simp [hw_ne]; ring
          have hden_ne : 1 + (z - z₀) ^ 2 * (L.weierstrassPExcept 0 (z - z₀) - x₀) ≠ 0 := by
            rw [← hden_eq]
            exact mul_ne_zero (pow_ne_zero 2 hw_ne) hsub_ne
          simp only [f, hz_not, ↓reduceIte, g]
          rw [eq_div_iff hden_ne, ← hden_eq]
          field_simp [hsub_ne]
      exact hg_diff.congr_of_eventuallyEq hfg
    · have hnhds : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z₀ := L.isClosed_lattice.isOpen_compl.mem_nhds hz₀
      have hfg : f =ᶠ[𝓝 z₀] fun z => (L.weierstrassP z - x₀)⁻¹ := by
        filter_upwards [hnhds] with z hz
        have hz' : z ∉ L.lattice := hz
        simp [f, hz']
      have hd : DifferentiableAt ℂ (fun z => (L.weierstrassP z - x₀)⁻¹) z₀ :=
        ((L.differentiableOn_weierstrassP z₀ hz₀).differentiableAt hnhds |>.sub
          (differentiableAt_const x₀)).inv (sub_ne_zero.mpr (h z₀ hz₀))
      exact hd.congr_of_eventuallyEq hfg
  have hconst := WeierstrassAddition.eq_const_of_doubly_periodic_differentiable L f hf_diff hf_per
  have hf0 : f 0 = 0 := by simp [f, L.lattice.zero_mem]
  have hw1 : L.ω₁ / 2 ∉ L.lattice := by
    have := half_period_notMem_lattice L 1 0 (by omega)
    simpa using this
  have hval : f (L.ω₁ / 2) = 0 := (hconst (L.ω₁ / 2)).trans hf0
  simp only [f, hw1, ↓reduceIte, inv_eq_zero] at hval
  exact h (L.ω₁ / 2) hw1 (sub_eq_zero.mp hval)

/-- Fundamental Weierstrass `℘`–`σ` difference identity:
    `℘(z) - ℘(v) = -(σ(z + v) * σ(z - v)) / (σ(z)² * σ(v)²)` for all `z, v ∉ L.lattice`. -/
theorem weierstrassP_sub_eq_sigma (L : PeriodPair) {z v : ℂ}
    (hz : z ∉ L.lattice) (hv : v ∉ L.lattice) :
    L.weierstrassP z - L.weierstrassP v =
      -(WeierstrassSigma.sigma L (z + v) * WeierstrassSigma.sigma L (z - v)) /
        ((WeierstrassSigma.sigma L z) ^ 2 * (WeierstrassSigma.sigma L v) ^ 2) := by
  obtain ⟨η₁, η₂, hqp⟩ := WeierstrassSigma.sigma_quasi_periodic L
  have hσv_ne : WeierstrassSigma.sigma L v ≠ 0 := by
    rwa [ne_eq, WeierstrassSigma.sigma_zero_iff]
  let q : ℂ → ℂ := dslope (WeierstrassSigma.sigma L) 0
  have hq_an : AnalyticAt ℂ q 0 :=
    analyticAt_dslope_zero ((WeierstrassSigma.differentiable_sigma L).analyticAt 0)
  have hq0 : q 0 = 1 := by
    simp [q, dslope_same, WeierstrassSigma.deriv_sigma_zero]
  have hq_eq : ∀ w : ℂ, w ≠ 0 → q w = WeierstrassSigma.sigma L w / w := by
    intro w hw
    simp [q, dslope_of_ne _ hw, slope_def_field, WeierstrassSigma.sigma_zero]
  let N : ℂ → ℂ := fun w =>
    (1 + w ^ 2 * L.weierstrassPExcept 0 w) * (q w) ^ 2 * (WeierstrassSigma.sigma L v) ^ 2 +
      WeierstrassSigma.sigma L (w + v) * WeierstrassSigma.sigma L (w - v)
  have hN_an : AnalyticAt ℂ N 0 := by
    have h1 : AnalyticAt ℂ (L.weierstrassPExcept 0) 0 := L.analyticAt_weierstrassPExcept 0
    have h2 : AnalyticAt ℂ (fun w => WeierstrassSigma.sigma L (w + v)) 0 :=
      ((WeierstrassSigma.differentiable_sigma L).comp (differentiable_id.add (differentiable_const v))).analyticAt 0
    have h3 : AnalyticAt ℂ (fun w => WeierstrassSigma.sigma L (w - v)) 0 :=
      ((WeierstrassSigma.differentiable_sigma L).comp (differentiable_id.sub (differentiable_const v))).analyticAt 0
    dsimp only [N]
    fun_prop
  have hN0 : N 0 = 0 := by
    simp only [N, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero, one_mul, hq0, one_pow,
      zero_add, zero_sub, WeierstrassSigma.sigma_neg]
    ring
  have hN_even : ∀ w : ℂ, N (-w) = N w := by
    intro w
    have hP0_even : L.weierstrassPExcept 0 (-w) = L.weierstrassPExcept 0 w := by
      by_cases hw : w = 0
      · simp [hw]
      · have h1 := weierstrassP_eq_except_zero_add L w
        have h2 := weierstrassP_eq_except_zero_add L (-w)
        rw [L.weierstrassP_neg] at h2
        have hsq : (-w) ^ 2 = w ^ 2 := by ring
        rw [hsq] at h2
        linear_combination h1 - h2
    have hq_even : q (-w) = q w := by
      by_cases hw : w = 0
      · simp [hw]
      · rw [hq_eq (-w) (neg_ne_zero.mpr hw), hq_eq w hw, WeierstrassSigma.sigma_neg]
        ring
    have hσ_prod : WeierstrassSigma.sigma L (-w + v) * WeierstrassSigma.sigma L (-w - v) =
        WeierstrassSigma.sigma L (w + v) * WeierstrassSigma.sigma L (w - v) := by
      have h1 : -w + v = -(w - v) := by ring
      have h2 : -w - v = -(w + v) := by ring
      rw [h1, h2, WeierstrassSigma.sigma_neg, WeierstrassSigma.sigma_neg]
      ring
    dsimp only [N]
    rw [hP0_even, hq_even, hσ_prod]
    ring
  have hN_deriv0 : deriv N 0 = 0 := by
    have hd : HasDerivAt N (deriv N 0) 0 := hN_an.differentiableAt.hasDerivAt
    have hd_neg : HasDerivAt (fun w => N (-w)) (-deriv N 0) 0 := by
      have h1 : HasDerivAt (fun w : ℂ => N (-w)) (deriv N 0 * (-1)) 0 :=
        (by simpa using hd : HasDerivAt N (deriv N 0) (-(0 : ℂ))).comp (0 : ℂ)
          (hasDerivAt_neg (0 : ℂ))
      convert h1 using 1
      ring
    have heq_fun : (fun w => N (-w)) = N := funext hN_even
    rw [heq_fun] at hd_neg
    have huniq := hd.unique hd_neg
    linear_combination huniq / 2
  let N1 : ℂ → ℂ := dslope N 0
  have hN1_an : AnalyticAt ℂ N1 0 := analyticAt_dslope_zero hN_an
  have hN1_0 : N1 0 = 0 := by simp [N1, dslope_same, hN_deriv0]
  let N2 : ℂ → ℂ := dslope N1 0
  have hN2_an : AnalyticAt ℂ N2 0 := analyticAt_dslope_zero hN1_an
  let φ : ℂ → ℂ := fun w => N2 w / ((q w) ^ 2 * (WeierstrassSigma.sigma L v) ^ 2)
  have hφ_an : AnalyticAt ℂ φ 0 := by
    refine hN2_an.div ((hq_an.pow 2).mul analyticAt_const) ?_
    simp [hq0, hσv_ne]
  let H : ℂ → ℂ := fun w =>
    if w ∈ L.lattice then φ 0 else
      L.weierstrassP w +
        (WeierstrassSigma.sigma L (w + v) * WeierstrassSigma.sigma L (w - v)) /
          ((WeierstrassSigma.sigma L w) ^ 2 * (WeierstrassSigma.sigma L v) ^ 2)
  have hterm_per : ∀ (w : ℂ) (m n : ℤ),
      let ω := (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂
      w ∉ L.lattice →
      (WeierstrassSigma.sigma L (w + ω + v) * WeierstrassSigma.sigma L (w + ω - v)) /
        ((WeierstrassSigma.sigma L (w + ω)) ^ 2 * (WeierstrassSigma.sigma L v) ^ 2) =
      (WeierstrassSigma.sigma L (w + v) * WeierstrassSigma.sigma L (w - v)) /
        ((WeierstrassSigma.sigma L w) ^ 2 * (WeierstrassSigma.sigma L v) ^ 2) := by
    intro w m n ω hw
    have h1 : w + ω + v = (w + v) + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ := by dsimp [ω]; ring
    have h2 : w + ω - v = (w - v) + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ := by dsimp [ω]; ring
    have h3 : w + ω = w + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ := by dsimp [ω]; ring
    rw [h1, h2, h3, hqp (w + v) m n, hqp (w - v) m n, hqp w m n]
    set sgn : ℂ := (-1 : ℂ) ^ (m + n)
    set α : ℂ := (m : ℂ) * η₁ + (n : ℂ) * η₂
    set c : ℂ := (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) + (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
        (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)
    have hα_exp : Complex.exp (α * (w + v) + c) * Complex.exp (α * (w - v) + c) =
        (Complex.exp (α * w + c)) ^ 2 := by
      rw [← Complex.exp_add, sq, ← Complex.exp_add]
      congr 1; ring
    have he1 : α * (w + v) + (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) + (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
        (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂) = α * (w + v) + c := by dsimp [c]; ring
    have he2 : α * (w - v) + (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) + (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
        (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂) = α * (w - v) + c := by dsimp [c]; ring
    have he3 : α * w + (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) + (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
        (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂) = α * w + c := by dsimp [c]; ring
    rw [he1, he2, he3]
    have hsgn_ne : sgn ^ 2 ≠ 0 := by
      dsimp [sgn]
      exact pow_ne_zero 2 (zpow_ne_zero _ (by norm_num))
    have hexp_ne : (Complex.exp (α * w + c)) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
    have hnum : (sgn * Complex.exp (α * (w + v) + c) * WeierstrassSigma.sigma L (w + v)) *
        (sgn * Complex.exp (α * (w - v) + c) * WeierstrassSigma.sigma L (w - v)) =
        (sgn ^ 2 * (Complex.exp (α * w + c)) ^ 2) *
          (WeierstrassSigma.sigma L (w + v) * WeierstrassSigma.sigma L (w - v)) := by
      rw [← hα_exp]; ring
    have hden : (sgn * Complex.exp (α * w + c) * WeierstrassSigma.sigma L w) ^ 2 *
        (WeierstrassSigma.sigma L v) ^ 2 =
        (sgn ^ 2 * (Complex.exp (α * w + c)) ^ 2) *
          ((WeierstrassSigma.sigma L w) ^ 2 * (WeierstrassSigma.sigma L v) ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hsgn_ne hexp_ne)]
  have hH_per : ∀ (ω : L.lattice) (w : ℂ), H (w + ω) = H w := by
    intro ω w
    have hiff : w + (ω : ℂ) ∈ L.lattice ↔ w ∈ L.lattice := by
      constructor
      · intro hm; simpa using L.lattice.sub_mem hm ω.2
      · intro hm; exact L.lattice.add_mem hm ω.2
    by_cases hw : w ∈ L.lattice
    · simp [H, hw, hiff.mpr hw]
    · have hw' : w + (ω : ℂ) ∉ L.lattice := mt hiff.mp hw
      obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp ω.2
      simp only [H, hw, hw', ↓reduceIte, L.weierstrassP_add_coe w ω]
      congr 1
      simpa [← hmn] using hterm_per w m n hw
  have hH_eq_φ : H =ᶠ[𝓝 (0 : ℂ)] φ := by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with w hwL
    by_cases hw0 : w = 0
    · subst hw0; simp [H, L.lattice.zero_mem]
    · have hw_not : w ∉ L.lattice := fun hm => hwL ⟨hm, hw0⟩
      have hσw_ne : WeierstrassSigma.sigma L w ≠ 0 := by
        rwa [ne_eq, WeierstrassSigma.sigma_zero_iff]
      have hN2_eq : N2 w = N w / w ^ 2 := by
        simp [N2, N1, dslope_of_ne _ hw0, slope_def_field, hN_deriv0, hN0]
        ring
      have hqw_eq : q w = WeierstrassSigma.sigma L w / w := hq_eq w hw0
      simp only [H, hw_not, ↓reduceIte, φ, hN2_eq, hqw_eq, N, weierstrassP_eq_except_zero_add L w]
      field_simp [hw0, hσw_ne, hσv_ne]
      ring
  have hH_diff : Differentiable ℂ H := by
    intro w₀
    by_cases hw₀ : w₀ ∈ L.lattice
    · have h0 : DifferentiableAt ℂ H 0 := hφ_an.differentiableAt.congr_of_eventuallyEq hH_eq_φ
      have hshift : (fun w => H (w - w₀)) = H := by
        funext w
        have := hH_per ⟨w₀, hw₀⟩ (w - w₀)
        simpa using this.symm
      rw [← hshift]
      have hsub : DifferentiableAt ℂ (fun w : ℂ => w - w₀) w₀ :=
        differentiableAt_id.sub (differentiableAt_const w₀)
      exact DifferentiableAt.comp (f := fun w : ℂ => w - w₀) w₀ (by simpa using h0) hsub
    · have hnhds : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 w₀ := L.isClosed_lattice.isOpen_compl.mem_nhds hw₀
      have heq : H =ᶠ[𝓝 w₀] fun w =>
          L.weierstrassP w +
            (WeierstrassSigma.sigma L (w + v) * WeierstrassSigma.sigma L (w - v)) /
              ((WeierstrassSigma.sigma L w) ^ 2 * (WeierstrassSigma.sigma L v) ^ 2) := by
        filter_upwards [hnhds] with w hw
        have hw' : w ∉ L.lattice := hw
        simp [H, hw']
      have hσw₀_ne : WeierstrassSigma.sigma L w₀ ≠ 0 := by
        rwa [ne_eq, WeierstrassSigma.sigma_zero_iff]
      have hd1 : DifferentiableAt ℂ L.weierstrassP w₀ :=
        (L.differentiableOn_weierstrassP w₀ hw₀).differentiableAt hnhds
      have hd2 : DifferentiableAt ℂ (fun w => WeierstrassSigma.sigma L (w + v)) w₀ :=
        ((WeierstrassSigma.differentiable_sigma L).comp (differentiable_id.add (differentiable_const v))) w₀
      have hd3 : DifferentiableAt ℂ (fun w => WeierstrassSigma.sigma L (w - v)) w₀ :=
        ((WeierstrassSigma.differentiable_sigma L).comp (differentiable_id.sub (differentiable_const v))) w₀
      have hd4 : DifferentiableAt ℂ (fun w => (WeierstrassSigma.sigma L w) ^ 2 *
          (WeierstrassSigma.sigma L v) ^ 2) w₀ :=
        (((WeierstrassSigma.differentiable_sigma L) w₀).pow 2).mul (differentiableAt_const _)
      have hd : DifferentiableAt ℂ (fun w =>
          L.weierstrassP w +
            (WeierstrassSigma.sigma L (w + v) * WeierstrassSigma.sigma L (w - v)) /
              ((WeierstrassSigma.sigma L w) ^ 2 * (WeierstrassSigma.sigma L v) ^ 2)) w₀ :=
        hd1.add ((hd2.mul hd3).div hd4 (mul_ne_zero (pow_ne_zero 2 hσw₀_ne) (pow_ne_zero 2 hσv_ne)))
      exact hd.congr_of_eventuallyEq heq
  have hconst := WeierstrassAddition.eq_const_of_doubly_periodic_differentiable L H hH_diff hH_per
  have hHz : H z = H v := (hconst z).trans (hconst v).symm
  simp only [H, hz, hv, ↓reduceIte, sub_self, WeierstrassSigma.sigma_zero, mul_zero, zero_div,
    add_zero] at hHz
  linear_combination hHz

/-- Exact equality criterion for `L.weierstrassP`:
    for `z, v ∉ L.lattice`, `℘(z) = ℘(v) ↔ z + v ∈ L.lattice ∨ z - v ∈ L.lattice`. -/
theorem weierstrassP_eq_iff (L : PeriodPair) {z v : ℂ}
    (hz : z ∉ L.lattice) (hv : v ∉ L.lattice) :
    L.weierstrassP z = L.weierstrassP v ↔ z + v ∈ L.lattice ∨ z - v ∈ L.lattice := by
  have hσz : WeierstrassSigma.sigma L z ≠ 0 := by rwa [ne_eq, WeierstrassSigma.sigma_zero_iff]
  have hσv : WeierstrassSigma.sigma L v ≠ 0 := by rwa [ne_eq, WeierstrassSigma.sigma_zero_iff]
  have hden : (WeierstrassSigma.sigma L z) ^ 2 * (WeierstrassSigma.sigma L v) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσz) (pow_ne_zero 2 hσv)
  rw [← sub_eq_zero, weierstrassP_sub_eq_sigma L hz hv, div_eq_zero_iff, neg_eq_zero,
    mul_eq_zero, WeierstrassSigma.sigma_zero_iff, WeierstrassSigma.sigma_zero_iff]
  tauto

/-- Exact `σ`-formula for `℘'(z)`: `℘'(z) = -σ(2 z) / σ(z)⁴` for `z ∉ L.lattice`. -/
theorem derivWeierstrassP_eq_sigma (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z =
      -WeierstrassSigma.sigma L (2 * z) / (WeierstrassSigma.sigma L z) ^ 4 := by
  have hσz : WeierstrassSigma.sigma L z ≠ 0 := by rwa [ne_eq, WeierstrassSigma.sigma_zero_iff]
  have hlim1 : Tendsto (fun w => (L.weierstrassP w - L.weierstrassP z) / (w - z))
      (𝓝[≠] z) (𝓝 (L.derivWeierstrassP z)) := by
    have hd : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
      have h := ((L.differentiableOn_weierstrassP z hz).differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
      simpa [L.deriv_weierstrassP] using h
    rw [hasDerivAt_iff_tendsto_slope] at hd
    exact hd.congr fun w => by simp [slope_def_field]
  have hlim2 : Tendsto (fun w =>
      -(WeierstrassSigma.sigma L (w + z) /
        ((WeierstrassSigma.sigma L w) ^ 2 * (WeierstrassSigma.sigma L z) ^ 2)) *
      ((WeierstrassSigma.sigma L (w - z) - WeierstrassSigma.sigma L 0) / (w - z)))
      (𝓝[≠] z) (𝓝 (-WeierstrassSigma.sigma L (2 * z) / (WeierstrassSigma.sigma L z) ^ 4)) := by
    have ha : Tendsto (fun w => -(WeierstrassSigma.sigma L (w + z) /
        ((WeierstrassSigma.sigma L w) ^ 2 * (WeierstrassSigma.sigma L z) ^ 2)))
        (𝓝[≠] z) (𝓝 (-(WeierstrassSigma.sigma L (z + z) /
          ((WeierstrassSigma.sigma L z) ^ 2 * (WeierstrassSigma.sigma L z) ^ 2)))) := by
      refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
      have hc1 : ContinuousAt (fun w => WeierstrassSigma.sigma L (w + z)) z :=
        ((WeierstrassSigma.differentiable_sigma L).continuous.comp
          (continuous_id.add continuous_const)).continuousAt
      have hc2 : ContinuousAt (fun w => (WeierstrassSigma.sigma L w) ^ 2 *
          (WeierstrassSigma.sigma L z) ^ 2) z :=
        (((WeierstrassSigma.differentiable_sigma L).continuous.continuousAt).pow 2).mul
          continuousAt_const
      exact (hc1.div hc2 (mul_ne_zero (pow_ne_zero 2 hσz) (pow_ne_zero 2 hσz))).neg
    have hb : Tendsto (fun w => (WeierstrassSigma.sigma L (w - z) - WeierstrassSigma.sigma L 0) /
        (w - z)) (𝓝[≠] z) (𝓝 (1 : ℂ)) := by
      have hd0 : HasDerivAt (WeierstrassSigma.sigma L) 1 0 := by
        have h := ((WeierstrassSigma.differentiable_sigma L) 0).hasDerivAt
        rwa [WeierstrassSigma.deriv_sigma_zero] at h
      rw [hasDerivAt_iff_tendsto_slope] at hd0
      have hmap : Tendsto (fun w : ℂ => w - z) (𝓝[≠] z) (𝓝[≠] (0 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have : ContinuousAt (fun w : ℂ => w - z) z := continuousAt_id.sub continuousAt_const
          simpa using this.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw
          exact sub_ne_zero.mpr hw
      have hcomp := hd0.comp hmap
      exact hcomp.congr fun w => by simp [slope_def_field]
    have hprod := ha.mul hb
    convert hprod using 2
    rw [show z + z = 2 * z by ring]
    ring
  have heq : (fun w => (L.weierstrassP w - L.weierstrassP z) / (w - z)) =ᶠ[𝓝[≠] z]
      (fun w => -(WeierstrassSigma.sigma L (w + z) /
        ((WeierstrassSigma.sigma L w) ^ 2 * (WeierstrassSigma.sigma L z) ^ 2)) *
        ((WeierstrassSigma.sigma L (w - z) - WeierstrassSigma.sigma L 0) / (w - z))) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hz),
      self_mem_nhdsWithin] with w hw _
    rw [weierstrassP_sub_eq_sigma L hw hz, WeierstrassSigma.sigma_zero, sub_zero]
    ring
  exact tendsto_nhds_unique (hlim1.congr' heq) hlim2

/-- Exact 2-torsion criterion: for `z ∉ L.lattice`, `℘'(z) = 0 ↔ 2 * z ∈ L.lattice`. -/
theorem derivWeierstrassP_eq_zero_iff (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z = 0 ↔ 2 * z ∈ L.lattice := by
  have hσz : WeierstrassSigma.sigma L z ≠ 0 := by rwa [ne_eq, WeierstrassSigma.sigma_zero_iff]
  rw [derivWeierstrassP_eq_sigma L hz, div_eq_zero_iff, neg_eq_zero,
    WeierstrassSigma.sigma_zero_iff]
  have hpow : (WeierstrassSigma.sigma L z) ^ 4 ≠ 0 := pow_ne_zero 4 hσz
  tauto

/-- Duplication formula for `L.weierstrassP` and `L.derivWeierstrassP / 2` on `y² = x³ + A x + B`:
    for `v ∉ L.lattice` with `2 * v ∉ L.lattice` (and `L.g₂ = -4 * A`), taking `z → v` in
    `WeierstrassAddition.weierstrassP_add` and `derivWeierstrassP_add` gives the exact tangent formulas. -/
theorem weierstrassP_two_mul (L : PeriodPair) (A : ℤ) (hg₂ : L.g₂ = -4 * (A : ℂ))
    {v : ℂ} (hv : v ∉ L.lattice) (h2v : 2 * v ∉ L.lattice) :
    let lam := (3 * (L.weierstrassP v) ^ 2 + (A : ℂ)) / L.derivWeierstrassP v
    L.weierstrassP (2 * v) = lam ^ 2 - 2 * L.weierstrassP v ∧
    L.derivWeierstrassP (2 * v) / 2 =
      lam * (L.weierstrassP v - L.weierstrassP (2 * v)) - L.derivWeierstrassP v / 2 := by
  intro lam
  have hP'_ne : L.derivWeierstrassP v ≠ 0 := mt (derivWeierstrassP_eq_zero_iff L hv).mp h2v
  have hvv : v + v ∉ L.lattice := by simpa [two_mul] using h2v
  have hdP : HasDerivAt L.weierstrassP (L.derivWeierstrassP v) v := by
    have h := ((L.differentiableOn_weierstrassP v hv).differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hv)).hasDerivAt
    simpa [L.deriv_weierstrassP] using h
  have hdP' : HasDerivAt L.derivWeierstrassP (6 * (L.weierstrassP v) ^ 2 - L.g₂ / 2) v := by
    have hnhds : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 v := L.isClosed_lattice.isOpen_compl.mem_nhds hv
    have heq : (fun w => (L.derivWeierstrassP w) ^ 2) =ᶠ[𝓝 v]
        (fun w => 4 * (L.weierstrassP w) ^ 3 - L.g₂ * L.weierstrassP w - L.g₃) := by
      filter_upwards [hnhds] with w hw
      exact L.derivWeierstrassP_sq w hw
    have hd_lhs : HasDerivAt (fun w => (L.derivWeierstrassP w) ^ 2)
        (2 * L.derivWeierstrassP v * deriv L.derivWeierstrassP v) v := by
      have hd0 : HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP v) v :=
        ((L.differentiableOn_derivWeierstrassP v hv).differentiableAt hnhds).hasDerivAt
      have hsq := hd0.mul hd0
      convert hsq using 1
      · funext w; simp [sq]
      · ring
    have hd_rhs : HasDerivAt (fun w => 4 * (L.weierstrassP w) ^ 3 - L.g₂ * L.weierstrassP w - L.g₃)
        ((12 * (L.weierstrassP v) ^ 2 - L.g₂) * L.derivWeierstrassP v) v := by
      have h1 := (hdP.pow 3).const_mul (4 : ℂ)
      have h2 := hdP.const_mul L.g₂
      have h3 := (h1.sub h2).sub_const L.g₃
      convert h3 using 1; ring
    have huniq := (hd_lhs.congr_of_eventuallyEq heq.symm).unique hd_rhs
    have hval : deriv L.derivWeierstrassP v = 6 * (L.weierstrassP v) ^ 2 - L.g₂ / 2 := by
      have h2ne : 2 * L.derivWeierstrassP v ≠ 0 := mul_ne_zero (by norm_num) hP'_ne
      apply mul_left_cancel₀ h2ne
      linear_combination huniq
    have hd0 : HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP v) v :=
      ((L.differentiableOn_derivWeierstrassP v hv).differentiableAt hnhds).hasDerivAt
    rwa [hval] at hd0
  have hlam_eq : lam = (6 * (L.weierstrassP v) ^ 2 - L.g₂ / 2) / (2 * L.derivWeierstrassP v) := by
    dsimp [lam]; rw [hg₂]; field_simp [hP'_ne]; ring
  have hslope_lim : Tendsto (fun z => (L.derivWeierstrassP z - L.derivWeierstrassP v) /
      (2 * (L.weierstrassP z - L.weierstrassP v))) (𝓝[≠] v) (𝓝 lam) := by
    have h1 : Tendsto (fun z => (L.derivWeierstrassP z - L.derivWeierstrassP v) / (z - v))
        (𝓝[≠] v) (𝓝 (6 * (L.weierstrassP v) ^ 2 - L.g₂ / 2)) := by
      rw [hasDerivAt_iff_tendsto_slope] at hdP'
      exact hdP'.congr fun z => by simp [slope_def_field]
    have h2 : Tendsto (fun z => 2 * ((L.weierstrassP z - L.weierstrassP v) / (z - v)))
        (𝓝[≠] v) (𝓝 (2 * L.derivWeierstrassP v)) := by
      have h2' : Tendsto (fun z => (L.weierstrassP z - L.weierstrassP v) / (z - v))
          (𝓝[≠] v) (𝓝 (L.derivWeierstrassP v)) := by
        rw [hasDerivAt_iff_tendsto_slope] at hdP
        exact hdP.congr fun z => by simp [slope_def_field]
      exact h2'.const_mul 2
    have hdiv := h1.div h2 (mul_ne_zero (by norm_num) hP'_ne)
    rw [← hlam_eq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hsub_ne : z - v ≠ 0 := sub_ne_zero.mpr hz
    dsimp only [Pi.div_apply]
    field_simp [hsub_ne]
  have hne_ev : ∀ᶠ z in 𝓝[≠] v,
      z ∉ L.lattice ∧ z + v ∉ L.lattice ∧ L.weierstrassP z ≠ L.weierstrassP v := by
    have h1 : ∀ᶠ z in 𝓝 v, z ∉ L.lattice := L.isClosed_lattice.isOpen_compl.mem_nhds hv
    have h2 : ∀ᶠ z in 𝓝 v, z + v ∉ L.lattice :=
      (continuousAt_id.add continuousAt_const).eventually
        (L.isClosed_lattice.isOpen_compl.mem_nhds hvv)
    have h3 : ∀ᶠ z in 𝓝[≠] v, L.weierstrassP z ≠ L.weierstrassP v := by
      have hlim := hasDerivAt_iff_tendsto_slope.mp hdP
      have hne0 : (Set.compl ({0} : Set ℂ)) ∈ 𝓝 (L.derivWeierstrassP v) :=
        isOpen_compl_singleton.mem_nhds hP'_ne
      filter_upwards [hlim.eventually hne0, self_mem_nhdsWithin] with z hz hzv
      intro heq
      apply hz
      simp [slope_def_field, heq]
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h2, h3] with z a b c
    exact ⟨a, b, c⟩
  have hadd_cont : ContinuousAt (fun z : ℂ => z + v) v := continuousAt_id.add continuousAt_const
  have hP2v : L.weierstrassP (2 * v) = lam ^ 2 - 2 * L.weierstrassP v := by
    have hL : Tendsto (fun z => L.weierstrassP (z + v)) (𝓝[≠] v) (𝓝 (L.weierstrassP (2 * v))) := by
      have hc : ContinuousAt (fun z => L.weierstrassP (z + v)) v :=
        ((L.differentiableOn_weierstrassP (v + v) hvv).differentiableAt
          (L.isClosed_lattice.isOpen_compl.mem_nhds hvv)).continuousAt.comp (f := fun z : ℂ => z + v) hadd_cont
      simpa [two_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hR : Tendsto (fun z =>
        ((L.derivWeierstrassP z - L.derivWeierstrassP v) /
          (2 * (L.weierstrassP z - L.weierstrassP v))) ^ 2 -
        L.weierstrassP z - L.weierstrassP v) (𝓝[≠] v) (𝓝 (lam ^ 2 - 2 * L.weierstrassP v)) := by
      have hcP : Tendsto L.weierstrassP (𝓝[≠] v) (𝓝 (L.weierstrassP v)) :=
        hdP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h := ((hslope_lim.pow 2).sub hcP).sub (tendsto_const_nhds (x := L.weierstrassP v))
      convert h using 2; ring
    have heq : (fun z => L.weierstrassP (z + v)) =ᶠ[𝓝[≠] v]
        (fun z => ((L.derivWeierstrassP z - L.derivWeierstrassP v) /
          (2 * (L.weierstrassP z - L.weierstrassP v))) ^ 2 -
          L.weierstrassP z - L.weierstrassP v) := by
      filter_upwards [hne_ev] with z ⟨hz1, hz2, hz3⟩
      exact WeierstrassAddition.weierstrassP_add L z v hz1 hv hz2 hz3
    exact tendsto_nhds_unique (hL.congr' heq) hR
  have hP'2v : L.derivWeierstrassP (2 * v) / 2 =
      lam * (L.weierstrassP v - L.weierstrassP (2 * v)) - L.derivWeierstrassP v / 2 := by
    have hL : Tendsto (fun z => L.derivWeierstrassP (z + v) / 2)
        (𝓝[≠] v) (𝓝 (L.derivWeierstrassP (2 * v) / 2)) := by
      have hc : ContinuousAt (fun z => L.derivWeierstrassP (z + v) / 2) v :=
        (((L.differentiableOn_derivWeierstrassP (v + v) hvv).differentiableAt
          (L.isClosed_lattice.isOpen_compl.mem_nhds hvv)).continuousAt.comp (f := fun z : ℂ => z + v) hadd_cont).div_const 2
      simpa [two_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hL_P : Tendsto (fun z => L.weierstrassP (z + v)) (𝓝[≠] v) (𝓝 (L.weierstrassP (2 * v))) := by
      have hc : ContinuousAt (fun z => L.weierstrassP (z + v)) v :=
        ((L.differentiableOn_weierstrassP (v + v) hvv).differentiableAt
          (L.isClosed_lattice.isOpen_compl.mem_nhds hvv)).continuousAt.comp (f := fun z : ℂ => z + v) hadd_cont
      simpa [two_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hR : Tendsto (fun z =>
        ((L.derivWeierstrassP z - L.derivWeierstrassP v) /
          (2 * (L.weierstrassP z - L.weierstrassP v))) *
          (L.weierstrassP v - L.weierstrassP (z + v)) - L.derivWeierstrassP v / 2)
        (𝓝[≠] v) (𝓝 (lam * (L.weierstrassP v - L.weierstrassP (2 * v)) -
          L.derivWeierstrassP v / 2)) :=
      (hslope_lim.mul (tendsto_const_nhds.sub hL_P)).sub tendsto_const_nhds
    have heq : (fun z => L.derivWeierstrassP (z + v) / 2) =ᶠ[𝓝[≠] v]
        (fun z => ((L.derivWeierstrassP z - L.derivWeierstrassP v) /
          (2 * (L.weierstrassP z - L.weierstrassP v))) *
          (L.weierstrassP v - L.weierstrassP (z + v)) - L.derivWeierstrassP v / 2) := by
      filter_upwards [hne_ev] with z ⟨hz1, hz2, hz3⟩
      exact WeierstrassAddition.derivWeierstrassP_add L z v hz1 hv hz2 hz3
    exact tendsto_nhds_unique (hL.congr' heq) hR
  exact ⟨hP2v, hP'2v⟩

/-- Every `α : ℂ` preserving `L.lattice` is an algebraic integer (`IsIntegral ℤ α`). -/
theorem isIntegral_of_preserves_lattice (L : PeriodPair) {α : ℂ}
    (hαL : ∀ z ∈ L.lattice, α * z ∈ L.lattice) :
    IsIntegral ℤ α := by
  have h1 : α * L.ω₁ ∈ L.lattice := hαL L.ω₁ (PeriodPair.mem_lattice.mpr ⟨1, 0, by simp⟩)
  have h2 : α * L.ω₂ ∈ L.lattice := hαL L.ω₂ (PeriodPair.mem_lattice.mpr ⟨0, 1, by simp⟩)
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp h1
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp h2
  have hω₁_ne : L.ω₁ ≠ 0 := by
    simpa [PeriodPair.basis_zero] using L.basis.ne_zero 0
  have hω₂_ne : L.ω₂ ≠ 0 := by
    simpa [PeriodPair.basis_one] using L.basis.ne_zero 1
  have hprod : ((α - (a : ℂ)) * (α - (d : ℂ)) - (b : ℂ) * (c : ℂ)) * (L.ω₁ * L.ω₂) = 0 := by
    have e1 : (α - (a : ℂ)) * L.ω₁ = (b : ℂ) * L.ω₂ := by linear_combination -hab
    have e2 : (α - (d : ℂ)) * L.ω₂ = (c : ℂ) * L.ω₁ := by linear_combination -hcd
    calc ((α - (a : ℂ)) * (α - (d : ℂ)) - (b : ℂ) * (c : ℂ)) * (L.ω₁ * L.ω₂)
        = ((α - (a : ℂ)) * L.ω₁) * ((α - (d : ℂ)) * L.ω₂) -
            (b : ℂ) * (c : ℂ) * (L.ω₁ * L.ω₂) := by ring
      _ = ((b : ℂ) * L.ω₂) * ((c : ℂ) * L.ω₁) - (b : ℂ) * (c : ℂ) * (L.ω₁ * L.ω₂) := by
            rw [e1, e2]
      _ = 0 := by ring
  have hquad : α ^ 2 - ((a + d : ℤ) : ℂ) * α + ((a * d - b * c : ℤ) : ℂ) = 0 := by
    have h0 := (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hω₁_ne hω₂_ne)
    push_cast
    linear_combination h0
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X + Polynomial.C (a * d - b * c),
    by monicity!, ?_⟩
  change Polynomial.aeval α
    (Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X + Polynomial.C (a * d - b * c)) = 0
  simpa [map_add, map_sub, map_mul, map_pow] using hquad

/-- If `y ^ 2 = (m : ℂ)` for an integer `m : ℤ`, then `IsIntegral ℤ y`. -/
private lemma isIntegral_of_sq_int {y : ℂ} {m : ℤ} (h : y ^ 2 = (m : ℂ)) :
    IsIntegral ℤ y := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C m, by monicity!, ?_⟩
  change Polynomial.aeval y (Polynomial.X ^ 2 - Polynomial.C m) = 0
  simp [h]

/-- Whenever `L.g₂ = -4 * A` and `L.g₃ = -4 * B`, the short Weierstrass curve `y² = x³ + A x + B`
    has nonzero discriminant `4 A³ + 27 B² ≠ 0`. -/
theorem four_A_cubed_add_27_B_sq_ne_zero (A B : ℤ) (L : PeriodPair)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ)) :
    4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0 := by
  set w₁ : ℂ := L.ω₁ / 2
  set w₂ : ℂ := L.ω₂ / 2
  set w₃ : ℂ := (L.ω₁ + L.ω₂) / 2
  have hw₁ : w₁ ∉ L.lattice := by
    simpa [w₁] using half_period_notMem_lattice L 1 0 (by omega)
  have hw₂ : w₂ ∉ L.lattice := by
    simpa [w₂] using half_period_notMem_lattice L 0 1 (by omega)
  have hw₃ : w₃ ∉ L.lattice := by
    simpa [w₃] using half_period_notMem_lattice L 1 1 (by omega)
  have h2w₁ : 2 * w₁ ∈ L.lattice := by
    have : 2 * w₁ = ((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂ := by dsimp [w₁]; push_cast; ring
    rw [this]; exact PeriodPair.mem_lattice.mpr ⟨1, 0, rfl⟩
  have h2w₂ : 2 * w₂ ∈ L.lattice := by
    have : 2 * w₂ = ((0 : ℤ) : ℂ) * L.ω₁ + ((1 : ℤ) : ℂ) * L.ω₂ := by dsimp [w₂]; push_cast; ring
    rw [this]; exact PeriodPair.mem_lattice.mpr ⟨0, 1, rfl⟩
  have h2w₃ : 2 * w₃ ∈ L.lattice := by
    have : 2 * w₃ = ((1 : ℤ) : ℂ) * L.ω₁ + ((1 : ℤ) : ℂ) * L.ω₂ := by dsimp [w₃]; push_cast; ring
    rw [this]; exact PeriodPair.mem_lattice.mpr ⟨1, 1, rfl⟩
  set e₁ := L.weierstrassP w₁
  set e₂ := L.weierstrassP w₂
  set e₃ := L.weierstrassP w₃
  have hroot : ∀ (w : ℂ), w ∉ L.lattice → 2 * w ∈ L.lattice →
      (L.weierstrassP w) ^ 3 + (A : ℂ) * L.weierstrassP w + (B : ℂ) = 0 := by
    intro w hw h2w
    have hd0 : L.derivWeierstrassP w = 0 := (derivWeierstrassP_eq_zero_iff L hw).mpr h2w
    have hsq := L.derivWeierstrassP_sq w hw
    rw [hd0, hg₂, hg₃] at hsq
    linear_combination -hsq / 4
  have hr₁ : e₁ ^ 3 + (A : ℂ) * e₁ + (B : ℂ) = 0 := hroot w₁ hw₁ h2w₁
  have hr₂ : e₂ ^ 3 + (A : ℂ) * e₂ + (B : ℂ) = 0 := hroot w₂ hw₂ h2w₂
  have hr₃ : e₃ ^ 3 + (A : ℂ) * e₃ + (B : ℂ) = 0 := hroot w₃ hw₃ h2w₃
  have hne₁₂ : e₁ ≠ e₂ := by
    intro heq
    rcases (weierstrassP_eq_iff L hw₁ hw₂).mp heq with hp | hm
    · have : w₁ + w₂ = w₃ := by dsimp [w₁, w₂, w₃]; ring
      rw [this] at hp; exact hw₃ hp
    · have : w₁ - w₂ = (((1 : ℤ) : ℂ) * L.ω₁ + ((-1 : ℤ) : ℂ) * L.ω₂) / 2 := by
        dsimp [w₁, w₂]; push_cast; ring
      rw [this] at hm
      exact half_period_notMem_lattice L 1 (-1) (by omega) hm
  have hne₂₃ : e₂ ≠ e₃ := by
    intro heq
    rcases (weierstrassP_eq_iff L hw₂ hw₃).mp heq with hp | hm
    · have : w₂ + w₃ = w₁ + L.ω₂ := by dsimp [w₁, w₂, w₃]; ring
      rw [this] at hp
      have hω₂ : L.ω₂ ∈ L.lattice := PeriodPair.mem_lattice.mpr ⟨0, 1, by simp⟩
      have := L.lattice.sub_mem hp hω₂
      simp at this; exact hw₁ this
    · have : w₂ - w₃ = -w₁ := by dsimp [w₁, w₂, w₃]; ring
      rw [this] at hm
      exact hw₁ (by simpa using L.lattice.neg_mem hm)
  have hne₃₁ : e₃ ≠ e₁ := by
    intro heq
    rcases (weierstrassP_eq_iff L hw₃ hw₁).mp heq with hp | hm
    · have : w₃ + w₁ = w₂ + L.ω₁ := by dsimp [w₁, w₂, w₃]; ring
      rw [this] at hp
      have hω₁ : L.ω₁ ∈ L.lattice := PeriodPair.mem_lattice.mpr ⟨1, 0, by simp⟩
      have := L.lattice.sub_mem hp hω₁
      simp at this; exact hw₂ this
    · have : w₃ - w₁ = w₂ := by dsimp [w₁, w₂, w₃]; ring
      rw [this] at hm; exact hw₂ hm
  have h12 : e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2 + (A : ℂ) = 0 := by
    have hsub : (e₁ - e₂) * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2 + (A : ℂ)) = 0 := by
      linear_combination hr₁ - hr₂
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne₁₂)
  have h23 : e₂ ^ 2 + e₂ * e₃ + e₃ ^ 2 + (A : ℂ) = 0 := by
    have hsub : (e₂ - e₃) * (e₂ ^ 2 + e₂ * e₃ + e₃ ^ 2 + (A : ℂ)) = 0 := by
      linear_combination hr₂ - hr₃
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne₂₃)
  have hsum : e₁ + e₂ + e₃ = 0 := by
    have hsub : (e₁ - e₃) * (e₁ + e₂ + e₃) = 0 := by linear_combination h12 - h23
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne₃₁.symm)
  have h3 : e₃ = -(e₁ + e₂) := by linear_combination hsum
  have hA : (A : ℂ) = e₁ * e₂ + e₂ * e₃ + e₃ * e₁ := by
    rw [h3]; linear_combination h12
  have hB : (B : ℂ) = -(e₁ * e₂ * e₃) := by
    rw [h3]; linear_combination hr₁ - e₁ * h12
  have hdisc : 4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 =
      -((e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)) ^ 2 := by
    rw [hA, hB, h3]; ring
  rw [hdisc]
  exact neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr hne₁₂) (sub_ne_zero.mpr hne₂₃)) (sub_ne_zero.mpr hne₃₁)))

/-- Automatic `IsElliptic` instance for `shortWeierstrassCurve K A B` over any field `K`
    with an embedding `ι : K →+* ℂ` when `L.g₂ = -4 * A` and `L.g₃ = -4 * B`. -/
private lemma shortWeierstrassCurve_isElliptic {K : Type*} [Field K] (ι : K →+* ℂ)
    (A B : ℤ) (L : PeriodPair) (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ)) :
    (CMRationality.shortWeierstrassCurve K A B).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  intro hΔ
  have hΔ_eq : (CMRationality.shortWeierstrassCurve K A B).Δ =
      -16 * (4 * (A : K) ^ 3 + 27 * (B : K) ^ 2) := by
    simp [CMRationality.shortWeierstrassCurve, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have h0 : ι ((CMRationality.shortWeierstrassCurve K A B).Δ) = 0 := by rw [hΔ, map_zero]
  rw [hΔ_eq] at h0
  simp only [map_mul, map_neg, map_ofNat, map_add, map_pow, map_intCast] at h0
  have h1 : 4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 = 0 := by linear_combination -h0 / 16
  exact four_A_cubed_add_27_B_sq_ne_zero A B L hg₂ hg₃ h1

/-- Any `x, y ∈ K` with `ι x = ℘(u)` and `ι y = ℘'(u) / 2` (`u ∉ L.lattice`) is a nonsingular
    point on `(shortWeierstrassCurve K A B).toAffine`. -/
private lemma shortWeierstrassCurve_nonsingular {K : Type*} [Field K] (ι : K →+* ℂ)
    (A B : ℤ) (L : PeriodPair) (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    {u : ℂ} (hu : u ∉ L.lattice) {x y : K}
    (hx : ι x = L.weierstrassP u) (hy : ι y = L.derivWeierstrassP u / 2) :
    (CMRationality.shortWeierstrassCurve K A B).toAffine.Nonsingular x y := by
  have : (CMRationality.shortWeierstrassCurve K A B).IsElliptic :=
    shortWeierstrassCurve_isElliptic ι A B L hg₂ hg₃
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular]
  simp only [CMRationality.shortWeierstrassCurve, WeierstrassCurve.toAffine,
    WeierstrassCurve.Affine.equation_iff, zero_mul, add_zero]
  apply ι.injective
  simp only [map_pow, map_add, map_mul, map_intCast, hx, hy]
  have hsq := L.derivWeierstrassP_sq u hu
  rw [hg₂, hg₃] at hsq
  linear_combination hsq / 4

/-- Addition compatibility between `WeierstrassCurve.Affine.Point` over `K ↪ ℂ` and `ℂ / L.lattice`:
    if `P = .some x₁ y₁ h₁` corresponds to `u` and `Q = .some x₂ y₂ h₂` corresponds to `v`,
    with `u, v, u + v ∉ L.lattice`, then `P + Q = .some x₃ y₃ h₃` corresponds to `u + v`. -/
private lemma expPoint_add {K : Type*} [Field K] [DecidableEq K] (ι : K →+* ℂ)
    (A B : ℤ) (L : PeriodPair) (hg₂ : L.g₂ = -4 * (A : ℂ)) (_hg₃ : L.g₃ = -4 * (B : ℂ))
    {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) (huv : u + v ∉ L.lattice)
    {x₁ y₁ x₂ y₂ : K}
    {h₁ : (CMRationality.shortWeierstrassCurve K A B).toAffine.Nonsingular x₁ y₁}
    {h₂ : (CMRationality.shortWeierstrassCurve K A B).toAffine.Nonsingular x₂ y₂}
    (hx₁ : ι x₁ = L.weierstrassP u) (hy₁ : ι y₁ = L.derivWeierstrassP u / 2)
    (hx₂ : ι x₂ = L.weierstrassP v) (hy₂ : ι y₂ = L.derivWeierstrassP v / 2) :
    ∃ (x₃ y₃ : K) (h₃ : (CMRationality.shortWeierstrassCurve K A B).toAffine.Nonsingular x₃ y₃),
      (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ :
          (CMRationality.shortWeierstrassCurve K A B).toAffine.Point) =
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ ∧
      ι x₃ = L.weierstrassP (u + v) ∧
      ι y₃ = L.derivWeierstrassP (u + v) / 2 := by
  let W := (CMRationality.shortWeierstrassCurve K A B).toAffine
  have hnegY : ∀ a b : K, W.negY a b = -b := by
    intro a b
    simp [W, CMRationality.shortWeierstrassCurve, WeierstrassCurve.Affine.negY]
  have haddX : ∀ a b l : K, W.addX a b l = l ^ 2 - a - b := by
    intro a b l
    simp [W, CMRationality.shortWeierstrassCurve, WeierstrassCurve.Affine.addX]
  have haddY : ∀ a b c l : K, W.addY a b c l = l * (a - W.addX a b l) - c := by
    intro a b c l
    simp only [W, CMRationality.shortWeierstrassCurve, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY, zero_mul, sub_zero]
    ring
  by_cases hx_eq : x₁ = x₂
  · subst hx_eq
    have hPeq : L.weierstrassP u = L.weierstrassP v := by rw [← hx₁, ← hx₂]
    have hdiff : u - v ∈ L.lattice :=
      ((weierstrassP_eq_iff L hu hv).mp hPeq).resolve_left huv
    have hP'eq : L.derivWeierstrassP u = L.derivWeierstrassP v := by
      have := L.derivWeierstrassP_add_coe v ⟨u - v, hdiff⟩
      simpa [add_sub_cancel] using this
    have hy_eq : y₁ = y₂ := ι.injective (by rw [hy₁, hy₂, hP'eq])
    have h2v : 2 * v ∉ L.lattice := by
      intro hmem
      have hsum : (u - v) + 2 * v ∈ L.lattice := L.lattice.add_mem hdiff hmem
      have : (u - v) + 2 * v = u + v := by ring
      rw [this] at hsum; exact huv hsum
    have hP'v_ne : L.derivWeierstrassP v ≠ 0 := mt (derivWeierstrassP_eq_zero_iff L hv).mp h2v
    have hy_ne_neg : y₁ ≠ W.negY x₁ y₂ := by
      rw [hnegY, hy_eq]
      intro h0
      have h0C : ι y₂ = -ι y₂ := by simpa using congrArg ι h0
      rw [hy₂] at h0C
      apply hP'v_ne
      linear_combination h0C
    have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne (W := W) (h₁ := h₁) (h₂ := h₂) hy_ne_neg
    have hslope : ι (W.slope x₁ x₁ y₁ y₂) =
        (3 * (L.weierstrassP v) ^ 2 + (A : ℂ)) / L.derivWeierstrassP v := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
      simp only [W, CMRationality.shortWeierstrassCurve, WeierstrassCurve.Affine.negY,
        map_div₀, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_intCast, map_zero,
        zero_mul, sub_zero, hy_eq, hx₂, hy₂]
      field_simp [hP'v_ne]
      ring
    have hdup := weierstrassP_two_mul L A hg₂ hv h2v
    have huv_eq : L.weierstrassP (u + v) = L.weierstrassP (2 * v) := by
      have := L.weierstrassP_add_coe (2 * v) ⟨u - v, hdiff⟩
      have h1 : 2 * v + (u - v) = u + v := by ring
      rwa [h1] at this
    have huv'_eq : L.derivWeierstrassP (u + v) = L.derivWeierstrassP (2 * v) := by
      have := L.derivWeierstrassP_add_coe (2 * v) ⟨u - v, hdiff⟩
      have h1 : 2 * v + (u - v) = u + v := by ring
      rwa [h1] at this
    refine ⟨W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₂), W.addY x₁ x₁ y₁ (W.slope x₁ x₁ y₁ y₂), _, hadd, ?_, ?_⟩
    · rw [haddX, map_sub, map_sub, map_pow, hslope, hx₂, huv_eq, hdup.1]
      ring
    · rw [haddY, haddX, map_sub, map_mul, map_sub, map_sub, map_sub, map_pow, hslope, hy_eq,
        hx₂, hy₂, huv'_eq, hdup.2, hdup.1]
      ring
  · have hPne : L.weierstrassP u ≠ L.weierstrassP v := by
      intro heq
      exact hx_eq (ι.injective (by rw [hx₁, hx₂, heq]))
    have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne (W := W) (h₁ := h₁) (h₂ := h₂) hx_eq
    have hslope : ι (W.slope x₁ x₂ y₁ y₂) =
        (L.derivWeierstrassP u - L.derivWeierstrassP v) /
          (2 * (L.weierstrassP u - L.weierstrassP v)) := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx_eq]
      simp only [map_div₀, map_sub, hx₁, hy₁, hx₂, hy₂]
      have hden : L.weierstrassP u - L.weierstrassP v ≠ 0 := sub_ne_zero.mpr hPne
      field_simp [hden]
    have hX3 := WeierstrassAddition.weierstrassP_add L u v hu hv huv hPne
    have hY3 := WeierstrassAddition.derivWeierstrassP_add L u v hu hv huv hPne
    refine ⟨W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂), W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂), _, hadd, ?_, ?_⟩
    · rw [haddX, map_sub, map_sub, map_pow, hslope, hx₁, hx₂, hX3]
    · rw [haddY, haddX, map_sub, map_mul, map_sub, map_sub, map_sub, map_pow, hslope, hx₁, hy₁,
        hx₂, hY3, hX3]
      have hden : L.weierstrassP u - L.weierstrassP v ≠ 0 := sub_ne_zero.mpr hPne
      field_simp [hden]
      ring

/-- Induction version: for `n ≥ 1`, if `k * u ∉ L.lattice` for all `1 ≤ k ≤ n`, then
    `n • P` is an affine point corresponding to `n * u`. -/
private lemma expPoint_nsmul {K : Type*} [Field K] [DecidableEq K] (ι : K →+* ℂ)
    (A B : ℤ) (L : PeriodPair) (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    {u : ℂ} {x y : K}
    {hns : (CMRationality.shortWeierstrassCurve K A B).toAffine.Nonsingular x y}
    (hx : ι x = L.weierstrassP u) (hy : ι y = L.derivWeierstrassP u / 2)
    {n : ℕ} (hn : 1 ≤ n)
    (hlat : ∀ k : ℕ, 1 ≤ k → k ≤ n → ((k : ℂ) * u) ∉ L.lattice) :
    ∃ (x_n y_n : K) (h_n : (CMRationality.shortWeierstrassCurve K A B).toAffine.Nonsingular x_n y_n),
      (n • (WeierstrassCurve.Affine.Point.some x y hns :
          (CMRationality.shortWeierstrassCurve K A B).toAffine.Point)) =
        WeierstrassCurve.Affine.Point.some x_n y_n h_n ∧
      ι x_n = L.weierstrassP ((n : ℂ) * u) ∧
      ι y_n = L.derivWeierstrassP ((n : ℂ) * u) / 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨x, y, hns, one_nsmul _, ?_, ?_⟩
      · simpa using hx
      · simpa using hy
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      obtain ⟨xm, ym, hm, hpm, hxm, hym⟩ :=
        ih hk1 (fun j hj1 hjm => hlat j hj1 (by omega))
      have hu1 : u ∉ L.lattice := by simpa using hlat 1 (by omega) (by omega)
      have hum : ((k + 1 : ℕ) : ℂ) * u ∉ L.lattice := hlat (k + 1) hk1 (by omega)
      have hum1 : ((k + 1 : ℕ) : ℂ) * u + u ∉ L.lattice := by
        have : ((k + 1 : ℕ) : ℂ) * u + u = ((k + 2 : ℕ) : ℂ) * u := by push_cast; ring
        rw [this]; exact hlat (k + 2) (by omega) (by omega)
      obtain ⟨x3, y3, h3, hadd, hx3, hy3⟩ :=
        expPoint_add ι A B L hg₂ hg₃ hum hu1 hum1 hxm hym hx hy
      refine ⟨x3, y3, h3, ?_, ?_, ?_⟩
      · rw [add_nsmul, one_nsmul, hpm]
        exact hadd
      · have : ((k + 1 : ℕ) : ℂ) * u + u = ((k + 2 : ℕ) : ℂ) * u := by push_cast; ring
        rwa [this] at hx3
      · have : ((k + 1 : ℕ) : ℂ) * u + u = ((k + 2 : ℕ) : ℂ) * u := by push_cast; ring
        rwa [this] at hy3

/-- Nonnegativity of `WeierstrassCurve.Affine.Point.naiveHeight`. -/
private lemma naiveHeight_nonneg {K : Type*} [Field K] [DecidableEq K]
    [Height.AdmissibleAbsValues K]
    {W : WeierstrassCurve.Affine K} (P : W.Point) :
    0 ≤ P.naiveHeight := by
  rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁]
  exact Height.zero_le_logHeight₁ _

/-- Quadratic naive height bound for linear combinations `j • P + k • Q`. -/
private lemma naiveHeight_add_nsmul_le {K : Type*} [Field K] [DecidableEq K]
    [Height.AdmissibleAbsValues K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P Q : W.Point) (j k : ℕ),
      (j • P + k • Q).naiveHeight ≤
        2 * ((j : ℝ) ^ 2 * (P.naiveHeight + C / 2) +
             (k : ℝ) ^ 2 * (Q.naiveHeight + C / 2)) + C := by
  obtain ⟨C₁, hC₁⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W
  obtain ⟨C₂, _, hC₂⟩ := HeightQuadCore.naiveHeight_nsmul_le W
  let C : ℝ := max (max C₁ 0) C₂
  have hC_nn : 0 ≤ C := le_trans (le_max_right C₁ 0) (le_max_left _ _)
  have hC₁_le : C₁ ≤ C := (le_max_left C₁ 0).trans (le_max_left _ _)
  have hC₂_le : C₂ ≤ C := le_max_right _ _
  refine ⟨C, hC_nn, fun P Q j k => ?_⟩
  have hpar := (abs_le.mp (hC₁ (j • P) (k • Q))).2
  have hsub_nn : 0 ≤ (j • P - k • Q).naiveHeight := naiveHeight_nonneg _
  have hj := hC₂ P j
  have hk := hC₂ Q k
  have hj' : (j • P).naiveHeight ≤ (j : ℝ) ^ 2 * (P.naiveHeight + C / 2) :=
    hj.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  have hk' : (k • Q).naiveHeight ≤ (k : ℝ) ^ 2 * (Q.naiveHeight + C / 2) :=
    hk.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  linarith

/-- Complex-valued version of `PointGridCore.multiplier_bound`. -/
private lemma multiplier_bound_complex {Y Z σ : ℂ} {C₁ C₂ c₃ C₄ K : ℝ} {e : ℕ}
    (hC₁ : 1 ≤ C₁) (hc₃ : 0 < c₃)
    (hY : ‖Y‖ ≤ C₁ * Real.exp (C₂ * K ^ e))
    (hZ : ‖Z‖ ≤ C₁ * Real.exp (C₂ * K ^ e))
    (hσ : c₃ * Real.exp (-(C₄ * K ^ e)) ≤ ‖σ‖) :
    ‖Y * Z / σ ^ 3‖ ≤
      max 1 (C₁ ^ 2 * c₃⁻¹ ^ 3) * Real.exp ((2 * C₂ + 3 * C₄) * K ^ e) := by
  have h := PointGridCore.multiplier_bound (Y := ‖Y‖) (Z := ‖Z‖) (σ := ‖σ‖) (e := e)
    hC₁ hc₃
    (by rwa [abs_of_nonneg (norm_nonneg Y)])
    (by rwa [abs_of_nonneg (norm_nonneg Z)])
    (by rwa [abs_of_nonneg (norm_nonneg σ)])
  have heq : ‖Y * Z / σ ^ 3‖ = |‖Y‖ * ‖Z‖ / ‖σ‖ ^ 3| := by
    rw [norm_div, norm_mul, norm_pow, abs_of_nonneg (by positivity)]
  rwa [heq]

/-- Step 3 of Section 7: choosing `R_2 K = C_0 * K^(e/2) + 4` and an explicit `C_tot > 0`
    guarantees `c_Φ K^e + log C_Φ + log C_Θ + c_Θ (R_2 K)^2 ≤ C_tot K^e` for all `K ≥ 4`. -/
private lemma step3_total_bound {e : ℕ} (he : e = 1 ∨ e = 2)
    {C_0 C_Φ c_Φ C_Θ c_Θ : ℝ}
    (hC_0 : 0 < C_0) (hC_Φ : 1 ≤ C_Φ) (hc_Φ : 0 < c_Φ)
    (hC_Θ : 1 ≤ C_Θ) (hc_Θ : 0 < c_Θ) :
    let R_2 : ℕ → ℝ := fun K => C_0 * (K : ℝ) ^ ((e : ℝ) / 2) + 4
    let C_tot : ℝ := c_Φ + Real.log C_Φ + Real.log C_Θ + c_Θ * (2 * C_0 ^ 2 + 8) + 1
    0 < C_tot ∧ (∀ K : ℕ, 1 ≤ R_2 K) ∧
      (∀ K : ℕ, 4 ≤ K →
        c_Φ * (K : ℝ) ^ e + Real.log C_Φ + Real.log C_Θ + c_Θ * (R_2 K) ^ 2 ≤
          C_tot * (K : ℝ) ^ e) := by
  intro R_2 C_tot
  have hlogΦ_nn : 0 ≤ Real.log C_Φ := Real.log_nonneg hC_Φ
  have hlogΘ_nn : 0 ≤ Real.log C_Θ := Real.log_nonneg hC_Θ
  have hCtot_pos : 0 < C_tot := by
    dsimp [C_tot]; positivity
  have hR2_ge1 : ∀ K : ℕ, 1 ≤ R_2 K := by
    intro K
    have hnn : 0 ≤ C_0 * (K : ℝ) ^ ((e : ℝ) / 2) :=
      mul_nonneg hC_0.le (Real.rpow_nonneg (Nat.cast_nonneg K) _)
    dsimp [R_2]; linarith
  refine ⟨hCtot_pos, hR2_ge1, fun K hK => ?_⟩
  have hKR_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKR_ge4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKe_ge4 : (4 : ℝ) ≤ (K : ℝ) ^ e := by
    rcases he with rfl | rfl
    · simpa using hKR_ge4
    · nlinarith
  have hKe_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ e := by linarith
  have hrpow_sq : ((K : ℝ) ^ ((e : ℝ) / 2)) ^ 2 = (K : ℝ) ^ e := by
    rw [← Real.rpow_natCast ((K : ℝ) ^ ((e : ℝ) / 2)) 2,
      ← Real.rpow_mul hKR_pos.le]
    have hmul : (e : ℝ) / 2 * (2 : ℕ) = (e : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]
  have hR2_sq : (R_2 K) ^ 2 ≤ (2 * C_0 ^ 2 + 8) * (K : ℝ) ^ e := by
    set x := C_0 * (K : ℝ) ^ ((e : ℝ) / 2)
    have h1 : (x + 4) ^ 2 ≤ 2 * x ^ 2 + 32 := by nlinarith [sq_nonneg (x - 4)]
    have h2 : x ^ 2 = C_0 ^ 2 * (K : ℝ) ^ e := by
      dsimp [x]; rw [mul_pow, hrpow_sq]
    dsimp [R_2]
    nlinarith [h1, h2]
  have hcΘ_term : c_Θ * (R_2 K) ^ 2 ≤ c_Θ * (2 * C_0 ^ 2 + 8) * (K : ℝ) ^ e := by
    nlinarith [hR2_sq]
  have hlog_term : Real.log C_Φ + Real.log C_Θ ≤ (Real.log C_Φ + Real.log C_Θ) * (K : ℝ) ^ e := by
    nlinarith
  dsimp [C_tot]
  nlinarith

/-! ## Section 2: Unified `EllipticGridPackage` Structure -/

/-- Grid cardinality `K = L_grid²` in the CM case (`e = 1`) and `K = L_grid` in the non-CM case (`e = 2`). -/
def gridCard (e L_grid : ℕ) : ℕ :=
  if e = 1 then L_grid ^ 2 else L_grid

/-- Unified **Point Grid + Multiplier + Analytic Constants** package (Section 3 & Section 7)
    covering all four cases `e ∈ {1, 2}` × `{non-torsion, period}`. -/
structure EllipticGridPackage (A B : ℤ) (L : PeriodPair) (u : ℝ) (e : ℕ) where
  /-- Ground field `F ⊆ ℂ`: `⊥` (`ℚ`) when `e = 2`, or the CM imaginary quadratic field when `e = 1`. -/
  F : Subfield ℂ
  /-- Ground-field classification witnesses (`e = 1`: CM imaginary quadratic; `e = 2`: `ℚ`). -/
  hF_imagQuad : e = 1 → IsImaginaryQuadraticField F
  hF_rat : e = 2 → F = ⊥
  /-- Fixed basepoint (`0` in the non-torsion cases; non-2-torsion basepoint `z₀` in the period cases). -/
  x0 : ℂ
  /-- Curve / point / analytic constants. -/
  C_0 : ℝ
  C_1 : ℝ
  C_2 : ℝ
  c_3 : ℝ
  C_4 : ℝ
  C_Φ : ℝ
  c_Φ : ℝ
  C_Θ : ℝ
  c_Θ : ℝ
  C_tot : ℝ
  r_E' : ℝ
  c_τ : ℝ
  C_ε : ℕ → ℝ
  R_2 : ℕ → ℝ
  /-- Positivity and lower-bound witnesses for all constants. -/
  hC_0 : 0 < C_0
  hC_1 : 1 ≤ C_1
  hC_2 : 0 < C_2
  hc_3 : 0 < c_3
  hC_4 : 0 < C_4
  hC_Φ : 1 ≤ C_Φ
  hc_Φ : 0 < c_Φ
  hC_Θ : 1 ≤ C_Θ
  hc_Θ : 0 < c_Θ
  hC_tot : 0 < C_tot
  hr_E' : 0 < r_E'
  hc_τ : 0 < c_τ
  hC_ε : ∀ K : ℕ, 0 < C_ε K
  hR_2 : ∀ K : ℕ, 1 ≤ R_2 K
  /-- Global Weierstrass theta growth bound with `(C_Θ, c_Θ)`. -/
  htheta : ∀ w : ℂ,
    max ‖WeierstrassSigma.Theta0 L w‖
      (max ‖WeierstrassSigma.Theta1 L w‖ ‖WeierstrassSigma.Theta2 L w‖) ≤
    C_Θ * Real.exp (c_Θ * ‖w‖ ^ 2)
  /-- Formal-group analyticity radius `r_E' ≤ rE A B`. -/
  hr_E'_le : r_E' ≤ FormalGroupAnalytic.rE A B
  /-- Step 3 of Section 7: total exponent closure for all `K ≥ 4`. -/
  hstep3 : ∀ K : ℕ, 4 ≤ K →
    c_Φ * (K : ℝ) ^ e + Real.log C_Φ + Real.log C_Θ + c_Θ * (R_2 K) ^ 2 ≤
      C_tot * (K : ℝ) ^ e
  /-- For every `L_grid ≥ 2`, a finite multiplier grid `Λ_grid` of cardinality `K = gridCard e L_grid`,
      centres `z_λ`, and integral projective representatives `Q_λ = (X_λ, Y_λ, Z_λ)`. -/
  grid_exists : ∀ L_grid : ℕ, 2 ≤ L_grid →
    let K := gridCard e L_grid
    ∃ (Λ_grid : Finset ℂ) (z_of : ℂ → ℂ) (X_of Y_of Z_of : ℂ → ℂ),
      Λ_grid.card = K ∧
      (∀ lam ∈ Λ_grid,
        IsIntegral ℤ lam ∧
        lam ∈ F ∧
        ‖lam‖ ≤ c_τ * (K : ℝ) ^ ((e : ℝ) / 2) ∧
        z_of lam = x0 + lam * (u : ℂ) ∧
        z_of lam ∉ L.lattice ∧
        ‖z_of lam‖ ≤ C_0 * (K : ℝ) ^ ((e : ℝ) / 2) ∧
        c_3 * Real.exp (-(C_4 * (K : ℝ) ^ e)) ≤ ‖WeierstrassSigma.sigma L (z_of lam)‖ ∧
        IsIntegral ℤ (X_of lam) ∧
        IsIntegral ℤ (Y_of lam) ∧
        IsIntegral ℤ (Z_of lam) ∧
        X_of lam ∈ F ∧
        (x0 = 0 → Y_of lam ∈ F) ∧
        Z_of lam ∈ F ∧
        Y_of lam ≠ 0 ∧
        Z_of lam ≠ 0 ∧
        X_of lam / Z_of lam = L.weierstrassP (z_of lam) ∧
        Y_of lam / Z_of lam = L.derivWeierstrassP (z_of lam) / 2 ∧
        max ‖X_of lam‖ (max ‖Y_of lam‖ ‖Z_of lam‖) ≤ C_1 * Real.exp (C_2 * (K : ℝ) ^ e) ∧
        ‖Y_of lam * Z_of lam / (WeierstrassSigma.sigma L (z_of lam)) ^ 3‖ ≤
          C_Φ * Real.exp (c_Φ * (K : ℝ) ^ e))

/-! ## Section 3: Existence of `EllipticGridPackage` in All Four Cases -/

/-- **Case 1 (`e = 2`, period case):** Non-CM period grid assembly using `PeriodCaseCore` and
    `PeriodInterpolationBridge`. -/
theorem gridPackage_nonCM_period (A B : ℤ) (L : PeriodPair)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (u : ℝ) (_hu_ne : u ≠ 0) (hu_lat : (u : ℂ) ∈ L.lattice) :
    ∃ pkg : EllipticGridPackage A B L u 2, pkg.F = ⊥ := by
  obtain ⟨x₀, _, _, hx₀_ne⟩ := PeriodCaseCore.exists_non_two_torsion_basepoint A B
  obtain ⟨z₀, hz₀_not, hz₀_P⟩ := exists_weierstrassP_eq L (x₀ : ℂ)
  let X₀ : ℂ := (x₀ : ℂ)
  let Y₀ : ℂ := L.derivWeierstrassP z₀ / 2
  let Z₀ : ℂ := 1
  have hY₀_sq : Y₀ ^ 2 = ((x₀ ^ 3 + A * x₀ + B : ℤ) : ℂ) := by
    have hsq := L.derivWeierstrassP_sq z₀ hz₀_not
    rw [hg₂, hg₃, hz₀_P] at hsq
    dsimp [Y₀]
    push_cast
    linear_combination hsq / 4
  have hY₀_ne : Y₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hY₀_sq
    have : ((x₀ ^ 3 + A * x₀ + B : ℤ) : ℂ) = 0 := hY₀_sq.symm
    exact hx₀_ne (by exact_mod_cast this)
  have hX₀_int : IsIntegral ℤ X₀ := isIntegral_intCast x₀
  have hY₀_int : IsIntegral ℤ Y₀ := isIntegral_of_sq_int hY₀_sq
  have hZ₀_int : IsIntegral ℤ Z₀ := isIntegral_one
  let C_0 : ℝ := ‖z₀‖ + |u| + 1
  have hC_0 : 0 < C_0 := by dsimp [C_0]; positivity
  let C_1 : ℝ := max 1 (max ‖X₀‖ (max ‖Y₀‖ ‖Z₀‖))
  have hC_1 : 1 ≤ C_1 := le_max_left _ _
  let C_2 : ℝ := 1
  have hC_2 : 0 < C_2 := zero_lt_one
  obtain ⟨c_3, hc_3, C_4, hC_4, hσ_shift⟩ :=
    PeriodCaseCore.sigma_lower_bound_period_shift L z₀ hz₀_not C_0
  let C_Φ : ℝ := max 1 (C_1 ^ 2 * c_3⁻¹ ^ 3)
  have hC_Φ : 1 ≤ C_Φ := le_max_left _ _
  let c_Φ : ℝ := 2 * C_2 + 3 * C_4
  have hc_Φ : 0 < c_Φ := by dsimp [c_Φ]; positivity
  obtain ⟨C_Θ, hC_Θ, c_Θ, hc_Θ, htheta⟩ := WeierstrassSigma.theta_growth_bound L
  obtain ⟨hC_tot, hR_2, hstep3⟩ :=
    step3_total_bound (e := 2) (Or.inr rfl) hC_0 hC_Φ hc_Φ hC_Θ hc_Θ
  let R_2 : ℕ → ℝ := fun K => C_0 * (K : ℝ) ^ (((2 : ℕ) : ℝ) / 2) + 4
  let C_tot : ℝ := c_Φ + Real.log C_Φ + Real.log C_Θ + c_Θ * (2 * C_0 ^ 2 + 8) + 1
  let c_τ : ℝ := 1
  let C_ε : ℕ → ℝ := fun K => c_τ * (K : ℝ) ^ (((2 : ℕ) : ℝ) / 2) + 2
  refine ⟨{
    F := ⊥
    hF_imagQuad := by intro h; omega
    hF_rat := fun _ => rfl
    x0 := z₀
    C_0 := C_0
    C_1 := C_1
    C_2 := C_2
    c_3 := c_3
    C_4 := C_4
    C_Φ := C_Φ
    c_Φ := c_Φ
    C_Θ := C_Θ
    c_Θ := c_Θ
    C_tot := C_tot
    r_E' := FormalGroupAnalytic.rE A B
    c_τ := c_τ
    C_ε := C_ε
    R_2 := R_2
    hC_0 := hC_0
    hC_1 := hC_1
    hC_2 := hC_2
    hc_3 := hc_3
    hC_4 := hC_4
    hC_Φ := hC_Φ
    hc_Φ := hc_Φ
    hC_Θ := hC_Θ
    hc_Θ := hc_Θ
    hC_tot := hC_tot
    hr_E' := FormalGroupAnalytic.rE_pos A B
    hc_τ := zero_lt_one
    hC_ε := fun K => by
      dsimp [C_ε, c_τ]
      have : 0 ≤ (K : ℝ) ^ (((2 : ℕ) : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg K) _
      linarith
    hR_2 := hR_2
    htheta := htheta
    hr_E'_le := le_rfl
    hstep3 := hstep3
    grid_exists := fun L_grid hL => by
      dsimp [gridCard]
      let Λ_grid : Finset ℂ := (Finset.Icc 1 L_grid).image (fun n : ℕ => (n : ℂ))
      refine ⟨Λ_grid, fun lam => z₀ + lam * (u : ℂ), fun _ => X₀, fun _ => Y₀, fun _ => Z₀, ?_, ?_⟩
      · have hcard := PeriodInterpolationBridge.period_centres_card_nonCM (r := (1 : ℚ)) one_ne_zero L_grid
        simpa [Λ_grid] using hcard
      · intro lam hlam
        rcases Finset.mem_image.mp hlam with ⟨n, hn, rfl⟩
        have hn_le : n ≤ L_grid := (Finset.mem_Icc.mp hn).2
        have hK_ge1 : (1 : ℝ) ≤ (L_grid : ℝ) := by exact_mod_cast (by omega : 1 ≤ L_grid)
        have hrpow1 : ((L_grid : ℝ) ^ (((2 : ℕ) : ℝ) / 2)) = (L_grid : ℝ) := by norm_num
        have hlam_norm : ‖(n : ℂ)‖ ≤ c_τ * (L_grid : ℝ) ^ (((2 : ℕ) : ℝ) / 2) := by
          rw [hrpow1, Complex.norm_natCast]
          dsimp [c_τ]; rw [one_mul]; exact_mod_cast hn_le
        have hlam_pres : ∀ z ∈ L.lattice, (n : ℂ) * z ∈ L.lattice := by
          intro z hz
          simpa [nsmul_eq_mul] using L.lattice.nsmul_mem hz n
        have hz_not : z₀ + (n : ℂ) * (u : ℂ) ∉ L.lattice := by
          intro hm
          have hsub := L.lattice.sub_mem hm (hlam_pres (u : ℂ) hu_lat)
          simp at hsub; exact hz₀_not hsub
        have hz_norm : ‖z₀ + (n : ℂ) * (u : ℂ)‖ ≤ C_0 * (L_grid : ℝ) ^ (((2 : ℕ) : ℝ) / 2) := by
          rw [hrpow1]
          calc ‖z₀ + (n : ℂ) * (u : ℂ)‖
              ≤ ‖z₀‖ + ‖(n : ℂ) * (u : ℂ)‖ := norm_add_le _ _
            _ = ‖z₀‖ + (n : ℝ) * |u| := by
                rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ ‖z₀‖ + (L_grid : ℝ) * |u| := by gcongr
            _ ≤ (‖z₀‖ + |u| + 1) * (L_grid : ℝ) := by
                nlinarith [norm_nonneg z₀, abs_nonneg u]
        have hσ_lb : c_3 * Real.exp (-(C_4 * (L_grid : ℝ) ^ 2)) ≤
            ‖WeierstrassSigma.sigma L (z₀ + (n : ℂ) * (u : ℂ))‖ :=
          hσ_shift 2 (L_grid : ℝ) hK_ge1 (u : ℂ) (n : ℂ) hu_lat hlam_pres hz_norm
        have hshift := PeriodCaseCore.weierstrassP_period_shift L z₀ (u : ℂ) (n : ℂ) hu_lat hlam_pres
        have hcoord : max ‖X₀‖ (max ‖Y₀‖ ‖Z₀‖) ≤ C_1 * Real.exp (C_2 * (L_grid : ℝ) ^ 2) := by
          have h1 : max ‖X₀‖ (max ‖Y₀‖ ‖Z₀‖) ≤ C_1 := le_max_right _ _
          have hexp : 1 ≤ Real.exp (C_2 * (L_grid : ℝ) ^ 2) := Real.one_le_exp (by positivity)
          nlinarith
        have hY_le : ‖Y₀‖ ≤ C_1 * Real.exp (C_2 * (L_grid : ℝ) ^ 2) :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hcoord
        have hZ_le : ‖Z₀‖ ≤ C_1 * Real.exp (C_2 * (L_grid : ℝ) ^ 2) :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hcoord
        refine ⟨isIntegral_natCast n, natCast_mem (⊥ : Subfield ℂ) n, hlam_norm,
          rfl, hz_not, hz_norm, hσ_lb, hX₀_int, hY₀_int, hZ₀_int,
          intCast_mem (⊥ : Subfield ℂ) x₀,
          fun h0 => absurd (h0 ▸ L.lattice.zero_mem) hz₀_not,
          (⊥ : Subfield ℂ).one_mem,
          hY₀_ne, one_ne_zero,
          ?_, ?_, hcoord, multiplier_bound_complex hC_1 hc_3 hY_le hZ_le hσ_lb⟩
        · rw [hshift.1]; simp [X₀, Z₀, hz₀_P]
        · rw [hshift.2]; simp [Y₀, Z₀]
  }, rfl⟩

/-- **Case 2 (`e = 1`, period case):** CM period grid assembly using `PeriodCaseCore` and
    `PeriodInterpolationBridge`. -/
theorem gridPackage_CM_period (A B : ℤ) (L : PeriodPair)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (F : Subfield ℂ) (hF : IsImaginaryQuadraticField F)
    (α : ℂ) (hαF : α ∈ F) (hαim : α.im ≠ 0)
    (hαL : ∀ z ∈ L.lattice, α * z ∈ L.lattice)
    (u : ℝ) (_hu_ne : u ≠ 0) (hu_lat : (u : ℂ) ∈ L.lattice) :
    ∃ pkg : EllipticGridPackage A B L u 1, pkg.F = F := by
  have hα_int : IsIntegral ℤ α := isIntegral_of_preserves_lattice L hαL
  obtain ⟨x₀, _, _, hx₀_ne⟩ := PeriodCaseCore.exists_non_two_torsion_basepoint A B
  obtain ⟨z₀, hz₀_not, hz₀_P⟩ := exists_weierstrassP_eq L (x₀ : ℂ)
  let X₀ : ℂ := (x₀ : ℂ)
  let Y₀ : ℂ := L.derivWeierstrassP z₀ / 2
  let Z₀ : ℂ := 1
  have hY₀_sq : Y₀ ^ 2 = ((x₀ ^ 3 + A * x₀ + B : ℤ) : ℂ) := by
    have hsq := L.derivWeierstrassP_sq z₀ hz₀_not
    rw [hg₂, hg₃, hz₀_P] at hsq
    dsimp [Y₀]; push_cast; linear_combination hsq / 4
  have hY₀_ne : Y₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hY₀_sq
    exact hx₀_ne (by exact_mod_cast hY₀_sq.symm)
  have hX₀_int : IsIntegral ℤ X₀ := isIntegral_intCast x₀
  have hY₀_int : IsIntegral ℤ Y₀ := isIntegral_of_sq_int hY₀_sq
  have hZ₀_int : IsIntegral ℤ Z₀ := isIntegral_one
  let c_τ : ℝ := 1 + ‖α‖
  have hc_τ : 0 < c_τ := by dsimp [c_τ]; positivity
  let C_0 : ℝ := ‖z₀‖ + c_τ * |u| + 1
  have hC_0 : 0 < C_0 := by dsimp [C_0]; positivity
  let C_1 : ℝ := max 1 (max ‖X₀‖ (max ‖Y₀‖ ‖Z₀‖))
  have hC_1 : 1 ≤ C_1 := le_max_left _ _
  let C_2 : ℝ := 1
  have hC_2 : 0 < C_2 := zero_lt_one
  obtain ⟨c_3, hc_3, C_4, hC_4, hσ_shift⟩ :=
    PeriodCaseCore.sigma_lower_bound_period_shift L z₀ hz₀_not C_0
  let C_Φ : ℝ := max 1 (C_1 ^ 2 * c_3⁻¹ ^ 3)
  have hC_Φ : 1 ≤ C_Φ := le_max_left _ _
  let c_Φ : ℝ := 2 * C_2 + 3 * C_4
  have hc_Φ : 0 < c_Φ := by dsimp [c_Φ]; positivity
  obtain ⟨C_Θ, hC_Θ, c_Θ, hc_Θ, htheta⟩ := WeierstrassSigma.theta_growth_bound L
  obtain ⟨hC_tot, hR_2, hstep3⟩ :=
    step3_total_bound (e := 1) (Or.inl rfl) hC_0 hC_Φ hc_Φ hC_Θ hc_Θ
  let R_2 : ℕ → ℝ := fun K => C_0 * (K : ℝ) ^ (((1 : ℕ) : ℝ) / 2) + 4
  let C_tot : ℝ := c_Φ + Real.log C_Φ + Real.log C_Θ + c_Θ * (2 * C_0 ^ 2 + 8) + 1
  let C_ε : ℕ → ℝ := fun K => c_τ * (K : ℝ) ^ (((1 : ℕ) : ℝ) / 2) + 2
  refine ⟨{
    F := F
    hF_imagQuad := fun _ => hF
    hF_rat := by intro h; omega
    x0 := z₀
    C_0 := C_0
    C_1 := C_1
    C_2 := C_2
    c_3 := c_3
    C_4 := C_4
    C_Φ := C_Φ
    c_Φ := c_Φ
    C_Θ := C_Θ
    c_Θ := c_Θ
    C_tot := C_tot
    r_E' := FormalGroupAnalytic.rE A B
    c_τ := c_τ
    C_ε := C_ε
    R_2 := R_2
    hC_0 := hC_0
    hC_1 := hC_1
    hC_2 := hC_2
    hc_3 := hc_3
    hC_4 := hC_4
    hC_Φ := hC_Φ
    hc_Φ := hc_Φ
    hC_Θ := hC_Θ
    hc_Θ := hc_Θ
    hC_tot := hC_tot
    hr_E' := FormalGroupAnalytic.rE_pos A B
    hc_τ := hc_τ
    hC_ε := fun K => by
      dsimp [C_ε]
      have : 0 ≤ c_τ * (K : ℝ) ^ (((1 : ℕ) : ℝ) / 2) :=
        mul_nonneg hc_τ.le (Real.rpow_nonneg (Nat.cast_nonneg K) _)
      linarith
    hR_2 := hR_2
    htheta := htheta
    hr_E'_le := le_rfl
    hstep3 := hstep3
    grid_exists := fun L_grid hL => by
      dsimp [gridCard]
      let Λ_grid : Finset ℂ :=
        ((Finset.Icc 1 L_grid) ×ˢ (Finset.Icc 1 L_grid)).image
          (fun p : ℕ × ℕ => (p.1 : ℂ) + (p.2 : ℂ) * α)
      refine ⟨Λ_grid, fun lam => z₀ + lam * (u : ℂ), fun _ => X₀, fun _ => Y₀, fun _ => Z₀, ?_, ?_⟩
      · have hcard := PeriodInterpolationBridge.period_centres_card_CM hαim (r := (1 : ℚ)) one_ne_zero L_grid
        simpa [Λ_grid] using hcard
      · intro lam hlam
        rcases Finset.mem_image.mp hlam with ⟨⟨j, k⟩, hjk, rfl⟩
        have hj_le : j ≤ L_grid := (Finset.mem_Icc.mp (Finset.mem_product.mp hjk).1).2
        have hk_le : k ≤ L_grid := (Finset.mem_Icc.mp (Finset.mem_product.mp hjk).2).2
        have hL_ge1 : (1 : ℝ) ≤ (L_grid : ℝ) := by exact_mod_cast (by omega : 1 ≤ L_grid)
        have hK_ge1 : (1 : ℝ) ≤ ((L_grid ^ 2 : ℕ) : ℝ) := by
          push_cast; nlinarith
        have hsqrt : (((L_grid ^ 2 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) = (L_grid : ℝ) := by
          push_cast
          rw [← Real.rpow_natCast (L_grid : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg L_grid)]
          norm_num
        have hlam_int : IsIntegral ℤ ((j : ℂ) + (k : ℂ) * α) :=
          (isIntegral_natCast j).add ((isIntegral_natCast k).mul hα_int)
        have hlam_F : (j : ℂ) + (k : ℂ) * α ∈ F :=
          F.add_mem (natCast_mem F j) (F.mul_mem (natCast_mem F k) hαF)
        have hlam_norm : ‖(j : ℂ) + (k : ℂ) * α‖ ≤
            c_τ * (((L_grid ^ 2 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) := by
          rw [hsqrt]
          calc ‖(j : ℂ) + (k : ℂ) * α‖
              ≤ ‖(j : ℂ)‖ + ‖(k : ℂ) * α‖ := norm_add_le _ _
            _ = (j : ℝ) + (k : ℝ) * ‖α‖ := by
                rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
            _ ≤ (L_grid : ℝ) + (L_grid : ℝ) * ‖α‖ := by gcongr
            _ = c_τ * (L_grid : ℝ) := by dsimp [c_τ]; ring
        have hlam_pres : ∀ z ∈ L.lattice, ((j : ℂ) + (k : ℂ) * α) * z ∈ L.lattice := by
          intro z hz
          have h1 : (j : ℂ) * z ∈ L.lattice := by
            simpa [nsmul_eq_mul] using L.lattice.nsmul_mem hz j
          have h2 : (k : ℂ) * (α * z) ∈ L.lattice := by
            simpa [nsmul_eq_mul] using L.lattice.nsmul_mem (hαL z hz) k
          have heq : ((j : ℂ) + (k : ℂ) * α) * z = (j : ℂ) * z + (k : ℂ) * (α * z) := by ring
          rw [heq]
          exact L.lattice.add_mem h1 h2
        have hz_not : z₀ + ((j : ℂ) + (k : ℂ) * α) * (u : ℂ) ∉ L.lattice := by
          intro hm
          have hsub := L.lattice.sub_mem hm (hlam_pres (u : ℂ) hu_lat)
          simp at hsub; exact hz₀_not hsub
        have hz_norm : ‖z₀ + ((j : ℂ) + (k : ℂ) * α) * (u : ℂ)‖ ≤
            C_0 * (((L_grid ^ 2 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) := by
          rw [hsqrt]
          have hlam_L : ‖(j : ℂ) + (k : ℂ) * α‖ ≤ c_τ * (L_grid : ℝ) := by
            rwa [hsqrt] at hlam_norm
          calc ‖z₀ + ((j : ℂ) + (k : ℂ) * α) * (u : ℂ)‖
              ≤ ‖z₀‖ + ‖((j : ℂ) + (k : ℂ) * α) * (u : ℂ)‖ := norm_add_le _ _
            _ = ‖z₀‖ + ‖(j : ℂ) + (k : ℂ) * α‖ * |u| := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ ‖z₀‖ + (c_τ * (L_grid : ℝ)) * |u| := by gcongr
            _ ≤ (‖z₀‖ + c_τ * |u| + 1) * (L_grid : ℝ) := by
                nlinarith [norm_nonneg z₀, abs_nonneg u]
        have hσ_lb : c_3 * Real.exp (-(C_4 * ((L_grid ^ 2 : ℕ) : ℝ) ^ 1)) ≤
            ‖WeierstrassSigma.sigma L (z₀ + ((j : ℂ) + (k : ℂ) * α) * (u : ℂ))‖ :=
          hσ_shift 1 ((L_grid ^ 2 : ℕ) : ℝ) hK_ge1 (u : ℂ) ((j : ℂ) + (k : ℂ) * α)
            hu_lat hlam_pres hz_norm
        have hshift := PeriodCaseCore.weierstrassP_period_shift L z₀ (u : ℂ)
          ((j : ℂ) + (k : ℂ) * α) hu_lat hlam_pres
        have hcoord : max ‖X₀‖ (max ‖Y₀‖ ‖Z₀‖) ≤ C_1 * Real.exp (C_2 * ((L_grid ^ 2 : ℕ) : ℝ) ^ 1) := by
          have h1 : max ‖X₀‖ (max ‖Y₀‖ ‖Z₀‖) ≤ C_1 := le_max_right _ _
          have hexp : 1 ≤ Real.exp (C_2 * ((L_grid ^ 2 : ℕ) : ℝ) ^ 1) := Real.one_le_exp (by positivity)
          nlinarith
        have hY_le : ‖Y₀‖ ≤ C_1 * Real.exp (C_2 * ((L_grid ^ 2 : ℕ) : ℝ) ^ 1) :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hcoord
        have hZ_le : ‖Z₀‖ ≤ C_1 * Real.exp (C_2 * ((L_grid ^ 2 : ℕ) : ℝ) ^ 1) :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hcoord
        refine ⟨hlam_int, hlam_F, hlam_norm, rfl, hz_not, hz_norm, hσ_lb,
          hX₀_int, hY₀_int, hZ₀_int,
          intCast_mem F x₀,
          fun h0 => absurd (h0 ▸ L.lattice.zero_mem) hz₀_not,
          F.one_mem,
          hY₀_ne, one_ne_zero,
          ?_, ?_, hcoord, multiplier_bound_complex hC_1 hc_3 hY_le hZ_le hσ_lb⟩
        · rw [hshift.1]; simp [X₀, Z₀, hz₀_P]
        · rw [hshift.2]; simp [Y₀, Z₀]
  }, rfl⟩

/-- **Case 3 (`e = 2`, non-torsion case):** Non-CM infinite-order grid assembly using
    `HeightQuadCore`, `PointGridCore`, `CMRationality`, and `WeierstrassSigma`. -/
theorem gridPackage_nonCM_nontors (A B : ℤ) (L : PeriodPair)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (u : ℝ) (hu_nontors : ∀ n : ℤ, n ≠ 0 → ((n : ℂ) * (u : ℂ)) ∉ L.lattice)
    (x_P y_P : ℚ) (hx_P : (x_P : ℂ) = L.weierstrassP u)
    (hy_P : (y_P : ℂ) = L.derivWeierstrassP u / 2) :
    ∃ pkg : EllipticGridPackage A B L u 2, pkg.F = ⊥ := by
  have : (CMRationality.shortWeierstrassCurve ℚ A B).IsElliptic :=
    shortWeierstrassCurve_isElliptic (algebraMap ℚ ℂ) A B L hg₂ hg₃
  have : (CMRationality.shortWeierstrassCurve ℚ A B).toAffine.IsElliptic := inferInstance
  have hu_not : (u : ℂ) ∉ L.lattice := by simpa using hu_nontors 1 one_ne_zero
  have hns_P : (CMRationality.shortWeierstrassCurve ℚ A B).toAffine.Nonsingular x_P y_P :=
    shortWeierstrassCurve_nonsingular (algebraMap ℚ ℂ) A B L hg₂ hg₃ hu_not
      (by simpa using hx_P) (by simpa using hy_P)
  let P : (CMRationality.shortWeierstrassCurve ℚ A B).toAffine.Point := .some x_P y_P hns_P
  obtain ⟨C_h, hCh_nn, hCh⟩ :=
    HeightQuadCore.naiveHeight_nsmul_le (CMRationality.shortWeierstrassCurve ℚ A B).toAffine
  let c_τ : ℝ := 2
  have hc_τ : 0 < c_τ := by norm_num
  let C_0 : ℝ := 2 * |u| + 1
  have hC_0 : 0 < C_0 := by dsimp [C_0]; positivity
  let C_1 : ℝ := 1 + |(A : ℝ)| + |(B : ℝ)|
  have hC_1 : 1 ≤ C_1 := by
    dsimp [C_1]; linarith [abs_nonneg (A : ℝ), abs_nonneg (B : ℝ)]
  let C_2 : ℝ := 16 * (P.naiveHeight + C_h / 2) + 1
  have hC_2 : 0 < C_2 := by
    have hP_nn : 0 ≤ P.naiveHeight := naiveHeight_nonneg P
    dsimp [C_2]; positivity
  obtain ⟨c_3, hc_3, C_4, hC_4, hσ_bound⟩ := WeierstrassSigma.sigma_lower_bound L C_0 C_1 C_2
  let C_Φ : ℝ := max 1 (C_1 ^ 2 * c_3⁻¹ ^ 3)
  have hC_Φ : 1 ≤ C_Φ := le_max_left _ _
  let c_Φ : ℝ := 2 * C_2 + 3 * C_4
  have hc_Φ : 0 < c_Φ := by dsimp [c_Φ]; positivity
  obtain ⟨C_Θ, hC_Θ, c_Θ, hc_Θ, htheta⟩ := WeierstrassSigma.theta_growth_bound L
  obtain ⟨hC_tot, hR_2, hstep3⟩ :=
    step3_total_bound (e := 2) (Or.inr rfl) hC_0 hC_Φ hc_Φ hC_Θ hc_Θ
  let R_2 : ℕ → ℝ := fun K => C_0 * (K : ℝ) ^ (((2 : ℕ) : ℝ) / 2) + 4
  let C_tot : ℝ := c_Φ + Real.log C_Φ + Real.log C_Θ + c_Θ * (2 * C_0 ^ 2 + 8) + 1
  let C_ε : ℕ → ℝ := fun K => c_τ * (K : ℝ) ^ (((2 : ℕ) : ℝ) / 2) + 2
  have hrep : ∀ n : ℕ, 1 ≤ n →
      ∃ X Y Z : ℂ,
        IsIntegral ℤ X ∧ IsIntegral ℤ Y ∧ IsIntegral ℤ Z ∧
        X ∈ (⊥ : Subfield ℂ) ∧ Y ∈ (⊥ : Subfield ℂ) ∧ Z ∈ (⊥ : Subfield ℂ) ∧
        Y ≠ 0 ∧ Z ≠ 0 ∧ 1 ≤ ‖Z‖ ∧
        X / Z = L.weierstrassP ((n : ℂ) * (u : ℂ)) ∧
        Y / Z = L.derivWeierstrassP ((n : ℂ) * (u : ℂ)) / 2 ∧
        max ‖X‖ (max ‖Y‖ ‖Z‖) ≤
          C_1 * Real.exp (4 * ((n : ℝ) ^ 2 * (P.naiveHeight + C_h / 2))) := by
    intro n hn
    have hlat : ∀ k : ℕ, 1 ≤ k → k ≤ n → ((k : ℂ) * (u : ℂ)) ∉ L.lattice := by
      intro k hk _
      exact_mod_cast hu_nontors (k : ℤ) (by omega)
    obtain ⟨xn, yn, hns_n, hpn, hxn, hyn⟩ :=
      expPoint_nsmul (algebraMap ℚ ℂ) A B L hg₂ hg₃ (by simpa using hx_P) (by simpa using hy_P) hn hlat
    have hxn' : (xn : ℂ) = L.weierstrassP ((n : ℂ) * (u : ℂ)) := by simpa using hxn
    have hyn' : (yn : ℂ) = L.derivWeierstrassP ((n : ℂ) * (u : ℂ)) / 2 := by simpa using hyn
    obtain ⟨X, Y, Z, hXi, hYi, hZi, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, ⟨z₀, hz₀⟩, hZne, hXZ, hYZ, hmax⟩ :=
      CMRationality.exists_integral_proj_rep_of_naiveHeight_rat A B xn yn hns_n
    have hZ_ge1 : 1 ≤ ‖Z‖ := by
      rw [← hz₀] at hZi hZne ⊢
      obtain ⟨m, hm⟩ := CMArithmeticCore.exists_int_of_rat_isIntegral hZi
      rw [← hm] at hZne ⊢
      have hm_ne : m ≠ 0 := by intro h0; subst h0; simp at hZne
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      simpa [Complex.norm_intCast] using h1
    have h2nu : 2 * ((n : ℂ) * (u : ℂ)) ∉ L.lattice := by
      have : 2 * ((n : ℂ) * (u : ℂ)) = ((2 * (n : ℤ) : ℤ) : ℂ) * (u : ℂ) := by push_cast; ring
      rw [this]; exact hu_nontors (2 * n) (by omega)
    have hYne : Y ≠ 0 := by
      intro h0
      have hP'0 : L.derivWeierstrassP ((n : ℂ) * (u : ℂ)) = 0 := by
        have h1 : L.derivWeierstrassP ((n : ℂ) * (u : ℂ)) / 2 = 0 := by
          rw [← hyn', ← hYZ, h0, zero_div]
        linear_combination 2 * h1
      exact h2nu ((derivWeierstrassP_eq_zero_iff L (hlat n hn le_rfl)).mp hP'0)
    have hht : (WeierstrassCurve.Affine.Point.some xn yn hns_n).naiveHeight ≤
        (n : ℝ) ^ 2 * (P.naiveHeight + C_h / 2) := by
      rw [← hpn]; exact hCh P n
    have hmax' : max ‖X‖ (max ‖Y‖ ‖Z‖) ≤
        C_1 * Real.exp (4 * ((n : ℝ) ^ 2 * (P.naiveHeight + C_h / 2))) := by
      refine hmax.trans ?_
      dsimp [C_1]
      gcongr
    exact ⟨X, Y, Z, hXi, hYi, hZi,
      by rw [← hx₀, Rat.cast_def]; exact (⊥ : Subfield ℂ).div_mem (intCast_mem _ _) (natCast_mem _ _),
      by rw [← hy₀, Rat.cast_def]; exact (⊥ : Subfield ℂ).div_mem (intCast_mem _ _) (natCast_mem _ _),
      by rw [← hz₀, Rat.cast_def]; exact (⊥ : Subfield ℂ).div_mem (intCast_mem _ _) (natCast_mem _ _),
      hYne, hZne, hZ_ge1, hXZ.trans hxn', hYZ.trans hyn', hmax'⟩
  refine ⟨{
    F := ⊥
    hF_imagQuad := by intro h; omega
    hF_rat := fun _ => rfl
    x0 := 0
    C_0 := C_0
    C_1 := C_1
    C_2 := C_2
    c_3 := c_3
    C_4 := C_4
    C_Φ := C_Φ
    c_Φ := c_Φ
    C_Θ := C_Θ
    c_Θ := c_Θ
    C_tot := C_tot
    r_E' := FormalGroupAnalytic.rE A B
    c_τ := c_τ
    C_ε := C_ε
    R_2 := R_2
    hC_0 := hC_0
    hC_1 := hC_1
    hC_2 := hC_2
    hc_3 := hc_3
    hC_4 := hC_4
    hC_Φ := hC_Φ
    hc_Φ := hc_Φ
    hC_Θ := hC_Θ
    hc_Θ := hc_Θ
    hC_tot := hC_tot
    hr_E' := FormalGroupAnalytic.rE_pos A B
    hc_τ := hc_τ
    hC_ε := fun K => by
      dsimp [C_ε, c_τ]
      have : 0 ≤ (K : ℝ) ^ (((2 : ℕ) : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg K) _
      linarith
    hR_2 := hR_2
    htheta := htheta
    hr_E'_le := le_rfl
    hstep3 := hstep3
    grid_exists := fun L_grid hL => by
      dsimp [gridCard]
      let S : Finset ℕ := Finset.Icc 1 (L_grid + 1)
      have hS_card : L_grid + 1 ≤ S.card := by simp [S]
      have hS_inj : Set.InjOn (fun n : ℕ => L.weierstrassP ((n : ℂ) * (u : ℂ))) (S : Set ℕ) := by
        intro j hj k hk heq
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hju : (j : ℂ) * (u : ℂ) ∉ L.lattice := by exact_mod_cast hu_nontors j (by omega)
        have hku : (k : ℂ) * (u : ℂ) ∉ L.lattice := by exact_mod_cast hu_nontors k (by omega)
        rcases (weierstrassP_eq_iff L hju hku).mp heq with hp | hm
        · have hsum : (((j : ℤ) + (k : ℤ) : ℤ) : ℂ) * (u : ℂ) ∈ L.lattice := by
            have : (((j : ℤ) + (k : ℤ) : ℤ) : ℂ) * (u : ℂ) = (j : ℂ) * (u : ℂ) + (k : ℂ) * (u : ℂ) := by
              push_cast; ring
            rwa [this]
          exact False.elim (hu_nontors ((j : ℤ) + (k : ℤ)) (by omega) hsum)
        · have hsub : (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (u : ℂ) ∈ L.lattice := by
            have : (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (u : ℂ) = (j : ℂ) * (u : ℂ) - (k : ℂ) * (u : ℂ) := by
              push_cast; ring
            rwa [this]
          by_contra hne
          exact hu_nontors ((j : ℤ) - (k : ℤ)) (by omega) hsub
      obtain ⟨Λ_nat, hΛ_sub, hΛ_card, _⟩ :=
        PointGridCore.exists_subset_avoiding_zero S (fun n : ℕ => L.weierstrassP ((n : ℂ) * (u : ℂ)))
          L_grid hS_card hS_inj
      let Λ_grid : Finset ℂ := Λ_nat.image (fun n : ℕ => (n : ℂ))
      choose Xn Yn Zn hXn_int hYn_int hZn_int hXn_F hYn_F hZn_F hYn_ne hZn_ne hZn_ge1 hXn_eq hYn_eq hXn_max using
        fun (n : ℕ) (hn : 1 ≤ n) => hrep n hn
      let X_of : ℂ → ℂ := fun lam => if h : ∃ n : ℕ, 1 ≤ n ∧ (n : ℂ) = lam
        then Xn h.choose h.choose_spec.1 else 0
      let Y_of : ℂ → ℂ := fun lam => if h : ∃ n : ℕ, 1 ≤ n ∧ (n : ℂ) = lam
        then Yn h.choose h.choose_spec.1 else 0
      let Z_of : ℂ → ℂ := fun lam => if h : ∃ n : ℕ, 1 ≤ n ∧ (n : ℂ) = lam
        then Zn h.choose h.choose_spec.1 else 1
      refine ⟨Λ_grid, fun lam => lam * (u : ℂ), X_of, Y_of, Z_of, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ Nat.cast_injective, hΛ_card]
      · intro lam hlam
        rcases Finset.mem_image.mp hlam with ⟨n, hn, rfl⟩
        have hnS : n ∈ S := hΛ_sub hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnS).1
        have hn_le : n ≤ L_grid + 1 := (Finset.mem_Icc.mp hnS).2
        have hn_le2 : (n : ℝ) ≤ 2 * (L_grid : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * L_grid)
        have hK_ge1 : (1 : ℝ) ≤ (L_grid : ℝ) := by exact_mod_cast (by omega : 1 ≤ L_grid)
        have hrpow1 : ((L_grid : ℝ) ^ (((2 : ℕ) : ℝ) / 2)) = (L_grid : ℝ) := by norm_num
        have hex : ∃ m : ℕ, 1 ≤ m ∧ (m : ℂ) = (n : ℂ) := ⟨n, hn1, rfl⟩
        have hch : hex.choose = n := Nat.cast_injective hex.choose_spec.2
        have hXeq : X_of (n : ℂ) = Xn hex.choose hex.choose_spec.1 := by simp only [X_of, hex, ↓reduceDIte]
        have hYeq : Y_of (n : ℂ) = Yn hex.choose hex.choose_spec.1 := by simp only [Y_of, hex, ↓reduceDIte]
        have hZeq : Z_of (n : ℂ) = Zn hex.choose hex.choose_spec.1 := by simp only [Z_of, hex, ↓reduceDIte]
        have hlam_norm : ‖(n : ℂ)‖ ≤ c_τ * (L_grid : ℝ) ^ (((2 : ℕ) : ℝ) / 2) := by
          rw [hrpow1, Complex.norm_natCast]; dsimp [c_τ]; exact hn_le2
        have hz_not : (n : ℂ) * (u : ℂ) ∉ L.lattice := by
          exact_mod_cast hu_nontors n (by omega)
        have hz_norm : ‖(n : ℂ) * (u : ℂ)‖ ≤ C_0 * (L_grid : ℝ) ^ (((2 : ℕ) : ℝ) / 2) := by
          rw [hrpow1, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
          calc (n : ℝ) * |u| ≤ (2 * (L_grid : ℝ)) * |u| := by gcongr
            _ ≤ (2 * |u| + 1) * (L_grid : ℝ) := by nlinarith [abs_nonneg u]
        have hcoord : max ‖X_of (n : ℂ)‖ (max ‖Y_of (n : ℂ)‖ ‖Z_of (n : ℂ)‖) ≤
            C_1 * Real.exp (C_2 * (L_grid : ℝ) ^ 2) := by
          rw [hXeq, hYeq, hZeq]
          refine (hXn_max hex.choose hex.choose_spec.1).trans ?_
          rw [hch]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by linarith)
          have hP_nn : 0 ≤ P.naiveHeight := naiveHeight_nonneg P
          have hsq : (n : ℝ) ^ 2 ≤ 4 * (L_grid : ℝ) ^ 2 := by nlinarith
          have hbase : 0 ≤ P.naiveHeight + C_h / 2 := by linarith
          dsimp [C_2]
          nlinarith
        have hP_le : ‖L.weierstrassP ((n : ℂ) * (u : ℂ))‖ ≤ C_1 * Real.exp (C_2 * (L_grid : ℝ) ^ 2) := by
          have h1 : X_of (n : ℂ) / Z_of (n : ℂ) = L.weierstrassP ((n : ℂ) * (u : ℂ)) := by
            rw [hXeq, hZeq, hXn_eq hex.choose hex.choose_spec.1, hch]
          have hZ1 : 1 ≤ ‖Z_of (n : ℂ)‖ := by rw [hZeq]; exact hZn_ge1 hex.choose hex.choose_spec.1
          rw [← h1, norm_div]
          calc ‖X_of (n : ℂ)‖ / ‖Z_of (n : ℂ)‖
              ≤ ‖X_of (n : ℂ)‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hZ1
            _ = ‖X_of (n : ℂ)‖ := div_one _
            _ ≤ C_1 * Real.exp (C_2 * (L_grid : ℝ) ^ 2) := (le_max_left _ _).trans hcoord
        have hσ_lb : c_3 * Real.exp (-(C_4 * (L_grid : ℝ) ^ 2)) ≤
            ‖WeierstrassSigma.sigma L ((n : ℂ) * (u : ℂ))‖ :=
          hσ_bound ((n : ℂ) * (u : ℂ)) (L_grid : ℝ) 2 hK_ge1 hz_not hP_le hz_norm
        have hY_le : ‖Y_of (n : ℂ)‖ ≤ C_1 * Real.exp (C_2 * (L_grid : ℝ) ^ 2) :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hcoord
        have hZ_le : ‖Z_of (n : ℂ)‖ ≤ C_1 * Real.exp (C_2 * (L_grid : ℝ) ^ 2) :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hcoord
        refine ⟨isIntegral_natCast n, natCast_mem (⊥ : Subfield ℂ) n, hlam_norm,
          by simp, hz_not, hz_norm, hσ_lb,
          by rw [hXeq]; exact hXn_int hex.choose hex.choose_spec.1,
          by rw [hYeq]; exact hYn_int hex.choose hex.choose_spec.1,
          by rw [hZeq]; exact hZn_int hex.choose hex.choose_spec.1,
          by rw [hXeq]; exact hXn_F hex.choose hex.choose_spec.1,
          fun _ => by rw [hYeq]; exact hYn_F hex.choose hex.choose_spec.1,
          by rw [hZeq]; exact hZn_F hex.choose hex.choose_spec.1,
          by rw [hYeq]; exact hYn_ne hex.choose hex.choose_spec.1,
          by rw [hZeq]; exact hZn_ne hex.choose hex.choose_spec.1,
          by rw [hXeq, hZeq, hXn_eq hex.choose hex.choose_spec.1, hch],
          by rw [hYeq, hZeq, hYn_eq hex.choose hex.choose_spec.1, hch],
          hcoord, multiplier_bound_complex hC_1 hc_3 hY_le hZ_le hσ_lb⟩
  }, rfl⟩

set_option maxHeartbeats 400000 in
/-- **Case 4 (`e = 1`, non-torsion case):** CM infinite-order grid assembly using
    `CMRationality`, `PeriodReduction`, `CMArithmeticCore`, `HeightQuadCore`, `PointGridCore`,
    and `WeierstrassSigma`. -/
theorem gridPackage_CM_nontors (A B : ℤ) (L : PeriodPair)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (F : Subfield ℂ) (hF : IsImaginaryQuadraticField F)
    (α : ℂ) (hαF : α ∈ F) (hαim : α.im ≠ 0)
    (hαL : ∀ z ∈ L.lattice, α * z ∈ L.lattice)
    (u : ℝ) (hu_nontors : ∀ n : ℤ, n ≠ 0 → ((n : ℂ) * (u : ℂ)) ∉ L.lattice)
    (x_P y_P : F) (hx_P : (x_P : ℂ) = L.weierstrassP u)
    (hy_P : (y_P : ℂ) = L.derivWeierstrassP u / 2) :
    ∃ pkg : EllipticGridPackage A B L u 1, pkg.F = F := by
  have : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by rw [hF.1]; norm_num)
  have : NumberField F := {}
  have : (CMRationality.shortWeierstrassCurve F A B).IsElliptic :=
    shortWeierstrassCurve_isElliptic F.subtype A B L hg₂ hg₃
  have : (CMRationality.shortWeierstrassCurve F A B).toAffine.IsElliptic := inferInstance
  have hα_int : IsIntegral ℤ α := isIntegral_of_preserves_lattice L hαL
  have hα_ne : α ≠ 0 := fun h0 => hαim (by simp [h0])
  have hfaith := PeriodReduction.cm_order_faithful_on_non_torsion hF L hαF hαim hαL hu_nontors
  have hu_not : (u : ℂ) ∉ L.lattice := by
    intro hm
    have := hfaith 1 0 (by simpa using hm)
    omega
  have hαu_not : α * (u : ℂ) ∉ L.lattice := by
    intro hm
    have := hfaith 0 1 (by simpa using hm)
    omega
  have hg₂F : L.g₂ ∈ F := by
    rw [hg₂]; exact F.mul_mem (F.neg_mem (ofNat_mem F 4)) (intCast_mem F A)
  have hg₃F : L.g₃ ∈ F := by
    rw [hg₃]; exact F.mul_mem (F.neg_mem (ofNat_mem F 4)) (intCast_mem F B)
  obtain ⟨hPαu_F, hP'αu_F⟩ :=
    CMRationality.cm_endomorphism_mem_subfield L F hg₂F hg₃F α hαF hα_ne hαL
      (u : ℂ) hu_not hαu_not (hx_P ▸ x_P.property) (hy_P ▸ y_P.property)
  let x_Q : F := ⟨L.weierstrassP (α * (u : ℂ)), hPαu_F⟩
  let y_Q : F := ⟨L.derivWeierstrassP (α * (u : ℂ)) / 2, hP'αu_F⟩
  have hns_P : (CMRationality.shortWeierstrassCurve F A B).toAffine.Nonsingular x_P y_P :=
    shortWeierstrassCurve_nonsingular F.subtype A B L hg₂ hg₃ hu_not hx_P hy_P
  have hns_Q : (CMRationality.shortWeierstrassCurve F A B).toAffine.Nonsingular x_Q y_Q :=
    shortWeierstrassCurve_nonsingular F.subtype A B L hg₂ hg₃ hαu_not rfl rfl
  let P : (CMRationality.shortWeierstrassCurve F A B).toAffine.Point := .some x_P y_P hns_P
  let Q : (CMRationality.shortWeierstrassCurve F A B).toAffine.Point := .some x_Q y_Q hns_Q
  obtain ⟨C_h, hCh_nn, hCh⟩ :=
    naiveHeight_add_nsmul_le (CMRationality.shortWeierstrassCurve F A B).toAffine
  let c_τ : ℝ := 2 * (1 + ‖α‖)
  have hc_τ : 0 < c_τ := by dsimp [c_τ]; positivity
  let C_0 : ℝ := c_τ * |u| + 1
  have hC_0 : 0 < C_0 := by dsimp [C_0]; positivity
  let C_1 : ℝ := 1 + |(A : ℝ)| + |(B : ℝ)|
  have hC_1 : 1 ≤ C_1 := by
    dsimp [C_1]; linarith [abs_nonneg (A : ℝ), abs_nonneg (B : ℝ)]
  let C_2 : ℝ := 32 * (P.naiveHeight + Q.naiveHeight + C_h) + 4 * C_h + 1
  have hC_2 : 0 < C_2 := by
    have hP_nn : 0 ≤ P.naiveHeight := naiveHeight_nonneg P
    have hQ_nn : 0 ≤ Q.naiveHeight := naiveHeight_nonneg Q
    dsimp [C_2]; positivity
  obtain ⟨c_3, hc_3, C_4, hC_4, hσ_bound⟩ := WeierstrassSigma.sigma_lower_bound L C_0 C_1 C_2
  let C_Φ : ℝ := max 1 (C_1 ^ 2 * c_3⁻¹ ^ 3)
  have hC_Φ : 1 ≤ C_Φ := le_max_left _ _
  let c_Φ : ℝ := 2 * C_2 + 3 * C_4
  have hc_Φ : 0 < c_Φ := by dsimp [c_Φ]; positivity
  obtain ⟨C_Θ, hC_Θ, c_Θ, hc_Θ, htheta⟩ := WeierstrassSigma.theta_growth_bound L
  obtain ⟨hC_tot, hR_2, hstep3⟩ :=
    step3_total_bound (e := 1) (Or.inl rfl) hC_0 hC_Φ hc_Φ hC_Θ hc_Θ
  let R_2 : ℕ → ℝ := fun K => C_0 * (K : ℝ) ^ (((1 : ℕ) : ℝ) / 2) + 4
  let C_tot : ℝ := c_Φ + Real.log C_Φ + Real.log C_Θ + c_Θ * (2 * C_0 ^ 2 + 8) + 1
  let C_ε : ℕ → ℝ := fun K => c_τ * (K : ℝ) ^ (((1 : ℕ) : ℝ) / 2) + 2
  have hrep : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k →
      let z := ((j : ℂ) + (k : ℂ) * α) * (u : ℂ)
      ∃ X Y Z : ℂ,
        IsIntegral ℤ X ∧ IsIntegral ℤ Y ∧ IsIntegral ℤ Z ∧
        X ∈ F ∧ Y ∈ F ∧ Z ∈ F ∧
        Y ≠ 0 ∧ Z ≠ 0 ∧ 1 ≤ ‖Z‖ ∧
        X / Z = L.weierstrassP z ∧
        Y / Z = L.derivWeierstrassP z / 2 ∧
        max ‖X‖ (max ‖Y‖ ‖Z‖) ≤
          C_1 * Real.exp (4 * (2 * ((j : ℝ) ^ 2 * (P.naiveHeight + C_h / 2) +
            (k : ℝ) ^ 2 * (Q.naiveHeight + C_h / 2)) + C_h)) := by
    intro j k hj hk z
    have hlat_j : ∀ m : ℕ, 1 ≤ m → m ≤ j → ((m : ℂ) * (u : ℂ)) ∉ L.lattice := by
      intro m hm _ hmem
      have := hfaith (m : ℤ) 0 (by simpa using hmem)
      omega
    have hlat_k : ∀ m : ℕ, 1 ≤ m → m ≤ k → ((m : ℂ) * (α * (u : ℂ))) ∉ L.lattice := by
      intro m hm _ hmem
      have hmem' : (((0 : ℤ) : ℂ) + ((m : ℤ) : ℂ) * α) * (u : ℂ) ∈ L.lattice := by
        have : (((0 : ℤ) : ℂ) + ((m : ℤ) : ℂ) * α) * (u : ℂ) = (m : ℂ) * (α * (u : ℂ)) := by
          push_cast; ring
        rwa [this]
      have := hfaith 0 (m : ℤ) hmem'
      omega
    obtain ⟨xj, yj, hns_j, hpj, hxj, hyj⟩ :=
      expPoint_nsmul F.subtype A B L hg₂ hg₃ hx_P hy_P hj hlat_j
    obtain ⟨xk, yk, hns_k, hpk, hxk, hyk⟩ :=
      expPoint_nsmul F.subtype A B L hg₂ hg₃ (x := x_Q) (y := y_Q) (hns := hns_Q) rfl rfl hk hlat_k
    have hjk_not : ((j : ℂ) * (u : ℂ)) + ((k : ℂ) * (α * (u : ℂ))) ∉ L.lattice := by
      intro hmem
      have hmem' : (((j : ℤ) : ℂ) + ((k : ℤ) : ℂ) * α) * (u : ℂ) ∈ L.lattice := by
        have : (((j : ℤ) : ℂ) + ((k : ℤ) : ℂ) * α) * (u : ℂ) =
            (j : ℂ) * (u : ℂ) + (k : ℂ) * (α * (u : ℂ)) := by push_cast; ring
        rwa [this]
      have := hfaith (j : ℤ) (k : ℤ) hmem'
      omega
    obtain ⟨xjk, yjk, hns_jk, hpjk, hxjk, hyjk⟩ :=
      expPoint_add F.subtype A B L hg₂ hg₃ (hlat_j j hj le_rfl) (hlat_k k hk le_rfl) hjk_not
        hxj hyj hxk hyk
    obtain ⟨X, Y, Z, hXi, hYi, hZi, hXF, hYF, hZF, hZne, hXZ, hYZ, hmax⟩ :=
      CMRationality.exists_integral_proj_rep_of_naiveHeight_imagQuad F hF A B xjk yjk hns_jk
    have hZ_ge1 : 1 ≤ ‖Z‖ :=
      CMArithmeticCore.one_le_norm_of_isIntegral_imagQuad hF hZF hZi hZne
    have hz_eq : ((j : ℂ) * (u : ℂ)) + ((k : ℂ) * (α * (u : ℂ))) = z := by dsimp [z]; ring
    have hz_not : z ∉ L.lattice := by rwa [← hz_eq]
    have h2z_not : 2 * z ∉ L.lattice := by
      intro hmem
      have hmem' : (((2 * (j : ℤ) : ℤ) : ℂ) + ((2 * (k : ℤ) : ℤ) : ℂ) * α) * (u : ℂ) ∈ L.lattice := by
        have : (((2 * (j : ℤ) : ℤ) : ℂ) + ((2 * (k : ℤ) : ℤ) : ℂ) * α) * (u : ℂ) = 2 * z := by
          dsimp [z]; push_cast; ring
        rwa [this]
      have := hfaith (2 * j) (2 * k) hmem'
      omega
    have hxjk' : (xjk : ℂ) = L.weierstrassP z := by simpa [hz_eq] using hxjk
    have hyjk' : (yjk : ℂ) = L.derivWeierstrassP z / 2 := by simpa [hz_eq] using hyjk
    have hYne : Y ≠ 0 := by
      intro h0
      have hP'0 : L.derivWeierstrassP z = 0 := by
        have h1 : L.derivWeierstrassP z / 2 = 0 := by
          rw [← hyjk', ← hYZ, h0, zero_div]
        linear_combination 2 * h1
      exact h2z_not ((derivWeierstrassP_eq_zero_iff L hz_not).mp hP'0)
    have hht : (WeierstrassCurve.Affine.Point.some xjk yjk hns_jk).naiveHeight ≤
        2 * ((j : ℝ) ^ 2 * (P.naiveHeight + C_h / 2) +
          (k : ℝ) ^ 2 * (Q.naiveHeight + C_h / 2)) + C_h := by
      rw [← hpjk, ← hpj, ← hpk]
      exact hCh P Q j k
    have hmax' : max ‖X‖ (max ‖Y‖ ‖Z‖) ≤
        C_1 * Real.exp (4 * (2 * ((j : ℝ) ^ 2 * (P.naiveHeight + C_h / 2) +
          (k : ℝ) ^ 2 * (Q.naiveHeight + C_h / 2)) + C_h)) := by
      refine hmax.trans ?_
      dsimp [C_1]
      gcongr
    exact ⟨X, Y, Z, hXi, hYi, hZi, hXF, hYF, hZF, hYne, hZne, hZ_ge1, hXZ.trans hxjk', hYZ.trans hyjk', hmax'⟩
  refine ⟨{
    F := F
    hF_imagQuad := fun _ => hF
    hF_rat := by intro h; omega
    x0 := 0
    C_0 := C_0
    C_1 := C_1
    C_2 := C_2
    c_3 := c_3
    C_4 := C_4
    C_Φ := C_Φ
    c_Φ := c_Φ
    C_Θ := C_Θ
    c_Θ := c_Θ
    C_tot := C_tot
    r_E' := FormalGroupAnalytic.rE A B
    c_τ := c_τ
    C_ε := C_ε
    R_2 := R_2
    hC_0 := hC_0
    hC_1 := hC_1
    hC_2 := hC_2
    hc_3 := hc_3
    hC_4 := hC_4
    hC_Φ := hC_Φ
    hc_Φ := hc_Φ
    hC_Θ := hC_Θ
    hc_Θ := hc_Θ
    hC_tot := hC_tot
    hr_E' := FormalGroupAnalytic.rE_pos A B
    hc_τ := hc_τ
    hC_ε := fun K => by
      dsimp [C_ε]
      have : 0 ≤ c_τ * (K : ℝ) ^ (((1 : ℕ) : ℝ) / 2) :=
        mul_nonneg hc_τ.le (Real.rpow_nonneg (Nat.cast_nonneg K) _)
      linarith
    hR_2 := hR_2
    htheta := htheta
    hr_E'_le := le_rfl
    hstep3 := hstep3
    grid_exists := fun L_grid hL => by
      dsimp [gridCard]
      let S : Finset (ℕ × ℕ) := (Finset.Icc 1 (L_grid + 1)) ×ˢ (Finset.Icc 1 (L_grid + 1))
      have hS_card : L_grid ^ 2 + 1 ≤ S.card := by
        have h1 : S.card = (L_grid + 1) * (L_grid + 1) := by
          simp [S, Finset.card_product]
        rw [h1]
        nlinarith
      have hS_inj : Set.InjOn
          (fun p : ℕ × ℕ => L.weierstrassP (((p.1 : ℂ) + (p.2 : ℂ) * α) * (u : ℂ)))
          (S : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hj₁ : 1 ≤ p₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₁).1).1
        have hj₂ : 1 ≤ p₂.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₂).1).1
        have hz₁ : ((p₁.1 : ℂ) + (p₁.2 : ℂ) * α) * (u : ℂ) ∉ L.lattice := by
          intro hm; have := hfaith p₁.1 p₁.2 (by push_cast; exact hm); omega
        have hz₂ : ((p₂.1 : ℂ) + (p₂.2 : ℂ) * α) * (u : ℂ) ∉ L.lattice := by
          intro hm; have := hfaith p₂.1 p₂.2 (by push_cast; exact hm); omega
        rcases (weierstrassP_eq_iff L hz₁ hz₂).mp heq with hp | hm
        · have hsum : (((p₁.1 + p₂.1 : ℤ) : ℂ) + ((p₁.2 + p₂.2 : ℤ) : ℂ) * α) * (u : ℂ) ∈ L.lattice := by
            have : (((p₁.1 + p₂.1 : ℤ) : ℂ) + ((p₁.2 + p₂.2 : ℤ) : ℂ) * α) * (u : ℂ) =
                ((p₁.1 : ℂ) + (p₁.2 : ℂ) * α) * (u : ℂ) +
                  ((p₂.1 : ℂ) + (p₂.2 : ℂ) * α) * (u : ℂ) := by push_cast; ring
            rwa [this]
          have := hfaith (p₁.1 + p₂.1) (p₁.2 + p₂.2) hsum
          omega
        · have hsub : (((p₁.1 - p₂.1 : ℤ) : ℂ) + ((p₁.2 - p₂.2 : ℤ) : ℂ) * α) * (u : ℂ) ∈ L.lattice := by
            have : (((p₁.1 - p₂.1 : ℤ) : ℂ) + ((p₁.2 - p₂.2 : ℤ) : ℂ) * α) * (u : ℂ) =
                ((p₁.1 : ℂ) + (p₁.2 : ℂ) * α) * (u : ℂ) -
                  ((p₂.1 : ℂ) + (p₂.2 : ℂ) * α) * (u : ℂ) := by push_cast; ring
            rwa [this]
          have ⟨ha, hb⟩ := hfaith (p₁.1 - p₂.1) (p₁.2 - p₂.2) hsub
          exact Prod.ext (by omega) (by omega)
      obtain ⟨Λ_pair, hΛ_sub, hΛ_card, _⟩ :=
        PointGridCore.exists_subset_avoiding_zero S
          (fun p : ℕ × ℕ => L.weierstrassP (((p.1 : ℂ) + (p.2 : ℂ) * α) * (u : ℂ)))
          (L_grid ^ 2) hS_card hS_inj
      have hinj_lam : Function.Injective (fun p : ℕ × ℕ => (p.1 : ℂ) + (p.2 : ℂ) * α) := by
        intro p₁ p₂ heq
        by_contra hne
        have hneZ : ((p₁.1 : ℤ), (p₁.2 : ℤ)) ≠ ((p₂.1 : ℤ), (p₂.2 : ℤ)) := by
          intro h
          have h1 : (p₁.1 : ℤ) = (p₂.1 : ℤ) := congrArg Prod.fst h
          have h2 : (p₁.2 : ℤ) = (p₂.2 : ℤ) := congrArg Prod.snd h
          exact hne (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
        exact PeriodInterpolationBridge.period_centres_distinct_CM hαim (r := (1 : ℚ)) one_ne_zero
          hneZ (by simpa using heq)
      let Λ_grid : Finset ℂ := Λ_pair.image (fun p : ℕ × ℕ => (p.1 : ℂ) + (p.2 : ℂ) * α)
      choose Xjk Yjk Zjk hX_int hY_int hZ_int hX_F hY_F hZ_F hY_ne hZ_ne hZ_ge1 hX_eq hY_eq hX_max using
        fun (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) => hrep j k hj hk
      let X_of : ℂ → ℂ := fun lam =>
        if h : ∃ p : ℕ × ℕ, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℂ) + (p.2 : ℂ) * α = lam
        then Xjk h.choose.1 h.choose.2 h.choose_spec.1 h.choose_spec.2.1 else 0
      let Y_of : ℂ → ℂ := fun lam =>
        if h : ∃ p : ℕ × ℕ, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℂ) + (p.2 : ℂ) * α = lam
        then Yjk h.choose.1 h.choose.2 h.choose_spec.1 h.choose_spec.2.1 else 0
      let Z_of : ℂ → ℂ := fun lam =>
        if h : ∃ p : ℕ × ℕ, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℂ) + (p.2 : ℂ) * α = lam
        then Zjk h.choose.1 h.choose.2 h.choose_spec.1 h.choose_spec.2.1 else 1
      refine ⟨Λ_grid, fun lam => lam * (u : ℂ), X_of, Y_of, Z_of, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hinj_lam, hΛ_card]
      · intro lam hlam
        rcases Finset.mem_image.mp hlam with ⟨⟨j, k⟩, hjk, rfl⟩
        have hjkS : (j, k) ∈ S := hΛ_sub hjk
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_product.mp hjkS).1).1
        have hj_le : j ≤ L_grid + 1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hjkS).1).2
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_product.mp hjkS).2).1
        have hk_le : k ≤ L_grid + 1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hjkS).2).2
        have hj_le2 : (j : ℝ) ≤ 2 * (L_grid : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * L_grid)
        have hk_le2 : (k : ℝ) ≤ 2 * (L_grid : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * L_grid)
        have hK_ge1 : (1 : ℝ) ≤ ((L_grid ^ 2 : ℕ) : ℝ) := by
          have : 1 ≤ L_grid ^ 2 := by nlinarith
          exact_mod_cast this
        have hsqrt : (((L_grid ^ 2 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) = (L_grid : ℝ) := by
          push_cast
          rw [← Real.rpow_natCast (L_grid : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg L_grid)]
          norm_num
        have hex : ∃ p : ℕ × ℕ, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
            (p.1 : ℂ) + (p.2 : ℂ) * α = (j : ℂ) + (k : ℂ) * α := ⟨(j, k), hj1, hk1, rfl⟩
        have hch : hex.choose = (j, k) := hinj_lam hex.choose_spec.2.2
        have hch1 : hex.choose.1 = j := congrArg Prod.fst hch
        have hch2 : hex.choose.2 = k := congrArg Prod.snd hch
        have hXeq : X_of ((j : ℂ) + (k : ℂ) * α) =
            Xjk hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1 := by
          simp only [X_of, hex, ↓reduceDIte]
        have hYeq : Y_of ((j : ℂ) + (k : ℂ) * α) =
            Yjk hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1 := by
          simp only [Y_of, hex, ↓reduceDIte]
        have hZeq : Z_of ((j : ℂ) + (k : ℂ) * α) =
            Zjk hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1 := by
          simp only [Z_of, hex, ↓reduceDIte]
        have hlam_int : IsIntegral ℤ ((j : ℂ) + (k : ℂ) * α) :=
          (isIntegral_natCast j).add ((isIntegral_natCast k).mul hα_int)
        have hlam_F : (j : ℂ) + (k : ℂ) * α ∈ F :=
          F.add_mem (natCast_mem F j) (F.mul_mem (natCast_mem F k) hαF)
        have hlam_norm : ‖(j : ℂ) + (k : ℂ) * α‖ ≤
            c_τ * (((L_grid ^ 2 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) := by
          rw [hsqrt]
          calc ‖(j : ℂ) + (k : ℂ) * α‖
              ≤ ‖(j : ℂ)‖ + ‖(k : ℂ) * α‖ := norm_add_le _ _
            _ = (j : ℝ) + (k : ℝ) * ‖α‖ := by
                rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
            _ ≤ 2 * (L_grid : ℝ) + (2 * (L_grid : ℝ)) * ‖α‖ := by gcongr
            _ = c_τ * (L_grid : ℝ) := by dsimp [c_τ]; ring
        have hz_not : ((j : ℂ) + (k : ℂ) * α) * (u : ℂ) ∉ L.lattice := by
          intro hm; have := hfaith j k (by push_cast; exact hm); omega
        have hz_norm : ‖((j : ℂ) + (k : ℂ) * α) * (u : ℂ)‖ ≤
            C_0 * (((L_grid ^ 2 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) := by
          rw [hsqrt, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hlam_L : ‖(j : ℂ) + (k : ℂ) * α‖ ≤ c_τ * (L_grid : ℝ) := by
            rwa [hsqrt] at hlam_norm
          calc ‖(j : ℂ) + (k : ℂ) * α‖ * |u|
              ≤ (c_τ * (L_grid : ℝ)) * |u| := by gcongr
            _ ≤ (c_τ * |u| + 1) * (L_grid : ℝ) := by
                nlinarith [abs_nonneg u]
        have hcoord : max ‖X_of ((j : ℂ) + (k : ℂ) * α)‖
            (max ‖Y_of ((j : ℂ) + (k : ℂ) * α)‖ ‖Z_of ((j : ℂ) + (k : ℂ) * α)‖) ≤
            C_1 * Real.exp (C_2 * ((L_grid ^ 2 : ℕ) : ℝ) ^ 1) := by
          rw [hXeq, hYeq, hZeq]
          refine (hX_max hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1).trans ?_
          rw [hch1, hch2]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by linarith)
          have hP_nn : 0 ≤ P.naiveHeight := naiveHeight_nonneg P
          have hQ_nn : 0 ≤ Q.naiveHeight := naiveHeight_nonneg Q
          have hj_sq : (j : ℝ) ^ 2 ≤ 4 * (L_grid : ℝ) ^ 2 := by nlinarith
          have hk_sq : (k : ℝ) ^ 2 ≤ 4 * (L_grid : ℝ) ^ 2 := by nlinarith
          have hK_eq : ((L_grid ^ 2 : ℕ) : ℝ) ^ 1 = (L_grid : ℝ) ^ 2 := by push_cast; ring
          have hL2_ge1 : (1 : ℝ) ≤ (L_grid : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (L_grid : ℝ) := by exact_mod_cast (by omega : 1 ≤ L_grid)
            nlinarith
          rw [hK_eq]
          dsimp [C_2]
          nlinarith
        have hP_le : ‖L.weierstrassP (((j : ℂ) + (k : ℂ) * α) * (u : ℂ))‖ ≤
            C_1 * Real.exp (C_2 * ((L_grid ^ 2 : ℕ) : ℝ) ^ 1) := by
          have h1 : X_of ((j : ℂ) + (k : ℂ) * α) / Z_of ((j : ℂ) + (k : ℂ) * α) =
              L.weierstrassP (((j : ℂ) + (k : ℂ) * α) * (u : ℂ)) := by
            rw [hXeq, hZeq,
              hX_eq hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1, hch1, hch2]
          have hZ1 : 1 ≤ ‖Z_of ((j : ℂ) + (k : ℂ) * α)‖ := by
            rw [hZeq]
            exact hZ_ge1 hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1
          rw [← h1, norm_div]
          calc ‖X_of ((j : ℂ) + (k : ℂ) * α)‖ / ‖Z_of ((j : ℂ) + (k : ℂ) * α)‖
              ≤ ‖X_of ((j : ℂ) + (k : ℂ) * α)‖ / 1 :=
                div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hZ1
            _ = ‖X_of ((j : ℂ) + (k : ℂ) * α)‖ := div_one _
            _ ≤ C_1 * Real.exp (C_2 * ((L_grid ^ 2 : ℕ) : ℝ) ^ 1) := (le_max_left _ _).trans hcoord
        have hσ_lb : c_3 * Real.exp (-(C_4 * ((L_grid ^ 2 : ℕ) : ℝ) ^ 1)) ≤
            ‖WeierstrassSigma.sigma L (((j : ℂ) + (k : ℂ) * α) * (u : ℂ))‖ :=
          hσ_bound (((j : ℂ) + (k : ℂ) * α) * (u : ℂ)) ((L_grid ^ 2 : ℕ) : ℝ) 1
            hK_ge1 hz_not hP_le hz_norm
        have hY_le : ‖Y_of ((j : ℂ) + (k : ℂ) * α)‖ ≤
            C_1 * Real.exp (C_2 * ((L_grid ^ 2 : ℕ) : ℝ) ^ 1) :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hcoord
        have hZ_le : ‖Z_of ((j : ℂ) + (k : ℂ) * α)‖ ≤
            C_1 * Real.exp (C_2 * ((L_grid ^ 2 : ℕ) : ℝ) ^ 1) :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hcoord
        refine ⟨hlam_int, hlam_F, hlam_norm, by simp, hz_not, hz_norm, hσ_lb,
          by rw [hXeq]; exact hX_int hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1,
          by rw [hYeq]; exact hY_int hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1,
          by rw [hZeq]; exact hZ_int hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1,
          by rw [hXeq]; exact hX_F hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1,
          fun _ => by rw [hYeq]; exact hY_F hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1,
          by rw [hZeq]; exact hZ_F hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1,
          by rw [hYeq]; exact hY_ne hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1,
          by rw [hZeq]; exact hZ_ne hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1,
          by rw [hXeq, hZeq,
            hX_eq hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1, hch1, hch2],
          by rw [hYeq, hZeq,
            hY_eq hex.choose.1 hex.choose.2 hex.choose_spec.1 hex.choose_spec.2.1, hch1, hch2],
          hcoord, multiplier_bound_complex hC_1 hc_3 hY_le hZ_le hσ_lb⟩
  }, rfl⟩

end

end EllipticLog.GridDataAssembly
